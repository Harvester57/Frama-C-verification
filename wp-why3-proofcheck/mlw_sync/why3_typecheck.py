"""Reproducible offline Why3 typecheck over the 12 canonical frama_c_wp .mlw files.

Uses ephemeral ``--network=none`` Docker containers with ``docker create`` +
``docker cp`` + ``docker start -a`` + ``docker rm -f`` (never ``-v`` bind mounts).
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

CANONICAL_MLW_DIR = Path(__file__).resolve().parent / "canonical_mlw"
DEFAULT_IMAGE = "framac-certc:local"
DEFAULT_TIMEOUT_SECS = 60

CANONICAL_FILES: tuple[str, ...] = (
    "cbits.mlw",
    "cdiv.mlw",
    "cfloat.mlw",
    "cint.mlw",
    "cmath.mlw",
    "memaddr.mlw",
    "membytes_be.mlw",
    "membytes_le.mlw",
    "memory.mlw",
    "sequence.mlw",
    "vlist.mlw",
    "vset.mlw",
)

_CONTAINER_SCRIPT = """\
#!/usr/bin/env bash
set -euo pipefail
mkdir -p /tmp/work/frama_c_wp
cp /tmp/src/*.mlw /tmp/work/frama_c_wp/
cd /tmp/work
why3 --version
for f in frama_c_wp/*.mlw; do
  echo "TYPECHECK_START:$f"
  timeout "${WHY3_TIMEOUT:-60}" why3 prove --type-only -L /tmp/work "$f"
  echo "TYPECHECK_OK:$f"
done
echo "ALL_WHY3_TYPECHECK_OK"
"""


def run_offline_why3_typecheck(
    mlw_dir: Path = CANONICAL_MLW_DIR,
    image: str = DEFAULT_IMAGE,
    timeout_secs: int = DEFAULT_TIMEOUT_SECS,
) -> dict[str, Any]:
    """Typecheck all 12 canonical .mlw files offline inside ``image``."""
    mlw_dir = mlw_dir.resolve()
    missing = [name for name in CANONICAL_FILES if not (mlw_dir / name).is_file()]
    if missing:
        raise FileNotFoundError(f"Missing canonical .mlw files in {mlw_dir}: {missing}")

    cid: str | None = None
    with tempfile.TemporaryDirectory(prefix="why3_tc_") as tmpdir:
        script_path = Path(tmpdir) / "run_typecheck.sh"
        script_path.write_bytes(_CONTAINER_SCRIPT.encode("utf-8"))

        create_cmd = [
            "docker",
            "create",
            "--network=none",
            "-e",
            f"WHY3_TIMEOUT={timeout_secs}",
            image,
            "bash",
            "/tmp/run_typecheck.sh",
        ]
        created = subprocess.run(create_cmd, capture_output=True, text=True, encoding="utf-8", check=True)
        cid = created.stdout.strip()
        try:
            subprocess.run(
                ["docker", "cp", str(mlw_dir), f"{cid}:/tmp/src"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=True,
            )
            subprocess.run(
                ["docker", "cp", str(script_path), f"{cid}:/tmp/run_typecheck.sh"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=True,
            )
            run_proc = subprocess.run(
                ["docker", "start", "-a", cid],
                capture_output=True,
                text=True,
                encoding="utf-8",
                check=False,
            )
        finally:
            if cid:
                subprocess.run(
                    ["docker", "rm", "-f", cid],
                    capture_output=True,
                    text=True,
                    encoding="utf-8",
                    check=False,
                )

    stdout = run_proc.stdout
    stderr = run_proc.stderr
    why3_version = ""
    passed_files: list[str] = []
    for line in stdout.splitlines():
        if line.startswith("Why3 platform"):
            why3_version = line.strip()
        elif line.startswith("TYPECHECK_OK:"):
            passed_files.append(Path(line.split(":", 1)[1].strip()).name)

    ok = (
        run_proc.returncode == 0
        and "ALL_WHY3_TYPECHECK_OK" in stdout
        and sorted(passed_files) == sorted(CANONICAL_FILES)
    )
    return {
        "ok": ok,
        "image": image,
        "why3_version": why3_version,
        "returncode": run_proc.returncode,
        "files_checked": sorted(passed_files),
        "expected_files": list(CANONICAL_FILES),
        "stdout": stdout,
        "stderr": stderr,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Offline Why3 typecheck over canonical frama_c_wp .mlw files.")
    parser.add_argument("--mlw-dir", type=Path, default=CANONICAL_MLW_DIR)
    parser.add_argument("--image", default=DEFAULT_IMAGE)
    parser.add_argument("--timeout", type=int, default=DEFAULT_TIMEOUT_SECS)
    parser.add_argument("--json-out", type=Path, default=None)
    args = parser.parse_args(argv)

    result = run_offline_why3_typecheck(
        mlw_dir=args.mlw_dir,
        image=args.image,
        timeout_secs=args.timeout,
    )
    if args.json_out is not None:
        summary = {k: v for k, v in result.items() if k not in ("stdout", "stderr")}
        args.json_out.write_bytes((json.dumps(summary, indent=2) + "\n").encode("utf-8"))

    if result["ok"]:
        print(
            f"Why3 typecheck PASSED ({len(result['files_checked'])}/12 files) "
            f"using {result['why3_version']} in {result['image']}"
        )
        return 0
    print(f"Why3 typecheck FAILED (rc={result['returncode']})", file=sys.stderr)
    if result["stdout"]:
        print(result["stdout"], file=sys.stderr)
    if result["stderr"]:
        print(result["stderr"], file=sys.stderr)
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
