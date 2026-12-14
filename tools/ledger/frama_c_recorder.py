"""Stands in front of `frama-c` during a replay and writes down each call. Runs inside the container.

    python3 frama_c_recorder.py <the real frama-c> <calls.jsonl> [arguments of the call ...]

`replay_stage.py --diff` puts a two-line `frama-c` first on `PATH` that starts this file, so the
stage's script is not edited. The call goes on to the real program with the same arguments, the
same standard input, and the same working directory; what the program writes is passed on as it
comes, and the exit code is the program's.

Two lines are appended to the record per call: one when it starts (arguments, directory) and one
when it ends (exit code or signal, number of bytes written and their SHA-256, seconds). A call
with no second line was killed with its recorder. The output itself is not kept.

A signal that cannot be passed on (`timeout -s KILL`, or `timeout -k` after a program that does
not end on TERM) kills the recorder alone. On Linux the kernel is asked to send KILL to the
program at that moment, so that it does not go on running behind a caller that believes it
ended; the first line of the call says whether that could be asked.

When the caller sent standard output and standard error to the same place (`2>&1`), the program is
given one pipe for both, so the order of its lines is the order the caller would have seen.

Standard library only: the image's own Python runs it.
"""

from __future__ import annotations

import hashlib
import json
import os
import signal
import subprocess
import sys
import threading
import time
from typing import Any


def append(path: str, line: dict[str, Any]) -> None:
    """One `write` on a descriptor opened for appending: calls made at the same time do not mix."""
    data = (json.dumps(line, sort_keys=True, ensure_ascii=True) + "\n").encode("ascii")
    descriptor = os.open(path, os.O_WRONLY | os.O_APPEND | os.O_CREAT, 0o644)
    try:
        os.write(descriptor, data)
    finally:
        os.close(descriptor)


def same_place(first: int, second: int) -> bool:
    try:
        one, two = os.fstat(first), os.fstat(second)
    except OSError:
        return False
    return (one.st_dev, one.st_ino) == (two.st_dev, two.st_ino)


def relay(source: Any, target: int, seen: dict[str, Any]) -> None:
    """Pass on what the program writes, and count and hash it."""
    digest = hashlib.sha256()
    size = 0
    open_target = True
    while True:
        try:
            chunk = os.read(source.fileno(), 65536)
        except OSError:
            break
        if not chunk:
            break
        digest.update(chunk)
        size += len(chunk)
        view = memoryview(chunk)
        while open_target and view:
            try:
                view = view[os.write(target, view) :]
            except OSError:
                # The reader went away (`| head -1`): close our end, so the program sees it too.
                open_target = False
                source.close()
        if not open_target:
            break
    seen["bytes"], seen["sha256"] = size, digest.hexdigest()


def killed_with_the_recorder() -> Any:
    """What the program runs before it starts, to be sent KILL when this recorder dies; None where that cannot be asked."""
    if not sys.platform.startswith("linux"):
        return None
    try:
        import ctypes

        prctl = ctypes.CDLL(None, use_errno=True).prctl
    except ImportError, OSError, AttributeError, TypeError:
        return None
    recorder = os.getpid()

    def ask() -> None:
        prctl(1, int(signal.SIGKILL), 0, 0, 0)  # PR_SET_PDEATHSIG
        if os.getppid() != recorder:
            # The recorder died before the request was made: nothing would be sent.
            os.kill(os.getpid(), signal.SIGKILL)

    return ask


def main() -> int:
    real, record, arguments = sys.argv[1], sys.argv[2], sys.argv[3:]
    call = f"{os.getpid()}-{time.time_ns()}"
    before_it_starts = killed_with_the_recorder()
    append(
        record,
        {
            "call": call,
            "event": "start",
            "argv": ["frama-c", *arguments],
            "cwd": os.getcwd(),
            "dies_with_the_recorder": before_it_starts is not None,
        },
    )
    started = time.monotonic()
    merged = same_place(1, 2)
    # No thread is running yet, so the function run in the new process is safe to call.
    more: dict[str, Any] = {"preexec_fn": before_it_starts} if before_it_starts is not None else {}
    process = subprocess.Popen(
        [real, *arguments],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT if merged else subprocess.PIPE,
        **more,
    )

    def pass_on(number: int, _frame: Any) -> None:
        if process.poll() is None:
            try:
                process.send_signal(number)
            except OSError:
                pass

    for name in ("SIGTERM", "SIGINT", "SIGHUP"):
        number = getattr(signal, name, None)
        if number is not None:
            signal.signal(number, pass_on)
    out: dict[str, Any] = {}
    err: dict[str, Any] = {}
    readers = [threading.Thread(target=relay, args=(process.stdout, 1, out))]
    if not merged:
        readers.append(threading.Thread(target=relay, args=(process.stderr, 2, err)))
    for reader in readers:
        reader.start()
    for reader in readers:
        reader.join()
    code = process.wait()
    line: dict[str, Any] = {
        "call": call,
        "event": "end",
        "exit_code": code if code >= 0 else None,
        "signal": -code if code < 0 else None,
        "seconds": round(time.monotonic() - started, 2),
        "streams": "stdout and stderr together" if merged else "stdout, then stderr",
        "output_bytes": out.get("bytes", 0) + err.get("bytes", 0),
        "output_sha256": hashlib.sha256((out.get("sha256", "") + "\n" + err.get("sha256", "")).encode()).hexdigest(),
    }
    append(record, line)
    if code < 0:
        # End the way the program ended, so the caller reads the same status.
        signal.signal(-code, signal.SIG_DFL)
        os.kill(os.getpid(), -code)
        return 128 - code
    return code


if __name__ == "__main__":
    sys.exit(main())
