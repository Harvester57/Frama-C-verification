"""Make the ledger tools importable as plain modules, the way the command-line entry points see them."""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
