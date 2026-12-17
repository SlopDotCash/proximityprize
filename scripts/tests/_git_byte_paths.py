"""Create a tracked byte name even on filesystems that require UTF-8."""

from contextlib import ExitStack
import errno
import os
from pathlib import Path
import subprocess
from unittest.mock import patch


def track_bytes(root: Path, name: bytes, data: bytes, stack: ExitStack) -> None:
    """Use a real file when possible. On APFS stage the same blob directly."""
    path = root / os.fsdecode(name)
    try:
        path.write_bytes(data)
    except OSError as exc:
        if exc.errno != errno.EILSEQ:
            raise
    else:
        subprocess.run(["git", "add", "--", os.fsdecode(name)], cwd=root, check=True)
        return

    oid = subprocess.check_output(["git", "hash-object", "-w", "--stdin"],
                                  cwd=root, input=data).strip()
    subprocess.run(["git", "update-index", "-z", "--index-info"], cwd=root,
                   input=b"100644 " + oid + b"\t" + name + b"\0", check=True)
    # The worktree comparison must not report this indexed file as deleted.
    subprocess.run(["git", "update-index", "--skip-worktree", "-z", "--stdin"],
                   cwd=root, input=name + b"\0", check=True)

    # Keep all Git queries real, including reads by tree ID. Redirect only
    # reads and stats of the unrepresentable name in the worktree audits.
    fixture = root / ".git" / "byte-name-fixture"
    fixture.write_bytes(data)
    original_open, original_stat = Path.open, Path.stat

    def open_file(file, *args, **kwargs):
        return original_open(fixture if file == path else file, *args, **kwargs)

    def stat_file(file, *args, **kwargs):
        return original_stat(fixture if file == path else file, *args, **kwargs)

    stack.enter_context(patch.object(Path, "open", open_file))
    stack.enter_context(patch.object(Path, "stat", stat_file))
