"""Stage declared inputs into a fresh, privately owned timing sandbox."""
import errno
import fcntl
import os
from pathlib import Path
import shutil
import stat
import sys

from streaming_8x4_tt_rehearsal import file_record, hash_string, require, stat_identity


def _clone_macos(source, target):
    # Unlike cp -c, clonefile creates the destination exclusively and tells us
    # why it failed. Never retry an existing file, permission or I/O error.
    import ctypes

    clone = getattr(ctypes.CDLL(None, use_errno=True), "clonefile", None)
    if clone is None:
        return False
    clone.argtypes = (ctypes.c_char_p, ctypes.c_char_p, ctypes.c_uint32)
    if clone(os.fsencode(source), os.fsencode(target), 0x0003) == 0:  # NOFOLLOW | NOOWNERCOPY
        return True
    error = ctypes.get_errno()
    if error in (errno.ENOTSUP, errno.EOPNOTSUPP, errno.EXDEV, errno.ENOSYS):
        return False
    raise OSError(error, os.strerror(error), target)


def _materialize(source, target):
    spef = source.suffix == target.suffix == ".spef"
    if spef and sys.platform == "darwin" and _clone_macos(source, target):
        # clonefile inherits the source mode, unlike an ordinary data copy.
        # The runner just created this input directory with the same umask.
        target.chmod(target.parent.stat().st_mode & 0o644, follow_symlinks=False)
        return
    with source.open("rb") as src, target.open("xb") as dst:
        if spef and sys.platform == "linux" and hasattr(fcntl, "FICLONE"):
            try:
                fcntl.ioctl(dst.fileno(), fcntl.FICLONE, src.fileno())
                return
            except OSError as error:
                if error.errno not in (errno.EOPNOTSUPP, errno.EXDEV, errno.ENOTTY, errno.EINVAL, errno.ENOSYS):
                    raise
        shutil.copyfileobj(src, dst, length=1024 * 1024)


def copy_input(source, target, expected):
    """Create once and verify exact bytes before the plan admits this input.

    A failed attempt may contain partial files. Never reuse that directory.
    PDK installs can have directory aliases, but the input itself must be a
    regular file and the output directory must be canonical.
    """
    require(hash_string(expected), f"Missing SHA-256 for {target.name}")
    require(target.parent.resolve(strict=True) == target.parent.absolute() and "\x00" not in target.name,
            f"Unsafe timing destination: {target}")
    before = source.lstat()
    require(stat.S_ISREG(before.st_mode), f"Not a regular staging input: {source}")
    try:
        _materialize(source, target)
    except FileExistsError as error:
        raise ValueError(f"Staging over an existing input: {target}") from error
    require(target.lstat().st_nlink == 1 and not target.samefile(source), f"Shared input inode: {target}")
    file_record(target.parent, target.name, expected)
    require(stat_identity(source.lstat()) == stat_identity(before), f"Input changed during staging: {source}")


def stage_inputs(out, source, plan):
    """Copy only top-level /work inputs. The native worker checks its own dependencies."""
    root = out / "inputs"
    root.mkdir()
    (out / "results").mkdir()
    for path, sha in plan["inputs"].items():
        if Path(path).parent == Path("/work"):
            name = Path(path).name
            copy_input(source / "inputs" / name, root / name, sha)
