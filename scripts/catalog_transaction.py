"""Local single-writer transaction for the fixed catalog files.

Each replacement is atomic. The on-disk journal provides all-or-rollback
recovery across files, not a simultaneous snapshot for uncoordinated readers.
Run the importer on an offline checkout, never a directory served directly.
"""
from __future__ import annotations

from contextlib import contextmanager
import hashlib
import json
import os
from pathlib import Path
import stat
import tempfile
from typing import Iterator

Snapshot = dict[Path, bytes | None]


def _sync_dir(directory: Path) -> None:
    fd = os.open(directory, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def _write(path: Path, content: bytes) -> None:
    with path.open("xb") as stream:
        stream.write(content)
        stream.flush()
        os.fsync(stream.fileno())


def _digest(content: bytes | None) -> str | None:
    return None if content is None else hashlib.sha256(content).hexdigest()


def _read(path: Path) -> bytes | None:
    if path.is_symlink() or (path.exists() and not path.is_file()):
        raise ValueError(f"Not a regular catalog file: {path.name}")
    return path.read_bytes() if path.exists() else None


class CatalogFiles:
    """All paths are supplied by trusted code, never taken from a manifest or journal."""

    def __init__(self, shards: Path, manifest: Path, report: Path, slugs: list[str]):
        self.data = manifest.parent
        self.shards = shards
        self.manifest = manifest
        self.report = report
        self.files = [shards / f"{slug}.json" for slug in [*slugs, "flagship"]] + [report, manifest]
        if (report.parent != self.data or shards.parent != self.data
                or len(set(self.files)) != len(self.files) or shards.is_symlink() or self.data.is_symlink()):
            raise ValueError("Invalid catalog layout")
        # Keep the journal outside the deployed web/ tree.
        self.private = self.data.parent.parent if self.data.parts[-2:] == ("web", "data") else self.data
        if self.private.is_symlink() or (self.private != self.data and self.data.parent.is_symlink()):
            raise ValueError("Invalid catalog parent directory")
        self.pending = self.private / ".catalog-import.pending"

    @contextmanager
    def lock(self) -> Iterator[None]:
        """Serialize local writers without creating a lock file, including in dry runs."""
        try:
            import fcntl
        except ImportError as exc:
            raise RuntimeError("Catalog imports require POSIX file locking") from exc
        fd = os.open(self.data, os.O_RDONLY | os.O_DIRECTORY)
        try:
            try:
                fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError as exc:
                raise RuntimeError("Another catalog import is running") from exc
            yield
        finally:
            os.close(fd)

    def snapshot(self) -> Snapshot:
        if self.shards.is_symlink() or self.data.is_symlink():
            raise ValueError("Unexpected link in catalog layout")
        if self.shards.exists():
            extra = set(self.shards.iterdir()) - set(self.files)
            if extra:
                raise ValueError(f"Unexpected file in shards: {min(extra).name}")
        return {p: _read(p) for p in self.files}

    def start(self) -> Snapshot:
        if self.pending.exists() or self.pending.is_symlink():
            raise RuntimeError("Interrupted catalog transaction. Inspect the checkout and run --recover first.")
        return self.snapshot()

    def _finish(self, work: Path) -> None:
        # Removing the pending name is the commit point. Garbage is not a live journal.
        os.replace(self.pending, work)
        try:
            _sync_dir(self.private)
        except OSError:
            os.replace(work, self.pending)
            raise

    def _restore(self) -> None:
        """Validate all backups and destinations before restoring any. Safe to retry."""
        if self.pending.is_symlink() or not self.pending.is_dir():
            raise ValueError("Invalid transaction directory")
        raw = _read(self.pending / "plan.json")
        if not raw or _read(self.pending / "plan.sha256") != hashlib.sha256(raw).hexdigest().encode("ascii"):
            raise ValueError("Missing or damaged import recovery plan")
        plan = json.loads(raw)
        if (not isinstance(plan, dict) or plan.get("version") != 1
                or not isinstance(plan.get("had_shards_dir"), bool) or not isinstance(plan.get("files"), dict)
                or set(plan["files"]) != {str(p.relative_to(self.data)) for p in self.files}):
            raise ValueError("Invalid import recovery plan")
        current = self.snapshot()
        original: Snapshot = {}
        for i, path in enumerate(self.files):
            item = plan["files"][str(path.relative_to(self.data))]
            old, new = item["old"], item["new"]
            if _digest(current[path]) not in (old, new):
                raise ValueError(f"File changed since interruption: {path.name}. Keep the journal for review.")
            backup = current[path] if old == new else _read(self.pending / f"{i}.old")
            if _digest(backup) != old:
                raise ValueError(f"Missing or damaged backup for {path.name}")
            original[path] = backup
        for i, path in enumerate(self.files):
            if current[path] == original[path]:
                continue
            if _read(path) != current[path]:
                raise ValueError("Concurrent catalog change during recovery")
            content = original[path]
            if content is None:
                path.unlink()  # Only files created by this interrupted transaction.
            else:
                # Keep even an interrupted restore inside the pending journal.
                with tempfile.TemporaryDirectory(dir=self.pending, prefix=".undo-") as name:
                    staged = Path(name) / f"{i}.restore"
                    _write(staged, content)
                    staged.chmod(stat.S_IMODE((self.pending / f"{i}.old").stat().st_mode))
                    os.replace(staged, path)
            _sync_dir(path.parent)
        if not plan["had_shards_dir"] and self.shards.exists():
            self.shards.rmdir()
            _sync_dir(self.data)
        if self.snapshot() != original:
            raise RuntimeError("Incomplete restore. Retain the journal and run --recover.")
        with tempfile.TemporaryDirectory(dir=self.private, prefix=".catalog-done-") as name:
            self._finish(Path(name))

    def recover(self) -> bool:
        with self.lock():
            if not self.pending.exists() and not self.pending.is_symlink():
                return False
            self._restore()
            return True

    def publish(self, before: Snapshot, after: Snapshot) -> None:
        """Caller holds lock. Stage and verify data, then publish manifest last."""
        if set(before) != set(self.files) or set(after) != set(self.files):
            raise ValueError("Incomplete output set")
        if self.start() != before:
            raise RuntimeError("Catalog changed during import")
        if before == after:
            return
        if None in after.values():
            raise ValueError("Missing staged catalog file")
        if self.private.stat().st_dev != self.data.stat().st_dev or (
                self.shards.exists() and self.shards.stat().st_dev != self.data.stat().st_dev):
            raise RuntimeError("Catalog transaction requires a single filesystem")
        with tempfile.TemporaryDirectory(dir=self.private, prefix=".catalog-stage-") as name:
            work = Path(name)
            entries = {}
            for i, path in enumerate(self.files):
                old, new = before[path], after[path]
                entries[str(path.relative_to(self.data))] = {"old": _digest(old), "new": _digest(new)}
                if old == new:
                    continue
                if old is not None:
                    backup = work / f"{i}.old"
                    _write(backup, old)
                    backup.chmod(stat.S_IMODE(path.stat().st_mode))
                    if backup.read_bytes() != old:
                        raise OSError(f"Invalid backup for {path.name}")
                staged = work / f"{i}.new"
                _write(staged, new)
                if old is not None:
                    staged.chmod(stat.S_IMODE(path.stat().st_mode))
                if staged.read_bytes() != new:
                    raise OSError(f"Invalid staged output for {path.name}")
            plan = {"version": 1, "files": entries, "had_shards_dir": self.shards.exists()}
            payload = json.dumps(plan, sort_keys=True).encode("utf-8")
            _write(work / "plan.json", payload)
            _write(work / "plan.sha256", hashlib.sha256(payload).hexdigest().encode("ascii"))
            _sync_dir(work)
            if self.start() != before:
                raise RuntimeError("Catalog changed while staging")
            os.replace(work, self.pending)
            try:
                _sync_dir(self.private)
                if not self.shards.exists():
                    self.shards.mkdir()
                    _sync_dir(self.data)
                for i, path in enumerate(self.files):
                    if before[path] == after[path]:
                        continue
                    if _read(path) != before[path]:
                        raise RuntimeError(f"Concurrent edit of {path.name}")
                    os.replace(self.pending / f"{i}.new", path)
                    _sync_dir(path.parent)
                if self.snapshot() != after:
                    raise OSError("Published catalog does not match staged output")
                self._finish(work)
            except BaseException:
                if not self.pending.exists():
                    raise
                self._restore()
                raise
