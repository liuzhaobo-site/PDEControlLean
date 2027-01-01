"""Exercise dependency rejection on disposable Git repositories only."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


class Integrity(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.repo = self.root / ".lake/packages/probe"
        self.repo.mkdir(parents=True)
        self.git("init", "-q")
        self.file = self.repo / "Example.lean"
        self.file.write_text("-- initial\n")
        self.git("add", ".")
        self.git("-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                 "-c", "commit.gpgsign=false", "commit", "-qm", "fixture")
        rev = self.git("rev-parse", "HEAD").strip()
        (self.root / "lake-manifest.json").write_text(json.dumps(
            {"packages": [{"name": "probe", "rev": rev}]}))

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True)

    def check(self, error=None):
        result = subprocess.run([sys.executable, str(ROOT/"dependency_check.py")],
                                cwd=self.root, text=True, capture_output=True)
        if error:
            self.assertNotEqual(result.returncode, 0)
            self.assertIn(error, result.stderr)
        else:
            self.assertEqual(result.returncode, 0, result.stderr)

    def test_dirty(self):
        self.check()
        self.file.write_text("-- modified\n")
        self.check("worktree-probe")
        self.git("add", ".")
        self.check("index-probe")
        self.file.write_text("-- initial\n")
        self.check("index-probe")

    def test_hidden(self):
        self.git("update-index", "--assume-unchanged", self.file.name)
        self.file.write_text("-- hidden\n")
        self.check("index flags")

    def test_extra(self):
        (self.repo/"Extra.lean").write_text("-- extra\n")
        self.check("Untracked")

    def test_pin(self):
        (self.root/"lake-manifest.json").write_text(json.dumps(
            {"packages": [{"name": "probe", "rev": "0"*40}]}))
        self.check("mismatch")


if __name__ == "__main__":
    unittest.main()
