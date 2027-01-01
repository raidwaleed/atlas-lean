#!/usr/bin/env python3
"""Tests for scripts/clean_git_environment.py and for what scripts/test_scripts.sh does in its place, and a check that
each test file of scripts/ that starts Git imports the module first.

    python3 -m unittest discover -s scripts -p test_clean_git_environment.py -v
"""

from __future__ import annotations

import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parent
sys.path.insert(0, str(SCRIPTS))

import clean_git_environment  # noqa: E402,F401

# Commits the folder it runs in. No hook of the caller's may run, and no automatic maintenance may still write once the
# commit is made.
COMMIT = """\
own() { git -c user.name=t -c user.email=t@t -c core.hooksPath=/dev/null -c maintenance.auto=false "$@"; }
own init -q && own add -A && own commit -qm x
"""
# The same, then the values of a setting.
COMMIT_AND_ASK = COMMIT + "git config --get-all core.hooksPath\n"
# Loads the test file it is given as far as its first import of a module of scripts/, whose names follow, and prints the
# file that this import finds.
FIRST_IMPORT = """\
import importlib.util, os, runpy, sys

class Watch:
    def find_spec(self, name, *_):
        if name.split(".")[-1] in sys.argv[2:]:
            sys.meta_path.remove(self)
            print(importlib.util.find_spec(name).origin, flush=True)
            os._exit(0)

sys.meta_path.insert(0, Watch())
runpy.run_path(sys.argv[1], run_name="suite")
"""


def files(root: Path) -> dict[Path, bytes]:
    return {path: path.read_bytes() for path in root.rglob("*") if path.is_file()}


class CleanGitEnvironment(unittest.TestCase):
    def setUp(self) -> None:
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.temp = Path(folder.name)
        self.own, self.other = self.temp / "own", self.temp / "other"
        for root in (self.own, self.other):
            root.mkdir()
            (root / "a.txt").write_text("a\n")
        subprocess.run(["bash", "-c", COMMIT], cwd=self.other, check=True)
        (self.other / "b.txt").write_text("b\n")  # a commit that reached this repository would take it

    def start(self, *command: str, **environment: str) -> subprocess.CompletedProcess[str]:
        """*command*, run in `own` with a setting and, as from a Git hook of `other`, with GIT_DIR and the like naming
        `other`, which it leaves as it is."""
        before = files(self.other)
        # GIT_CONFIG is no setting: it names the file that `git config` reads and writes.
        variables = {"GIT_DIR": str(self.other / ".git"), "GIT_WORK_TREE": str(self.other),
                     "GIT_INDEX_FILE": str(self.other / ".git/index"), "GIT_CONFIG": str(self.other / ".git/config"),
                     "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "core.hooksPath",
                     "GIT_CONFIG_VALUE_0": str(self.temp / "no-hooks")}
        done = subprocess.run(command, cwd=self.own, env={**os.environ, **variables, **environment},
                              stdout=subprocess.PIPE, text=True)
        self.assertEqual(files(self.other), before)
        return done

    def check(self, *command: str) -> None:
        """*command*, which runs COMMIT_AND_ASK, commits `own` and sees the caller's setting."""
        done = self.start(*command)
        tree = subprocess.check_output(["git", "ls-tree", "--name-only", "HEAD"], cwd=self.own, text=True)
        self.assertEqual(tree, "a.txt\n")
        self.assertIn(str(self.temp / "no-hooks"), done.stdout.splitlines())

    def shell_script(self) -> str:
        """scripts/test_scripts.sh up to where it has unset the variables, then COMMIT_AND_ASK."""
        head = re.match(r"(?s).*?\nunset [^\n]*\n", (SCRIPTS / "test_scripts.sh").read_text(encoding="utf-8"))
        path = self.temp / "test_scripts.sh"
        path.write_text(head[0] + COMMIT_AND_ASK, encoding="utf-8")
        return str(path)

    def test_a_suite_that_imports_the_module(self) -> None:
        program = ("import subprocess, sys\nsys.path.insert(0, sys.argv[1])\nimport clean_git_environment\n"
                   "subprocess.run(['bash', '-c', sys.argv[2]])")
        self.check(sys.executable, "-c", program, str(SCRIPTS), COMMIT_AND_ASK)

    def test_what_test_scripts_sh_starts(self) -> None:
        self.check("bash", self.shell_script())

    def test_test_scripts_sh_stops_when_it_cannot_list_the_variables(self) -> None:
        # Git fails at that question alone: its other commands still work.
        for name, script in (("git", f'[[ "$*" == *--local-env-vars ]] || exec {shutil.which("git")} "$@"\nexit 1\n'),
                             ("grep", "exit 2\n")):
            with self.subTest(failing=name):
                program = self.temp / f"failing-{name}" / name
                program.parent.mkdir()
                program.write_text("#!/usr/bin/env bash\n" + script)
                program.chmod(0o755)
                done = self.start("bash", self.shell_script(), PATH=f"{program.parent}{os.pathsep}{os.environ['PATH']}")
                self.assertNotEqual(done.returncode, 0)
                self.assertFalse((self.own / ".git").exists())


class Imports(unittest.TestCase):
    def test_a_test_file_that_starts_git_imports_the_module_first(self) -> None:
        # First among the modules of scripts/, as one that copies the environment while it is imported (bump_branch.py)
        # would keep the variables; and from this checkout, even when the folder it is started from has a module of that
        # name. A test file that runs Git only through the script it tests is seen here once it imports the module.
        modules = sorted(path.stem for path in SCRIPTS.rglob("*.py"))
        with tempfile.TemporaryDirectory() as folder:
            Path(folder, "clean_git_environment.py").touch()
            for path in sorted(SCRIPTS.rglob("test_*.py")):
                text = path.read_text(encoding="utf-8")
                if not re.search(r"""[\[(]["']git["']|import clean_git_environment""", text):
                    continue
                with self.subTest(path=path.relative_to(SCRIPTS).as_posix()):
                    done = subprocess.run([sys.executable, "-c", FIRST_IMPORT, str(path), *modules], cwd=folder,
                                          env={**os.environ, "PYTHONPATH": str(SCRIPTS.parent)},
                                          capture_output=True, text=True)
                    self.assertEqual(done.stdout.strip(), str(SCRIPTS / "clean_git_environment.py"),
                                     f"import it first (scripts/README.md, Test a script)\n{done.stderr}")


if __name__ == "__main__":
    unittest.main()
