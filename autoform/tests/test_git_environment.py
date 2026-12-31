"""The tests' Git commands stay in the folder they run in, even when the tests start with GIT_DIR and the like naming
another repository, as in a Git hook, and they keep the settings the caller passes (conftest.py)."""

from __future__ import annotations

import os
import subprocess
import sys
from pathlib import Path

from tests.github_folder import git

#: Commits the folder it is given and prints a setting's values, in a process that conftest sets up like the tests'.
PROGRAM = """
import sys
from pathlib import Path
import tests.conftest
from tests.test_git_environment import commit, git
commit(Path(sys.argv[1]))
print(git(Path(sys.argv[1]), "config", "--get-all", "core.hooksPath"))
"""


def commit(root: Path) -> None:
    # No hook of the caller's may run, and no automatic maintenance may still write once the commit is made.
    for command in (["init", "-q"], ["add", "-A"], ["commit", "-qm", "Fixture"]):
        git(root, "-c", "user.name=Test", "-c", "user.email=test@example.invalid", "-c", "core.hooksPath=/dev/null",
            "-c", "maintenance.auto=false", *command)


def files(root: Path) -> dict[Path, bytes]:
    return {path: path.read_bytes() for path in root.rglob("*") if path.is_file()}


def test_git_gets_the_callers_settings_but_not_its_repository(tmp_path: Path, repo_root: Path) -> None:
    own, other, hooks = tmp_path / "own", tmp_path / "other", str(tmp_path / "no-hooks")
    for root in (own, other):
        root.mkdir()
        (root / "a.txt").write_text("a\n", encoding="utf-8")
    commit(other)
    (other / "b.txt").write_text("b\n", encoding="utf-8")  # a commit that reached this repository would take it
    before = files(other)
    # GIT_CONFIG is no setting: it names the file that `git config` reads and writes.
    repository = {"GIT_DIR": str(other / ".git"), "GIT_WORK_TREE": str(other),
                  "GIT_INDEX_FILE": str(other / ".git/index"), "GIT_CONFIG": str(other / ".git/config")}
    setting = {"GIT_CONFIG_COUNT": "1", "GIT_CONFIG_KEY_0": "core.hooksPath", "GIT_CONFIG_VALUE_0": hooks}

    done = subprocess.run([sys.executable, "-c", PROGRAM, str(own)], cwd=repo_root, stdout=subprocess.PIPE, text=True,
                          env={**os.environ, **repository, **setting}, check=False)

    assert files(other) == before
    assert git(own, "ls-tree", "--name-only", "HEAD") == "a.txt"
    assert hooks in done.stdout.splitlines()
