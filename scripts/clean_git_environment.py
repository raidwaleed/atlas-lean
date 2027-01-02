"""Importing this module takes the variables that point Git at a repository out of the environment.

Git runs a hook with GIT_DIR, GIT_INDEX_FILE and the like set, and a Git command started from it works on the hook's
repository, whatever folder it runs in, unless they are cleared first (githooks(5)). The tests run Git, and scripts that
run Git, in folders of their own. So each suite that does imports this module before the scripts it tests, and
scripts/test_scripts.sh unsets the same variables. A test of one of them sets it itself. The settings a caller passes in
GIT_CONFIG_COUNT or GIT_CONFIG_PARAMETERS stay: they may switch hooks off or trust the checkout.
"""

import contextlib
import os
import subprocess

with contextlib.suppress(FileNotFoundError):  # without Git, only the tests that run it fail
    for _name in subprocess.check_output(["git", "rev-parse", "--local-env-vars"], text=True).split():
        if not _name.startswith("GIT_CONFIG_"):
            os.environ.pop(_name, None)
