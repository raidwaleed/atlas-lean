"""Line budgets for the docs agents read, so they cannot quietly grow back.

An agent skips a file that is too long, and then the rules in it do nothing.
"""

from __future__ import annotations

from pathlib import Path

# Each budget is its page's length: cut prose before raising one, and say why in the change that raises it.
BUDGETS = {
    "autoform_cli/README.md": 15,
    "../docs/autoform/blueprint-format.md": 174,
    "../docs/autoform/outputs.md": 165,
    "../docs/autoform/validation-and-audit.md": 126,
}


def _lines(path: Path) -> int:
    return len(path.read_text(encoding="utf-8").splitlines())


def test_docs_stay_within_their_line_budgets(repo_root: Path) -> None:
    over = [
        f"{relative}: {count} lines, budget {budget} (+{count - budget})"
        for relative, budget in sorted(BUDGETS.items())
        if (count := _lines(repo_root / relative)) > budget
    ]
    assert not over, "cut prose, or raise BUDGETS with a reason:\n" + "\n".join(over)


def test_every_reference_page_has_a_budget(repo_root: Path) -> None:
    pages = sorted((repo_root / "../docs/autoform").glob("*.md"))
    missing = sorted(relative for path in pages if (relative := path.relative_to(repo_root).as_posix()) not in BUDGETS)
    assert not missing, f"no line budget for {missing}"
