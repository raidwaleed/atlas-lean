from __future__ import annotations

import json
import os
import subprocess
from pathlib import Path

import pytest

from autoform_cli import __main__ as cli, ranked_search
from tests.search_fixture import _article, _project

_LEAN = """namespace Project

/-- Two disjoint convex sets are separated by an affine functional. -/
theorem separation (A B : Set ℝ) : True := trivial

/-- An unrelated count. -/
theorem counting_widgets (n : Nat) : n = n := rfl

/-- A docstring that a plain comment cuts off. -/
/- not a docstring -/
theorem cut_off : True := trivial

/-- Uses the separation theorem. -/
theorem support_by_separation : True := by
  exact Project.separation ∅ ∅

end Project
"""


@pytest.fixture(autouse=True)
def _private_cache(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    cache = tmp_path / "cache"
    cache.mkdir(mode=0o700)
    monkeypatch.setenv("AUTOFORM_RANKED_SEARCH_CACHE", str(cache))


def _git(root: Path, *args: str) -> str:
    environment = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.com",
                   "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.com"}
    return subprocess.run(["git", "-C", str(root), *args], capture_output=True, text=True, check=True,
                          env=environment).stdout.strip()


def _lean_project(tmp_path: Path, *, commit: bool = False) -> Path:
    project = _project(tmp_path)
    (project / "Project").mkdir()
    (project / "Project/Separation.lean").write_text(_LEAN, encoding="utf-8")
    if commit:
        _git(project, "init", "-q")
        _git(project, "add", "-A")
        _git(project, "commit", "-qm", "base")
        _git(project, "update-ref", "refs/remotes/origin/main", "HEAD")
    return project


def _run(capsys: pytest.CaptureFixture[str], *args: str) -> tuple[int, dict | str, str]:
    code = cli.main(["ranked-search", *args])
    out, err = capsys.readouterr()
    return code, (json.loads(out) if "--json" in args and code == 0 else out), err


def _articles(item: dict) -> list[str]:
    return [p["path"].rsplit("/", 1)[-1] for p in item["articles"]]


def _declarations(item: dict) -> list[str]:
    return [d["name"] for d in item["declarations"]]


def test_a_paraphrase_finds_the_article_and_declaration_without_every_word(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    project = _lean_project(tmp_path)

    code, result, _ = _run(
        capsys, str(project), "separating two disjoint convex regions", "--lean-root", str(project), "--json"
    )

    assert code == 0 and result["schema"] == "autoform-ranked-search/v0"
    item = result["results"][0]
    assert _articles(item)[0] == "hyperplane.md"
    hit = item["articles"][0]
    assert (hit["state"], hit["linked"], hit["path"]) == ("lean", "Project.separation",
                                                          "blueprint/roadmap/convexity/hyperplane.md")
    assert _declarations(item)[0] == "Project.separation"
    assert item["declarations"][0]["file"] == "Project/Separation.lean"
    assert "README.md" not in _articles(item)  # a chapter is read as its folder's title, not as an article


def test_reads_a_docstring_only_when_it_is_right_above_the_declaration(tmp_path: Path) -> None:
    project = _lean_project(tmp_path)
    decls = {d["name"]: d for d in ranked_search.lean_declarations(project)}

    assert decls["Project.separation"]["docstring"].startswith("Two disjoint convex sets")
    assert decls["Project.cut_off"]["docstring"] == ""
    assert decls["Project.separation"]["statement"] == "theorem separation (A B : Set ℝ) : True"
    assert "Project.separation" in decls["Project.support_by_separation"]["proof_names"]


def test_a_statement_ends_where_the_proof_or_body_starts(tmp_path: Path) -> None:
    cases = "theorem\n\ncases : (n : Nat) → match n with\n    | 0 => True\n    | _ => n = n"
    chosen = "theorem chosen :\n    let f : Nat → Nat\n      | 0 => 1\n      | _ => 2\n    f 0 = 1"
    (tmp_path / "A.lean").write_text(
        "/-- An absolute value. -/\n@[simp] -- " + "-" * 99 + "\nprivate theorem bound (x : Int := 0) :\n"
        "    |x| = |x| := by\n  exact same\n\n"
        f"{cases}\n  | 0 => split\n\n{chosen} := done\n\n"
        "def count : Nat → Nat\n  | 0 => base\n  | n + 1 => count n\n\nstructure Pair where\n  left : Nat\n",
        encoding="utf-8",
    )
    found = {d["name"]: (d["statement"], d["docstring"], d["proof_names"])
             for d in ranked_search.lean_declarations(tmp_path)}
    assert found == {
        "bound": ("private theorem bound (x : Int := 0) :\n    |x| = |x|", "An absolute value.",
                  ["by", "exact", "same"]),
        "cases": (cases, "", ["split"]),
        "chosen": (chosen, "", ["done"]),
        "count": ("def count : Nat → Nat", "", ["base", "count", "n"]),
        "Pair": ("structure Pair", "", ["Nat", "left", "where"]),
    }


def test_accents_quotes_and_dashes_fold(tmp_path: Path) -> None:
    assert ranked_search.tokens("Gödel’s – x") == ranked_search.tokens("Godel's - x")
    assert ranked_search.tokens("Go\u0308del") == ranked_search.tokens("Godel")
    assert "ℝ" in ranked_search.tokens("a map to ℝ")


@pytest.mark.skipif(os.name == "nt", reason="Windows file names cannot contain newlines")
def test_a_newline_in_project_text_cannot_forge_a_line(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    project = _lean_project(tmp_path, commit=True)
    project = project.rename(project.with_name("project\n== Injected root"))
    _article(project, "convexity/evil\n== Injected line.md", title="Evil convex page", body="Convex sets.")

    code, out, err = _run(capsys, str(project), "evil convex page")

    assert code == 0
    assert not [line for line in (out + err).splitlines() if line.startswith("== Injected")]


def test_links_can_surface_a_prerequisite_with_no_matching_words(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _article(project, "lemma.md", title="Counting widgets", body="There are finitely many.")
    _article(project, "result.md", title="Triangle inequality", depends=("lemma.md",))

    def hits(keywords: bool) -> list[str]:
        return _articles(ranked_search.run(project, ["triangle"], [], keywords=keywords)["results"][0])

    assert hits(False) == ["result.md", "lemma.md"]
    assert hits(True) == ["result.md"]


def test_a_draft_article_finds_its_duplicate_and_leaves_itself_out(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    project = _lean_project(tmp_path)
    draft = _article(
        project,
        "convexity/draft.md",
        title="Hyperplane separation",
        body="Disjoint convex sets can be separated by an affine functional.\n\n"
        "## Depends on\n\n- supporting functional",
    )

    code, result, _ = _run(capsys, str(project), "--draft", str(draft), "--json")

    assert code == 0
    items = {item["item"]: item for item in result["results"]}
    assert _articles(items["Hyperplane separation"])[0] == "hyperplane.md"
    assert all("draft.md" not in _articles(item) for item in items.values())
    assert _articles(items["uses: supporting functional"])[0] == "support.md"


def test_drafts_favor_prerequisites_unless_looking_for_duplicates(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    project = _lean_project(tmp_path)
    article = _article(project, "convexity/new.md", title="Supporting functional",
                       body="A closed convex set is the intersection of its supporting half-spaces.")
    lean = project / "Project/Support.lean"
    lean.write_text("namespace Project\n/-- Uses the separation theorem. -/\n"
                    "theorem support_by_separation_new : True := trivial\nend Project\n", encoding="utf-8")
    args = (str(project), "supporting functional", "--draft", str(article), "--draft", str(lean),
            "--lean-root", str(project), "--json")

    def results(*flags: str) -> list[dict]:
        code, result, _ = _run(capsys, *args, *flags)
        assert code == 0
        return result["results"]

    query, page, theorem = results()
    same_query, close_page, close_theorem = results("--duplicates")
    assert query == same_query
    assert _articles(page) == ["hyperplane.md", "support.md"]
    assert _articles(close_page) == ["support.md", "hyperplane.md"]
    assert _declarations(theorem)[0] == "Project.separation"
    assert _declarations(close_theorem)[0] == "Project.support_by_separation"
    assert _declarations(close_theorem)[:3] == _declarations(results("--keywords")[2])[:3]


def test_drafts_of_one_call_leave_each_other_out(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    project = _lean_project(tmp_path)
    first = _article(project, "convexity/first.md", title="Affine separation of convex sets",
                     body="Convex sets separated by an affine functional.")
    second = _article(project, "convexity/second.md", title="Separation of convex sets by affine maps",
                      body="Convex sets separated by an affine functional.")

    code, result, _ = _run(capsys, str(project), "--draft", str(first), "--draft", str(second), "--json")

    assert code == 0
    assert all(not {"first.md", "second.md"} & set(_articles(item)) for item in result["results"])


def test_a_lean_draft_searches_only_its_new_declarations_and_not_itself(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    project = _lean_project(tmp_path, commit=True)
    lean = project / "Project/Separation.lean"
    lean.write_text(_LEAN.replace("end Project", "/-- Affine separation of disjoint convex sets. -/\n"
                                  "theorem separation' (A B : Set ℝ) : True := trivial\n\nend Project"),
                    encoding="utf-8")
    _git(project, "commit", "-qam", "draft")

    code, result, _ = _run(capsys, str(project), "--draft", str(lean), "--lean-root", str(project), "--json")

    assert code == 0
    assert [item["item"] for item in result["results"]] == ["theorem Project.separation'"]
    found = _declarations(result["results"][0])
    assert found[0] == "Project.separation" and "Project.separation'" not in found
    assert result["results"][0]["articles"] == []


@pytest.mark.skipif(ranked_search.fcntl is None, reason="the cache requires file locking")
def test_the_index_is_cached_per_commit_in_a_private_folder(
    tmp_path: Path, capsys: pytest.CaptureFixture[str], monkeypatch: pytest.MonkeyPatch
) -> None:
    project = _lean_project(tmp_path, commit=True)

    assert _run(capsys, str(project), "convex", "--lean-root", str(project))[2].startswith("ranked-search: indexing")
    code, out, err = _run(capsys, str(project), "convex", "--lean-root", str(project))
    assert code == 0 and err == "" and "hyperplane.md" in out
    saved, = (tmp_path / "cache").glob("*.pkl")
    unrelated = [saved.parent / name for name in ("ranked-notes.tmp", "ranked-export.pkl")]
    for file in unrelated:
        file.write_bytes(b"keep")
    (saved.parent / f"ranked-{'a' * 24}.pkl").mkdir()
    (saved.parent / f"ranked-{'b' * 24}.pkl").symlink_to(tmp_path / "missing")
    saved.write_bytes(b"truncated")
    assert "indexing" in _run(capsys, str(project), "convex", "--lean-root", str(project))[2]
    _article(project, "convexity/later.md", title="Later", body="A later convex statement.")
    _git(project, "add", "-A")
    _git(project, "commit", "-qm", "later")
    assert "indexing" in _run(capsys, str(project), "convex", "--lean-root", str(project))[2]

    assert all(file.read_bytes() == b"keep" for file in unrelated)
    shared = tmp_path / "shared"
    shared.mkdir()
    shared.chmod(0o777)
    monkeypatch.setenv("AUTOFORM_RANKED_SEARCH_CACHE", str(shared))
    code, _, err = _run(capsys, str(project), "convex")
    assert code == 2 and "writable by you alone" in err


def test_excluded_lean_folders_are_not_indexed(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    project = _lean_project(tmp_path)
    (project / "tests").mkdir()
    (project / "tests/Copy.lean").write_text(_LEAN.replace("namespace Project", "namespace ProjectTest"),
                                             encoding="utf-8")

    def names(*extra: str) -> list[str]:
        code, result, _ = _run(capsys, str(project), "disjoint convex sets separated", "--lean-root", str(project),
                               "--json", *extra)
        assert code == 0
        return _declarations(result["results"][0])

    assert "ProjectTest.separation" in names()
    assert not [n for n in names("--exclude", "tests") if n.startswith("ProjectTest.")]


@pytest.mark.skipif(os.name == "nt", reason="symlinks need permission on Windows")
def test_hidden_files_and_links_outside_the_roadmap_are_not_inputs(tmp_path: Path) -> None:
    project = _project(tmp_path)
    note = project / "note.md"
    note.write_text("# Invisible witness\n", encoding="utf-8")
    (project / "blueprint/roadmap/.note.md").symlink_to(note)
    draft = _article(project, "draft.md", title="A draft", depends=("../../note.md",))
    result = ranked_search.run(project, ["invisible witness"], [draft])
    assert result["results"][0]["articles"] == []
    assert result["results"][-1]["item"] == "uses: dependency"


def test_exact_titles_use_visible_headings_and_keep_operators(tmp_path: Path) -> None:
    project = _project(tmp_path)
    _article(project, "a.md", title="Bounds $a ≤ b$")
    other = _article(project, "b.md", title="Bounds $a ≥ b$")
    other.write_text("<!--\n# Wrong title\n-->\n# Bounds $a ≥ b$\n", encoding="utf-8")
    result = ranked_search.run(project, ["Bounds $a ≥ b$"], [], limit=1)
    assert _articles(result["results"][0]) == ["b.md"]
    assert result["results"][0]["articles"][0]["title"] == "Bounds $a ≥ b$"


def test_lean_source_and_names_come_from_one_snapshot(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> None:
    project = _lean_project(tmp_path)
    snapshot = ranked_search.snapshot_project_sources(project)
    (project / "Project/Separation.lean").write_text("theorem replacement : True := trivial\n", encoding="utf-8")
    monkeypatch.setattr(ranked_search, "snapshot_project_sources", lambda *args, **kwargs: snapshot)
    first = ranked_search.lean_declarations(project)[0]
    assert first["name"] == "Project.separation" and first["statement"].startswith("theorem separation ")


@pytest.mark.parametrize("binder", ["let", "have"])
def test_a_lean_draft_compares_the_conclusion_after_a_local_binding(tmp_path: Path, binder: str) -> None:
    project = _lean_project(tmp_path, commit=True)
    path = project / "Project/Separation.lean"
    prefix = f"theorem t : {binder} n : Nat := 2; "
    path.write_text(prefix + "n = 2 := rfl\n", encoding="utf-8")
    _git(project, "commit", "-qam", "base with local binding")
    _git(project, "update-ref", "refs/remotes/origin/main", "HEAD")

    path.write_text(prefix + "n = 2 := by rfl\n", encoding="utf-8")
    assert not ranked_search.run(project, [], [path], lean_root=project)["results"]
    path.write_text(prefix + "n + 1 = 3 := rfl\n", encoding="utf-8")
    result = ranked_search.run(project, [], [path], lean_root=project)
    assert [r["item"] for r in result["results"]] == ["theorem t"]
    decl, = ranked_search.lean_declarations(project)
    assert decl["statement"] == prefix + "n + 1 = 3"
    assert decl["proof_names"] == ["rfl"]


def test_a_change_past_the_indexed_prefix_still_counts_as_a_draft(tmp_path: Path) -> None:
    project = _lean_project(tmp_path, commit=True)
    path = project / "Project/Long.lean"
    prefix = "theorem long\r\n  " + " " * 3100 + ": "
    path.write_bytes((prefix + "True := trivial\r\n").encode())
    _git(project, "add", "-A")
    _git(project, "commit", "-qm", "long")
    _git(project, "update-ref", "refs/remotes/origin/main", "HEAD")
    assert not ranked_search.run(project, [], [path], lean_root=project)["results"]
    path.write_bytes((prefix + "1 = 1 := rfl\r\n").encode())
    result = ranked_search.run(project, [], [path], lean_root=project)
    assert [r["item"] for r in result["results"]] == ["theorem long"]


@pytest.mark.parametrize("folder", ["blueprint", "blueprint/roadmap", "blueprint/roadmap/convexity", "blueprint/links"])
def test_separate_blueprint_checkout_is_not_cached_under_its_parent(tmp_path: Path, folder: str) -> None:
    project = _lean_project(tmp_path, commit=True)
    ranked_search.run(project, ["convex"], [])  # a cached index can predate the nested checkout
    _git(project / folder, "init", "-q")
    assert ranked_search.run(project, ["convex"], [])["source_revision"] is None
    _article(project, "convexity/later.md", title="Later")
    assert _articles(ranked_search.run(project, ["later"], [])["results"][0])[0] == "later.md"


@pytest.mark.parametrize("newline", ["\n", "\r", "\r\n"])
def test_lean_lines_follow_the_scanner_even_with_nonstandard_separators(tmp_path: Path, newline: str) -> None:
    project = _lean_project(tmp_path)
    source = newline.join([
        "namespace NS", 'def s := "a\u2028b"', "/-- Convex separation. -/", "theorem first : True := trivial",
        "theorem second : 1 = 1 := rfl", "end NS", "",
    ])
    (project / "Project/Separation.lean").write_bytes(source.encode())
    found = ranked_search.lean_declarations(project)
    assert [(d["name"], d["line"], d["statement"]) for d in found] == [
        ("NS.s", 2, "def s"), ("NS.first", 4, "theorem first : True"), ("NS.second", 5, "theorem second : 1 = 1")
    ]
    result = ranked_search.run(project, ["convex separation"], [], lean_root=project)
    assert _declarations(result["results"][0]) == ["NS.first"]


def test_invalid_base_encoding_exits_with_a_diagnostic(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    project = _lean_project(tmp_path, commit=True)
    path = project / "Project/Separation.lean"
    path.write_bytes(b"\xff")
    _git(project, "commit", "-qam", "old encoding")
    _git(project, "update-ref", "refs/remotes/origin/main", "HEAD")
    path.write_text(_LEAN, encoding="utf-8")
    code, out, err = _run(capsys, str(project), "--lean-root", str(project), "--draft", str(path))
    assert code == 2 and not out and "error:" in err and "Traceback" not in err


def test_keywords_ranking_and_usage_errors(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    project = _lean_project(tmp_path)

    code, result, _ = _run(capsys, str(project), "supporting half-spaces", "--keywords", "--json", "--limit", "1")
    assert code == 0 and _articles(result["results"][0]) == ["support.md"]
    assert _run(capsys, str(project))[0] == 2
    assert _run(capsys, str(project), "convex", "--duplicates")[0] == 2
    with pytest.raises(SystemExit) as error:
        cli.main(["ranked-search", str(project), "--draft", "draft.md", "--keywords", "--duplicates"])
    assert error.value.code == 2
    assert _run(capsys, str(project), "--draft", str(project / "Project/Separation.lean"))[0] == 2
    assert _run(capsys, str(tmp_path / "missing"), "convex")[0] == 2
