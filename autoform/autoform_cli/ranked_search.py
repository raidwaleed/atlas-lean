"""Ranked search for articles and Lean declarations a statement, concept or draft may restate or use.

``autoform search`` requires a match for each search term. ``ranked-search`` also finds partial matches and uses
links and names in proofs to suggest prerequisites. See ``docs/autoform/outputs.md`` for the command and its
limits.

Articles are the Markdown pages the graph reader finds below ``roadmap/`` except READMEs, whose titles supply
folder names. Declarations are those :func:`autoform_cli.lean.index_project` finds below ``--lean-root``, structure
fields and examples left out and a name declared more than once kept in each place.

- Articles are ranked by BM25F over the title (weight 3), the titles of the two nearest chapters, the statement (the
  text before the first ``## `` heading), the file name, the declaration the article's annotation links, and the texts
  of the links other articles make to it (weight 2); declarations by BM25 over their name, docstring and statement.
- The first 100 results then vote, each with 1/(5 + rank), for the articles they link or the declarations their proofs
  name, and the votes are fused with the keyword list by reciprocal rank: with weight 3 for a draft article's
  statement, whose prerequisites they find, 0.5 for other article searches, 2 for a Lean draft's declarations and not
  at all for other declaration searches.
- Drafts favor prerequisites by default. With ``--duplicates``, keep the closest matches first: for an article, its
  best keyword match; for a Lean declaration, the three best of its per-field search (name, docstring and statement
  apart).
- Articles titled exactly as the query come first.

``--keywords`` leaves out the votes, the link texts, the file names and the linked declarations: the keyword ranking
alone, and the per-field search for Lean drafts.

The cache stores one working-tree snapshot per checkout, commit, blueprint, Lean root, exclusions and reader version.
Use ``--rebuild`` to see later edits at the same commit.
"""

from __future__ import annotations

import bisect
import hashlib
import heapq
import json
import math
import os
import pickle
import posixpath
import re
import stat
import sys
import tempfile
import time
import unicodedata
from array import array
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable
from itertools import accumulate
from pathlib import Path

from ._fs import path_is
from ._repository import git, repository_top_level, run_git
from .annotations import LINKS_DIR, read_links
from .graph import _discover_nodes
from .lean import _without_lean_comments, declaration_names, snapshot_project_sources
from .markdown import HEADING, article_parts, content_lines, frontmatter_end
from .runtime import PROJECT_BLUEPRINT_FOLDERS, resolve_runtime_paths

try:
    import fcntl
except ImportError:  # Windows: no cache
    fcntl = None  # type: ignore[assignment]

SCHEMA = "autoform-ranked-search/v0"
GRAPH = {"title": 3, "folders": 1, "statement": 1, "slug": 1, "linked": 1, "anchors": 2}  # article fields, weights
KEYWORDS = {"title": 3, "folders": 1, "statement": 1}
C, VOTERS, KEEP, FULL = 5, 100, 3, 5  # fusion constant, voting results, cached indexes, results shown in full

IDENT = re.compile(r"[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)*|\d+")
PART = re.compile(r"[A-Z]+(?=[A-Z][a-z])|[A-Z]?[a-z]+|[A-Z]+|\d+|[^\W\d_a-zA-Z]+")
NOTATION = re.compile(r"(?<![\w.\\])([A-Z][A-Za-z]{0,2}\d+(?:\.\d+)*)(?![\w])")  # K4.3, S5: names of logics
STOP = frozenset("""a an and are as at be by for from if in into is it its of on or such that the then this to with
which where when whose we let all any each every there their these those than not no only also both either one two can
may has have holds hold given gives give show shows shown note our over under via up so do does theorem lemma def abbrev
private public protected noncomputable instance fun by using else match return true false prop type sort example
theorem_wanted def_wanted""".split())
NAME = re.compile(r"(?<![\w.'])[A-Za-z_][\w'!?₀-₉]*(?:\.[A-Za-z_][\w'!?₀-₉]*)*")
LINK = re.compile(r"\[([^\]]+)\]\(\s*<?([^\s)>]*)[^)]*\)")
BULLET = re.compile(r"\s*(?:[-*+]|\d+[.)])\s+(.*)")
MATH = re.compile(r"\$\$.*?\$\$|\$[^$\n]*\$|`[^`\n]*`", re.DOTALL)
TERM = re.compile(r"(?<![*\w])\*{1,2}([^*\n]{3,80}?)\*{1,2}(?![*\w])")
RUN_IN = re.compile(r"(?:theorem|lemma|proposition|corollary|definition|setting|remark|example|claim|notation|proof|"
                    r"conventions?|statement)\b|.*[.:]$", re.IGNORECASE)  # bold run-in labels, not terms
DOCSTRING = re.compile(r"/--((?:(?!-/).)*)-/(?:\s|@\[[^\]]*\]|[a-z]|--[^\n]*+)*", re.DOTALL)  # then attributes, modifiers
CONTINUES = re.compile(r"\s*(?:[|)\]}⟩⦄]|(?:where|deriving(?!\s+instance\b)|termination_by|decreasing_by)\b)")
HEADER = re.compile(r"«[^«»]*»|\b(?:(?:let|have)I?|match|where)\b|:=|^[ \t]*\|\s|[(\[{⦃⟨)\]}⦄⟩]", re.MULTILINE)
PREREQUISITES = {"depends on": "uses", "informally uses": "uses", "proof depends on": "proof step"}
DEFAULT_BRANCHES = ("origin/HEAD", "origin/main", "origin/master")


class RankedSearchError(Exception):
    """A reason the search cannot run, printed as one line."""


class _Fold(dict):
    """``str.translate`` table: a letter loses its accents (``é`` reads as ``e``), curly quotes read as straight ones
    and the dashes as a hyphen, as ``autoform search`` folds them; other characters, ``ℝ`` among them, stay."""

    def __missing__(self, code: int) -> str:
        char = chr(code)
        if char in "‘’":
            folded = "'"
        elif char in "“”":
            folded = '"'
        elif char in "‐‑‒–—―−":
            folded = "-"
        elif unicodedata.combining(char):
            folded = ""
        elif char.isalpha():
            folded = "".join(c for c in unicodedata.normalize("NFD", char) if not unicodedata.combining(c)) or char
        else:
            folded = char
        self[code] = folded
        return folded


FOLD = _Fold()


def tokens(text: str) -> list[str]:
    """Identifier parts (split at dots, underscores and case changes, lower case, a plural `s` dropped), mathematical
    symbols and short names with digits ("K4.3"); stop words and single ASCII letters are left out."""
    text = text or ""
    if not text.isascii():
        text = text.translate(FOLD)
    out = []
    for word in IDENT.findall(text):
        for component in re.split(r"[._'!?₀-₉]+", word):
            for part in PART.findall(component):
                t = part.lower()
                if len(t) > 3 and t.endswith("s") and not t.endswith("ss"):
                    t = t[:-1]
                if t not in STOP and not (len(t) == 1 and t.isascii()):
                    out.append(t)
    return out + re.findall(r"[^\w\s\x00-\x7f]", text) + [m.casefold() for m in NOTATION.findall(text)]


def normal_title(text: str) -> str:
    """Keep mathematical operators: ``a ≤ b`` and ``a ≥ b`` must not be exact matches."""
    return " ".join(text.translate(FOLD).casefold().split())


def clip(text: str, n: int) -> str:
    text = " ".join((text or "").split())
    return text if len(text) <= n else text[: n - 1] + "…"


class BM25F:
    """BM25F (each field's length normalized, then one saturation per document); a posting holds its term's final
    weight. Terms in more than a quarter of a large collection weigh nothing."""

    def __init__(self, docs: list[dict[str, list[str]]], weights: dict[str, float], k1: float = 1.2, b: float = 0.75):
        self.weights, self.k1, self.b, self.n = weights, k1, b, len(docs)
        self.average = {f: max(1e-9, sum(len(d[f]) for d in docs) / max(1, self.n)) for f in weights}
        postings = defaultdict(list)
        for i, d in enumerate(docs):
            for t, v in self.pseudo(d).items():
                postings[t].append((i, v))
        self.postings, self.df = {}, {}
        for t, p in postings.items():
            self.df[t] = len(p)
            if idf := self.idf(t):
                self.postings[t] = (array("I", (i for i, _ in p)).tobytes(),
                                    array("f", (idf * self.sat(v) for _, v in p)).tobytes())

    def pseudo(self, d: dict[str, list[str]]) -> dict[str, float]:
        out = defaultdict(float)
        for f, w in self.weights.items():
            norm = w / (1 - self.b + self.b * len(d[f]) / self.average[f])
            for t, c in Counter(d[f]).items():
                out[t] += c * norm
        return out

    def idf(self, t: str) -> float:
        df = self.df.get(t, 0)
        return 0.0 if not df or df > max(1000, self.n / 4) else math.log(1 + (self.n - df + 0.5) / (df + 0.5))

    def sat(self, v: float) -> float:
        return v * (self.k1 + 1) / (v + self.k1)

    def scores(self, query: list[str]) -> dict[int, float]:
        out = defaultdict(float)
        for t in set(query):
            if t in self.postings:
                ids, scores = self.postings[t]
                for i, w in zip(memoryview(ids).cast("I"), memoryview(scores).cast("f")):
                    out[i] += w
        return out

    def score(self, d: dict[str, list[str]], query: list[str]) -> float:
        """The score of one document given by its fields' tokens."""
        v = self.pseudo(d)
        return sum(self.idf(t) * self.sat(v[t]) for t in set(query) if v.get(t))


def best(scores: dict[int, float], n: int, keep: Callable[[int], bool]) -> list[int]:
    """The n best documents with a positive score that keep keeps, best first; ties by index."""
    top = heapq.nsmallest(2 * n, scores.items(), key=lambda kv: (-kv[1], kv[0]))
    if len(top) < len(scores) and sum(1 for i, _ in top if keep(i)) < n:
        top = sorted(scores.items(), key=lambda kv: (-kv[1], kv[0]))
    return [i for i, v in top if v > 0 and keep(i)][:n]


def fuse(lists: list[list[int]], weights: list[float]) -> list[int]:
    """Weighted reciprocal-rank fusion; ties keep the order in which the lists first name their items."""
    s = defaultdict(float)
    for items, w in zip(lists, weights):
        for r, i in enumerate(items):
            s[i] += w / (C + r + 1)
    return sorted(s, key=lambda i: -s[i])


def votes(voters: list[int], links: Callable[[int], Iterable[int]]) -> list[int]:
    """What the voters link, each scored by the summed reciprocal ranks of the voters linking it; ties by index."""
    s = defaultdict(float)
    for r, n in enumerate(voters[:VOTERS]):
        for d in links(n):
            s[d] += 1 / (C + r + 1)
    return sorted(s, key=lambda d: (-s[d], d))[:100]


# --- Reading the project --------------------------------------------------------------------------------------------


def page_title(lines: list[str]) -> str:
    return next((m[2] for line in lines[frontmatter_end(lines):] if (m := HEADING.match(line)) and m[1] == "#"), "")


def read_page(rel: str, text: str) -> dict:
    lines = content_lines(text)
    links = []
    for line in lines:
        for anchor, target in LINK.findall(line):
            target = target.split("#")[0]
            if target.endswith(".md"):
                links.append((anchor, posixpath.normpath(posixpath.join(posixpath.dirname(rel), target))))
    return {"path": rel, "title": page_title(lines), "statement": article_parts(text).statement[:3000], "links": links}


def declaration_end(lines: list[str], start: int, keyword: str) -> int:
    """The first line after the declaration on line ``start`` that is indented no deeper and does not continue it. A
    keyword that ends its line has the declaration's name on the next nonblank one."""
    def indent(line: str) -> int:
        return len(line) - len(line.lstrip())
    named = next((k for k in range(start, len(lines)) if lines[k].split()[-1:] not in ([], [keyword])), start)
    return next((k for k in range(named + 1, len(lines)) if lines[k].strip() and not CONTINUES.match(lines[k])
                 and indent(lines[k]) <= indent(lines[start])), len(lines))


def header_end(text: str) -> int:
    """Where a declaration's proof or body starts: outside brackets, at ``where``, at the first ``:=`` that no ``let``
    or ``have`` takes, or at a line that starts with ``| `` and is no alternative of a ``let``, ``have`` or ``match``,
    whose alternatives are indented at least as deep as its first."""
    depth, binding, matching, bars = 0, False, False, math.inf
    for m in HEADER.finditer(text):
        token = m.group().strip()
        if token in "([{⦃⟨":
            depth += 1
        elif token in ")]}⦄⟩":
            depth = max(0, depth - 1)
        elif depth or token[0] == "«":
            continue
        elif token == "match":
            matching = True
        elif token[0] in "lh":
            binding = True
        elif token == ":=" and binding:
            binding = False
        elif token == "|" and (binding or matching or len(m.group()) >= bars):
            binding, matching, bars = False, False, min(bars, len(m.group()))
        else:
            return m.start()
    return len(text)


def lean_declarations(root: Path, exclude: tuple[str, ...] = ()) -> list[dict]:
    """Use the same snapshot for the names and their source, even if a file changes during indexing."""
    snapshot = snapshot_project_sources(root, exclude_roots=exclude)
    index = snapshot.index
    by_file = defaultdict(list)
    for name in index.declarations.keys() | index.duplicates.keys():
        for d in index.occurrences(name):
            if d.keyword not in ("field", "example"):
                by_file[d.path].append(d)
    out = []
    for path, data in snapshot.source_files:
        if path not in by_file:
            continue
        rel = path.as_posix()
        text = data.decode("utf-8")
        mask = _without_lean_comments(text, mask_literals=True)
        masked = mask.splitlines()
        # A separator inside a string or comment disappears from the mask. Try just physical line breaks
        # in that case; never take a docstring from lines that still disagree with the scanner.
        lines = text.splitlines()
        if len(lines) != len(masked):
            lines = text.replace("\r\n", "\n").replace("\r", "\n").split("\n")
            if mask.endswith(("\n", "\r")):
                lines.pop()
            if len(lines) != len(masked):
                lines = masked
        # As in lean._scan, use the mask's offsets to recover each statement with its literals intact.
        offsets = list(accumulate(map(len, mask.splitlines(keepends=True)), initial=0))
        plain = _without_lean_comments(text)
        opens = [k for k, line in enumerate(lines) if "/--" in line]
        for d in sorted(by_file[path], key=lambda item: (item.line, item.name)):
            start = d.line - 1
            body = mask[offsets[start] : offsets[declaration_end(masked, start, d.keyword)]]
            cut = header_end(body)
            # The text above, from the nearest line that opens a docstring.
            above = "\n".join(lines[opens[k - 1] : start]) if (k := bisect.bisect_left(opens, start)) else ""
            docstring = DOCSTRING.fullmatch(above, above.rfind("/--"))
            out.append({"name": d.name, "kind": d.keyword, "private": d.private, "file": rel, "line": d.line,
                        "docstring": docstring[1].strip() if docstring else "",
                        "statement": plain[offsets[start] : offsets[start] + cut].strip().replace("\r\n", "\n"),
                        "proof_names": sorted(set(NAME.findall(body[cut:])))})
    return out


def page_fields(p: dict, anchors: Iterable[tuple[str, str]]) -> dict[str, list[str]]:
    return {"title": tokens(p["title"]), "folders": tokens(" ".join(p["folders"])), "statement": tokens(p["statement"]),
            "slug": tokens(posixpath.basename(p["path"])[:-3].replace("-", " ")),
            "linked": tokens((p["linked"] or "").split(".")[-1].replace("_", " ")),
            "anchors": tokens(" ".join(text for _, text in anchors))}


def premises(decls: list[dict]) -> dict[int, list[int]]:
    """The declarations each proof names, each name resolved in its declaration's namespaces, innermost first, then at
    the root; bare names only when distinctive (five characters or more, with `_`, a digit, `'` or a capital)."""
    at = {}
    for i, d in enumerate(decls):
        at.setdefault(d["name"], i)
    out = {}
    for i, d in enumerate(decls):
        scopes, ids = d["name"].split(".")[:-1], set()
        for u in d["proof_names"]:
            if "." in u or (len(u) >= 5 and re.search(r"[_\d'A-Z]", u[1:])):
                j = next((at[c] for k in range(len(scopes), -1, -1) if (c := ".".join(scopes[:k] + [u])) in at), None)
                if j is not None and j != i:
                    ids.add(j)
        if ids:
            out[i] = sorted(ids)
    return out


def build(root: Path, blueprint: Path, lean_root: Path | None, exclude: tuple[str, ...]) -> dict:
    """The index of the articles below ``blueprint/roadmap`` and, with a Lean root, its declarations; paths of articles
    relative to the project ``root``, of declarations to the Lean root."""
    t0 = time.time()
    sources, issues, _ = _discover_nodes(blueprint)
    if issues:
        raise RankedSearchError(issues[0])
    folder_title = {s.path.parent.relative_to(root).as_posix(): page_title(content_lines(s.text))
                    for s in sources if s.path.name == "README.md"}
    pages = [read_page(s.path.relative_to(root).as_posix(), s.text) for s in sources if s.path.name != "README.md"]
    facts = read_links(blueprint, {s.path: s.id for s in sources})
    del sources
    decls = lean_declarations(lean_root, exclude) if lean_root else []
    for d in decls:
        d["statement"] = d["statement"][:3000]  # truncate only for indexing, not for comparing draft statements
    at = {p["path"]: i for i, p in enumerate(pages)}
    anchors, out = defaultdict(list), defaultdict(list)
    for i, p in enumerate(pages):
        d = posixpath.dirname(p["path"])
        p["folders"] = [folder_title.get(d, ""), folder_title.get(posixpath.dirname(d), "")]
        f = facts.facts.get(root / p["path"], {}) if facts else {}
        p["linked"] = next(iter(declaration_names(f.get("lean") or f.get("mathlib_declaration") or "")), None)
        p["state"] = "lean" if f.get("lean") else "mathlib" if f.get("mathlib_declaration") else "planned"
        p["id"] = f.get("article_id")
        for anchor, target in p.pop("links"):
            if target in at and target != p["path"]:
                anchors[at[target]].append((p["path"], anchor))
                out[i].append(at[target])
    fields = [page_fields(p, anchors.get(i, ())) for i, p in enumerate(pages)]
    titles = defaultdict(list)
    for i, p in enumerate(pages):
        titles[normal_title(p["title"])].append(i)
    decl_fields = [{"name": tokens(d["name"]), "docstring": tokens(d["docstring"]), "statement": tokens(d["statement"])}
                   for d in decls]
    uses = premises(decls)
    for d in decls:  # what only the indexes need, kept out of the cache
        del d["docstring"], d["proof_names"]
    return {"folder": blueprint.relative_to(root).as_posix(), "pages": pages, "decls": decls,
            "anchors": dict(anchors), "out": {i: sorted(set(v)) for i, v in out.items()}, "uses": uses,
            "titles": dict(titles), "pages_graph": vars(BM25F(fields, GRAPH)),
            "pages_keywords": vars(BM25F(fields, KEYWORDS)),
            "decls_all": vars(BM25F([{"all": f["name"] + f["docstring"] + f["statement"]} for f in decl_fields],
                                    {"all": 1})),
            "decls_field": {f: vars(BM25F([{f: d[f]} for d in decl_fields], {f: 1}))
                            for f in ("name", "docstring", "statement")},
            "seconds": round(time.time() - t0)}


def restore(data: dict) -> BM25F:
    bm = BM25F.__new__(BM25F)
    bm.__dict__.update(data)
    return bm


class Index:
    """The index: plain data, so that a cached one loads however Autoform was started."""

    def __init__(self, data: dict):
        self.__dict__.update(data)
        self.pages_graph, self.pages_keywords = restore(self.pages_graph), restore(self.pages_keywords)
        self.decls_all = restore(self.decls_all)
        self.decls_field = {f: restore(d) for f, d in self.decls_field.items()}
        self.at = {p["path"]: i for i, p in enumerate(self.pages)}


class _IndexReader(pickle.Unpickler):
    """The index contains only plain data, including the postings as packed bytes."""

    def find_class(self, module: str, name: str):
        raise pickle.UnpicklingError("unexpected object in ranked-search index")


def cache_folder() -> Path:
    base = os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache"
    cache = Path(os.environ.get("AUTOFORM_RANKED_SEARCH_CACHE") or Path(base) / "autoform" / "ranked-search")
    cache.mkdir(mode=0o700, parents=True, exist_ok=True)
    st = cache.stat()
    if st.st_uid != os.getuid() or st.st_mode & 0o022:
        raise RankedSearchError(f"the cache {cache} must be yours and writable by you alone; chmod 700 it or set "
                                  "AUTOFORM_RANKED_SEARCH_CACHE to a folder of your own")
    return cache


def _nested_checkout(blueprint: Path) -> bool:
    """A nested clone, worktree or submodule can change without moving the project's HEAD."""
    for folder in (blueprint / "roadmap", blueprint / LINKS_DIR):
        if not path_is(folder, stat.S_ISDIR, follow_symlinks=False):
            continue
        for _, dirs, files in os.walk(folder):
            if ".git" in dirs or ".git" in files:
                return True
            dirs[:] = [d for d in dirs if not d.startswith(".")]
    return False


def load_index(target: str | Path, lean_root: str | Path | None, exclude: tuple[str, ...] = (), *,
               rebuild: bool = False) -> Index:
    """The index of a project (or its blueprint folder) and, with ``lean_root``, its Lean declarations but those below
    ``exclude`` (relative to the Lean root): cached in a git checkout, built afresh otherwise."""
    paths = resolve_runtime_paths(target)
    root, blueprint = paths.project_root.resolve(), paths.blueprint_dir.resolve()
    lean = Path(lean_root).resolve() if lean_root is not None else None
    top = repository_top_level(root)
    commit = git(root, "rev-parse", "--verify", "HEAD") if top else None
    if (not commit or fcntl is None or any(repository_top_level(p) != top for p in (blueprint, lean) if p)
            or _nested_checkout(blueprint)):
        print("ranked-search: indexing without a cache ...", file=sys.stderr)
        return Index(build(root, blueprint, lean, exclude) | {"commit": None})
    here = Path(__file__).parent
    readers = ("ranked_search.py", "graph.py", "annotations.py", "lean.py", "markdown.py")
    code = hashlib.sha256(b"".join((here / name).read_bytes() for name in readers)).hexdigest()
    scope = json.dumps([commit, str(blueprint), str(lean), sorted(exclude), code, sys.byteorder])
    cache = cache_folder()
    path = cache / f"ranked-{hashlib.sha256(scope.encode()).hexdigest()[:24]}.pkl"

    def read() -> Index | None:
        try:
            if not path_is(path, stat.S_ISREG, follow_symlinks=False):
                return None
            with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as f:
                return Index(_IndexReader(f).load())
        except (FileNotFoundError, EOFError, pickle.UnpicklingError, ValueError, KeyError, AttributeError, TypeError):
            return None  # absent, truncated or corrupt: build it again

    if not rebuild and (ix := read()):
        return ix
    with os.fdopen(os.open(cache / "ranked.lock", os.O_CREAT | os.O_RDWR | os.O_NOFOLLOW, 0o600), "r+") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)  # one builder at a time; the others wait, then load what it wrote
        if not rebuild and (ix := read()):
            return ix
        print(f"ranked-search: indexing at {commit[:12]} ...", file=sys.stderr)
        data = build(root, blueprint, lean, exclude) | {"commit": commit}
        fd, tmp = tempfile.mkstemp(dir=cache, prefix=path.stem + "-", suffix=".tmp")
        try:
            with os.fdopen(fd, "wb") as f:
                pickle.dump(data, f, protocol=pickle.HIGHEST_PROTOCOL)
            os.replace(tmp, path)
        finally:
            Path(tmp).unlink(missing_ok=True)
        indexes = [p for p in cache.iterdir() if re.fullmatch(r"ranked-[0-9a-f]{24}\.pkl", p.name)
                   and path_is(p, stat.S_ISREG, follow_symlinks=False)]
        for old in sorted(indexes, key=lambda p: p.lstat().st_mtime, reverse=True)[KEEP:]:
            old.unlink(missing_ok=True)
    print(f"ranked-search: indexed {len(data['pages'])} articles and {len(data['decls'])} declarations in "
          f"{data['seconds']} s", file=sys.stderr)
    return Index(data)


# --- Search ---------------------------------------------------------------------------------------------------------


def nearest(ix: Index, query: dict, keep: Callable[[int], bool], n: int) -> list[int]:
    """A Lean declaration's per-field search: its name, docstring and statement each against the same field, and all
    three against all three, fused."""
    lists = [best(ix.decls_field[f].scores(tokens(query.get(f, ""))), 500, keep) for f in ix.decls_field]
    lists.append(best(ix.decls_all.scores(tokens(" ".join(query.get(f, "") for f in ix.decls_field))), 500, keep))
    return fuse(lists, [1, 1, 1, 1])[:n] if any(lists) else []


def search(ix: Index, query: dict, k: int, keywords: bool = False, which: str = "both", skip_pages=frozenset(),
           skip_decls=frozenset(), *, duplicates: bool = False) -> tuple[list[dict], list[dict]]:
    """The best k articles and k declarations for a query {name, docstring, statement, draft, lean}. Articles in
    skip_pages are left out, do not vote and lend no link texts; skip_decls holds (name, file)."""
    text = " ".join(query.get(f, "") for f in ("name", "docstring", "statement")).strip()
    graph, n = not keywords, max(k, 100)
    pages, decls = [], []
    if which in ("both", "pages"):
        keep = lambda i: ix.pages[i]["path"] not in skip_pages  # noqa: E731
        index = ix.pages_graph if graph else ix.pages_keywords
        s = index.scores(tokens(text))
        if graph:  # the link texts of the articles left out do not count
            for i in {j for p in skip_pages if p in ix.at for j in ix.out.get(ix.at[p], ())}:
                anchors = [a for a in ix.anchors.get(i, ()) if a[0] not in skip_pages]
                s[i] = index.score(page_fields(ix.pages[i], anchors), tokens(text))
        lexical = best(s, n, keep)
        pages = lexical
        if graph:
            vote = 3 if query.get("draft") else 0.5
            linked = [i for i in votes(lexical, lambda v: ix.out.get(v, ())) if keep(i)]
            pages = fuse([lexical, linked], [1, vote])
            if duplicates and query.get("draft"):
                pages = lexical[:1] + [i for i in pages if i not in lexical[:1]]
        exact = [i for i in ix.titles.get(normal_title(text), ()) if keep(i)]
        pages = exact + [i for i in pages if i not in exact]
    if which in ("both", "decls"):
        keep = lambda i: (ix.decls[i]["name"], ix.decls[i]["file"]) not in skip_decls  # noqa: E731
        lexical = best(ix.decls_all.scores(tokens(text)), n, keep)
        decls = lexical
        if query.get("lean"):
            if graph:
                linked = [i for i in votes(lexical, lambda v: ix.uses.get(v, ())) if keep(i)]
                decls = fuse([lexical, linked], [1, 2])
                if duplicates:
                    lead = nearest(ix, query, keep, 3)
                    decls = lead + [i for i in decls if i not in lead]
            else:
                decls = nearest(ix, query, keep, n)
    return [ix.pages[i] for i in pages[:k]], [ix.decls[i] for i in decls[:k]]


# --- Drafts ---------------------------------------------------------------------------------------------------------


def prerequisite_items(text: str) -> list[tuple[str, str, str | None]]:
    """(kind, text, link target or None) for the items under an article's `## Depends on`, `## Proof depends on` and
    `## Informally uses`."""
    out, section = [], None
    for line in content_lines(text):
        if m := HEADING.match(line):
            section = PREREQUISITES.get(m.group(2).strip().casefold()) if len(m.group(1)) == 2 else None
        elif section and (bullet := BULLET.match(line)):
            body = bullet.group(1)
            out += [(section, t, target) for t, target in LINK.findall(body)] or [
                (section, re.sub(r"[`*_]", "", re.sub(r"\]\([^)]*\)", "]", body)), None)]
    return out


def draft_path(path: Path, ix: Index, lean_root: Path | None) -> str:
    """A draft's path as the index names it. An article's is its path below the nearest ``roadmap`` folder of a
    blueprint, under the index's blueprint folder, so that a draft in another checkout, or in one from before the
    blueprint folder was renamed, still matches. A Lean file's is its path from the Lean root, or from its own checkout
    when it is outside the Lean root."""
    path = path.resolve()
    if path.suffix == ".md":
        folders = {*PROJECT_BLUEPRINT_FOLDERS, posixpath.basename(ix.folder)}
        roadmap = next((p for p in path.parents if p.name == "roadmap" and p.parent.name in folders), None)
        if roadmap is None:
            raise RankedSearchError(f"{path} is not below a blueprint's roadmap folder")
        return f"{ix.folder}/roadmap/{path.relative_to(roadmap).as_posix()}"
    if lean_root is not None and path.is_relative_to(lean_root):
        return path.relative_to(lean_root).as_posix()
    top = repository_top_level(path.parent)
    if top is None:
        raise RankedSearchError(f"{path} is neither below the Lean root nor in a git checkout")
    rel = path.relative_to(top)
    lean_top = repository_top_level(lean_root) if lean_root else None
    if lean_top is not None and rel.is_relative_to(lean_root.relative_to(lean_top)):
        rel = rel.relative_to(lean_root.relative_to(lean_top))
    return rel.as_posix()


def file_declarations(rel: str, text: str) -> list[dict]:
    """The declarations of one Lean file's text, read as the index reads them."""
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / rel).parent.mkdir(parents=True, exist_ok=True)
        (Path(tmp) / rel).write_text(text, encoding="utf-8", newline="")
        return lean_declarations(Path(tmp))


def base_text(path: Path) -> str | None:
    """The file at the merge base of its checkout's HEAD with the default branch (origin's HEAD, else origin/main or
    origin/master): empty when it is new there, None when there is no such base."""
    for ref in DEFAULT_BRANCHES:
        if base := git(path.parent, "merge-base", "HEAD", ref):
            blob = run_git(path.parent, "cat-file", "blob", f"{base}:./{path.name}")
            return blob.stdout.decode("utf-8") if blob.returncode == 0 else ""
    return None


def draft_queries(
    path: Path, ix: Index, lean_root: Path | None, own_pages: set[str]
) -> list[tuple[str, dict, set, set]]:
    """(label, query, articles to leave out, declarations to leave out) for a draft file."""
    text, rel = path.read_bytes().decode("utf-8"), draft_path(path, ix, lean_root)
    if path.suffix == ".lean":
        old = base_text(path.resolve())
        known = {(d["name"], d["statement"]) for d in file_declarations(rel, old)} if old else set()
        mine = [d for d in file_declarations(rel, text) if (d["name"], d["statement"]) not in known]
        own = {(d["name"], rel) for d in mine}  # the draft's searched declarations, in the index once committed
        return [(f"{d['kind']} {d['name']}", {f: d[f] for f in ("name", "docstring", "statement")} | {"lean": True},
                 set(), own) for d in mine]
    title, statement = page_title(content_lines(text)), article_parts(text).statement
    query = re.sub(r"\]\(([^)]*)\)", lambda m: "] " + posixpath.basename(m.group(1).split("#")[0])[:-3].replace(
        "-", " ") if m.group(1).split("#")[0].endswith(".md") else "]", statement)  # a link target: its file's words
    jobs = [(title or path.name, {"docstring": title, "statement": query, "draft": True}, {rel}, set())]
    seen = {title.casefold()}
    terms = [("term", t, None) for t in TERM.findall(MATH.sub(" ", statement))
             if not RUN_IN.match(t) and len(t.split()) > 1]
    for kind, item, target in prerequisite_items(text) + terms:
        if target:
            dest = posixpath.normpath(posixpath.join(posixpath.dirname(rel), target.split("#")[0]))
            if dest in ix.at or dest in own_pages:
                continue  # never probe the filesystem for a target named by draft text
        item = " ".join(item.split())
        if len(item) > 2 and item.casefold() not in seen:
            seen.add(item.casefold())
            jobs.append((f"{kind}: {item}", {"statement": item}, {rel}, set()))
    return jobs


# --- Running it -----------------------------------------------------------------------------------------------------


def run(target: str | Path, queries: list[str], drafts: list[Path], *, lean_root: str | Path | None = None,
        exclude: tuple[str, ...] = (), limit: int = 10, keywords: bool = False, duplicates: bool = False,
        rebuild: bool = False) -> dict:
    """Search every query and draft; the result as ``--json`` writes it."""
    ix = load_index(target, lean_root, exclude, rebuild=rebuild)
    lean = Path(lean_root).resolve() if lean_root is not None else None
    own = {draft_path(f, ix, lean) for f in drafts if f.suffix == ".md"}  # drafts of one call skip each other
    jobs = [job for f in drafts for job in draft_queries(f, ix, lean, own)]
    own_decls = set().union(*(skip_decls for _, _, _, skip_decls in jobs))
    jobs = [(label, q, skip | own, own_decls) for label, q, skip, _ in jobs]
    jobs = [(t, {"statement": t}, own, own_decls) for t in queries] + jobs
    results = []
    for label, query, skip, skip_decls in jobs:
        which = "decls" if query.get("lean") else "both"  # articles rarely answer a Lean declaration
        pages, decls = search(ix, query, limit, keywords, which, frozenset(skip), frozenset(skip_decls),
                              duplicates=duplicates)
        results.append({
            "item": label,
            "articles": [{k: p[k] for k in ("path", "title", "state", "linked", "id")}
                         | {"statement": clip(p["statement"], 400)} for p in pages],
            "declarations": [{k: d[k] for k in ("name", "kind", "private", "file", "line")}
                             | {"statement": clip(d["statement"], 400)} for d in decls]})
    return {"schema": SCHEMA, "source_revision": ix.commit, "folder": ix.folder, "results": results}


def human(result: dict) -> list[str]:
    """The result's lines: the first five of each list with their statements, the rest by name."""
    revision = result["source_revision"]
    out = [f"Index of {revision[:12]} (its working tree when first indexed)" if revision else
           "Index of the working tree"]
    roadmap = f"{result['folder']}/roadmap/"
    for item in result["results"]:
        out += ["", f"== {item['item']}"]
        if item["articles"]:
            out.append("Articles:")
        for n, p in enumerate(item["articles"], 1):
            where = f"  {n}. {p['path'].removeprefix(roadmap)}"
            state = {"lean": f"Lean {p['linked']}", "mathlib": f"Mathlib {p['linked']}"}.get(p["state"], p["state"])
            out.append(f"{where}  [{state}]  {p['title']}: {clip(p['statement'], 160)}" if n <= FULL else
                       f"{where}  {p['title']}")
        if item["declarations"]:
            out.append("Declarations:")
        page_of = {p["linked"]: n for n, p in enumerate(item["articles"], 1) if p["linked"]}
        for n, d in enumerate(item["declarations"], 1):
            flags = (", private" if d["private"] else "") + (
                f", article {page_of[d['name']]} above" if d["name"] in page_of else "")
            out.append(f"  {n}. {d['name']}  [{d['kind']}{flags}]  {d['file']}:{d['line']}  {clip(d['statement'], 160)}"
                       if n <= FULL else f"  {n}. {d['name']}  [{d['kind']}{flags}]")
        if not item["articles"] and not item["declarations"]:
            out.append("No results.")
    if not result["results"]:
        out.append("Nothing to search: the drafts add no declaration and list no prerequisite that is not linked.")
    return out


def to_json(result: dict) -> str:
    return json.dumps(result, indent=1)  # ASCII, so project text cannot forge a terminal line
