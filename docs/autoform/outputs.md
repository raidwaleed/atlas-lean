# Output for scripts and websites

Autoform reads a *blueprint*, the Markdown pages that plan what to formalize in Lean, and works
out which results are ready to state or prove and how they depend on each other. A script or a
website can use that too: as JSON from a command, as files from `autoform render`, or in Python.
The schemas, fields and exit codes on this page are stable, unless it says otherwise; printed
text may change.

Run the examples from the project's root. In ATLAS-Lean, write `graph` for `blueprint`.

## Task lists

```bash
autoform task list . --json
autoform task context chapter/result . --json
autoform task nodes . --json
```

`autoform task list` gives the results that can be stated or proved now. `autoform task context`
gives one article, ready or not, by its ID or `article_id`. Both write `autoform-work/v2`, with
`schema` and `source_revision`, a hash of the whole blueprint. A list adds `open_statements` and
`items`; one article is an `item`. An item has:

- `node_id`, `article_id`, `title`, `article_path` (from the project's folder), and
  `claim_target`, the ID to claim it by: its `article_id` or else its `node_id`;
- `article_revision`, a hash of its page and the
  [facts recorded about it](blueprint-format.md#facts-and-status), and nothing else;
- `phase`, the next one (`statement`, `proof` or null), `ready`, and `state`, one of the
  [ten states](blueprint-format.md#facts-and-status);
- `blockers`: the prerequisites it waits for, or `roadmap:not-a-formalizable-leaf`,
  `roadmap:missing-article-id`, `roadmap:missing-article-revision` or `roadmap:not-ready`;
- `dependencies`, `source_targets` (in a list, only paths in the repository) and
  `lean_targets`, whose `source_file` is always null;
- `open_statements`, the project's setting; `assumes`, the open statements its proof rests on;
  and `revision`, true when its statement is `retracted`.

A list fails if an unfinished result has no `article_id`. `autoform task nodes` gives the pages
still to break down, marked `not_ready` and neither stated nor proved. Its
`autoform-work-nodes/v1` has `schema`, `source_revision` and `items`, each with `node_id`,
`article_id`, `title` and `article_path`.

## Search

```bash
autoform search . "non-ambiguous" --lean-root . --json --limit 20
```

An article is a hit when every word of the query is part of one of these, best first: `title`;
`lean`, the last part of a Lean or Mathlib name; `node_id`, the last part of its ID;
`statement_text`, with inline code and formulas; `ancestors`, the titles of the folders that
contain it; and `qualified_names`, its ID and Lean names in full.

One missing word means no hit: there is no phrase, synonym or prefix search. Case, accents and
typographic quotes and dashes don't matter. Common endings are cut from the query alone, so
`indices` does not find `index`; nor does `S^1` find `S¹`. A word with a dot, an underscore or a
digit is kept whole. How words are cut and hits ranked may change. The exit status is 0 with or
without hits, and 2 for an error.

`--json` writes `autoform-search/v1`: `schema`, `source_revision`, `open_statements`, `query`,
`terms` (as searched), `filters` (two empty lists), `limit`, `total_matches` (before the limit)
and `hits`. A hit has:

- `node_id`, `article_path` and `article_revision`, as in a task list, `title`, and
  `shared_title`, true when another article has the same title;
- the recorded facts, null if absent: `article_id`, `declaration`, `catalog`, `statement`,
  `proof`, `origin`, `review_approved`, `discussion`, `area` (not one from `atlas.json`),
  `navigation` and `mathlib_file`; `not_ready` and `mathlib`, false if absent; and
  `mathlib_declarations`, a list;
- `state`, derived, and `statement_text`, as written;
- `source_targets`, its web links and paths inside the blueprint;
- `lean_targets`, each a `declaration`, `source_file` (relative to `--lean-root`) and `line`, the
  last two null without `--lean-root` or when the name does not
  [resolve](validation-and-audit.md#the-lean-index);
- `used_by`, the first ten dependents by ID, and `used_by_count`, all of them;
- `matched_fields`, best first.

### Ranked search

When no page holds every word of your query, `autoform ranked-search` lists the closest ones. Use
it on a sentence, or on a page you are drafting, to find what the draft could link to or repeats:

```bash
autoform ranked-search . "every recognizable predicate reduces to the halting set" --lean-root .
autoform ranked-search . --draft blueprint/roadmap/new-result.md --lean-root .
```

It ranks the articles, except the folders' own pages, and with `--lean-root` the project's Lean
declarations, except structure fields, examples and the folders that `--exclude` names. It
matches shared words, not synonyms, and an article titled exactly as the query comes first. The
best matches also raise the articles they link to or, for a Lean draft, the declarations their
proofs name; `--keywords` turns that off.

`--draft` takes a page under `roadmap/` or, with `--lean-root`, a `.lean` file:

- a page is searched by its statement, its prerequisites without a link and its emphasized
  phrases;
- a Lean file is searched by each declaration whose name or statement is new since the branch
  left `origin/HEAD`, `origin/main` or `origin/master`, whichever exists first; if none does, by
  all of them.

What you search for is left out of the results. Likely prerequisites come first; with
`--duplicates`, close matches do. Read a match's statement before you call it a duplicate.

In a Git checkout, except on Windows, the index is kept for each commit, in
`$AUTOFORM_RANKED_SEARCH_CACHE` (by default `autoform/ranked-search` under `$XDG_CACHE_HOME` or
`~/.cache`). To search later edits, commit them or pass `--rebuild`. `--json` writes
`autoform-ranked-search/v0`, which may change until `v1`. The exit status is 0 with or without
results, and 2 for an error.

## Audit and move

`autoform audit --json` writes `clean`, `coverage`, `findings` and `warnings`, the last two
sorted by path and code, with paths from the blueprint's folder:

- `coverage` has the [table](blueprint-format.md#coverage)'s `entries`, `counts`, `complete`,
  `source_path` and `source_sha256`, or is null if the table is invalid;
- a finding has `article_path`, `code` and `reason`; a warning has `article_path`, `code`,
  `message` and `declarations`, empty except for a catalog's elaboration limits, each with
  `name`, `option`, `value`, `location` (`path:line` below the Lean root) and `scope` (`file`,
  `section`, `declaration` or `proof`).

`autoform move blueprint OLD NEW` renames an article, with every link, annotation and working
note that names it: its ID changes and its `article_id` stays. It does all of that or, with
exit 2, nothing. `--json` writes `autoform-move-plan/v1`: `schema`, `dry_run`, `old`, `new`,
`node_ids` and `renamed` (lists of `from` and `to`), `edited`, `warnings` and `claims`
(`checked` or `not checked`), with paths from the blueprint's folder too.

## Render

```bash
autoform render blueprint --output site-src --lean-root . --require-declarations
```

`autoform render` writes the data a website needs: the same blueprint, Lean files and Autoform
always give the same data. To preview unfinished work, leave out `--require-declarations`, and
a Lean name that doesn't exist only warns. Without `--lean-root`, it reads the Lean files of the
folder that holds the blueprint.

`publication.json`, `autoform-publication/v3`, says what the data was made from, with no date and
no absolute path:

- `source_revision` and `lean_source_revision`: hashes of the blueprint and of the Lean files,
  the latter empty when none is read;
- `git_ref`: the full ID of the commit that holds those Lean files, or null, with a warning;
- `nodes` and `dependencies`, their counts, and `coverage`, the table's counts, hash and
  `complete`;
- `files`, the hash of each file, `directories`, and `autoform`, the `version`, `commit` and
  `source` of the Autoform that ran.

`dependencies/` holds the project map (`autoform-project-map/v1`, in `map/data/`) and the catalog
of articles (`autoform-dag-search/v1`, in `index.json`). Both are internal, so their schemas may
change.

Render leaves out hidden files, and refuses to publish symbolic links, credentials, logs, and
agent or task state. It also refuses an output folder that overlaps the blueprint, and paths that
differ only in case or Unicode form. It replaces only an empty folder or its own unmodified
output (`autoform-publication/v2` or v3), all at once, so a failed run changes nothing. If one is
killed, look in the hidden `.autoform-publication-*` folder beside the output before deleting
it: it can hold the previous files.

## Python

`autoform_cli.runtime` gives a read-only copy of the graph, `autoform-runtime/v6`, with the
fields of its `RuntimeGraph` and `RuntimeNode`. In lasting records, name an article by its
`article_id`: its `id` changes when it moves.
