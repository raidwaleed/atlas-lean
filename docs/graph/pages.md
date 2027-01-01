# Writing and expanding pages

Each page of the ATLAS graph states one mathematical result in words and lists what that
result needs. This guide shows how to write a page that a reader who knows no Lean can
check, how to split a page that covers too much, and how to bring in a source. New to the
graph? Start with [How the graph works](README.md).

## Statement and proof prerequisites

A page states one result in words, for a reader who knows no Lean, and links
at most one Lean declaration stating it (none while planned). `## Depends on`
lists what its statement needs, `## Proof depends on` what only its proof
needs ([an example](README.md#pages-and-declarations)). For a linked page, the
Lean decides ([Source ownership](data.md#source-ownership)): definition values
(`def`, `abbrev`, `inductive`, data `instance`) add statement dependencies;
proofs (theorems, proposition `instance`, `opaque` bodies) add proof
dependencies only. Search the wiki and pinned Mathlib before writing a page or
a lemma ([Searching the wiki](#searching-the-wiki)).

## Writing pages

These rules bind what a PR writes or changes, including on existing pages; they do not
require a sweep of untouched pages on `main`. A page you add by hand also needs
[its own row](data.md#the-data-files) and a line on
[its folder's page](cards.md#placing-pages).

- **State what the declaration states** in standard notation (`$P_i$`, not `P i`)
  for a reader who knows no Lean: introduce every symbol; state every variable,
  hypothesis, typeclass assumption and meaning-changing convention (`x / 0 = 0`,
  truncated subtraction, `[NeZero q]`); unfold project definitions in words;
  note degenerate quantifier cases (zero, empty set, impossible hypotheses);
  keep exact relation/connective strength (`≤` vs `<`, implication vs
  equivalence). Fix the Lean docstring too (same PR or linked issue; sync
  reports drift one way only). For a false, vacuous or mis-specified
  declaration, state the source's mathematics and hold it back
  ([Held declarations](maintaining.md#held-declarations)).
- **Link only a declaration stating the page's main result.** Never move the
  main result into `## Remarks` to fit a link; leave the page planned or unlink
  it. Put extra source claims under `## Remarks`, opening with "The source's
  claims beyond the statement above.": credited paraphrases with locators, plus
  a note (e.g. "The source is an unrefereed preprint.") when unsettled
  ([Sources](../contributing/sources.md)). If a planned page claims more than the
  statement still to prove that you link it to, move the source's extra claim
  unchanged under `## Remarks`; the page keeps its `id`. Link an existing page
  that states a claim instead of restating it. Anything else, including a derivation or
  counterexample, goes in the issue or pull-request body. Synced docstrings
  follow this rule ([Changed declarations](../contributing/working.md#changed-declarations)).
- **Keep correct derivations and examples that a page already has.** The rule on
  new ones is no reason to delete them, or to ask an author to; nor is linking
  the page to its Lean. If one was lost, bring it back as it stood, after
  comparing it with the page as it is now: what is wrong, said twice or only
  about planning stays out. An argument goes under `## Proof sketch`. If it is
  not the source's, it opens with "Argument given here; not taken from the
  source."; never add a source credit that it did not have. A new
  argument of your own still goes in the pull-request body
  ([Own results with no Lean](../contributing/sources.md#own-results-with-no-lean)).
- **Be unambiguous.** A planned page states its result precisely and cites the
  source it follows, against which it is reviewed. For settlement and its
  exceptions, see [What settles a claim](../contributing/sources.md#what-settles-a-claim).
- **Leave no gaps.** Planned pages write `## Depends on` and
  `## Proof depends on` (counted for readiness) and drop them once linked—only
  when the declaration states the result and records its prerequisites
  ([Expanding a node](#expanding-a-node)). A definition or a proved result
  records all it uses; a statement still to prove can't record what its proof
  will need. A page linked to one is the exception: it keeps its
  `## Proof depends on` whole, at the end of the section on its proof, after the
  line `The proof uses:`. Once the proof has landed, a list there that only links
  pages may go. Keep a planned page's two sections to links, each with a few
  words on its use. A proof that the source gives goes, paraphrased and credited,
  under `## Proof sketch`; one you work out yourself goes in the pull-request
  body ([Own results with no Lean](../contributing/sources.md#own-results-with-no-lean)).
- **Lose no text when you link a page.** Drop one of its two dependency sections
  only when it is empty, says just that it lists nothing, or only links pages.
  Move any other whole, word for word: `## Depends on` to the end of
  `## Remarks`, after the line `The statement uses:`, and `## Proof depends on` to
  the end of the section on the proof, after `One proof uses:`. That section is
  the page's `## Proof sketch`, `## Proof`, `## Proof outline`, `## Proof idea`,
  `## Proof route` or `## Proof strategy`, or else a new `## Proof sketch`. The
  graph-sync batch follows this rule and leaves `## Expansion` as it is. When you
  link a page by hand, move the mathematics in its `## Expansion` too: an argument
  to the section on the proof, an explanation to `## Remarks`. The rest of
  `## Expansion`, such as lists of prerequisites and instructions for splitting
  the page, goes. Everything else on the page stays.
- **Count what is not yet in Lean.** A planned page stating a result sets in its row
  `"extensions": {"org.atlas-wiki": {"kind": "theorem"}}` (or `lemma`, `def`,
  `abbrev`, `instance`, `structure`, `class`, `inductive`, `opaque`;
  `lean-facts` refuses others) and lists every statement prerequisite (planned
  included) under `## Depends on` so it becomes a task when ready and keeps its
  topic unproved. Definition main statements take a definition kind (proved
  results count on their own pages); result main statements take `theorem` or
  `lemma`. Held pages take their declaration's kind (`theorem_wanted` is
  `theorem`, while a result held back as a `def` of a proposition records
  `theorem` or `lemma`). Omit `kind` on expositions and rows naming an ATLAS
  declaration as a reference; if an unlinked ATLAS declaration already states
  the result, relink instead.
- **One page per result.** Search the [wiki](#searching-the-wiki) and pinned
  Mathlib first; link existing pages instead of restating. Let
  `sync_wiki.py declarations` create pages for documented declarations; record
  repeated declarations in [`duplicates`](maintaining.md#duplicates). A
  declaration in a namespace `Internal`, as `Foo.Internal.bar`, gets no page of
  its own; pages that such declarations have already stay. Nor does an
  intermediate step of a proof ([Steps](maintaining.md#steps)): the pull request
  that adds it says `No page: <full Lean name> (intermediate step of af_…)`.
  Leave that line out only when you say why others can use the step and the
  reviewer agrees.
- **Write maths the website renders.** Put display `$$…$$` in its own block
  with blank lines around it (indented four spaces in a list item), or it
  renders inline. Where a literal dollar needs escaping, use `&#36;` or
  inline code: Markdown strips the backslash in `\$`. The website check fails
  on unpaired delimiters or `$` attached to TeX-shaped text. Put an inline
  formula wider than its paragraph in a scrolling display, and use
  only supported commands
  ([MathJax](../autoform/validation-and-audit.md#validation)).
- **Prose is timeless.** Don't describe library state ("not formalized yet");
  dated status lines are fine.
- **`## Informally uses`** lists existing pages (never itself) used by the
  cited proof but not needed in Lean; it closes no cycle and never counts
  toward readiness.

### Searching the wiki

Run `autoform search graph '<words>'` with distinctive statement words, and
again by Lean name if known. Matching is literal AND across title, Lean name,
path, statement and ancestor titles, with no synonyms or prefixes
([search contract](../autoform/outputs.md#search)).
Each search reads the whole graph and takes minutes. To try other words,
`git grep -l -i -F --all-match -e '<word>' -e '<word>' -- graph/roadmap` lists
in seconds, unranked, the pages whose Markdown holds every word as typed.
Shorten words as search does (`halt` for halting, `inequalit` for inequality).
Grep does not fold accents, dashes or quotes, or see Lean names, paths or
ancestor titles: read the pages it lists, narrow a long list with more words
(never `head`), and count a retry as finding no page only once
`autoform search` with its words finds none.
Treat a result as new only if retries with fewer words and the usual alternate
names of its objects find no page stating it. Bound output with `--limit` (never `head`) and narrow truncated queries.
`autoform ranked-search graph --draft PAGE --lean-root . --exclude library/tests`
also ranks possible prerequisites without needing every word. Add `--duplicates`
to put close matches first ([ranked search](../autoform/outputs.md#ranked-search)).
Don't substitute a more general, special-case or similar page; link it where
used.

## Nodes still to expand

A planned page too broad to state precisely is a *node still to expand*: it has to be broken
into smaller pages first. Mark it in its row with
`"extensions": {"org.autoform": {"not_ready": true}}`. That makes it a
[graph task](../contributing/picking-work.md#graph-tasks), never a statement or proof task,
and keeps its folder unfinished. State what it covers, its sources and what a good expansion
contains. An [expansion](#expanding-a-node) replaces it. Mark any new page that is still
high-level `not_ready` too.

### Expanding a node

Expanding a node replaces its page with smaller ones that each state one result. Check the
node's annotation first. If it still has `pending` entries from a mathgraph import, **keep
the page** and [complete it in place](maintaining.md#pages-imported-from-mathgraph). For any
other node:

1. Add new pages beside the node, each with [its own row](data.md#the-data-files), list
   them on the folder page, and move the node's prose and sources to them or the folder
   page.
2. Delete the node's page and annotation (never reuse its `id`), and add its retirement row
   to the PR's [move-ledger](cards.md#move-ledger) fragment. Point each link **to** the
   deleted page at the new pages that the linking page needs (`autoform check` fails on
   links left under `## Depends on` or `## Proof depends on`).
3. On each new page, list what its statement needs under `## Depends on` and what only its
   proof needs under `## Proof depends on`, including other new pages that are still planned.
4. Keep a low-level page planned until its Lean statement contains every
   statement prerequisite and every proof prerequisite is proved. Only then
   make it a `theorem_wanted` or `def_wanted` in
   [`WantedExt`](../../library/WantedExt/README.md#stating-a-target) with a docstring,
   never merely to show it ready. Use a module whose pages the folder holds,
   or place the new module (`graph/taxonomy/<module>.json`) in the same PR.

Some fields of a row are [the tools' to write](data.md#what-the-tools-own).

## Bringing in a source

Split a large source by independent sections among agents, under one owner who keeps
coverage and dependencies consistent, and use it as
[Sources and credits](../contributing/sources.md) says. For an imported page,
follow [mathgraph imports](maintaining.md#pages-imported-from-mathgraph). Never
delete or reverse a real dependency to break a cycle.
