# Validation and audit

When you change a *blueprint*, the Markdown pages that plan what to formalize in Lean, two
commands tell you what you broke or left out. `autoform check` tests whether the pages still
form a valid graph, and `autoform audit` whether each says enough for someone to work from. Run
them from the project's root; in ATLAS-Lean, write `graph` for `blueprint`:

```bash
autoform check blueprint --lean-root .
autoform audit blueprint --lean-root .
```

Each message names the file, the problem and usually the fix. Read on when you need the rule
behind one; the [blueprint format](blueprint-format.md#facts-and-status) explains facts such as
`declaration` and `cited`. Both commands only read, and offline. An error makes them exit with a
nonzero status, a warning never does, and passing doesn't mean that every result is proved.

## Validation

`autoform check` fails on:

- a cycle between articles, or an article that depends on itself (two folders may still use
  each other's articles);
- a prerequisite or a local source that is missing, outside the blueprint or hidden (a part of
  its path starts with `.`); a hidden note under `sources/` only warns;
- a symbolic link under `roadmap/`, or a folder directly under it that holds articles but no
  `README.md`;
- a missing title, a bad value for a frontmatter setting, or an unknown frontmatter key on a
  page without an annotation;
- a link from a published article into a `published: false` folder;
- with `--lean-root`, a `lean` name that [the index](#the-lean-index) does not resolve.

It warns about an unclosed code fence or comment, which can hide every link after it, and
about a broken link that wraps across lines, which counts as no link. A `declaration` only
warns when its command, after any modifiers, is none of `abbrev`, `axiom`, `class`,
`corollary`, `def`, `definition`, `example`, `inductive`, `instance`, `irreducible_def`,
`lemma`, `opaque`, `proposition`, `structure` and `theorem`: render captions it as written,
and `audit` skips its kind check.

It also warns about what a website could not show as written; `--no-site-warnings` leaves these
to `render`:

- raw HTML, character references and attribute lists;
- a link to anything but the site's own pages and `http:`, `https:` or `mailto:` addresses;
- a formula that would change others on its page: one that defines a command (`\newcommand`,
  `\def`, `\let` and the like), loads a package (`\require`), or uses `\label`, `\mmlToken`,
  `\DeclareMathOperator`, `\mathtoolsset` or mathtools' paired-delimiter and tag commands.

### The Lean index

With `--lean-root`, Autoform finds declarations by reading the project's own `.lean` files. It
neither runs Lean nor looks in Mathlib. It knows `theorem`, `lemma`, `def`, `abbrev`,
`instance`, `structure`, `class`, `inductive`, `opaque`, `axiom`, `irreducible_def`,
Batteries' `alias`, and the *wanted* commands for what is still to prove or build:
`theorem_wanted`, `proof_wanted`, `def_wanted` and `instance_wanted`. Attributes and the
modifiers `public`, `private`, `protected`, `noncomputable`, `partial`, `unsafe`, `scoped` and
`local` may come first. A structure's own fields and named parents are `Structure.field`. It
misses:

- a declaration behind `meta`, `nonrec` or `open X in`, or after `#exit`;
- unnamed instances and the names Lean generates, such as constructors, recursors and
  inherited fields: give the type as the `lean` name instead.

A name declared once resolves, even if that declaration is `private` or wanted. A name declared
more than once resolves only if exactly one of its declarations is neither. Otherwise, or if
nothing declares the name, `check` and `audit` fail, `search` gives no file for it, and `render`
warns, or fails with `--require-declarations`. In a file that starts with `module`, all that is
not marked `private` counts as public, so a duplicate that Lean accepts may be reported.

It stops at a file it can't read and at a `.lean` file that is a symbolic link. To keep files
out, put them in a folder it skips: `.direnv`, `.git`, `.lake`, `.obsidian`, `.trash`,
`.venv`, `build`, or one with its own `.git`. It skips `render`'s output too. For a Lake
project in a subdirectory, pass that folder, as in `--lean-root v1`.

## Audit

Beyond what fails `check`, `autoform audit` reports:

- a result to formalize, or a module catalog, with articles below it;
- a result without a [statement](#statement-text) or a `## Depends on` section, and a `cited`
  one without a source;
- Lean or Mathlib facts without a `declaration`, and `mathlib: true` without a Mathlib name;
- a source link to a missing heading, or with a scheme other than `http` or `https`, and a
  catalog without a ledger;
- a [coverage table](blueprint-format.md#coverage) that is missing, invalid or still `MAPPED`;
- an unclosed code fence, and an [implementation note](blueprint-format.md#implementation-notes)
  kept after its work is proved;
- with `--lean-root`, a `lean` name that is deprecated or of another kind than its
  `declaration`, and a wanted one that a proved article or a stated definition names
  (`lean-target-wanted`): it is not proved, yet a search for `sorry` finds nothing.

An `alias` has its target's kind, size and limits. If the index can't tell what the target is,
any kind is accepted. Each name in `alias ⟨mp, mpr⟩` is a theorem. A catalog's names are not
checked for kind, size or deprecation. The audit only warns about:

- `duplicate-lean-target`: two articles take the credit for one declaration. A result takes it
  for its main `lean` name once its `status` is `stated` or `formalized`, and for its first
  Mathlib name with `mathlib: true`. Its other names, catalogs and folders take none;
- `lean-target-wanted`, when an open statement names a wanted one, which no proof can cite;
- `node-too-large`: an article's Lean spans at least 200 lines and four times the project's
  median;
- `decomposed-without-declaration`: a `DECOMPOSED` row reaches no article with a `declaration`;
- `site-heading`, `site-reading`: a website would read a heading or a coverage link otherwise;
- `atlas-omission`, `invalid-implementation-note`: part of `atlas.json`, or a note, is ignored.

### Structure

A folder may hold 24 articles directly, a root whose children are all chapters 64, and a
`navigation: module` page 120 (`overfull-container`). More than 30 parts below a folder on the
project map only warn (`map-overwide`).

### Elaboration limits

With `--lean-root`, the audit reports a `maxHeartbeats` or `synthInstance.maxHeartbeats` of `0`,
on a declaration or inside its proof (`lean-target-unbounded-limit`), and a raised one, or a
raised `maxRecDepth`, set for a whole file or section (`lean-target-unscoped-limit`). Set a
finite limit on the declaration itself, with `set_option ... in`. In a module catalog, both only
warn (`catalog-unbounded-limit`, `catalog-unscoped-limit`).

### Statement text

A statement must be prose on the published page: inline code and formulas count, but headings,
code blocks, images and empty links don't (`missing-statement-text`, `empty-statement-text`).
One that is only `pending`, `placeholder`, `todo`, `tbd` or `unknown`, or opens with one as a
marker (`TODO: state it`), counts as missing too (`placeholder-statement-text`), as does such
evidence in a coverage table.
