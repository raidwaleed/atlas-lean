# Blueprint format

Before you formalize a piece of mathematics in Lean, write down each result you want and what
it needs. Autoform, ATLAS-Lean's command-line tool, reads such a plan, a *blueprint*, from a
folder of Markdown pages: one for each result, with links to the results it needs. It can then
tell you what is ready to state or prove. This page shows how to write the pages, and how to
record what has been checked about each.

The blueprint is in `blueprint/` here. ATLAS-Lean's is in `graph/`, with
[rules of its own](../graph/pages.md).

## Articles

Every Markdown file below `blueprint/roadmap/` is an *article*. Its ID is its path there
without `.md`, such as `chapter/result`. A folder's `README.md` is the folder's own article:
its ID is the folder's path (`roadmap` for the top one), and it contains the articles below.

```markdown
# Separating hyperplane theorem

State the result here.

## Depends on

- [Convex set](convex.md)

## Proof depends on

- [Supporting hyperplane](supporting-hyperplane.md)

## Sources

- [Chapter 2](../../sources/convexity.md#separation)
```

The first H1 is the title, and the text up to the first `##` heading is the statement. A deeper
heading doesn't end it. A title placed below a `##` section ends that section, and the statement
goes on below the title. Links to other articles count under three headings only:

- `## Depends on`: what the *statement* needs. Every result to formalize has this section,
  even with nothing to link.
- `## Proof depends on`: what only the *proof* needs.
- `## Informally uses`: what the source's proof cites but the Lean proof need not use. It
  never affects status.

Any other link is navigation or a citation, and one in a code block, a comment or raw HTML
counts nowhere. A folder's page sets the reading order: first the articles its list items
link, then the rest.

## Facts and status

Facts that someone has verified go in an *annotation*, not on the page: a
[literature-links](https://github.com/mathlib-initiative/literature-links) 1.0.2 JSON object
in `blueprint/links/`, alone in a `.json` file or one a line in a `.jsonl` file. In
`links/roadmap/result.jsonl`:

```json
{"subject":[{"type":"generic","uri":"../../roadmap/result.md"}],"id":"af_0123456789abcdef01234567","kind":"theorem","status":"formalized","object":[{"type":"lean","uri":"../../..","location":{"declaration":"Ns.main"},"role":"states"}],"extensions":{"org.autoform":{"origin":"cited"}}}
```

| Key | Autoform calls it | What it says |
| --- | --- | --- |
| `subject` | the article | The page, without a `#` part |
| `id` | `article_id` | A permanent name: `af_` and 24 lowercase hex digits. `autoform task list` needs one on every unfinished result |
| `kind` | `declaration` | The intended Lean command, such as `theorem` or `def`. It marks a result to formalize; folders and exposition have none |
| `status` | `statement`, `proof` | `stated` (`statement: formalized`): the Lean statement compiles. `formalized` (`proof: formalized` too): so does its proof. `retracted` (`statement: retracted`): the statement was withdrawn, but its old declaration is still in the build |
| `object` whose `uri` is the folder that holds the blueprint | `lean` | The project's declarations that state or prove the result |
| `object` whose `uri` is `https://github.com/leanprover-community/mathlib4` | `mathlib_declaration`, `mathlib_file` | A Mathlib declaration and, from `module`, its file |

A result not yet in Lean has `"object": []` and no `status`. A `_defaults.json` in the same
folder, or one above it, can supply the `type` and `uri` of `object` entries. A `status` needs
one main `lean` name, which takes the *credit*: the one with `role` `states`, or the only one if
it has no role. A definition has no separate proof, so `formalized` says that it is written; for
an `axiom`, it says only that it is stated.

`extensions["org.autoform"]` holds the other facts:

- `mathlib: true`: the article restates the Mathlib declaration it names.
- `not_ready: true`: the page needs more work before anyone can state it.
- `origin`: `cited` from a source, linked under `## Sources`; `bridged`, introduced between
  such results; or `background`.
- `discussion`: an issue number or URL. `review_approved`: `sha256:` and the hash of the text
  someone approved.
- `area`, `navigation` and `catalog`: [below](#areas-navigation-and-catalogs).

A fact that Autoform can't use is left out with a warning. Only three settings go in a page's
frontmatter; `render` fails on a fact there:

- `open_statements: allowed`, in `roadmap/README.md`: [below](#open-statements).
- `tracks_lean: false`, there too: the project writes no Lean, so a website shows no Lean
  progress.
- `published: false`, in the `README.md` of a folder below `roadmap/` or `sources/`: `render`
  leaves the folder out, and `check` fails on a published article that links into it.

Autoform works out the rest each time it runs. A result counts as proved once its proof is
formalized, once it is written if it is a definition, or if it is in Mathlib. Its `state` is:

- `not_ready` if marked so, or `planned` while a prerequisite is missing;
- `can_state` once every statement prerequisite is stated and every proof prerequisite proved;
- `stated` while a prerequisite is missing, then `can_prove`;
- `proved`, or `defined` for a definition, while something it rests on is unfinished;
- `conditional` if it is proved but rests on an open statement;
- `fully_proved` once everything it rests on is proved too, or `mathlib` if it is in Mathlib.

Progress counts only articles with a `kind`, so never a catalog. A folder stays open until every
result below it is fully proved, and a `not_ready` page below it keeps it open too. A result
that depends on a catalog waits for that catalog.

## Open statements

By default, a theorem goes into the Lean project only with its proof. ATLAS-Lean works this way,
and keeps [unproved targets](../contributing/formalising.md#statement-and-proof-tasks) apart, in
`WantedExt`.

In a project that sets `open_statements: allowed`, a theorem's statement can go in first, with
`sorry` as its whole proof: record it as `stated`, and build without `--wfail` or
`warningAsError`. Nothing else may hold a `sorry`: no definition, no declaration that only a
catalog names, and no theorem without a `status`, even if its article names Lean.

Proof prerequisites then need only be stated, and a theorem can be stated before they are, but a
proof that rests on an open statement is `conditional`, never `fully_proved`. It can rest on one
directly or through other articles, including a `retracted` definition and a catalog that names
Lean. Autoform reads this from the links between articles, so Lean may find no `sorry` behind a
`conditional` proof.

There, don't use `theorem_wanted` or `proof_wanted` for an open statement: no other proof can
cite one. A `retracted` theorem stays open until it is restated and proved. Turn the setting off
only once no open statement is left.

## Areas, navigation and catalogs

`area` names a mathematical area, by which the project map groups chapters.
`blueprint/atlas.json` can assign areas to article IDs instead; an article's own `area` wins:

```json
{"schema":"autoform-atlas/v1","areas":{"Geometry & Topology":["topology","geometry"]}}
```

`navigation` changes only how a website shows a folder: `topic` (the default), `source` for a
book, `module` for one Lean module, `collection` for a group such as a library, or
`transparent` for a generated page range. The last two are flattened, so depend on an article
inside them.

`catalog: module` marks an article that lists one existing Lean module. It isn't a result to
formalize, so it has no `kind`, and its `status` covers the whole module. Its `lean` names are
the public declarations that the [Lean index](validation-and-audit.md#the-lean-index) finds
there; the names Lean generates go on a ledger page under `blueprint/sources/`, linked from
`## Sources`. No command can tell that a name is missing.

## Implementation notes

`blueprint/.implementation-notes/<article ID>.md` can hold working notes on an article's Lean.
They are never published. Delete a result's note once the result is proved. Delete a folder's
note once there is at least one result or `not_ready` page below it and all of these are proved;
catalogs don't count. `audit` reports a note kept longer.

While someone has claimed a result, its note is theirs too. Otherwise anyone may delete a note
that is out of date. If its article is gone, first move anything still useful to another
article's note.

## Coverage

`coverage/README.md` says what the blueprint sets out to cover, in one table with the columns
`Area | Coverage | Evidence`:

- `MAPPED`: not worked out yet. `audit` fails while any row says so.
- `DECOMPOSED`: links articles with a `declaration`, or a folder that holds some.
- `INVENTORIED`: links `catalog: module` articles in the same way. Every catalog needs a row.
- `DEFERRED` or `OUT`: left for later, or excluded.

Give each area its own label. Write the table with outer pipes, a blank line above and nothing
between its rows, outside any comment or code block. Each row's evidence must show some text,
and its local links must resolve, headings included. A complete table means only that no row
is `MAPPED`: not that it covers the whole source, nor that anything is proved.
