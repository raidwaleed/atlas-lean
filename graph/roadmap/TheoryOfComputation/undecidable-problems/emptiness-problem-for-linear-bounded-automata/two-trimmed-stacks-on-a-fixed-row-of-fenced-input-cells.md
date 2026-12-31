# Two trimmed stacks on a fixed row of fenced input cells

Let $\Delta$ be the fenced alphabet of a nonempty finite alphabet. Let $F$ be a deterministic
single-tape machine over $\Delta$ using at most $n+1$ cells throughout each run on an input
of length $n$, including runs that never halt. Space counts the scanned cell and, on each
side, the cells through the outermost nonblank at that time. The interval may move.

From the transition table and initial state of $F$ one can compute a finite set of
nonterminals, three disjoint copies $m_\ell,m,m_r$ of $\Delta$ in that set, and a finite
list of length-preserving productions with terminals $\Delta$. For every $n\ge 2$ and
$w=w_1\cdots w_n\in\Delta^n$, start rewriting from the row

$$
m_\ell(w_1)\,m(w_2)\cdots m(w_{n-1})\,m_r(w_n),
$$

with no interior marks when $n=2$. Each production acts on one cell or two adjacent cells
and requires a nonterminal carrying a cursor. Of the three kinds of input marks, only the
rightmost kind $m_r$ carries a cursor. Each cell retains its original input letter.

Every form reachable from this row that still contains a nonterminal has one cursor and
exactly one possible rewrite. At the start of each simulated step the cursor at the first
position holds the state and scanned symbol. Two tracks of $n$ slots each store the left and right tape halves as lists
in order of increasing distance from the head, omitting only trailing blanks. An unused
slot is distinct from a stored blank. After initialization the successive completed steps
represent exactly the run of $F$ on $w$.

The simulation enters its output phase exactly when $F$ halts. The set of terminal words
derivable from the marked row is $\{w\}$ if $F$ halts on $w$ and is empty otherwise.

## Depends on

- [Fenced alphabet](fence-symbol.md)
- [Linear bounded automaton](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/linear-bounded-automata/is-lba.md)
- [Halting on an input](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)
- [Code of a single-tape configuration](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/to-coded-cfg.md)
- [Unrestricted grammar](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [One rewriting step of a grammar](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/rewrites.md)
- [Derivation in an unrestricted grammar](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/derives.md)

## Proof depends on

- [One step of a single-tape machine on coded configurations](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/coded-step.md)
- [The coded step commutes with coding](../../equivalence-of-models/single-tape-machines-decide-the-recursive-predic/coded-step-to-coded-cfg.md)

## Sources

- ATLAS, `Cslib.Turing.SingleTapeTM` (`FenceSymbol`, `IsLBA`, `HaltsOn`, `Cfg.toCodedCfg`, `codedStep`, `codedStep_toCodedCfg`) and `Cslib.Language` (`CSGrammar`, `Rewrites`, `Derives`), for the machine and rewriting conventions and the coded step.
- The fixed-row simulation with two trimmed stacks is derived here.
