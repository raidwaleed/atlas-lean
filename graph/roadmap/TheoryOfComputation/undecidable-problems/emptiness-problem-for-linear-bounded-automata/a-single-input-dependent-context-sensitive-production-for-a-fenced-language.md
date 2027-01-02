# A single input-dependent context-sensitive production for a fenced language

Let $\Gamma$ be a nonempty finite alphabet and $\Delta$ its fenced alphabet. For a word
$u\in\Gamma^*$ and nonnegative integers $i,j$, let $x_{i,j}(u)$ consist, in order, of a wall,
$i$ left padding letters, the letters of $u$ copied into $\Delta$, $j$ right padding letters
and a wall. Even $x_{0,0}(\varepsilon)$ has two wall positions.

Let $F$ be a deterministic single-tape machine over $\Delta$. Suppose that at every step on
every input of length $n$, the head cell and the cells on either side through the outermost nonblank
on that side occupy at most $n+1$ cells in total. This bound applies even to infinite runs
and does not fix the location of the occupied interval.

From the finite transition table and initial state of $F$ one can effectively construct a
finite nonterminal alphabet $N$, symbols $S,A,B\in N$, a map $h:\Gamma\to N$ and a finite
list $P$ of productions over $\Delta$ and $N$. For every $u\in\Gamma^*$, let $G_u$ have
terminals $\Delta$, nonterminals $N$, start symbol $S$ and the list $P$ with just one
additional production

$$
A\to h(u)B,
$$

where $h$ acts letter by letter. For $u=\varepsilon$ this is $A\to B$, not an erasing rule.
Each production has a nonterminal on the left and never decreases length. The resulting
context-sensitive grammar generates exactly

$$
L(G_u)=\{x_{i,j}(u)\mid i,j\in\mathbb N,\ F\text{ halts on }x_{i,j}(u)\}.
$$

The symbol numbering can be fixed independently of $u$. For any computable family of words
$e(c)\in\Gamma^*$ indexed by codes $c$, the finite production list of $G_{e(c)}$ is
computable from $c$ with this same numbering.

## Depends on

- [Fenced alphabet](fence-symbol.md)
- [Fenced input](fence-input.md)
- [Linear bounded automaton](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/linear-bounded-automata/is-lba.md)
- [Halting on an input](../../turing-machines/single-tape/decidable-and-recognizable-predicates-on-single/halts-on.md)
- [Unrestricted grammar](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/csgrammar.md)
- [Context-sensitive grammar](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/is-context-sensitive.md)
- [Language of an unrestricted grammar](../../automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/context-sensitive-grammars/language.md)

## Proof depends on

- [Length of a fenced input](length-fence-input.md)
- [Two trimmed stacks on a fixed row of fenced input cells](two-trimmed-stacks-on-a-fixed-row-of-fenced-input-cells.md)

## Sources

- ATLAS, `Cslib.Turing.SingleTapeTM` (`FenceSymbol`, `fenceInput`, `IsLBA`, `HaltsOn`) and `Cslib.Language` (`CSGrammar`, `IsContextSensitive`, `language`), for the machine, input and grammar conventions only.
- The uniform construction with one input-dependent production is derived here.
