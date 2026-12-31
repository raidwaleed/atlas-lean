# A positional response makes infinite visits to the target branch necessary

Let $C$ be a finite set of colors and let $\mathcal F\subseteq 2^C$ contain a nonempty set. Consider any [leaf arena](muller-leaf-arena.md) of $\mathcal F$, with start vertex $s$ and retained leaf set $L$. Each round begins with Eve taking an uncolored edge $s\to a_\ell$ for some $\ell\in L$. Adam chooses a return path at $a_\ell$. Its edges emit each color of the chosen label once, and its internal moves are forced.

For each target $t\in L$ there is a positional strategy $\tau_t$ for Adam such that for every infinite play $\rho$ from $s$ consistent with $\tau_t$,

$$
\mathrm{Inf}(\rho)\in\mathcal F
\quad\Longrightarrow\quad
\{n\in\mathbb N:\text{Eve takes }s\to a_t\text{ in round }n\}\text{ is infinite}.
$$

Here $\mathrm{Inf}(\rho)$ is the set of colors occurring infinitely often after omitting the uncolored edges. The target is a particular leaf, not all leaves with its label. The implication is a necessary condition for Eve to win against this response. When $L=\{t\}$, every infinite play from $s$ takes the target edge infinitely often.

## Depends on

- [Leaf arena of a Muller condition](muller-leaf-arena.md)
- [Arenas, strategies and memory structures](arenas-strategies-and-memory-structures.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)

## Proof depends on

- [A fixed target leaf determines nested rejecting return labels](a-fixed-target-leaf-determines-nested-rejecting-return-labels.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md), for the existence of an accepting node on the target path.
- [Infinitely many input lengths](../../circuit-complexity/circuit-lower-bounds-by-failure-frequency/infinitely-many-input-lengths.md), applied to the round indices of a fixed leaf.

## Sources

The positional test is derived here. For the strategy and Zielonka tree conventions:

- N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, numbering of arXiv:2305.10546v2 (2025): N. Fijalkow, “Introduction”, Section 1.8 (not read; unverified), and N. Fijalkow and F. Horn, “Regular games”, Definition 3.1 (not read; unverified).
