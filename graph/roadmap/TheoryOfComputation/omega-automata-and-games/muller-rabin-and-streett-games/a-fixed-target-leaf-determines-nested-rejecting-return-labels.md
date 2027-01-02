# A fixed target leaf determines nested rejecting return labels

Let $C$ be a finite set of colors and let $\mathcal F\subseteq 2^C$ contain a nonempty set. In the Zielonka tree of $\mathcal F$, write $S(u)$ for the label of node $u$. A node is accepting if $S(u)\in\mathcal F$ and rejecting otherwise. The children of a node are labeled by the maximal nonempty subsets of its label with opposite acceptance status.

Fix any [leaf arena](muller-leaf-arena.md). The retained tree keeps the root, all children of each retained accepting node and one child of maximum subtree memory number at each retained rejecting node with children. Write $L$ for its leaves. Distinct nodes remain distinct even if they have the same label.

Fix $t\in L$. For $\ell\in L\setminus\{t\}$, let $u_\ell$ be the last common node on the root paths to $\ell$ and $t$, and let $v_\ell$ be its child toward $t$. Put $B_\ell=S(v_\ell)$.

Then $u_\ell$ is accepting, $B_\ell$ is nonempty and $B_\ell\notin\mathcal F$. The pair $(u_\ell,B_\ell)$ is a legal return choice for Adam at $a_\ell$: it uses a child off the path to $\ell$. The labels $B_\ell$ are totally ordered by inclusion. In particular, for any $\ell,j\in L\setminus\{t\}$,

$$
B_\ell\subseteq B_j\quad\text{or}\quad B_j\subseteq B_\ell.
$$

If $t$ is the only retained leaf, there are no such choices to make.

## Depends on

- [Leaf arena of a Muller condition](muller-leaf-arena.md)
- [Zielonka tree of a Muller condition](zielonka-tree-of-a-muller-condition.md)
- [Muller, Rabin and Streett objectives](muller-rabin-and-streett-objectives.md)

## Proof depends on

None beyond the tree and arena definitions.

## Sources

The split and nesting statements are derived here. For the Zielonka tree convention:

- N. Fijalkow and F. Horn, “Regular games”, in N. Fijalkow (ed.), *Games on Graphs: From Logic and Automata to Algorithms*, Cambridge University Press, 2026, numbering of arXiv:2305.10546v2 (2025), Definition 3.1 (not read; unverified).
