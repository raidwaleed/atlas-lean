# Logarithmic bound on the disentangling number of lists of phylogenetic trees

Two different multisets of $r$ phylogenetic trees on the same labels can always be told apart by restricting them to some set of about $3\log_2 r$ labels, and this many labels are needed.

**Definitions.** For $n \in \mathbb N$ and a set $K$ of labels in $\{1, \dots, n\}$:
- An unrooted binary (trivalent) phylogenetic tree $T$ on $\{1, \dots, n\}$ is compared up to label-preserving isomorphism through its displayed quartets. Its [restriction](unrooted-restriction.md) $T|_K$ is the set of quartets $ab|cd$ that $T$ displays on distinct labels $a, b, c, d \in K$.
- A rooted binary phylogenetic tree on $\{1, \dots, n\}$ is a binary hierarchy of clusters. Its restriction to $K$ intersects every cluster with $K$ and removes the empty set, which suppresses degree-two vertices.
- For a multiset $S = (T_1, \dots, T_r)$ of trees, $S|_K = (T_1|_K, \dots, T_r|_K)$, again as a multiset.

The [disentangling number](disentangling-number.md) $D(r) \in \mathbb N \cup \{\infty\}$ is the least $k$ with the following property. For every $n$, and every two multisets $S_1 \ne S_2$ of $r$ unrooted binary trees on $\{1, \dots, n\}$, some set $K$ of at most $k$ labels has $S_1|_K \ne S_2|_K$. The [rooted disentangling number](rooted-disentangling-number.md) $RD(r)$ is defined in the same way for multisets of rooted binary trees.

**Theorem** (Sullivant's Theorems 2 and 4 and Proposition 3, with Humphries's lower bound). For every integer $r \ge 1$:

1. $RD(r) = 3\big(\lfloor \log_2 r \rfloor + 1\big)$.
2. $D(r) \le RD(r) + 1$.
3. (Humphries) $D(r) \ge 3\big(\lfloor \log_2 r \rfloor + 1\big)$.

Items 1 and 2 give only the upper bound for $D(r)$; with item 3,

$$3\big(\lfloor \log_2 r \rfloor + 1\big) \le D(r) \le 3\big(\lfloor \log_2 r \rfloor + 1\big) + 1.$$

## Remarks

The source's claims beyond the statement above.

Sullivant attributes to Humphries the bounds $3(\lfloor\log_{2}r\rfloor+1)\leq D(r)\leq 3r$: Humphries [2] established the existence of the disentangling number and bounded it by $3(\lfloor\log_{2}r\rfloor+1)\leq D(r)\leq 3r$, reference [2] being Humphries's PhD thesis (University of Canterbury, 2008). The upper bound fails at $r = 1$, where $3r = 3$ but $D(1) = 4$. He gives the exact values: $D(1)=4$ and $D(2)=6$ [4] are the only values of the disentangling number known exactly, reference [4] being Matsen, Mossel and Steel; and he adds that the first, $D(1)=4$, is usually expressed by saying that a tree is determined by its quartets.

For $r \ge 2$ the linear bound $D(r) \le 3r$ follows from the theorem and $D(2) = 6$ (derived here, not stated in the source): $D(2) = 6 = 3 \cdot 2$, and for $r \ge 3$, $3(\lfloor \log_2 r \rfloor + 1) + 1 \le 3r$, as $3 \cdot 2 + 1 = 7 \le 9$ at $r = 3$ and, as $r$ increases, the left side increases by $3$ only at powers of $2$, the right side by $3$ at every step.

**Use in mixture identifiability.** Take a phylogenetic model in which dropping leaves gives the same model on the restricted tree, with generic parameters going to generic ones (this page's own condition). If it can be shown, for some value $s \ge D(r)$, that the tree parameters of $r$-class mixtures on $s$-leaf phylogenetic trees are (generically) identifiable under this model, then the tree parameters are (generically) identifiable for $r$-class mixtures on all trees with $t \ge s$ leaves. With the theorem, $s = 3(\lfloor \log_2 r \rfloor + 1) + 1$ leaves suffice in this statement, so logarithmically many leaves suffice as the base case.

**Outline of the upper bounds.** Rooting at a fixed leaf reduces unrooted lists to rooted ones at the cost of one label, giving $D(r) \le RD(r) + 1$. A rooted binary tree is determined by its rooted triples, so a list $S$ is encoded by the nonnegative integer array $u_S = \sum_i e_{T_i}$ in the tensor space indexed by the triple-topologies of all $3$-subsets of the labels, with $\|u_S\|_1 = r$. Let $g = 3(\lfloor \log_2 r\rfloor + 1)$. If two different lists agree on every label set of size at most $g$, they have equal marginals on the simplicial complex whose faces are the collections of triples covering at most $g$ labels, so $u_{S_1} - u_{S_2}$ is a nonzero integer vector in the kernel of that marginal map. A theorem of Kahle says such a kernel vector has $1$-norm at least $2^{s}$, where $s$ is the size of the smallest non-face; here $s = \lfloor \log_2 r\rfloor + 2$ (since $n>g$, take $g/3$ disjoint triples and one more triple containing a new label; fewer triples cover at most $g$ labels), which forces $2r \ge \|u_{S_1} - u_{S_2}\|_1 \ge 2^{\lfloor \log_2 r \rfloor + 2} > 2r$, a contradiction.

## Sources

- Seth Sullivant, "The disentangling number for phylogenetic mixtures", SIAM Journal on Discrete Mathematics 26 (2012), no. 2, 856–859, <https://doi.org/10.1137/110843459>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1107.2880v1.
- Seth Sullivant, "The disentangling number for phylogenetic mixtures", arXiv:1107.2880v1 (2011): the introduction (Humphries's bounds and the exact values), Theorem 2, Proposition 3, Theorem 4, Theorem 5 (Kahle's bound), <https://arxiv.org/abs/1107.2880v1>.
