# Envy-free cake divisions into connected pieces exist

Let $n \ge 1$ agents have preferences given by nonatomic Borel probability measures $v_1, \dots, v_n$ on $[0, 1]$, that is, $v_i(\{x\}) = 0$ for every $i$ and every $x \in [0, 1]$.

**Theorem.** There are cuts $0 = c_0 < c_1 < \dots < c_n = 1$ and a permutation $\sigma$ of $\{1, \dots, n\}$ such that the intervals $I_j = (c_{j-1}, c_j]$ satisfy

$$
v_i(I_{\sigma(i)}) \ge v_i(I_j) \qquad \text{for all } i, j \in \{1, \dots, n\}.
$$

So if agent $i$ receives $I_{\sigma(i)}$, then no agent values another agent's interval more than her own. With the point $0$ added to $I_1$, which changes no value, the intervals are a partition of $[0, 1]$ into $n$ intervals, made by the $n - 1$ cuts $c_1, \dots, c_{n-1}$.

## Remarks

The source's claims beyond the statement above. The proof is existential: for $n \ge 3$ no finite protocol, one making finitely many marks on the cake in the [Robertson–Webb style of cut and evaluation queries](../../cake-cutting-in-the-robertson-webb-query-model.md), finds such a division for every choice of the measures (Stromquist 2008, Theorem 1).

See [No finite protocol finds contiguous envy-free divisions for three or more agents](../envy-free-cake-cutting-query-complexity/no-finite-protocol-contiguous-envy-free.md).

## Proof sketch

Parametrize divisions into $n$ intervals, empty ones allowed, by the standard $(n-1)$-simplex of the interval lengths and triangulate it finely, so that the vertices can be distributed among the agents with one vertex of every small simplex for each agent. Label each vertex of the triangulation with the index of an interval that its agent prefers at that division; an agent always prefers some nonempty interval to an empty one, since an empty interval has measure $0$ while some interval has measure at least $1/n$, so the labelling is a Sperner labelling. Sperner's lemma gives a small simplex whose vertices have all $n$ labels, and compactness and the continuity of interval values in the cut positions (the measures are nonatomic) yield in the limit a division in which each agent can be assigned a distinct preferred interval. Each agent values her interval at least at $1/n$, so no interval is empty.

## Sources

- W. Stromquist, "How to Cut a Cake Fairly", American Mathematical Monthly 87(8) (1980).
- W. Stromquist, "Envy-free cake divisions cannot be found by finite protocols", Electronic Journal of Combinatorics 15 (2008), #R11, Section 1 (existence for nonatomic measures with $n - 1$ cuts, citing the 1980 paper) and Theorem 1.
- F. E. Su, "Rental Harmony: Sperner's Lemma in Fair Division", American Mathematical Monthly 106(10) (1999).
