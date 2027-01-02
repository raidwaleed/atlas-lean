# Semantic cutting planes depth of Tseitin formulas on expanding graphs

Let $G = (V, E)$ be a finite simple graph with $n$ vertices and let $\ell : V \to \{0,1\}$. The Tseitin formula of $(G, \ell)$ is the CNF formula that has one variable $x_e$ for each $e \in E$ and, for each vertex $v$ and each $z \in \{0,1\}^E$ with $\bigoplus_{e \ni v} z_e \ne \ell(v)$, the clause that is falsified exactly by the $x$ with $x_e = z_e$ for all edges $e$ at $v$.

**Theorem.** Suppose that for every set $W$ of at most $\lfloor n/2 \rfloor$ vertices at least $4|W|$ edges have exactly one endpoint in $W$. Then every [semantic cutting planes refutation](semantic-cutting-planes-refutation.md) of the Tseitin formula of $(G, \ell)$ of depth $d$ satisfies

$$
\lfloor n/2 \rfloor \le 2d.
$$

See [Semantic cutting planes depth of boundary-expanding parity systems](semantic-cutting-planes-depth-of-parity-systems.md).

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, A. Wigderson, "On the power and limitations of branch and cut", *CCC 2021*, LIPIcs 200, doi:10.4230/LIPIcs.CCC.2021.6, arXiv:2102.05019v2 (version read: Section 5.2, Theorem 5.8, the boundary-expander theorem; Section 5.4, Theorem 5.13 for Tseitin formulas).
