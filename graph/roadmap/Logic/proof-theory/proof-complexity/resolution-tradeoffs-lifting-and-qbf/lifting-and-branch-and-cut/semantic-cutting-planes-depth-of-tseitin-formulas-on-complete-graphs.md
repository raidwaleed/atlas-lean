# Semantic cutting planes depth of Tseitin formulas on complete graphs

Let $G = (V, E)$ be a finite simple graph and let $\ell : V \to \{0,1\}$. The Tseitin formula of $(G, \ell)$ is the CNF formula that has one variable $x_e$ for each $e \in E$ and, for each vertex $v$ and each $z \in \{0,1\}^E$ with $\bigoplus_{e \ni v} z_e \ne \ell(v)$, the clause that is falsified exactly by the $x$ with $x_e = z_e$ for all edges $e$ at $v$.

**Theorem.** For every integer $n \ge 8$ there is a labelling $\ell$ of the vertices of the complete graph $K_n$ with $\sum_v \ell(v)$ odd such that every [semantic cutting planes refutation](semantic-cutting-planes-refutation.md) of the Tseitin formula of $(K_n, \ell)$ of depth $d$ satisfies

$$
n \le 4d.
$$

In particular, for every $n \ge 8$ there are a graph on $n$ vertices and a labelling whose Tseitin formula has no semantic cutting planes refutation of depth less than $n/4$.

See [Semantic cutting planes depth of Tseitin formulas on expanding graphs](semantic-cutting-planes-depth-of-tseitin-formulas-on-expanding-graphs.md).

See [Stabbing planes refute Tseitin formulas in quasi-polynomial size](../../stabbing-planes-and-semi-algebraic-branching/sp-tseitin-quasipoly.md).

## Sources

- N. Fleming, M. Göös, R. Impagliazzo, T. Pitassi, R. Robere, L.-Y. Tan, A. Wigderson, "On the power and limitations of branch and cut", *CCC 2021*, LIPIcs 200, doi:10.4230/LIPIcs.CCC.2021.6, arXiv:2102.05019v2 (version read: Section 5.4, Theorem 5.13 for Tseitin formulas). The statement for complete graphs with the constant $1/4$ is derived here from Theorem 5.8 of the source.
