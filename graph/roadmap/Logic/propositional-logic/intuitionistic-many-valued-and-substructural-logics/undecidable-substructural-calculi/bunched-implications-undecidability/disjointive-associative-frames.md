# Disjointive associative frames and models

Let $S$ be a set, and let $\circ : S \times S \to \mathcal P(S)$ be a map. The composition is extended to sets by

$$
X \circ Z = \bigcup \{x \circ z : x \in X,\ z \in Z\} \qquad \text{for } X, Z \subseteq S,
$$

with $X \circ z = X \circ \{z\}$ and $x \circ Z = \{x\} \circ Z$.

A triple $\mathfrak F = (S, \circ, N)$ of a set $S$, a map $\circ : S \times S \to \mathcal P(S)$ and a map $N : \mathcal P(S) \to \mathcal P(S)$ is a *disjointive associative frame* when, for all $x, y, z \in S$ and all $X \subseteq S$,

$$
(x \circ y) \circ z = x \circ (y \circ z) \qquad \text{and} \qquad X \cap N(X) = \varnothing .
$$

A *disjointive associative model* is a pair $\mathfrak M = (\mathfrak F, V)$ of such a frame and a valuation $V : P \to \mathcal P(S)$ of a set $P$ of propositional letters.

For any map $\circ : S \times S \to \mathcal P(S)$, the membership $z \in x \circ y$ is a ternary relation $R(x, y, z)$ on $S$, and the equation $(x \circ y) \circ z = x \circ (y \circ z)$ for all $x, y, z \in S$ says that, for all $x, y, z, w \in S$, there is $u$ with $u \in x \circ y$ and $w \in u \circ z$ exactly when there is $v$ with $v \in y \circ z$ and $w \in x \circ v$. This is the [associativity condition](../../../../modal-logic/undecidable-modal-logics/is-associative.md) of frames for the binary diamond, with their relation holding of $(w, u, z)$ exactly when $w \in u \circ z$. This paragraph is not part of the formal statement.

## Remarks

The definitions are those of Definition 15 of the source (p. 46:7), which also notes that writing $z \in x \circ y$ amounts to the usual ternary relation $R(x, y, z)$ and is more convenient (p. 46:7).

See [Satisfaction and refutation in disjointive associative models](satisfaction-in-disjointive-associative-models.md).

## Sources

- N. Galatos, P. Jipsen, S. B. Knudstorp and R. Ramanayake, "The logic of bunched implications is undecidable", in *41st Annual Symposium on Logic in Computer Science (LICS 2026)*, Leibniz International Proceedings in Informatics 380, Schloss Dagstuhl, 2026, article 46, pp. 46:1–46:23, <https://doi.org/10.4230/LIPIcs.LICS.2026.46>; read in the published open-access version, whose page numbers are used: Section 3, Definition 15 (p. 46:7).
