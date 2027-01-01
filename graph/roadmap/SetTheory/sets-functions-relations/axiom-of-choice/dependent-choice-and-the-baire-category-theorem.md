# Dependent choice and the Baire category theorem for complete metric spaces in ZF

Work in Zermelo–Fraenkel set theory without the axiom of choice ([ZF](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)). ZF proves that the following two statements are equivalent.

1. *Dependent choice*: if $X$ is a nonempty set and $R \subseteq X \times X$ is a relation such that for every $x \in X$ there is a $y \in X$ with $(x, y) \in R$, then there is a sequence $(x_n)_{n \in \mathbb{N}}$ in $X$ with $(x_n, x_{n + 1}) \in R$ for all $n \in \mathbb{N}$.
2. *Baire category theorem*: if $(X, d)$ is a metric space in which every Cauchy sequence converges, and $(U_n)_{n \in \mathbb{N}}$ is a sequence of open dense subsets of $X$, then $\bigcap_{n \in \mathbb{N}} U_n$ is dense in $X$.

## Expansion

Suppose that dependent choice holds, let $X$ and $(U_n)$ be as in statement 2, and let $V \subseteq X$ be open and nonempty. Consider the triples $(n, x, r)$ with $n \in \mathbb{N}$, $x \in X$ and $0 < r \le 2^{-n}$ for which the closed ball of radius $r$ about $x$ lies in $V$ and in $U_m$ for all $m < n$. There are such triples with $n = 0$. Relate $(n, x, r)$ to $(n + 1, x', r')$ if the closed ball of radius $r'$ about $x'$ lies in the open ball of radius $r$ about $x$. Since $U_n$ is open and dense, every triple is related to another one. Dependent choice gives a sequence of triples; their centres form a Cauchy sequence, and its limit lies in $V$ and in all $U_n$.

Suppose that the Baire category theorem holds, and let $X$ and $R$ be as in statement 1. The set $X^{\mathbb{N}}$ of all sequences in $X$ is a nonempty complete metric space, since the constant sequences belong to it and a Cauchy sequence becomes constant at each index, with the distance $2^{-k}$ between two different sequences, where $k$ is the first index at which they differ. For $n \in \mathbb{N}$ let $U_n$ be the set of the $f \in X^{\mathbb{N}}$ for which there is an $m \in \mathbb{N}$ with $(f(n), f(m)) \in R$. This set is open. It is also dense: to meet $U_n$ with given first values, extend them with a fixed $a \in X$ up to the index $n$ if needed, append one $y$ with $(f(n), y) \in R$, and continue with $a$. So some $f$ lies in all $U_n$. Let $m(n)$ be the least $m$ with $(f(n), f(m)) \in R$. With $n_0 = 0$ and $n_{k + 1} = m(n_k)$, the sequence of the $x_k = f(n_k)$ is as required. No form of choice is used in this direction, since $m(n)$ is a least number; the first direction uses dependent choice once. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Blair's article for the implication from the Baire category theorem to dependent choice, compare statement 2 with the form used there and give the place.

## Depends on

- [Zermelo–Fraenkel set theory ZF as a first-order theory](../../axiomatic-set-theory/zermelo-fraenkel-axioms/zf-axioms.md)
- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md), for metric spaces
- [Pairwise distances on sufficiently late tails](../../../Topology/metric-spaces/the-metric-cauchy-criterion/pairwise-distances-on-sufficiently-late-tails.md), for Cauchy sequences
- [Dense subset of a topological space](../../../Topology/topological-spaces/open-and-closed-sets/dense-subset.md)

## Proof depends on

- [Open ball in a pseudometric space](../../../Topology/metric-spaces/metric-open-ball.md)

## Related topics

- [Baire category theorem for completely pseudometrizable spaces](../../../Topology/general-topology/baire-category-theorem.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)

## Sources

- C. E. Blair, "The Baire category theorem implies the principle of dependent choices", *Bulletin de l'Académie Polonaise des Sciences, Série des Sciences Mathématiques, Astronomiques et Physiques* 25 (1977), 933–934 (not read; unverified).
- T. J. Jech, *The Axiom of Choice*, Studies in Logic and the Foundations of Mathematics 75, North-Holland, 1973 (not read; unverified).
