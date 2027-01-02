# Admissibility of a (g, K)-module

Let $K$ be a compact connected Lie group and $\mathfrak{g}$ a finite-dimensional real Lie algebra containing
$\mathfrak{k} = \operatorname{Lie}(K)$ as a Lie subalgebra. Suppose the adjoint action of $\mathfrak{k}$ on $\mathfrak{g}$ integrates
to $K$. Let $V$ be a $(\mathfrak{g}, K)$-module for this Harish-Chandra pair, with $K$-action $\rho$.

The module $V$ is **admissible** if every irreducible finite-dimensional continuous complex representation
$\tau$ of $K$ occurs in $V$ with finite multiplicity. That is, for each such $\tau$ on a space $W$,

$$
\dim_{\mathbb{C}} \operatorname{Hom}_K(W,V) < \infty,
$$

where $\operatorname{Hom}_K(W,V)$ consists of the complex-linear maps $T \colon W \to V$ satisfying
$T\tau(k) = \rho(k)T$ for every $k \in K$.

## Expansion

The remaining prerequisite is the multiplicity of a single $K$-type in an algebraic direct sum of
finite-dimensional continuous $K$-modules.

## Depends on

- [(g, K)-modules for a Harish-Chandra pair](g-k-module-for-a-compatible-pair.md)
- [Smooth vectors and K-finite vectors of continuous representations](../../lie-and-topological-representations/smooth-and-k-finite-vectors.md), for $K$-types
- [Linear maps that commute with two actions](../../representations-of-groups/intertwining-maps-of-representations/linear-maps-that-commute-with-two-actions.md), for $\operatorname{Hom}_K(W,V)$

## Proof depends on

None.

## Sources

- P. Etingof, *Representations of Lie groups*, lecture notes, arXiv:2401.01446v3 (2026), §5.2,
  Definition 5.7(ii), p. 31.
