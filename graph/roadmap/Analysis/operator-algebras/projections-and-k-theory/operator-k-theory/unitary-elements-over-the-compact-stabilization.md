# Operator K1 from unitary elements over the compact stabilization

Let $C$ be a unital complex C-star algebra, and let $S = C \otimes_{\min} \mathcal K(\ell^2(\mathbb N))$ be its
[compact stabilization](cstar-tensor-products.md). For $n \ge 1$ the algebra $M_n(C)$ is identified with the corner of
$S$ made of the matrices $\operatorname{diag}(x, 0)$ with $x \in M_n(C)$. Let $S^+ = \mathbb C \oplus S$ be the
[forced unitization](unitization-coefficient-inclusion.md) with its [C-star norm](unitization-coefficient-norm.md), and
$\epsilon \colon S^+ \to \mathbb C$ the
[scalar projection](../../commutative-algebras-and-constructions/unitization/fst-star-alg-hom.md).

Let $U_1(S)$ be the group of the unitary elements $w \in S^+$ with $\epsilon(w) = 1$, and $U_1(S)_0$ the normal subgroup
of those that are joined to $1$ by a norm-continuous path in $U_1(S)$. For a unitary matrix $u \in M_n(C)$ put

$$
\theta(u) = 1 + (u - 1_n) \in U_1(S), \qquad u - 1_n \in M_n(C) \subseteq S.
$$

This element does not change if $u$ is replaced by $\operatorname{diag}(u, 1)$.

There is a unique isomorphism of groups

$$
K_1^{\mathrm{un}}(C) \longrightarrow U_1(S) / U_1(S)_0
$$

that sends, for every $n \ge 1$ and every unitary matrix $u \in M_n(C)$, the class of $u$ to the class of $\theta(u)$. Here
$K_1^{\mathrm{un}}(C)$ is the group of [stable path classes of invertible matrices](stable-invertible-homotopy-k1.md) over
$C$.

## Expansion

A good expansion credits a published proof that $\theta$ gives this isomorphism, or links a declaration that proves it.

## Depends on

- [Stable invertible homotopy and operator K1](stable-invertible-homotopy-k1.md)
- [Unitary To GL](../../matrices-over-c-star-algebras/unitary-to-gl/unitary-to-gl.md)
- [Spatial and maximal C-star tensor products](cstar-tensor-products.md)
- [Coefficient inclusion into a unitization](unitization-coefficient-inclusion.md)
- [The unitization preserves the coefficient norm](unitization-coefficient-norm.md)
- [Scalar projection from a C*-unitization](../../commutative-algebras-and-constructions/unitization/fst-star-alg-hom.md)

## Proof depends on

- [Invertible matrices over a C-star algebra deform to unitary matrices](unitary-picture-of-stable-invertible-matrices.md)
- [Invertibility is open in a normed ring](../../../normed-groups-and-fields/openness-of-the-unit-group/invertibility-is-open-in-a-normed-ring.md)

## Sources

- B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press, 1998. The paragraph after
  Definition 8.1.1 (p. 59) states that the two groups are isomorphic, without a proof and without naming a map. For
  $U_1(S)$ and $U_1(S)_0$ see 3.4.2 (pp. 18–19), and for $S$ see 5.1.1 (p. 27).
- That $\theta$ gives an isomorphism, and that no other one has these values, is derived here.
