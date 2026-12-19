# The lattice-point ideal of a dilated Newton polyhedron

Let $K$ be a field, $d\ge 1$ an integer and $I$ a monomial ideal of $R=K[x_1,\ldots,x_d]$. Write $x^a=\prod_{i=1}^d x_i^{a_i}$ for $a\in\mathbb Z_{\ge 0}^d$. The exponent set and the Newton polyhedron use all monomials of $I$:

$$
L(I)=\{a\in\mathbb Z_{\ge 0}^d:x^a\in I\},\qquad
\operatorname{NP}(I)=\operatorname{conv}_{\mathbb R} L(I)\subseteq\mathbb R^d.
$$

For a real number $r\ge 0$, set $r\operatorname{NP}(I)=\{ru:u\in\operatorname{NP}(I)\}$. The lattice-point ideal at scale $r$ is

$$
J_r=\big(x^a:a\in r\operatorname{NP}(I)\cap\mathbb Z_{\ge0}^d\big)\subseteq R.
$$

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Monomial ideals in a polynomial ring](../../../ideals-and-constructions/gr-bner-bases/monomial-ideals/monomial-ideal.md)
- [Exponent vectors as integer vectors](../../../syzygies-and-resolutions/multigraded-betti-numbers-and-poincar-series/multigraded-polynomial-modules/nat-degree-to-int.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)
- [Convex hull as the smallest convex superset](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-sets-and-convex-hulls/convex-hull-as-the-smallest-convex-superset.md): the real convex hull of a subset of $\mathbb R^d$.

## Proof depends on

None; this is a definition.

## Sources

- Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu and Tingting Tang, [*Computing rational powers of monomial ideals*](https://arxiv.org/pdf/2101.10462v2), arXiv:2101.10462v2 (2022), Definition 2.1, p. 2, and Definition 3.1, p. 4. The [v2 listing](https://arxiv.org/abs/2101.10462v2) of 29 August 2022 records acceptance for the *Journal of Symbolic Computation* (read 19 December 2026).
- Pratik Dongre, Benjamin Drabkin, Josiah Lim, Ethan Partida, Ethan Roy, Dylan Ruff, Alexandra Seceleanu and Tingting Tang, [*Computing rational powers of monomial ideals*](https://doi.org/10.1016/j.jsc.2022.08.018), *Journal of Symbolic Computation* **116** (2023), 39–57 (not read; unverified).
