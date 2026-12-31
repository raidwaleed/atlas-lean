# Uniqueness from the mod-2 square axioms

Steenrod and Epstein (Chapter I, §§1–2) and Hatcher (§4.L, pp. 489–495)
state that if $S$ and $T$ are two families satisfying the [square axioms](mod-two-square-family.md)
on singular cohomology with $\mathbb F_2$ coefficients, then for every CW
pair $(X,A)$, all integers $n,i\ge 0$ and every $x\in H^n(X,A;\mathbb F_2)$,

$$
S^i(x)=T^i(x)\quad\text{in } H^{n+i}(X,A;\mathbb F_2).
$$

Their uniqueness statement does not assume agreement with the Bockstein in degree shift one.

## Depends on

- [Axioms for a family of mod-2 squares](mod-two-square-family.md)
- [CW pairs](../../homotopy-theory/cw-subcomplex.md)
- [Relative singular cohomology](../../homology-cohomology/relative-cohomology.md)

## Proof depends on

- [Quotients by nonempty CW subcomplexes](../../homotopy-theory/cw-quotient-by-subcomplex.md)
- [CW pairs with nonempty subcomplex are good pairs](../../homology-cohomology/singular-homology/cw-pair-good-pair.md)
- [Integral relative homology of a good pair and its quotient](../../homology-cohomology/singular-homology/good-pair-quotient-homology.md)
- [Cohomology pullback along integral homology equivalences of pairs](../../../not-yet-classified/excision/is-iso-relative-cohomology-pullback-of-i.md)
- [Excision in relative cohomology](../../../not-yet-classified/excision/is-iso-relative-singular-cohomology-exci-2.md): deletion of a disjoint basepoint.
- [The cohomology long exact sequence of a pair](../../homology-cohomology/cohomology-long-exact-sequence-pair.md)
- [Contractibility of the cone](../../homotopy-theory/contractibility-and-local-contractibility/cone-contractible.md)
- [Homotopy invariance of cohomology](../../spectral-sequences/cohomology-homotopy-invariance.md)
- [Unreduced suspension](../../homotopy-theory/cones-and-suspensions/let-x-be-a-topological-space.md)
- [Collapsing a contractible subcomplex](../../homotopy-theory/cw-collapse-contractible-subcomplex-homotopy-equivalence.md): the arc over the basepoint.
- [Reduced suspension of a based CW complex](../../../not-yet-classified/based-cwcomplex/suspension.md)
- [Cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operation.md): stable operations on reduced cohomology.
- [Classification of unstable cohomology operations](../unstable-to-stable-and-serre-finiteness/cohomology-operations-classification.md): evaluation on the fundamental class in positive input degree.
- [Products of CW complexes](../../../topological-spaces/subspace-quotient-and-dependent-product-topologi/products-of-cw-complexes.md)
- [The cup product](../../homology-cohomology/cup-product.md)
- [The cohomology Künneth isomorphism](../../homology-cohomology/part-01/relative-cohomology-kunneth-cw-pairs.md): empty subcomplexes and a second factor with finite-dimensional mod-2 cohomology in each degree.

## Expansion

Use $\mathbb F_2$ coefficients and write $\widetilde H^n(Y)=H^n(Y,\{y_0\})$
for a CW complex $Y$ based at a vertex $y_0$.

- **Quotient comparison.** For every CW pair $(X,A)$ and $n\ge 0$, the
  isomorphism $q^*:\widetilde H^n(X/A)\to H^n(X,A)$. For nonempty $A$,
  $q$ collapses $A$ to the basepoint. For $A=\varnothing$, set
  $X/\varnothing=X_+=X\sqcup\{*\}$ and take $q:X\to X_+$ to be the
  inclusion, even when $X$ is empty.
- **Suspension compatibility.** Let $U$ be a natural family of homomorphisms
  of fixed degree $i\ge 0$ on CW pairs. If $U$ commutes with the connecting
  maps of pairs, then $U\sigma_Y=\sigma_Y U$ on $\widetilde H^n(Y)$ for $n\ge 0$.
  Use the suspension isomorphism
  $\sigma_Y:\widetilde H^n(Y)\to\widetilde H^{n+1}(\Sigma Y)$
  specified by $\rho^*\sigma_Y=\delta j^*$,
  where $j:(Y,\varnothing)\to(Y,\{y_0\})$ is the identity on $Y$,
  $\delta$ is the connecting map of $(CY,Y)$ and
  $\rho:(CY,Y)\to(\Sigma Y,\{*\})$ collapses the base of the cone and the
  arc over $y_0$ to one point.
- **Projective products.** For $m\ge 1$, the graded ring isomorphism
  $H^*(P_m)\cong\mathbb F_2[t_1,\ldots,t_m]$ for $P_m=(\mathbb{RP}^\infty)^m$,
  with $t_j$ the pullback of the nonzero degree-one class along projection
  onto factor $j$.
- **Detection.** Two stable mod-2 operations of the same degree $i\ge 0$
  that agree on $\widetilde H^n(P_m)$ for all $n\ge 0$ and $m\ge 1$ agree
  on every based CW complex. Give $P_m$ the product basepoint.

Check the cited uniqueness statements for the precise hypotheses on pairs
and on the operation of degree one.

## Sources

- [N. E. Steenrod and D. B. A. Epstein, *Cohomology Operations* (Chapter I, Sections 1–2, and Chapter VII)][steenrodEpstein1962] (not read; unverified).
- [A. Hatcher, *Algebraic Topology* (Section 4.L, pp. 489–495)][hatcher2022online] (not read; unverified).
