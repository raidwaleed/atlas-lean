# Left exact sheafification for concrete coefficients

Let $(C,J)$ be a site and $D$ a concrete category, such as the category of left $R$-modules
for a ring $R$. Write $U$ for the forgetful functor to sets. Measure smallness in the
universe of the underlying sets and hom-sets of $D$.

For an object $X$ of $C$, order its covering sieves by reverse inclusion. For a covering
sieve $S$ on $X$ and a presheaf $P$ with values in $D$, the matching diagram has a vertex
$P(Y)$ for each arrow $Y \to X$ in $S$. For every pair of such arrows and every pair of
maps from a common source $Z$ to their domains with equal composites to $X$, it also has a
vertex $P(Z)$ and the two restriction maps to it.

Suppose that:

- $D$ has finite limits and all these matching diagrams have limits in $D$.
- For every $X$, the poset of covering sieves on $X$ is small and $D$ has colimits indexed
  by this poset.
- $U$ reflects isomorphisms and preserves small limits, limits of every matching diagram
  shape and colimits indexed by each of these posets.

Then the inclusion of $D$-valued $J$-sheaves into presheaves has a left adjoint $a_J$,
called sheafification. For every finite diagram of presheaves $(P_i)$, the canonical map

$$
a_J\bigl(\varprojlim_i P_i\bigr) \longrightarrow \varprojlim_i a_J(P_i)
$$

is an isomorphism of sheaves, including for the empty diagram.

## Sources

- Mathlib, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  `Mathlib/CategoryTheory/Sites/LeftExact.lean:247–254,311–314`,
  `CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover`;
  `Mathlib/CategoryTheory/Sites/Sheafification.lean:46–48,73–77` for `HasSheafify` and
  `presheafToSheaf`.
