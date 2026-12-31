# Long exact sequence of sheaf cohomology with supports in a closed subset

Let $X$ be a topological space, $Z \subseteq X$ a closed subset and $U = X \setminus Z$. For a sheaf $F$ of abelian groups on $X$ let

$$\Gamma_Z(X, F) = \{ s \in F(X) : s|_U = 0 \}$$

be the group of sections with support in $Z$. The functor $\Gamma_Z(X, -)$ from sheaves of abelian groups on $X$ to abelian groups is left exact. For $n \ge 0$ let $H^n_Z(X, -)$ be its $n$-th [right derived functor](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md); the group $H^n_Z(X, F)$ is the $n$-th *cohomology group of $F$ with supports in $Z$*, and $H^0_Z(X, F) = \Gamma_Z(X, F)$.

Then, for every sheaf $F$ of abelian groups on $X$, there is a long exact sequence

$$0 \to H^0_Z(X, F) \to H^0(X, F) \to H^0(U, F|_U) \to H^1_Z(X, F) \to H^1(X, F) \to H^1(U, F|_U) \to H^2_Z(X, F) \to \cdots,$$

which is natural in $F$, and in which the maps $H^n(X, F) \to H^n(U, F|_U)$ are the restriction maps.

## Expansion

Take an injective resolution of $F$. Its terms are flasque sheaves, so their sections over $U$ extend to $X$; hence the sections with support in $Z$, the sections over $X$ and the sections over $U$ form a short exact sequence of complexes. The restrictions of the terms to $U$ are flasque too, so the third complex computes the cohomology of $F|_U$. The long exact sequence of cohomology of these complexes is the sequence of the statement. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Hartshorne's lecture notes for the exact sequence of cohomology with supports in a closed subset, compare the statement with it and give the place.

## Depends on

- [Cohomology of an abelian sheaf](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/cohomology-of-an-abelian-sheaf/statement.md)
- [The restriction functor to an open subspace](../restriction-of-sheaves-to-open-subspaces/the-restriction-functor-to-an-open-subspace.md)
- [Right derived functors from injective resolutions](../../../CategoryTheory/homological-algebra/resolutions-and-derived-functors/right-derived-functors/right-derived-functors-from-injective-resolution/statement.md)

## Proof depends on

- [An injective sheaf is flasque](../flasque-sheaves/injective-is-flasque.md)
- [Flasque sheaves are acyclic](../flasque-sheaves/subsingleton-sheaf-h-succ-of-is-flasque.md)
- [Global sections of an acyclic sheaf resolution](../direct-and-inverse-images-of-sheaves/sections-of-an-acyclic-sheaf-resolution.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Sources

- R. Hartshorne, *Local Cohomology*, Lecture Notes in Mathematics 41, Springer, 1967 (not read; unverified).
