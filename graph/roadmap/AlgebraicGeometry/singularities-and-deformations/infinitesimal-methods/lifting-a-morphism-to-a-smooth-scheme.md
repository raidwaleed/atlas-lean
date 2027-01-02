# Lifting a morphism to a smooth scheme over a square-zero thickening

Let $S$ be a scheme, let $X'$ be a scheme over $S$ and let $i \colon X \to X'$ be a [closed immersion](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md) whose ideal sheaf $I \subseteq \mathcal O_{X'}$ satisfies $I^2 = 0$. So $X$ and $X'$ have the same underlying topological space, and $I$ is a quasi-coherent $\mathcal O_X$-module. Let $Y \to S$ be a [smooth](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md) morphism and $f \colon X \to Y$ a morphism over $S$.

For an open subset $U$ of $X$ let $U'$ be the open subscheme of $X'$ with the same points, and let $\mathcal P(U)$ be the set of the morphisms $f' \colon U' \to Y$ over $S$ with $f' \circ i|_U = f|_U$. With restriction of morphisms, $\mathcal P$ is a sheaf of sets on $X$. Put

$$
\mathcal T = \mathcal Hom_{\mathcal O_X}\bigl( f^* \Omega_{Y/S}, I \bigr).
$$

A section $D$ of $\mathcal T$ over $U$ is the same as an $\mathcal O_S$-linear derivation $\mathcal O_Y \to f_*(I|_U)$, and it acts on $f' \in \mathcal P(U)$ by addition to the homomorphism $\mathcal O_Y \to f_* \mathcal O_{U'}$ of $f'$.

Then this action makes $\mathcal P$ a torsor under $\mathcal T$: over every open $U$ with $\mathcal P(U) \ne \emptyset$ the group $\mathcal T(U)$ acts simply transitively on $\mathcal P(U)$, and every point of $X$ has an open neighbourhood $U$ with $\mathcal P(U) \ne \emptyset$.

In particular the class of $\mathcal P$ in $H^1(X, \mathcal T)$ is zero if and only if there is a morphism $f' \colon X' \to Y$ over $S$ with $f' \circ i = f$, and then $H^0(X, \mathcal T)$ acts simply transitively on the set of these morphisms.

## Expansion

All sections of $\mathcal P$ over $U$ have the same underlying continuous map as $f|_U$. The difference of the ring homomorphisms of two of them has values in $I$, and since $I^2 = 0$ it is a derivation over $\mathcal O_S$. Conversely the sum of such a ring homomorphism and a derivation with values in $I$ is again a ring homomorphism, and it gives a section of $\mathcal P$. Local sections exist: if $U'$ is affine and $f$ maps $U$ into an affine open subset of $Y$ that lies over an affine open subset of $S$, then the lifting property of smooth ring maps gives a lift. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the fourth part of the fourth chapter of Grothendieck's treatise for the torsor of the extensions of a morphism to a smooth scheme, compare the statement with it and give the place.

## Depends on

- [Closed immersion of schemes](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Sheaf of relative Kähler differential forms and its universal derivation](../../schemes-and-morphisms/sheaves-of-modules-on-schemes/differential-forms-on-schemes/d0.md)
- [Sheaf Torsor](../../../CategoryTheory/sites-and-sheaves/sheaf-cohomology-hypercovers-and-torsors/torsors-under-a-sheaf-of-modules/sheaf-torsor.md)

## Proof depends on

- [Smooth algebra](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/smooth-algebra.md), for the local lifts
- [Adding an ideal-valued derivation to an algebra map](../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/adding-a-derivation.md)

## Sources

- A. Grothendieck, [*Éléments de géométrie algébrique IV, quatrième partie*](https://www.numdam.org/item/PMIHES_1967__32__5_0.pdf), Publications Mathématiques de l’IHÉS 32 (1967) (not read; unverified).
- R. Hartshorne, *Deformation Theory*, Graduate Texts in Mathematics 257, Springer, 2010 (not read; unverified).
