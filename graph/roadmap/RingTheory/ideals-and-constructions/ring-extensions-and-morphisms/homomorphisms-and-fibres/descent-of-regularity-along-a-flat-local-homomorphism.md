# Descent of regularity along a flat local homomorphism

Let $(R, \mathfrak m)$ and $(S, \mathfrak n)$ be commutative Noetherian local rings, and let $f \colon R \to S$ be a ring homomorphism with $f(1) = 1$ and $f(\mathfrak m) \subseteq \mathfrak n$ that makes $S$ a flat $R$-module. If $S$ is a regular local ring, then $R$ is a regular local ring.

## Expansion

Let $\kappa = R / \mathfrak m$ and $d = \dim S$. Choose a resolution of $\kappa$ by finitely generated free $R$-modules, and let $K$ be its $d$-th syzygy module, with $K = \kappa$ if $d = 0$. By flatness, $S \otimes_R K$ is a $d$-th syzygy module of $S \otimes_R \kappa$ over $S$. The global dimension of the regular local ring $S$ is at most $d$, so $S \otimes_R K$ is a projective $S$-module, and hence flat over $S$. Since $S$ is faithfully flat over $R$, it follows that $K$ is flat over $R$. As $K$ is also finitely presented, it is projective. So $\kappa$ has finite projective dimension over $R$, and $R$ is regular by Serre's homological characterization. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Matsumura's book for the descent of regularity along a flat local homomorphism, compare the statement with it and give the place.

## Depends on

- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Flatness of a ring homomorphism](../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flat-ring-homomorphism.md)
- [Regular local ring](../../../local-rings/regular-local-rings/regular-local-ring.md)

## Proof depends on

- [Residue field of a local ring](../../../local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)
- [Projective dimension of an object](../../../syzygies-and-resolutions/projective-and-global-dimension/projective-dimension.md)
- [Global dimension of a regular local ring](../../../local-rings/regular-local-rings/global-dimension-le-ring-krull-dim.md)
- [A flat local homomorphism of local rings is faithfully flat](../../../modules/nakayama-and-finite-modules/faithful-flatness-along-a-local-homomorphism/flat-local-ring-map.md)
- [Finitely generated modules over a Noetherian ring are Noetherian](../../../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)
- [A finitely presented flat module is projective](../../../modules/finitely-presented-flat-modules-are-projective.md)
- [Serre's homological characterization of regular local rings](../../../syzygies-and-resolutions/projective-and-global-dimension/serre-regularity-criterion.md)

## Sources

- H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge University Press, 1986 (not read; unverified).
- W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, Cambridge Studies in Advanced Mathematics 39, Cambridge University Press, 1993 (not read; unverified).
