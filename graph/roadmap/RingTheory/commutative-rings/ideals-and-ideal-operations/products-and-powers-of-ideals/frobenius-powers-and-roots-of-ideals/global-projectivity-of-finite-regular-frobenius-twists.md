# Global projectivity of finite regular Frobenius twists

Let $R$ be a commutative ring with identity and $p$ a prime with $p\cdot1_R=0$.
Assume $R$ is regular: it is Noetherian and $R_P$ is a regular local ring
for every prime ideal $P$. Assume also that $R$ is $F$-finite, meaning that
$R$ is finitely generated over itself through $F(x)=x^p$.

For every integer $e\ge1$, put $q=p^e$ and give the additive group of $R$
the scalar action $a\cdot x=a^q x$. The resulting $R$-module $R_e$ is finitely
generated and projective, hence flat. In particular it is a direct summand
of a finite free $R$-module.

At every prime ideal $P$, the localization $(R_e)_P$ is finite free over
$R_P$. Under the [local fraction isomorphism](local-fractions-for-the-iterated-frobenius-scalar-action.md)
it is the additive group of $R_P$ with the $q$th-power scalar action.
No common rank or global basis is asserted. If $R$ is the zero ring, $R_e$
is zero and there are no primes to test.

## Depends on

- [Regularity convention for Frobenius powers of ideals](bracket-power.md)
- [Noetherian ring](../../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Regular local ring](../../../../local-rings/regular-local-rings/regular-local-ring.md)
- [An $F$-finite ring](f-finite.md)
- [Iterated Frobenius map](iterated-frobenius.md)
- [Localization of a module](../../../../../Algebra/modules/module-localization.md)
- [Finitely generated module](../../../../modules/finitely-generated-module.md)
- [Free module](../../../../../LinearAlgebra/bases-and-dimension/free-module.md)
- [Projectivity via a section of the canonical free cover](../../../../../Algebra/modules/finite-presentations-of-modules/projective-modules-and-the-canonical-free-cover.md)
- [Flatness of a ring homomorphism](../../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/flat-ring-homomorphism.md)

## Proof depends on

- [Local fractions for the iterated Frobenius scalar action](local-fractions-for-the-iterated-frobenius-scalar-action.md)
- [Finite generation in a tower of scalars](../../../../modules/finitely-generated-modules-and-submodules/finite-generation-in-a-tower-of-scalars.md)
- [Finite presentation of a module](../../../../modules/nakayama-and-finite-modules/finite-presentation.md)
- [Tensoring with a flat module preserves exactness](../../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md)
- [System of parameters](../../../../local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/system-of-parameters.md)
- [Every regular local ring is Cohen–Macaulay](../../../../local-rings/regular-local-rings/regular-local-cohen-macaulay.md)
- [Permuting a regular sequence over a local ring](../../../../local-rings/graduate-commutative-algebra/regular-sequences-and-base-change/permuting-a-regular-sequence-over-a-local-ring.md)
- [Freeness from a weakly regular sequence generating the maximal ideal](../../../../modules/free-of-regular-sequence/free-of-is-weakly-regular-of-span-eq-max.md)
- [Free modules are flat](../../../../modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/module-flat-of-free.md)
- [Flatness over a localization and over the original ring](../../../absolutely-flat-commutative-rings/flatness-after-localization.md)
- [Testing flatness at maximal ideals over the base](../../../absolutely-flat-commutative-rings/testing-over-the-base.md)
- [A finitely presented flat module is projective](../../../../modules/finitely-presented-flat-modules-are-projective.md)

## Expansion

Check the regularity of the $q$th powers of a regular system of parameters
and the action of the original parameters on the local twist. Distinguish
flatness over each localized ring from the flatness test over the base ring.

## Related topics

- [A regular $F$-finite local ring is free over its $q$th powers](local-frobenius-free.md): this uses the image subring as the scalar ring.

## Sources

- E. Kunz, *Characterization of regular local rings in characteristic p*, Amer. J. Math. 91 (1969), as cited in M. Blickle, M. Mustață and K. E. Smith, *Discreteness and rationality of F-thresholds*, arXiv:math/0607660v2, <https://arxiv.org/abs/math/0607660v2>, §2, standing notation, p. 3 (not read; unverified), for the flatness.

The finite projectivity result is derived here.
