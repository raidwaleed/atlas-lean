# Krull–Schmidt theorem over a complete Noetherian local ring

Let $R$ be a commutative [Noetherian](../../../noetherian-and-artinian-rings/noetherian-ring.md) [local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md) that is complete in the topology defined by the powers of its maximal ideal, and let $M$ be a [finitely generated](../../finitely-generated-module.md) $R$-module. A module is called [indecomposable](../../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-indecomposable.md) if it is not $0$ and not the direct sum of two nonzero submodules.

Then $M$ is a direct sum of finitely many indecomposable submodules; for $M = 0$ there are none. If

$$M_1 \oplus \dots \oplus M_s \cong N_1 \oplus \dots \oplus N_t$$

with indecomposable finitely generated $R$-modules $M_i$ and $N_j$, then $s = t$, and there is a permutation $\pi$ of $\{1, \dots, s\}$ with $M_i \cong N_{\pi(i)}$ for all $i$.

## Expansion

Since $M$ is a Noetherian module, it is a finite direct sum of indecomposable submodules. Let $N$ be indecomposable and finitely generated, and let $x$ be an endomorphism of $N$. The subring $R[x]$ of the ring of endomorphisms is commutative and finitely generated as an $R$-module. The ring $R$ is Henselian, so $R[x]$ is a finite product of local rings. It has no idempotents except $0$ and $1$, because $N$ is indecomposable, so it is local, and $x$ or $1 - x$ is invertible. So in a finite sum of endomorphisms of $N$ that is the identity, one summand is invertible. Applied to the identity of $M_1$, written as the sum of the maps through $N_1, \dots, N_t$, this gives an index $j$ for which $M_1$ is isomorphic to a direct summand of $N_j$, and so to $N_j$. Moreover, $M_1$ and the $N_i$ with $i \ne j$ together form a direct sum decomposition of the whole module, so $M_1$ and $N_j$ can be cancelled, and induction on $s$ finishes the proof. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Swan's article and in the book of Leuschke and Wiegand for the Krull–Schmidt theorem over complete local rings, compare the statement with them and give the places.

## Depends on

- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Local ring](../../../local-rings/local-rings-and-residue-fields/local-ring.md)
- [Finitely generated module](../../finitely-generated-module.md)
- [Indecomposable modules](../../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-indecomposable.md)

## Proof depends on

- [Finitely generated modules over a Noetherian ring are Noetherian](../../../noetherian-and-artinian-rings/finitely-generated-module-noetherian.md)
- [Complete local rings are Henselian](../../../valuation-rings/henselian-rings-and-hensel-s-lemma/of-is-adic-complete-maximal-ideal.md)
- [Finite algebras over Henselian local rings](../../../valuation-rings/henselian-local-ring-criteria/finite-algebras-over-henselian-local-rings.md)

## Sources

- R. G. Swan, Induced representations and projective modules, *Annals of Mathematics* (2) 71 (1960), 552–578 (not read; unverified).
- G. J. Leuschke and R. Wiegand, *Cohen–Macaulay Representations*, Mathematical Surveys and Monographs 181, American Mathematical Society, 2012 (not read; unverified).
