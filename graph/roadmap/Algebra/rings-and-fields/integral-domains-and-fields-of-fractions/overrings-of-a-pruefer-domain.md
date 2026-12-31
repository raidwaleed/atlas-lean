# Every overring of a Prüfer domain is an intersection of localizations at prime ideals

Let $R$ be a Prüfer domain, that is, an integral domain in which every nonzero finitely generated ideal is invertible as a fractional ideal. Let $K$ be its field of fractions, and let $T$ be a ring with $R \subseteq T \subseteq K$. For a prime ideal $\mathfrak p$ of $R$ let $R_{\mathfrak p} = \{a/s : a \in R, \ s \in R \setminus \mathfrak p\} \subseteq K$, and for a prime ideal $\mathfrak n$ of $T$ let $T_{\mathfrak n} \subseteq K$ be defined in the same way.

Then $T_{\mathfrak n} = R_{\mathfrak n \cap R}$ for every maximal ideal $\mathfrak n$ of $T$, and

$$T = \bigcap_{\mathfrak n} R_{\mathfrak n \cap R},$$

where $\mathfrak n$ runs over the maximal ideals of $T$.

## Expansion

Let $\mathfrak p = \mathfrak n \cap R$, which is a prime ideal of $R$. The inclusion $R_{\mathfrak p} \subseteq T_{\mathfrak n}$ is clear. In the local ring $R_{\mathfrak p}$ every nonzero finitely generated ideal is invertible, hence principal, and it follows that $R_{\mathfrak p}$ is a valuation subring of $K$. If some $x \in T_{\mathfrak n}$ were not in $R_{\mathfrak p}$, then $x^{-1}$ would be in $\mathfrak p R_{\mathfrak p} \subseteq \mathfrak n T_{\mathfrak n}$, which is impossible for the inverse of an element of $T_{\mathfrak n}$. Finally, the domain $T$ is the intersection in $K$ of its localizations at its maximal ideals. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Gilmer's book for the overrings of a Prüfer domain as intersections of localizations, compare the statement with it and give the place.

## Depends on

- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../domain.md)
- [Fraction classes of an integral domain form a field](fraction-classes-form-a-field.md)
- [Overring of an integral domain](../../../RingTheory/commutative-rings/jacobson-rings/goldman-domains-and-the-pseudo-radical/overring.md)
- [Prüfer domains are exactly the Gaussian domains](../../../RingTheory/factorization-domains/dedekind-mertens-and-gaussian-polynomials/prufer.md), for the definition of a Prüfer domain
- [Prime ideal of a commutative ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)
- [Maximal ideal of a commutative ring](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal.md)

## Proof depends on

- [Valuation subrings of a field](../../../RingTheory/valuation-rings/discrete-valuation-rings/valuation-subring.md)
- [The maximal ideal of a localization at a prime](../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/maximal-ideal-of-a-localization-at-a-prime.md)
- [Every maximal ideal of a commutative ring is prime](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md)
- [The preimage of a prime ideal under a ring homomorphism is prime](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/preimage-of-prime-ideal.md)
- [The image of an ideal in the fraction field is the intersection of its localizations at maximal ideals](../../../RingTheory/ideals-and-constructions/localization-of-rings-and-modules/localization-of-ideals-and-submodules/eq-i-inf-localized-at-maximal.md), for the unit ideal of $T$

## Sources

- R. Gilmer, *Multiplicative Ideal Theory*, Marcel Dekker, 1972 (not read; unverified).
- E. D. Davis, "Overrings of commutative rings. II. Integrally closed overrings", *Transactions of the American Mathematical Society* 110 (1964), 196–212 (not read; unverified).
