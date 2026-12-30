# The normalization under (R₁) is an intersection of discrete valuation rings

Let $A$ be a universally catenary integral domain: $A$ is Noetherian, and in every finitely generated $A$-algebra saturated chains of primes between the same two primes have the same length. Let $K$ be its fraction field. Suppose that $A$ satisfies $(R_1)$: the localization $A_{\mathfrak p}$ is a valuation domain for every prime $\mathfrak p$ of height one. Then the integral closure $\overline A$ of $A$ in $K$ is

$$
\overline A=\bigcap_{\operatorname{ht}\mathfrak p=1}A_{\mathfrak p},
$$

the intersection over the primes of $A$ of height one, which is $K$ if there are none. Each of these localizations is a Noetherian valuation domain of dimension one, so it is a discrete valuation ring. No property of the ring $\overline A$ is used or claimed beyond this; it need not be a finite $A$-module.

## Depends on

- [Height of a prime ideal](../../../local-rings/krull-dimension/height-of-prime-ideal.md)
- [Normal domain](../normal-domain.md)
- [Noetherian ring](../../../noetherian-and-artinian-rings/noetherian-ring.md)
- [Valuation subrings of a field](../../../valuation-rings/discrete-valuation-rings/valuation-subring.md), for valuation domains
- [Discrete valuation rings](../../../valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)

## Proof depends on

- [Localization at a prime ideal](../../../ideals-and-constructions/localization-of-rings-and-modules/localization-at-a-prime-ideal/localization-at-a-prime-ideal.md): the elements of $A_{\mathfrak p}$ are the fractions $a/s$ with $a\in A$ and $s\in A\setminus\mathfrak p$; as $A$ is a domain, $A_{\mathfrak p}$ is the subring of such fractions in $K$, and its fraction field is $K$ (Mathlib, `IsFractionRing.isFractionRing_of_isDomain_of_isLocalization`).
- The localization at a prime is a local ring (Mathlib, `IsLocalization.AtPrime.isLocalRing`).
- [Valuation rings are integrally closed](../../../valuation-rings/discrete-valuation-rings/valuation-ring-integrally-closed.md): valuation rings are integrally closed, applied to $A_{\mathfrak p}$ with its valuation on $K$ (Mathlib, `ValuationRing.integers`).
- An element integral over $A$ is integral over any $A$-algebra between $A$ and $K$ (Mathlib, `IsIntegral.tower_top`).
- [A simple subalgebra as an evaluation image](../../../algebras-and-differentials/generators-and-presentations-of-algebras/a-simple-subalgebra-as-a-polynomial-evaluation-i/a-simple-subalgebra-as-an-evaluation-image.md): $A[y]$ is the image of polynomial evaluation at $y$, so its elements are $\sum_i a_iy^i$ with $a_i\in A$.
- A principal ideal is the whole ring exactly when its generator is a unit (Mathlib, `Ideal.span_singleton_eq_top`).
- Zero is integral (Mathlib, `isIntegral_zero`).
- [Every proper ideal of a commutative ring lies in a maximal ideal](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/proper-ideal-in-maximal-ideal.md): a proper ideal lies in a maximal ideal.
- [Every maximal ideal of a commutative ring is prime](../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/maximal-ideal-is-prime.md): maximal ideals are prime.
- [A minimal prime inside a given prime](../../../commutative-rings/a-minimal-prime-inside-a-given-prime.md): a prime containing an ideal contains a minimal prime over it.
- [Height above a generator in a simple birational extension](height-above-a-generator-in-a-simple-birational-extension.md): for $y\in K$ and a prime $\mathfrak Q$ of $A[y]$ minimal over $y\ne0$, the prime $\mathfrak Q\cap A$ has height one.
- [Localizing a Noetherian commutative semiring preserves Noetherianity](../../../noetherian-and-artinian-rings/noetherian-modules-and-rings-basics/localizations.md): localizations of a Noetherian ring are Noetherian.
- [The height of a prime ideal of a commutative ring equals the Krull dimension of the localization at it](../../../local-rings/height-equals-dimension-localization.md): the Krull dimension of $A_{\mathfrak p}$ is the height of $\mathfrak p$.
- [A field has Krull dimension zero](../../../commutative-rings/jacobson-rings/goldman-domains-and-the-pseudo-radical/field-dimension-zero.md): a field has Krull dimension zero, so $A_{\mathfrak p}$, of dimension one, is not a field.
- [Equivalent conditions for a Noetherian local domain to be a DVR](../../../valuation-rings/discrete-valuation-rings/dimension-one-characterizations.md): a Noetherian local domain that is not a field and is a valuation ring is a discrete valuation ring.

## Expansion

- Formalize the statement, derived here.

## Sources

- The statement is derived here.
