# Cancellation criterion

The map `of:M→+Groth(M)` is injective if and only if `M` satisfies
additive cancellation.

## Remarks

More generally, this holds for every localization map at the full monoid (Mathlib's
`AddSubmonoid.LocalizationMap.top_injective_iff`).
Let $M$ and $N$ be commutative additive monoids, and let $f \colon M \to_+ N$ be a localization
map of $M$ at the full additive submonoid $M$ (the universal homomorphism inverting all elements of
$M$, such as the canonical map into the Grothendieck additive group of $M$). Then $f$ is injective
if and only if $M$ satisfies additive cancellation.
