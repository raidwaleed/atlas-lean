# The prime spectrum of a commutative semiring is quasi-compact

Let $R$ be a commutative semiring and let $\operatorname{Spec}(R)$ be its prime spectrum, the set of prime ideals of $R$ with the Zariski topology. Then $\operatorname{Spec}(R)$ is quasi-compact: every open cover of it has a finite subcover.

Nothing is claimed about separation. The space need not be Hausdorff, and quasi-compactness here is compactness in the sense that does not include it.

Every commutative ring is a commutative semiring, so the statement covers the prime spectrum of a commutative ring. The zero semiring is included: its prime spectrum is empty, and the empty space is quasi-compact.

## Remarks

- Mathlib states this as an instance of its `CompactSpace`, which is quasi-compactness alone: [PrimeSpectrum.compactSpace](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Spectrum/Prime/Topology.lean#L289 "PrimeSpectrum.compactSpace").

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Mathlib/RingTheory/Spectrum/Prime/Topology.lean`, `PrimeSpectrum.compactSpace`, stated for a commutative semiring.
