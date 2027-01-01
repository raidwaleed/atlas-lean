# Coefficientwise convergence of multivariable power series

Let $R$ be a semiring carrying a topology, and form the formal power series in any set of variables over $R$, with the product topology on their coefficients. A family of series converges to a given series along a filter if and only if, for every finitely supported monomial exponent, its coefficient converges along that filter to the corresponding coefficient of the given series.

## Idea

A basic neighbourhood can test only finitely many coefficients. Once each of these tests holds eventually, their intersection still holds eventually; there is no uniform test over all monomials.

## Statements

- [Convergence of formal series coefficient by coefficient (`MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto`)](convergence-of-formal-series-coefficient-by-coef.md)

## In Mathlib

- [A basis of ideal conditions on coefficients when the coefficient ring is linearly topologized on both sides](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/MvPowerSeries/LinearTopology.lean#L120 "MvPowerSeries.LinearTopology.hasBasis_nhds_zero")
- [The coefficientwise convergence criterion in one variable](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Mathlib/RingTheory/PowerSeries/PiTopology.lean#L100 "PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto")
