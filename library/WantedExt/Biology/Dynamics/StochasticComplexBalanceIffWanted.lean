/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StochasticComplexBalance
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Stochastic and deterministic complex balance

The target compares stochastic complex balance of a whole reaction system with complex balance
of its deterministic mass-action system, and describes the stationary distributions on the
irreducible components of a complex balanced mass-action system.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.StochasticComplexBalance

open MathlibExt.Biology.Dynamics.ComplexBalanced
open Domains.Biology.Biophysics.IrreducibleStateSpaces

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Deterministic complex balance implies stochastic complex balance.** Let `N` be a reaction
network with finitely many species and reactions.

1. Let the intensities `lam` be nonnegative with `lam r x > 0` exactly when `N.src r ≤ x`. If
   the stochastic system is stochastically complex balanced (`IsStochasticallyComplexBalanced`:
   some irreducible component on which every reaction is active carries a complex balanced
   stationary distribution), then `N` is weakly reversible.
2. Under mass action with positive rate constants `κ` (intensities `N.propensity κ`,
   `κ r ∏_s x_s! / (x_s - src_s)!`, zero unless `N.src r ≤ x`), if the deterministic
   mass-action system is complex balanced, that is, some `c : S → ℝ` with all entries positive
   satisfies `N.IsComplexBalanced κ c`, then the stochastic system is stochastically complex
   balanced.
3. In that case every irreducible component `Γ` (`IsIrreducibleStateSpace N (N.propensity κ)
   Set.univ Γ`) carries a unique stationary distribution: there is a `π` with
   `IsStationaryDistributionOn N (N.propensity κ) Γ π` (a nonnegative solution of the global
   master equation summing to `1` and vanishing off `Γ`) equal to every other such
   distribution. This `π` is complex balanced on `Γ` (`IsComplexBalancedStationaryOn`), and for
   every `c` with all entries positive and `N.IsComplexBalanced κ c` there is `M > 0` with
   `π x = M * ∏_s c_s ^ x_s / x_s!` for all `x ∈ Γ` (the product-Poisson form; since `π` sums to
   `1` and vanishes off `Γ`, `M` is the normalizing constant).

The converse of the implication in part 2 fails in general: the stochastic system can be
stochastically complex balanced while the deterministic mass-action system is not complex
balanced.

On main, `StochasticCRNErgodicity.isStationaryMasterSolution_poissonWeight` gives, for mass
action and a complex balanced `c`, the product-Poisson weights as a solution of the stationary
master equation on all of `ℕ^S`, and
`StochasticCRNConditioned.isStationaryMasterSolution_conditionedLaw` and
`conditionedLaw_compatClass_eq` restrict that law to reaction-closed sets, among them the
stoichiometric compatibility classes, where it does not depend on the choice of `c`;
`productWeight_stationary_of_isComplexBalanced` gives proportional weights,
`∏_s c_s ^ x_s / x_s!`, when every species' source coefficients have greatest common divisor at
most one. Complex balance on an irreducible
component, uniqueness there and part 1 are not on main. Uniqueness uses that
complex balanced mass-action systems are non-explosive, so that an irreducible component
carrying a stationary distribution is positive recurrent.

Source: D. Cappelletti and C. Wiuf, "Product-form Poisson-like distributions and complex
balanced reaction systems", SIAM J. Appl. Math. 76 (2016) 411–432, arXiv:1507.02195,
Corollary 4.4. -/
theorem_wanted stochastic_iff_deterministic_complexBalance (N : ReactionNetwork S ρ) :
    (∀ lam : ρ → (S → ℕ) → ℝ, (∀ r x, 0 ≤ lam r x) → IsMassActionType N lam Set.univ →
      IsStochasticallyComplexBalanced N lam → N.IsWeaklyReversible) ∧
    ∀ κ : ρ → ℝ, (∀ r, 0 < κ r) →
      ((∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.IsComplexBalanced κ c) →
          IsStochasticallyComplexBalanced N (N.propensity κ)) ∧
        ((∃ c : S → ℝ, (∀ s, 0 < c s) ∧ N.IsComplexBalanced κ c) →
          ∀ Γ : Set (S → ℕ), IsIrreducibleStateSpace N (N.propensity κ) Set.univ Γ →
            ∃ π, IsStationaryDistributionOn N (N.propensity κ) Γ π ∧
              (∀ π', IsStationaryDistributionOn N (N.propensity κ) Γ π' → π' = π) ∧
              IsComplexBalancedStationaryOn N (N.propensity κ) Γ π ∧
              ∀ c : S → ℝ, (∀ s, 0 < c s) → N.IsComplexBalanced κ c →
                ∃ M : ℝ, 0 < M ∧ ∀ x ∈ Γ,
                  π x = M * ∏ s, c s ^ x s / ((x s).factorial : ℝ))

end Domains.Biology.Dynamics.StochasticComplexBalance
