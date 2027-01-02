/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Sustainability.OneSidedUnsustainability

@[expose] public section

namespace MathlibExt.Economics.OneSidedUnsustainability

open Set Filter MeasureTheory
open scoped Topology

/-- A feasible path for time-dependent production starts at stock `k` at time `a`,
    has continuous consumption and integrable discounted utility on `[a, ∞)`,
    has stock path derivative `I(s)` within `[a, ∞)`, which is a right derivative at `a`, and
    satisfies `(c(s), I(s)) ∈ S(K(s), s)` for every `s ≥ a`. This is `Feasible` with `S(K(s), s)` in
    place of a time-independent production set `S(K(s))`.

    Source: [J. C. V. Pezzey, *One-sided sustainability tests with amenities, and changes in
    technology, trade and population* (§3, p. 620)][pezzey2004one-sided]. -/
def TimeDependentFeasible {m n : ℕ}
    (S : (Fin n → ℝ) → ℝ → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ a : ℝ) (k : Fin n → ℝ)
    (x : EconomicPath m n) : Prop :=
  x.stocks a = k ∧ ContinuousOn x.consumption (Ici a) ∧
    IntegrableOn (fun s => U (x.consumption s) * Real.exp (-ρ * (s - a))) (Ici a) ∧
    ∀ s ∈ Ici a,
      HasDerivWithinAt x.stocks (x.investment s) (Ici a) s ∧
        (x.consumption s, x.investment s) ∈ S (x.stocks s) s

/-- The utility floors `u` for which some time-dependent feasible path starts at stock `k`
    at time `a` and satisfies `u ≤ U(c(s))` for every `s ≥ a`.

    Source: [J. C. V. Pezzey, *One-sided sustainability tests with amenities, and changes in
    technology, trade and population* (§3, p. 620)][pezzey2004one-sided]. -/
def timeDependentSustainableFloors {m n : ℕ}
    (S : (Fin n → ℝ) → ℝ → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ a : ℝ) (k : Fin n → ℝ) : Set ℝ :=
  {u | ∃ x : EconomicPath m n, TimeDependentFeasible S U ρ a k x ∧
    ∀ s ∈ Ici a, u ≤ U (x.consumption s)}

/-- The current-value Hamiltonian augmented by the co-state of time:
    `U(c(s)) + Ψ(s) · I(s) + Ψt(s)`.

    Source: [J. C. V. Pezzey, *One-sided sustainability tests with amenities, and changes in
    technology, trade and population* (§3, p. 620)][pezzey2004one-sided]. -/
def augmentedHamiltonian {m n : ℕ} (U : (Fin m → ℝ) → ℝ)
    (x : EconomicPath m n) (Ψ : ℝ → Fin n → ℝ) (Ψt : ℝ → ℝ) (s : ℝ) : ℝ :=
  hamiltonian U x Ψ s + Ψt s

/-- Real net investment augmented by the value of time: `Q(s) · I(s) + Qt(s)`.

    Source: [J. C. V. Pezzey, *One-sided sustainability tests with amenities, and changes in
    technology, trade and population* (§3, p. 620)][pezzey2004one-sided]. -/
def augmentedNetInvestment {m n : ℕ} (x : EconomicPath m n)
    (Q : ℝ → Fin n → ℝ) (Qt : ℝ → ℝ) (s : ℝ) : ℝ :=
  netInvestment x Q s + Qt s

/-- Green net national product augmented by the value of time:
    `P(s) · c(s) + Q(s) · I(s) + Qt(s)`.

    Source: [J. C. V. Pezzey, *One-sided sustainability tests with amenities, and changes in
    technology, trade and population* (§3, p. 620)][pezzey2004one-sided]. -/
def augmentedGreenNNP {m n : ℕ} (x : EconomicPath m n)
    (P : ℝ → Fin m → ℝ) (Q : ℝ → Fin n → ℝ) (Qt : ℝ → ℝ) (s : ℝ) : ℝ :=
  greenNNP x P Q s + Qt s

/-- **One-sided unsustainability tests when technology and prices change over time.**
    Production possibilities may depend directly on time. The Hamiltonian, net investment, and
    green NNP are augmented by the co-state or real value of time. The discount rate `ρ` is
    positive, and real prices are co-states divided by the positive price conversion `λπ > 0`:
    `Q = Ψ / (λπ)` and `Qt = Ψt / (λπ)`. Under the augmented Hamiltonian relation (17), the
    augmented green-NNP relation (19), uniqueness and nonconstancy of the optimal utility path,
    attainment of maximum sustainable utility, and transversality, the augmented Hamiltonian equals
    the discount rate times optimal welfare and strictly exceeds maximum sustainable utility.
    Nonpositive augmented net investment therefore implies current utility above the sustainable
    maximum. If the real interest rate is positive, nonpositive augmented green-NNP growth gives the
    same conclusion. The hypothesis `h_augmented_green_derivative` identifies `Ydot + Qtdot` with
    that growth.

    Source: [J. C. V. Pezzey, *One-sided sustainability tests with amenities, and changes in
    technology, trade and population* (§3, Proposition 4, (17)–(21),
    pp. 620–621)][pezzey2004one-sided]. -/
public theorem_wanted augmented_unsustainability_tests
    {m n : ℕ}
    (S : (Fin n → ℝ) → ℝ → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ : ℝ) (x : EconomicPath m n)
    (Ψ Q : ℝ → Fin n → ℝ) (Ψt Qt : ℝ → ℝ)
    (P : ℝ → Fin m → ℝ) (lam π R Ydot Qtdot : ℝ → ℝ)
    (t Um : ℝ)
    (h_time : 0 ≤ t) (h_discount : 0 < ρ)
    (h_feasible : TimeDependentFeasible S U ρ t (x.stocks t) x)
    (h_optimal : ∀ y : EconomicPath m n,
      TimeDependentFeasible S U ρ t (x.stocks t) y → welfare U ρ t y ≤ welfare U ρ t x)
    (h_unique_nonconstant :
      (∀ y : EconomicPath m n, TimeDependentFeasible S U ρ t (x.stocks t) y →
        welfare U ρ t y = welfare U ρ t x →
          ∀ s ∈ Ici t, U (y.consumption s) = U (x.consumption s)) ∧
      ∃ s₁ ∈ Ici t, ∃ s₂ ∈ Ici t, U (x.consumption s₁) ≠ U (x.consumption s₂))
    (h_hamiltonian : ∀ s ∈ Ici t,
      HasDerivWithinAt (augmentedHamiltonian U x Ψ Ψt)
        (ρ * (augmentedHamiltonian U x Ψ Ψt s - U (x.consumption s))) (Ici t) s)
    (h_positive_prices : ∀ s ∈ Ici t, 0 < lam s * π s)
    (h_investment_prices : ∀ s ∈ Ici t, ∀ j : Fin n,
      Q s j = Ψ s j / (lam s * π s))
    (h_time_price : ∀ s ∈ Ici t, Qt s = Ψt s / (lam s * π s))
    (h_augmented_green_derivative : ∀ s ∈ Ici t,
      HasDerivWithinAt (augmentedGreenNNP x P Q Qt) (Ydot s + Qtdot s) (Ici t) s)
    (h_augmented_green_identity : ∀ s ∈ Ici t,
      Ydot s + Qtdot s = R s * augmentedNetInvestment x Q Qt s)
    (h_maximum : IsGreatest
      (timeDependentSustainableFloors S U ρ t (x.stocks t)) Um)
    (h_transversality : Tendsto
      (fun s => augmentedHamiltonian U x Ψ Ψt s * Real.exp (-ρ * (s - t))) atTop (𝓝 0)) :
    augmentedHamiltonian U x Ψ Ψt t = ρ * welfare U ρ t x ∧
      Um < augmentedHamiltonian U x Ψ Ψt t ∧
      (augmentedNetInvestment x Q Qt t ≤ 0 → Um < U (x.consumption t)) ∧
      (0 < R t → Ydot t + Qtdot t ≤ 0 → Um < U (x.consumption t))

/-- **Augmented Hartwick rule.** Let real prices be co-states divided by the positive price
    conversion `λπ > 0`, `Q = Ψ / (λπ)` and `Qt = Ψt / (λπ)`. If the augmented Hamiltonian relation
    (17) holds and augmented net investment is zero from `t₀` onward, then optimal utility is
    constant from `t₀` onward. Feasibility, optimality, positive discount, and nonnegative time
    retain the source's optimal-path setting; the differential argument itself needs only the
    remaining hypotheses.

    Source: [J. C. V. Pezzey, *One-sided sustainability tests with amenities, and changes in
    technology, trade and population* (§3, (17) and (22), pp. 620–621)][pezzey2004one-sided]. -/
public theorem_wanted utility_constant_of_augmented_hartwick_rule
    {m n : ℕ}
    (S : (Fin n → ℝ) → ℝ → Set ((Fin m → ℝ) × (Fin n → ℝ)))
    (U : (Fin m → ℝ) → ℝ) (ρ : ℝ) (x : EconomicPath m n)
    (Ψ Q : ℝ → Fin n → ℝ) (Ψt Qt lam π : ℝ → ℝ) (t₀ : ℝ)
    (_h_time : 0 ≤ t₀) (_h_discount : 0 < ρ)
    (_h_feasible : TimeDependentFeasible S U ρ t₀ (x.stocks t₀) x)
    (_h_optimal : ∀ y : EconomicPath m n,
      TimeDependentFeasible S U ρ t₀ (x.stocks t₀) y →
        welfare U ρ t₀ y ≤ welfare U ρ t₀ x)
    (h_hamiltonian : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (augmentedHamiltonian U x Ψ Ψt)
        (ρ * (augmentedHamiltonian U x Ψ Ψt s - U (x.consumption s))) (Ici t₀) s)
    (h_positive_prices : ∀ s ∈ Ici t₀, 0 < lam s * π s)
    (h_investment_prices : ∀ s ∈ Ici t₀, ∀ j : Fin n,
      Q s j = Ψ s j / (lam s * π s))
    (h_time_price : ∀ s ∈ Ici t₀, Qt s = Ψt s / (lam s * π s))
    (h_zero_investment : ∀ s ∈ Ici t₀, augmentedNetInvestment x Q Qt s = 0) :
    ∃ u : ℝ, ∀ s ∈ Ici t₀, U (x.consumption s) = u

end MathlibExt.Economics.OneSidedUnsustainability
