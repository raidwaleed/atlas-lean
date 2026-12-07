/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Invariance and backward bifurcation for the leaky-vaccine COVID-19 model

This file proves the two theorems from
`WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted`:

* `exists_unique_solution`: global existence, positive invariance (`x(t) ≥ 0` and
  `N(t) ≤ Λ / μ`), and uniqueness on `[0, ∞)` for admissible parameters and initial states
  with `x₀ ≥ 0` and `0 < N(x₀) ≤ Λ / μ` (Tegegn and Terefe, arXiv:2311.18369v3, Theorem 3.1).
* `backwardBifurcation_bistableParams`: explicit rational curve of positive endemic equilibria
  bifurcating backward from the disease-free equilibrium at `R₀ = 1` in the `bistableParams`
  family (Tegegn and Terefe, Theorem 3.7).
-/

@[expose] public section

open Real Set Filter Topology Metric MeasureTheory
open Domains.Biology.Epidemiology.LeakyVaccineBackwardBifurcation
open scoped NNReal

namespace WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted

/-! ### Positive-part clamped vector field and Lipschitz / boundedness estimates -/

private noncomputable def posPart (r : ℝ) : ℝ := max r 0

private lemma posPart_nonneg (r : ℝ) : 0 ≤ posPart r := le_max_right r 0

private lemma posPart_eq_self {r : ℝ} (hr : 0 ≤ r) : posPart r = r := max_eq_left hr

private lemma abs_posPart_sub (a b : ℝ) : |posPart a - posPart b| ≤ |a - b| := by
  dsimp [posPart]
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]

private lemma posPart_le_abs (r : ℝ) : posPart r ≤ |r| := by
  dsimp [posPart]
  exact max_le (le_abs_self r) (abs_nonneg r)

private lemma abs_coord_le_norm (x : Fin 4 ⊕ Fin 4 → ℝ) (i : Fin 4 ⊕ Fin 4) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

private lemma abs_totalPopulation_sub (x y : Fin 4 ⊕ Fin 4 → ℝ) :
    |totalPopulation x - totalPopulation y| ≤ 8 * ‖x - y‖ := by
  have hsub : totalPopulation x - totalPopulation y = ∑ i, (x i - y i) := by
    simp [totalPopulation, Finset.sum_sub_distrib]
  rw [hsub]
  calc |∑ i : Fin 4 ⊕ Fin 4, (x i - y i)|
      ≤ ∑ i : Fin 4 ⊕ Fin 4, |x i - y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 4 ⊕ Fin 4, ‖x - y‖ :=
        Finset.sum_le_sum fun i _ => abs_coord_le_norm (x - y) i
    _ = 8 * ‖x - y‖ := by simp

private lemma abs_totalPopulation_le (x : Fin 4 ⊕ Fin 4 → ℝ) :
    |totalPopulation x| ≤ 8 * ‖x‖ := by
  simpa [totalPopulation] using abs_totalPopulation_sub x 0

private noncomputable def infectiousLoadPos (P : Params) (x : Fin 4 ⊕ Fin 4 → ℝ) : ℝ :=
  posPart (x (.inl 1)) + P.ν * posPart (x (.inl 0)) + P.ν₁ * posPart (x (.inl 2)) +
    P.κ * posPart (x (.inl 3))

private noncomputable def forceOfInfectionPos (P : Params) (x : Fin 4 ⊕ Fin 4 → ℝ) : ℝ :=
  P.β * infectiousLoadPos P x / totalPopulation x

private noncomputable def fieldPos (P : Params) (x : Fin 4 ⊕ Fin 4 → ℝ) : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim
    ![P.η * forceOfInfectionPos P x * posPart (x (.inr 0)) - P.k₁ * x (.inl 0),
      (1 - P.η) * forceOfInfectionPos P x * posPart (x (.inr 0)) - P.k₂ * x (.inl 1),
      P.ϕ * (1 - P.ρ) * forceOfInfectionPos P x * posPart (x (.inr 1)) - P.k₃ * x (.inl 2),
      (1 - P.ϕ) * (1 - P.ρ) * forceOfInfectionPos P x * posPart (x (.inr 1)) - P.k₄ * x (.inl 3)]
    ![P.Λ - (forceOfInfectionPos P x + P.σ + P.μ) * x (.inr 0) + P.φ * posPart (x (.inr 3)),
      P.σ * posPart (x (.inr 0)) - ((1 - P.ρ) * forceOfInfectionPos P x + P.μ) * x (.inr 1) +
        (P.ω - P.φ) * posPart (x (.inr 3)),
      P.θ * posPart (x (.inl 0)) + P.θ₁ * posPart (x (.inl 2)) + P.ε * posPart (x (.inl 1)) +
        P.ε₁ * posPart (x (.inl 3)) - P.k₅ * x (.inr 2),
      P.γ₁ * posPart (x (.inl 0)) + P.γ₂ * posPart (x (.inl 1)) + P.γ₃ * posPart (x (.inr 2)) +
        P.γ₄ * posPart (x (.inl 2)) + P.γ₅ * posPart (x (.inl 3)) - (P.ω + P.μ) * x (.inr 3)]

private lemma fieldPos_eq_field {P : Params} {x : Fin 4 ⊕ Fin 4 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    fieldPos P x = field P x := by
  have hload : infectiousLoadPos P x = infectiousLoad P x := by
    simp only [infectiousLoadPos, infectiousLoad, posPart_eq_self (hx _)]
  have hlam : forceOfInfectionPos P x = forceOfInfection P x := by
    simp only [forceOfInfectionPos, forceOfInfection, hload]
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp only [fieldPos, field, hlam, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, posPart_eq_self (hx _)]

private lemma infectiousLoadPos_nonneg {P : Params} (hP : P.Valid) (x : Fin 4 ⊕ Fin 4 → ℝ) :
    0 ≤ infectiousLoadPos P x := by
  have := hP.ν_nonneg; have := hP.ν₁_nonneg; have := hP.κ_nonneg
  dsimp [infectiousLoadPos]
  have h0 := posPart_nonneg (x (.inl 0))
  have h1 := posPart_nonneg (x (.inl 1))
  have h2 := posPart_nonneg (x (.inl 2))
  have h3 := posPart_nonneg (x (.inl 3))
  positivity

private lemma forceOfInfectionPos_nonneg {P : Params} (hP : P.Valid) {x : Fin 4 ⊕ Fin 4 → ℝ}
    (hN : 0 ≤ totalPopulation x) : 0 ≤ forceOfInfectionPos P x :=
  div_nonneg (mul_nonneg hP.β_nonneg (infectiousLoadPos_nonneg hP x)) hN

private lemma infectiousLoadPos_le {P : Params} (hP : P.Valid) {R : ℝ}
    {x : Fin 4 ⊕ Fin 4 → ℝ} (hx : ‖x‖ ≤ R) :
    infectiousLoadPos P x ≤ (1 + P.ν + P.ν₁ + P.κ) * R := by
  have h0 : posPart (x (.inl 0)) ≤ R :=
    le_trans (posPart_le_abs _) (le_trans (abs_coord_le_norm x _) hx)
  have h1 : posPart (x (.inl 1)) ≤ R :=
    le_trans (posPart_le_abs _) (le_trans (abs_coord_le_norm x _) hx)
  have h2 : posPart (x (.inl 2)) ≤ R :=
    le_trans (posPart_le_abs _) (le_trans (abs_coord_le_norm x _) hx)
  have h3 : posPart (x (.inl 3)) ≤ R :=
    le_trans (posPart_le_abs _) (le_trans (abs_coord_le_norm x _) hx)
  have := hP.ν_nonneg; have := hP.ν₁_nonneg; have := hP.κ_nonneg
  dsimp [infectiousLoadPos]
  nlinarith

private lemma abs_infectiousLoadPos_sub {P : Params} (hP : P.Valid) (x y : Fin 4 ⊕ Fin 4 → ℝ) :
    |infectiousLoadPos P x - infectiousLoadPos P y| ≤ (1 + P.ν + P.ν₁ + P.κ) * ‖x - y‖ := by
  have hc : ∀ i, |posPart (x i) - posPart (y i)| ≤ ‖x - y‖ := fun i =>
    le_trans (abs_posPart_sub (x i) (y i)) (abs_coord_le_norm (x - y) i)
  have hsplit : infectiousLoadPos P x - infectiousLoadPos P y =
      (posPart (x (.inl 1)) - posPart (y (.inl 1))) +
        P.ν * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
        P.ν₁ * (posPart (x (.inl 2)) - posPart (y (.inl 2))) +
        P.κ * (posPart (x (.inl 3)) - posPart (y (.inl 3))) := by
    dsimp [infectiousLoadPos]; ring
  rw [hsplit]
  have htri1 := abs_add_le
    ((posPart (x (.inl 1)) - posPart (y (.inl 1))) +
      P.ν * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
      P.ν₁ * (posPart (x (.inl 2)) - posPart (y (.inl 2))))
    (P.κ * (posPart (x (.inl 3)) - posPart (y (.inl 3))))
  have htri2 := abs_add_le
    ((posPart (x (.inl 1)) - posPart (y (.inl 1))) +
      P.ν * (posPart (x (.inl 0)) - posPart (y (.inl 0))))
    (P.ν₁ * (posPart (x (.inl 2)) - posPart (y (.inl 2))))
  have htri3 := abs_add_le
    (posPart (x (.inl 1)) - posPart (y (.inl 1)))
    (P.ν * (posPart (x (.inl 0)) - posPart (y (.inl 0))))
  rw [abs_mul, abs_of_nonneg hP.κ_nonneg] at htri1
  rw [abs_mul, abs_of_nonneg hP.ν₁_nonneg] at htri2
  rw [abs_mul, abs_of_nonneg hP.ν_nonneg] at htri3
  have h0 := hc (.inl 0); have h1 := hc (.inl 1); have h2 := hc (.inl 2); have h3 := hc (.inl 3)
  have := hP.ν_nonneg; have := hP.ν₁_nonneg; have := hP.κ_nonneg
  nlinarith

private lemma forceOfInfectionPos_le {P : Params} (hP : P.Valid) {c R : ℝ} (hc : 0 < c)
    {x : Fin 4 ⊕ Fin 4 → ℝ} (hxN : c ≤ totalPopulation x) (hxR : ‖x‖ ≤ R) :
    forceOfInfectionPos P x ≤ P.β * ((1 + P.ν + P.ν₁ + P.κ) * R) / c := by
  dsimp [forceOfInfectionPos]
  have hnum := mul_le_mul_of_nonneg_left (infectiousLoadPos_le hP hxR) hP.β_nonneg
  have hnn : 0 ≤ P.β * infectiousLoadPos P x :=
    mul_nonneg hP.β_nonneg (infectiousLoadPos_nonneg hP x)
  exact le_trans (div_le_div_of_nonneg_left hnn hc hxN) (div_le_div_of_nonneg_right hnum hc.le)

private lemma abs_forceOfInfectionPos_sub {P : Params} (hP : P.Valid) {c R : ℝ}
    (hc : 0 < c) (hR : 0 ≤ R) {x y : Fin 4 ⊕ Fin 4 → ℝ}
    (hxN : c ≤ totalPopulation x) (hyN : c ≤ totalPopulation y) (hyR : ‖y‖ ≤ R) :
    |forceOfInfectionPos P x - forceOfInfectionPos P y| ≤
      P.β * (1 + P.ν + P.ν₁ + P.κ) * (16 * R) / c ^ 2 * ‖x - y‖ := by
  have hx0 : totalPopulation x ≠ 0 := (lt_of_lt_of_le hc hxN).ne'
  have hy0 : totalPopulation y ≠ 0 := (lt_of_lt_of_le hc hyN).ne'
  have hdiv : forceOfInfectionPos P x - forceOfInfectionPos P y =
      P.β * ((infectiousLoadPos P x - infectiousLoadPos P y) * totalPopulation y +
        infectiousLoadPos P y * (totalPopulation y - totalPopulation x)) /
        (totalPopulation x * totalPopulation y) := by
    dsimp [forceOfInfectionPos]
    field_simp [hx0, hy0]
    ring
  rw [hdiv, abs_div, abs_of_pos (mul_pos (lt_of_lt_of_le hc hxN) (lt_of_lt_of_le hc hyN)),
    abs_mul, abs_of_nonneg hP.β_nonneg]
  have hC : 0 ≤ 1 + P.ν + P.ν₁ + P.κ := by
    have := hP.ν_nonneg; have := hP.ν₁_nonneg; have := hP.κ_nonneg; linarith
  have hNy : |totalPopulation y| ≤ 8 * R := le_trans (abs_totalPopulation_le y) (by nlinarith)
  have hnum : |(infectiousLoadPos P x - infectiousLoadPos P y) * totalPopulation y +
      infectiousLoadPos P y * (totalPopulation y - totalPopulation x)| ≤
      (1 + P.ν + P.ν₁ + P.κ) * (16 * R) * ‖x - y‖ := by
    have htri := abs_add_le
      ((infectiousLoadPos P x - infectiousLoadPos P y) * totalPopulation y)
      (infectiousLoadPos P y * (totalPopulation y - totalPopulation x))
    rw [abs_mul, abs_mul, abs_of_nonneg (infectiousLoadPos_nonneg hP y),
      abs_sub_comm (totalPopulation y)] at htri
    have h1 := abs_infectiousLoadPos_sub hP x y
    have h2 := infectiousLoadPos_le hP hyR
    have h3 := abs_totalPopulation_sub x y
    have h4 := mul_le_mul h1 hNy (abs_nonneg _) (by positivity)
    have h5 := mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
    linarith
  have hden : c ^ 2 ≤ totalPopulation x * totalPopulation y := by
    rw [sq]; exact mul_le_mul hxN hyN hc.le (le_trans hc.le hxN)
  have hnum' := mul_le_mul_of_nonneg_left hnum hP.β_nonneg
  calc P.β * |(infectiousLoadPos P x - infectiousLoadPos P y) * totalPopulation y +
        infectiousLoadPos P y * (totalPopulation y - totalPopulation x)| /
        (totalPopulation x * totalPopulation y)
      ≤ P.β * ((1 + P.ν + P.ν₁ + P.κ) * (16 * R) * ‖x - y‖) /
        (totalPopulation x * totalPopulation y) :=
        div_le_div_of_nonneg_right hnum'
          (mul_pos (lt_of_lt_of_le hc hxN) (lt_of_lt_of_le hc hyN)).le
    _ ≤ P.β * ((1 + P.ν + P.ν₁ + P.κ) * (16 * R) * ‖x - y‖) / c ^ 2 :=
        div_le_div_of_nonneg_left (by have := hP.β_nonneg; positivity) (sq_pos_of_pos hc) hden
    _ = P.β * (1 + P.ν + P.ν₁ + P.κ) * (16 * R) / c ^ 2 * ‖x - y‖ := by ring

private lemma fieldPos_bound {P : Params} (hP : P.Valid) {c R : ℝ}
    (hc : 0 < c) (hR : 0 ≤ R) :
    ∃ B : ℝ≥0,
      ∀ x : Fin 4 ⊕ Fin 4 → ℝ, c ≤ totalPopulation x → ‖x‖ ≤ R → ‖fieldPos P x‖ ≤ B := by
  let LamMax : ℝ := P.β * ((1 + P.ν + P.ν₁ + P.κ) * R) / c
  have hLamMax_nn : 0 ≤ LamMax := by
    have := hP.β_nonneg; have := hP.ν_nonneg; have := hP.ν₁_nonneg; have := hP.κ_nonneg
    dsimp [LamMax]; positivity
  have h1ρ : 0 ≤ 1 - P.ρ := sub_nonneg.mpr hP.ρ_le_one
  have h1η : 0 ≤ 1 - P.η := sub_nonneg.mpr hP.η_le_one
  have h1ϕ : 0 ≤ 1 - P.ϕ := sub_nonneg.mpr hP.ϕ_le_one
  have hωφ : 0 ≤ P.ω - P.φ := sub_nonneg.mpr hP.φ_le_ω
  have hω : 0 ≤ P.ω := le_trans hP.φ_nonneg hP.φ_le_ω
  have hk₁ : 0 ≤ P.k₁ := by
    dsimp [Params.k₁]; linarith [hP.θ_nonneg, hP.γ₁_nonneg, hP.μ_pos]
  have hk₂ : 0 ≤ P.k₂ := by
    dsimp [Params.k₂]; linarith [hP.ε_nonneg, hP.γ₂_nonneg, hP.δ_nonneg, hP.μ_pos]
  have hk₃ : 0 ≤ P.k₃ := by
    dsimp [Params.k₃]; linarith [hP.θ₁_nonneg, hP.γ₄_nonneg, hP.μ_pos]
  have hk₄ : 0 ≤ P.k₄ := by
    dsimp [Params.k₄]; linarith [hP.ε₁_nonneg, hP.γ₅_nonneg, hP.δ₁_nonneg, hP.μ_pos]
  have hk₅ : 0 ≤ P.k₅ := by
    dsimp [Params.k₅]; linarith [hP.γ₃_nonneg, hP.δ_nonneg, hP.μ_pos]
  let Ksum : ℝ := P.k₁ + P.k₂ + P.k₃ + P.k₄ + P.k₅ + P.σ + P.μ + P.ω + P.φ +
    P.θ + P.θ₁ + P.ε + P.ε₁ + P.γ₁ + P.γ₂ + P.γ₃ + P.γ₄ + P.γ₅
  have hKsum_nn : 0 ≤ Ksum := by
    dsimp [Ksum]
    linarith [hP.σ_nonneg, hP.μ_pos, hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg,
      hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
  let B_r : ℝ := P.Λ + (LamMax + Ksum) * R
  have hB_nn : 0 ≤ B_r := by
    dsimp [B_r]; linarith [hP.Λ_pos, mul_nonneg (add_nonneg hLamMax_nn hKsum_nn) hR]
  refine ⟨⟨B_r, hB_nn⟩, fun x hxN hxR => ?_⟩
  change ‖fieldPos P x‖ ≤ B_r
  rw [pi_norm_le_iff_of_nonneg hB_nn]
  have hlam_nn := forceOfInfectionPos_nonneg hP (le_trans hc.le hxN)
  have hlam_le : forceOfInfectionPos P x ≤ LamMax := forceOfInfectionPos_le hP hc hxN hxR
  have habs : ∀ i, |x i| ≤ R := fun i => le_trans (abs_coord_le_norm x i) hxR
  have hpos : ∀ i, posPart (x i) ≤ R := fun i => le_trans (posPart_le_abs _) (habs i)
  have hpos_nn : ∀ i, 0 ≤ posPart (x i) := fun i => posPart_nonneg (x i)
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have hlamR : forceOfInfectionPos P x * R ≤ LamMax * R := mul_le_mul_of_nonneg_right hlam_le hR
  rcases i with i | i <;> fin_cases i <;>
    simp only [fieldPos, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · have h1 : P.η * forceOfInfectionPos P x * posPart (x (.inr 0)) ≤ LamMax * R := by
      have : P.η * forceOfInfectionPos P x ≤ LamMax := by nlinarith [hP.η_nonneg, hP.η_le_one]
      exact le_trans (mul_le_mul_of_nonneg_left (hpos (.inr 0)) (mul_nonneg hP.η_nonneg hlam_nn))
        (mul_le_mul_of_nonneg_right this hR)
    have h2 : |P.k₁ * x (.inl 0)| ≤ Ksum * R := by
      rw [abs_mul, abs_of_nonneg hk₁]
      exact mul_le_mul (by dsimp [Ksum]; linarith [hk₂, hk₃, hk₄, hk₅, hP.σ_nonneg, hP.μ_pos, hω,
        hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg,
        hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]) (habs (.inl 0)) (abs_nonneg _)
        hKsum_nn
    have h0 : 0 ≤ P.η * forceOfInfectionPos P x * posPart (x (.inr 0)) :=
      mul_nonneg (mul_nonneg hP.η_nonneg hlam_nn) (hpos_nn (.inr 0))
    dsimp [B_r]; constructor <;> linarith [abs_le.mp h2, hP.Λ_pos, mul_nonneg hLamMax_nn hR]
  · have h1 : (1 - P.η) * forceOfInfectionPos P x * posPart (x (.inr 0)) ≤ LamMax * R := by
      have : (1 - P.η) * forceOfInfectionPos P x ≤ LamMax := by nlinarith [hP.η_nonneg, hP.η_le_one]
      exact le_trans (mul_le_mul_of_nonneg_left (hpos (.inr 0)) (mul_nonneg h1η hlam_nn))
        (mul_le_mul_of_nonneg_right this hR)
    have h2 : |P.k₂ * x (.inl 1)| ≤ Ksum * R := by
      rw [abs_mul, abs_of_nonneg hk₂]
      exact mul_le_mul (by dsimp [Ksum]; linarith [hk₁, hk₃, hk₄, hk₅, hP.σ_nonneg, hP.μ_pos, hω,
        hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg,
        hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]) (habs (.inl 1)) (abs_nonneg _)
        hKsum_nn
    have h0 : 0 ≤ (1 - P.η) * forceOfInfectionPos P x * posPart (x (.inr 0)) :=
      mul_nonneg (mul_nonneg h1η hlam_nn) (hpos_nn (.inr 0))
    dsimp [B_r]; constructor <;> linarith [abs_le.mp h2, hP.Λ_pos, mul_nonneg hLamMax_nn hR]
  · have hpr_nn : 0 ≤ P.ϕ * (1 - P.ρ) := mul_nonneg hP.ϕ_nonneg h1ρ
    have hpr_le : P.ϕ * (1 - P.ρ) ≤ 1 := by
      nlinarith [hP.ϕ_nonneg, hP.ϕ_le_one, hP.ρ_nonneg, hP.ρ_le_one]
    have h1 : P.ϕ * (1 - P.ρ) * forceOfInfectionPos P x * posPart (x (.inr 1)) ≤ LamMax * R := by
      have : P.ϕ * (1 - P.ρ) * forceOfInfectionPos P x ≤ LamMax := by nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left (hpos (.inr 1)) (mul_nonneg hpr_nn hlam_nn))
        (mul_le_mul_of_nonneg_right this hR)
    have h2 : |P.k₃ * x (.inl 2)| ≤ Ksum * R := by
      rw [abs_mul, abs_of_nonneg hk₃]
      exact mul_le_mul (by dsimp [Ksum]; linarith [hk₁, hk₂, hk₄, hk₅, hP.σ_nonneg, hP.μ_pos, hω,
        hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg,
        hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]) (habs (.inl 2)) (abs_nonneg _)
        hKsum_nn
    have h0 : 0 ≤ P.ϕ * (1 - P.ρ) * forceOfInfectionPos P x * posPart (x (.inr 1)) :=
      mul_nonneg (mul_nonneg hpr_nn hlam_nn) (hpos_nn (.inr 1))
    dsimp [B_r]; constructor <;> linarith [abs_le.mp h2, hP.Λ_pos, mul_nonneg hLamMax_nn hR]
  · have hpr_nn : 0 ≤ (1 - P.ϕ) * (1 - P.ρ) := mul_nonneg h1ϕ h1ρ
    have hpr_le : (1 - P.ϕ) * (1 - P.ρ) ≤ 1 := by
      nlinarith [hP.ϕ_nonneg, hP.ϕ_le_one, hP.ρ_nonneg, hP.ρ_le_one]
    have h1 : (1 - P.ϕ) * (1 - P.ρ) * forceOfInfectionPos P x * posPart (x (.inr 1)) ≤
        LamMax * R := by
      have : (1 - P.ϕ) * (1 - P.ρ) * forceOfInfectionPos P x ≤ LamMax := by nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left (hpos (.inr 1)) (mul_nonneg hpr_nn hlam_nn))
        (mul_le_mul_of_nonneg_right this hR)
    have h2 : |P.k₄ * x (.inl 3)| ≤ Ksum * R := by
      rw [abs_mul, abs_of_nonneg hk₄]
      exact mul_le_mul (by dsimp [Ksum]; linarith [hk₁, hk₂, hk₃, hk₅, hP.σ_nonneg, hP.μ_pos, hω,
        hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg,
        hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]) (habs (.inl 3)) (abs_nonneg _)
        hKsum_nn
    have h0 : 0 ≤ (1 - P.ϕ) * (1 - P.ρ) * forceOfInfectionPos P x * posPart (x (.inr 1)) :=
      mul_nonneg (mul_nonneg hpr_nn hlam_nn) (hpos_nn (.inr 1))
    dsimp [B_r]; constructor <;> linarith [abs_le.mp h2, hP.Λ_pos, mul_nonneg hLamMax_nn hR]
  · have h1 : |forceOfInfectionPos P x * x (.inr 0)| ≤ LamMax * R := by
      rw [abs_mul, abs_of_nonneg hlam_nn]
      exact mul_le_mul hlam_le (habs (.inr 0)) (abs_nonneg _) hLamMax_nn
    have h2 : |(P.σ + P.μ) * x (.inr 0)| ≤ (P.σ + P.μ) * R := by
      rw [abs_mul, abs_of_nonneg (add_nonneg hP.σ_nonneg hP.μ_pos.le)]
      exact mul_le_mul_of_nonneg_left (habs (.inr 0)) (add_nonneg hP.σ_nonneg hP.μ_pos.le)
    have h3 : P.φ * posPart (x (.inr 3)) ≤ P.φ * R :=
      mul_le_mul_of_nonneg_left (hpos (.inr 3)) hP.φ_nonneg
    have h30 : 0 ≤ P.φ * posPart (x (.inr 3)) := mul_nonneg hP.φ_nonneg (hpos_nn (.inr 3))
    have hK_ge : P.σ + P.μ + P.φ ≤ Ksum := by
      dsimp [Ksum]; linarith [hk₁, hk₂, hk₃, hk₄, hk₅, hω, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg,
        hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
    have hKR : (P.σ + P.μ + P.φ) * R ≤ Ksum * R := mul_le_mul_of_nonneg_right hK_ge hR
    dsimp [B_r]; constructor <;> linarith [abs_le.mp h1, abs_le.mp h2, hP.Λ_pos]
  · have h1 : |(1 - P.ρ) * forceOfInfectionPos P x * x (.inr 1)| ≤ LamMax * R := by
      rw [abs_mul, abs_mul, abs_of_nonneg h1ρ, abs_of_nonneg hlam_nn]
      have : (1 - P.ρ) * forceOfInfectionPos P x ≤ LamMax := by nlinarith [hP.ρ_nonneg, hP.ρ_le_one]
      exact mul_le_mul this (habs (.inr 1)) (abs_nonneg _) hLamMax_nn
    have h2 : |P.μ * x (.inr 1)| ≤ P.μ * R := by
      rw [abs_mul, abs_of_nonneg hP.μ_pos.le]
      exact mul_le_mul_of_nonneg_left (habs (.inr 1)) hP.μ_pos.le
    have h3 : P.σ * posPart (x (.inr 0)) ≤ P.σ * R :=
      mul_le_mul_of_nonneg_left (hpos (.inr 0)) hP.σ_nonneg
    have h30 : 0 ≤ P.σ * posPart (x (.inr 0)) := mul_nonneg hP.σ_nonneg (hpos_nn (.inr 0))
    have h4 : (P.ω - P.φ) * posPart (x (.inr 3)) ≤ (P.ω - P.φ) * R :=
      mul_le_mul_of_nonneg_left (hpos (.inr 3)) hωφ
    have h40 : 0 ≤ (P.ω - P.φ) * posPart (x (.inr 3)) := mul_nonneg hωφ (hpos_nn (.inr 3))
    have hK_ge : P.σ + P.μ + (P.ω - P.φ) ≤ Ksum := by
      dsimp [Ksum]
      linarith [hk₁, hk₂, hk₃, hk₄, hk₅, hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg,
        hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
    have hKR : (P.σ + P.μ + (P.ω - P.φ)) * R ≤ Ksum * R := mul_le_mul_of_nonneg_right hK_ge hR
    dsimp [B_r]; constructor <;> linarith [abs_le.mp h1, abs_le.mp h2, hP.Λ_pos]
  · have h0 : 0 ≤ P.θ * posPart (x (.inl 0)) + P.θ₁ * posPart (x (.inl 2)) +
        P.ε * posPart (x (.inl 1)) + P.ε₁ * posPart (x (.inl 3)) :=
      add_nonneg (add_nonneg (add_nonneg (mul_nonneg hP.θ_nonneg (hpos_nn _))
        (mul_nonneg hP.θ₁_nonneg (hpos_nn _))) (mul_nonneg hP.ε_nonneg (hpos_nn _)))
        (mul_nonneg hP.ε₁_nonneg (hpos_nn _))
    have h1 : P.θ * posPart (x (.inl 0)) + P.θ₁ * posPart (x (.inl 2)) +
        P.ε * posPart (x (.inl 1)) + P.ε₁ * posPart (x (.inl 3)) ≤
        (P.θ + P.θ₁ + P.ε + P.ε₁) * R := by
      have := mul_le_mul_of_nonneg_left (hpos (.inl 0)) hP.θ_nonneg
      have := mul_le_mul_of_nonneg_left (hpos (.inl 2)) hP.θ₁_nonneg
      have := mul_le_mul_of_nonneg_left (hpos (.inl 1)) hP.ε_nonneg
      have := mul_le_mul_of_nonneg_left (hpos (.inl 3)) hP.ε₁_nonneg
      linarith
    have h2 : |P.k₅ * x (.inr 2)| ≤ P.k₅ * R := by
      rw [abs_mul, abs_of_nonneg hk₅]; exact mul_le_mul_of_nonneg_left (habs (.inr 2)) hk₅
    have hK_ge : P.θ + P.θ₁ + P.ε + P.ε₁ + P.k₅ ≤ Ksum := by
      dsimp [Ksum]; linarith [hk₁, hk₂, hk₃, hk₄, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
        hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
    have hKR : (P.θ + P.θ₁ + P.ε + P.ε₁ + P.k₅) * R ≤ Ksum * R :=
      mul_le_mul_of_nonneg_right hK_ge hR
    dsimp [B_r]; constructor <;> linarith [abs_le.mp h2, hP.Λ_pos, mul_nonneg hLamMax_nn hR]
  · have h0 : 0 ≤ P.γ₁ * posPart (x (.inl 0)) + P.γ₂ * posPart (x (.inl 1)) +
        P.γ₃ * posPart (x (.inr 2)) + P.γ₄ * posPart (x (.inl 2)) +
        P.γ₅ * posPart (x (.inl 3)) :=
      add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hP.γ₁_nonneg (hpos_nn _))
        (mul_nonneg hP.γ₂_nonneg (hpos_nn _))) (mul_nonneg hP.γ₃_nonneg (hpos_nn _)))
        (mul_nonneg hP.γ₄_nonneg (hpos_nn _))) (mul_nonneg hP.γ₅_nonneg (hpos_nn _))
    have h1 : P.γ₁ * posPart (x (.inl 0)) + P.γ₂ * posPart (x (.inl 1)) +
        P.γ₃ * posPart (x (.inr 2)) + P.γ₄ * posPart (x (.inl 2)) +
        P.γ₅ * posPart (x (.inl 3)) ≤ (P.γ₁ + P.γ₂ + P.γ₃ + P.γ₄ + P.γ₅) * R := by
      have := mul_le_mul_of_nonneg_left (hpos (.inl 0)) hP.γ₁_nonneg
      have := mul_le_mul_of_nonneg_left (hpos (.inl 1)) hP.γ₂_nonneg
      have := mul_le_mul_of_nonneg_left (hpos (.inr 2)) hP.γ₃_nonneg
      have := mul_le_mul_of_nonneg_left (hpos (.inl 2)) hP.γ₄_nonneg
      have := mul_le_mul_of_nonneg_left (hpos (.inl 3)) hP.γ₅_nonneg
      linarith
    have h2 : |(P.ω + P.μ) * x (.inr 3)| ≤ (P.ω + P.μ) * R := by
      rw [abs_mul, abs_of_nonneg (add_nonneg hω hP.μ_pos.le)]
      exact mul_le_mul_of_nonneg_left (habs (.inr 3)) (add_nonneg hω hP.μ_pos.le)
    have hK_ge : P.γ₁ + P.γ₂ + P.γ₃ + P.γ₄ + P.γ₅ + (P.ω + P.μ) ≤ Ksum := by
      dsimp [Ksum]; linarith [hk₁, hk₂, hk₃, hk₄, hk₅, hP.σ_nonneg, hP.φ_nonneg,
        hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg]
    have hKR : (P.γ₁ + P.γ₂ + P.γ₃ + P.γ₄ + P.γ₅ + (P.ω + P.μ)) * R ≤ Ksum * R :=
      mul_le_mul_of_nonneg_right hK_ge hR
    dsimp [B_r]; constructor <;> linarith [abs_le.mp h2, hP.Λ_pos, mul_nonneg hLamMax_nn hR]

private lemma fieldPos_lip {P : Params} (hP : P.Valid) {c R : ℝ}
    (hc : 0 < c) (hR : 0 ≤ R) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fieldPos P) {x | c ≤ totalPopulation x ∧ ‖x‖ ≤ R} := by
  let LamMax : ℝ := P.β * ((1 + P.ν + P.ν₁ + P.κ) * R) / c
  let LamLip : ℝ := P.β * (1 + P.ν + P.ν₁ + P.κ) * (16 * R) / c ^ 2
  have hLamMax_nn : 0 ≤ LamMax := by
    have := hP.β_nonneg; have := hP.ν_nonneg; have := hP.ν₁_nonneg; have := hP.κ_nonneg
    dsimp [LamMax]; positivity
  have hLamLip_nn : 0 ≤ LamLip := by
    have := hP.β_nonneg; have := hP.ν_nonneg; have := hP.ν₁_nonneg; have := hP.κ_nonneg
    dsimp [LamLip]; positivity
  have h1ρ : 0 ≤ 1 - P.ρ := sub_nonneg.mpr hP.ρ_le_one
  have h1η : 0 ≤ 1 - P.η := sub_nonneg.mpr hP.η_le_one
  have h1ϕ : 0 ≤ 1 - P.ϕ := sub_nonneg.mpr hP.ϕ_le_one
  have hωφ : 0 ≤ P.ω - P.φ := sub_nonneg.mpr hP.φ_le_ω
  have hω : 0 ≤ P.ω := le_trans hP.φ_nonneg hP.φ_le_ω
  have hk₁ : 0 ≤ P.k₁ := by
    dsimp [Params.k₁]; linarith [hP.θ_nonneg, hP.γ₁_nonneg, hP.μ_pos]
  have hk₂ : 0 ≤ P.k₂ := by
    dsimp [Params.k₂]; linarith [hP.ε_nonneg, hP.γ₂_nonneg, hP.δ_nonneg, hP.μ_pos]
  have hk₃ : 0 ≤ P.k₃ := by
    dsimp [Params.k₃]; linarith [hP.θ₁_nonneg, hP.γ₄_nonneg, hP.μ_pos]
  have hk₄ : 0 ≤ P.k₄ := by
    dsimp [Params.k₄]; linarith [hP.ε₁_nonneg, hP.γ₅_nonneg, hP.δ₁_nonneg, hP.μ_pos]
  have hk₅ : 0 ≤ P.k₅ := by
    dsimp [Params.k₅]; linarith [hP.γ₃_nonneg, hP.δ_nonneg, hP.μ_pos]
  let Ksum : ℝ := P.k₁ + P.k₂ + P.k₃ + P.k₄ + P.k₅ + P.σ + P.μ + P.ω + P.φ +
    P.θ + P.θ₁ + P.ε + P.ε₁ + P.γ₁ + P.γ₂ + P.γ₃ + P.γ₄ + P.γ₅
  have hKsum_nn : 0 ≤ Ksum := by
    dsimp [Ksum]
    linarith [hP.σ_nonneg, hP.μ_pos, hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg,
      hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
  let L_r : ℝ := LamLip * R + LamMax + Ksum
  have hL_nn : 0 ≤ L_r := by dsimp [L_r]; linarith [mul_nonneg hLamLip_nn hR]
  refine ⟨⟨L_r, hL_nn⟩, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm]
    change ‖fieldPos P x - fieldPos P y‖ ≤ L_r * ‖x - y‖
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))]
    have hlam_x_nn := forceOfInfectionPos_nonneg hP (le_trans hc.le hx.1)
    have hlam_x_le : forceOfInfectionPos P x ≤ LamMax := forceOfInfectionPos_le hP hc hx.1 hx.2
    have hlam_diff : |forceOfInfectionPos P x - forceOfInfectionPos P y| ≤ LamLip * ‖x - y‖ :=
      abs_forceOfInfectionPos_sub hP hc hR hx.1 hy.1 hy.2
    have hdx : ∀ i, |x i - y i| ≤ ‖x - y‖ := fun i => abs_coord_le_norm (x - y) i
    have hdp : ∀ i, |posPart (x i) - posPart (y i)| ≤ ‖x - y‖ := fun i =>
      le_trans (abs_posPart_sub _ _) (hdx i)
    have hpy : ∀ i, posPart (y i) ≤ R := fun i =>
      le_trans (posPart_le_abs _) (le_trans (abs_coord_le_norm y i) hy.2)
    have hpy_nn : ∀ i, 0 ≤ posPart (y i) := fun i => posPart_nonneg (y i)
    have hprod_pos : ∀ i, |forceOfInfectionPos P x * posPart (x i) -
        forceOfInfectionPos P y * posPart (y i)| ≤ (LamLip * R + LamMax) * ‖x - y‖ := by
      intro i
      have hsp : forceOfInfectionPos P x * posPart (x i) - forceOfInfectionPos P y * posPart (y i) =
          forceOfInfectionPos P x * (posPart (x i) - posPart (y i)) +
            (forceOfInfectionPos P x - forceOfInfectionPos P y) * posPart (y i) := by ring
      rw [hsp]
      have htri := abs_add_le
        (forceOfInfectionPos P x * (posPart (x i) - posPart (y i)))
        ((forceOfInfectionPos P x - forceOfInfectionPos P y) * posPart (y i))
      rw [abs_mul, abs_mul, abs_of_nonneg hlam_x_nn, abs_of_nonneg (hpy_nn i)] at htri
      have h1 := mul_le_mul hlam_x_le (hdp i) (abs_nonneg _) hLamMax_nn
      have h2 := mul_le_mul hlam_diff (hpy i) (hpy_nn i) (mul_nonneg hLamLip_nn (norm_nonneg _))
      linarith
    have hprod_raw : ∀ i, |forceOfInfectionPos P x * x i - forceOfInfectionPos P y * y i| ≤
        (LamLip * R + LamMax) * ‖x - y‖ := by
      intro i
      have hsp : forceOfInfectionPos P x * x i - forceOfInfectionPos P y * y i =
          forceOfInfectionPos P x * (x i - y i) +
            (forceOfInfectionPos P x - forceOfInfectionPos P y) * y i := by ring
      rw [hsp]
      have htri := abs_add_le
        (forceOfInfectionPos P x * (x i - y i))
        ((forceOfInfectionPos P x - forceOfInfectionPos P y) * y i)
      rw [abs_mul, abs_mul, abs_of_nonneg hlam_x_nn] at htri
      have hy_le : |y i| ≤ R := le_trans (abs_coord_le_norm y i) hy.2
      have h1 := mul_le_mul hlam_x_le (hdx i) (abs_nonneg _) hLamMax_nn
      have h2 := mul_le_mul hlam_diff hy_le (abs_nonneg _) (mul_nonneg hLamLip_nn (norm_nonneg _))
      linarith
    have hnn := norm_nonneg (x - y)
    have hcomb : ∀ a k d1 d2 : ℝ, 0 ≤ a → a ≤ 1 → k ≤ Ksum →
        d1 ≤ (LamLip * R + LamMax) * ‖x - y‖ → 0 ≤ d2 → d2 ≤ ‖x - y‖ →
        a * d1 + k * d2 ≤ L_r * ‖x - y‖ := by
      intro a k d1 d2 ha0 ha1 hk hd1 hd20 hd2
      have h1 : a * d1 ≤ (LamLip * R + LamMax) * ‖x - y‖ := by
        have h1' := mul_le_mul_of_nonneg_right ha1
          (mul_nonneg (add_nonneg (mul_nonneg hLamLip_nn hR) hLamMax_nn) hnn)
        rw [one_mul] at h1'
        exact le_trans (mul_le_mul_of_nonneg_left hd1 ha0) h1'
      have h2 : k * d2 ≤ Ksum * ‖x - y‖ := mul_le_mul hk hd2 hd20 hKsum_nn
      dsimp [L_r]; linarith only [h1, h2]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs]
    rcases i with i | i <;> fin_cases i <;>
      simp only [fieldPos, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · have hsp : P.η * forceOfInfectionPos P x * posPart (x (.inr 0)) - P.k₁ * x (.inl 0) -
          (P.η * forceOfInfectionPos P y * posPart (y (.inr 0)) - P.k₁ * y (.inl 0)) =
          P.η * (forceOfInfectionPos P x * posPart (x (.inr 0)) -
            forceOfInfectionPos P y * posPart (y (.inr 0))) -
            P.k₁ * (x (.inl 0) - y (.inl 0)) := by ring
      rw [hsp]; refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hP.η_nonneg, abs_of_nonneg hk₁]
      exact hcomb P.η P.k₁ _ _ hP.η_nonneg hP.η_le_one
        (by dsimp [Ksum]; linarith [hk₂, hk₃, hk₄, hk₅, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
          hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg,
          hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg])
        (hprod_pos (.inr 0)) (abs_nonneg _) (hdx (.inl 0))
    · have hsp : (1 - P.η) * forceOfInfectionPos P x * posPart (x (.inr 0)) - P.k₂ * x (.inl 1) -
          ((1 - P.η) * forceOfInfectionPos P y * posPart (y (.inr 0)) - P.k₂ * y (.inl 1)) =
          (1 - P.η) * (forceOfInfectionPos P x * posPart (x (.inr 0)) -
            forceOfInfectionPos P y * posPart (y (.inr 0))) -
            P.k₂ * (x (.inl 1) - y (.inl 1)) := by ring
      rw [hsp]; refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h1η, abs_of_nonneg hk₂]
      exact hcomb (1 - P.η) P.k₂ _ _ h1η (by linarith [hP.η_nonneg])
        (by dsimp [Ksum]; linarith [hk₁, hk₃, hk₄, hk₅, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
          hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg,
          hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg])
        (hprod_pos (.inr 0)) (abs_nonneg _) (hdx (.inl 1))
    · have hsp : P.ϕ * (1 - P.ρ) * forceOfInfectionPos P x * posPart (x (.inr 1)) -
          P.k₃ * x (.inl 2) -
          (P.ϕ * (1 - P.ρ) * forceOfInfectionPos P y * posPart (y (.inr 1)) -
            P.k₃ * y (.inl 2)) =
          P.ϕ * (1 - P.ρ) * (forceOfInfectionPos P x * posPart (x (.inr 1)) -
            forceOfInfectionPos P y * posPart (y (.inr 1))) -
            P.k₃ * (x (.inl 2) - y (.inl 2)) := by ring
      rw [hsp]; refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hP.ϕ_nonneg, abs_of_nonneg h1ρ,
        abs_of_nonneg hk₃]
      exact hcomb (P.ϕ * (1 - P.ρ)) P.k₃ _ _ (mul_nonneg hP.ϕ_nonneg h1ρ)
        (by nlinarith [hP.ϕ_nonneg, hP.ϕ_le_one, hP.ρ_nonneg, hP.ρ_le_one])
        (by dsimp [Ksum]; linarith [hk₁, hk₂, hk₄, hk₅, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
          hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg,
          hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg])
        (hprod_pos (.inr 1)) (abs_nonneg _) (hdx (.inl 2))
    · have hsp : (1 - P.ϕ) * (1 - P.ρ) * forceOfInfectionPos P x * posPart (x (.inr 1)) -
          P.k₄ * x (.inl 3) -
          ((1 - P.ϕ) * (1 - P.ρ) * forceOfInfectionPos P y * posPart (y (.inr 1)) -
            P.k₄ * y (.inl 3)) =
          (1 - P.ϕ) * (1 - P.ρ) * (forceOfInfectionPos P x * posPart (x (.inr 1)) -
            forceOfInfectionPos P y * posPart (y (.inr 1))) -
            P.k₄ * (x (.inl 3) - y (.inl 3)) := by ring
      rw [hsp]; refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1ϕ, abs_of_nonneg h1ρ, abs_of_nonneg hk₄]
      exact hcomb ((1 - P.ϕ) * (1 - P.ρ)) P.k₄ _ _ (mul_nonneg h1ϕ h1ρ)
        (by nlinarith [hP.ϕ_nonneg, hP.ϕ_le_one, hP.ρ_nonneg, hP.ρ_le_one])
        (by dsimp [Ksum]; linarith [hk₁, hk₂, hk₃, hk₅, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
          hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg,
          hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg])
        (hprod_pos (.inr 1)) (abs_nonneg _) (hdx (.inl 3))
    · have hsp : P.Λ - (forceOfInfectionPos P x + P.σ + P.μ) * x (.inr 0) +
          P.φ * posPart (x (.inr 3)) -
          (P.Λ - (forceOfInfectionPos P y + P.σ + P.μ) * y (.inr 0) +
            P.φ * posPart (y (.inr 3))) =
          -(forceOfInfectionPos P x * x (.inr 0) - forceOfInfectionPos P y * y (.inr 0)) -
            (P.σ + P.μ) * (x (.inr 0) - y (.inr 0)) +
            P.φ * (posPart (x (.inr 3)) - posPart (y (.inr 3))) := by ring
      rw [hsp]
      have h1 := abs_add_le
        (-(forceOfInfectionPos P x * x (.inr 0) - forceOfInfectionPos P y * y (.inr 0)) -
          (P.σ + P.μ) * (x (.inr 0) - y (.inr 0)))
        (P.φ * (posPart (x (.inr 3)) - posPart (y (.inr 3))))
      have h2 := abs_sub
        (-(forceOfInfectionPos P x * x (.inr 0) - forceOfInfectionPos P y * y (.inr 0)))
        ((P.σ + P.μ) * (x (.inr 0) - y (.inr 0)))
      rw [abs_neg, abs_mul, abs_of_nonneg (add_nonneg hP.σ_nonneg hP.μ_pos.le)] at h2
      rw [abs_mul, abs_of_nonneg hP.φ_nonneg] at h1
      have h3 := hprod_raw (.inr 0); have h4 := hdx (.inr 0); have h5 := hdp (.inr 3)
      have hK_ge : P.σ + P.μ + P.φ ≤ Ksum := by
        dsimp [Ksum]
        linarith [hk₁, hk₂, hk₃, hk₄, hk₅, hω, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg,
          hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
      have hle1 : (P.σ + P.μ) * |x (.inr 0) - y (.inr 0)| ≤ (P.σ + P.μ) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left h4 (add_nonneg hP.σ_nonneg hP.μ_pos.le)
      have hle2 : P.φ * |posPart (x (.inr 3)) - posPart (y (.inr 3))| ≤ P.φ * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left h5 hP.φ_nonneg
      have hle3 : (P.σ + P.μ + P.φ) * ‖x - y‖ ≤ Ksum * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hK_ge hnn
      dsimp [L_r]; linarith only [h1, h2, h3, hle1, hle2, hle3]
    · have hsp : P.σ * posPart (x (.inr 0)) -
          ((1 - P.ρ) * forceOfInfectionPos P x + P.μ) * x (.inr 1) +
          (P.ω - P.φ) * posPart (x (.inr 3)) -
          (P.σ * posPart (y (.inr 0)) -
            ((1 - P.ρ) * forceOfInfectionPos P y + P.μ) * y (.inr 1) +
            (P.ω - P.φ) * posPart (y (.inr 3))) =
          P.σ * (posPart (x (.inr 0)) - posPart (y (.inr 0))) -
            (1 - P.ρ) * (forceOfInfectionPos P x * x (.inr 1) -
              forceOfInfectionPos P y * y (.inr 1)) -
            P.μ * (x (.inr 1) - y (.inr 1)) +
            (P.ω - P.φ) * (posPart (x (.inr 3)) - posPart (y (.inr 3))) := by ring
      rw [hsp]
      have h1 := abs_add_le
        (P.σ * (posPart (x (.inr 0)) - posPart (y (.inr 0))) -
          (1 - P.ρ) * (forceOfInfectionPos P x * x (.inr 1) -
            forceOfInfectionPos P y * y (.inr 1)) -
          P.μ * (x (.inr 1) - y (.inr 1)))
        ((P.ω - P.φ) * (posPart (x (.inr 3)) - posPart (y (.inr 3))))
      have h2 := abs_sub
        (P.σ * (posPart (x (.inr 0)) - posPart (y (.inr 0))) -
          (1 - P.ρ) * (forceOfInfectionPos P x * x (.inr 1) -
            forceOfInfectionPos P y * y (.inr 1)))
        (P.μ * (x (.inr 1) - y (.inr 1)))
      have h3 := abs_sub
        (P.σ * (posPart (x (.inr 0)) - posPart (y (.inr 0))))
        ((1 - P.ρ) * (forceOfInfectionPos P x * x (.inr 1) -
          forceOfInfectionPos P y * y (.inr 1)))
      rw [abs_mul, abs_of_nonneg hωφ] at h1
      rw [abs_mul, abs_of_nonneg hP.μ_pos.le] at h2
      rw [abs_mul, abs_mul, abs_of_nonneg hP.σ_nonneg, abs_of_nonneg h1ρ] at h3
      have h4 := hdp (.inr 0); have h5 := hprod_raw (.inr 1)
      have h6 := hdx (.inr 1); have h7 := hdp (.inr 3)
      have hK_ge : P.σ + P.μ + (P.ω - P.φ) ≤ Ksum := by
        dsimp [Ksum]
        linarith [hk₁, hk₂, hk₃, hk₄, hk₅, hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg,
          hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
      have hle1 : P.σ * |posPart (x (.inr 0)) - posPart (y (.inr 0))| ≤ P.σ * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left h4 hP.σ_nonneg
      have hle2 : (1 - P.ρ) * |forceOfInfectionPos P x * x (.inr 1) -
          forceOfInfectionPos P y * y (.inr 1)| ≤ (LamLip * R + LamMax) * ‖x - y‖ := by
        calc (1 - P.ρ) * |forceOfInfectionPos P x * x (.inr 1) -
              forceOfInfectionPos P y * y (.inr 1)|
            ≤ (1 - P.ρ) * ((LamLip * R + LamMax) * ‖x - y‖) := mul_le_mul_of_nonneg_left h5 h1ρ
          _ ≤ 1 * ((LamLip * R + LamMax) * ‖x - y‖) :=
              mul_le_mul_of_nonneg_right (by linarith [hP.ρ_nonneg])
                (mul_nonneg (add_nonneg (mul_nonneg hLamLip_nn hR) hLamMax_nn) hnn)
          _ = (LamLip * R + LamMax) * ‖x - y‖ := one_mul _
      have hle3 : P.μ * |x (.inr 1) - y (.inr 1)| ≤ P.μ * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left h6 hP.μ_pos.le
      have hle4 : (P.ω - P.φ) * |posPart (x (.inr 3)) - posPart (y (.inr 3))| ≤
          (P.ω - P.φ) * ‖x - y‖ := mul_le_mul_of_nonneg_left h7 hωφ
      have hle5 : (P.σ + P.μ + (P.ω - P.φ)) * ‖x - y‖ ≤ Ksum * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right hK_ge hnn
      dsimp [L_r]; linarith only [h1, h2, h3, hle1, hle2, hle3, hle4, hle5]
    · have hsp : P.θ * posPart (x (.inl 0)) + P.θ₁ * posPart (x (.inl 2)) +
          P.ε * posPart (x (.inl 1)) + P.ε₁ * posPart (x (.inl 3)) - P.k₅ * x (.inr 2) -
          (P.θ * posPart (y (.inl 0)) + P.θ₁ * posPart (y (.inl 2)) +
            P.ε * posPart (y (.inl 1)) + P.ε₁ * posPart (y (.inl 3)) - P.k₅ * y (.inr 2)) =
          P.θ * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
            P.θ₁ * (posPart (x (.inl 2)) - posPart (y (.inl 2))) +
            P.ε * (posPart (x (.inl 1)) - posPart (y (.inl 1))) +
            P.ε₁ * (posPart (x (.inl 3)) - posPart (y (.inl 3))) -
            P.k₅ * (x (.inr 2) - y (.inr 2)) := by ring
      rw [hsp]
      have h1 := abs_sub
        (P.θ * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
          P.θ₁ * (posPart (x (.inl 2)) - posPart (y (.inl 2))) +
          P.ε * (posPart (x (.inl 1)) - posPart (y (.inl 1))) +
          P.ε₁ * (posPart (x (.inl 3)) - posPart (y (.inl 3))))
        (P.k₅ * (x (.inr 2) - y (.inr 2)))
      have h2 := abs_add_le
        (P.θ * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
          P.θ₁ * (posPart (x (.inl 2)) - posPart (y (.inl 2))) +
          P.ε * (posPart (x (.inl 1)) - posPart (y (.inl 1))))
        (P.ε₁ * (posPart (x (.inl 3)) - posPart (y (.inl 3))))
      have h3 := abs_add_le
        (P.θ * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
          P.θ₁ * (posPart (x (.inl 2)) - posPart (y (.inl 2))))
        (P.ε * (posPart (x (.inl 1)) - posPart (y (.inl 1))))
      have h4 := abs_add_le (P.θ * (posPart (x (.inl 0)) - posPart (y (.inl 0))))
        (P.θ₁ * (posPart (x (.inl 2)) - posPart (y (.inl 2))))
      rw [abs_mul, abs_of_nonneg hk₅] at h1
      rw [abs_mul, abs_of_nonneg hP.ε₁_nonneg] at h2
      rw [abs_mul, abs_of_nonneg hP.ε_nonneg] at h3
      rw [abs_mul, abs_mul, abs_of_nonneg hP.θ_nonneg, abs_of_nonneg hP.θ₁_nonneg] at h4
      have hK_ge : P.θ + P.θ₁ + P.ε + P.ε₁ + P.k₅ ≤ Ksum := by
        dsimp [Ksum]
        linarith [hk₁, hk₂, hk₃, hk₄, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
          hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
      have hle0 := mul_le_mul_of_nonneg_left (hdp (.inl 0)) hP.θ_nonneg
      have hle1 := mul_le_mul_of_nonneg_left (hdp (.inl 2)) hP.θ₁_nonneg
      have hle2 := mul_le_mul_of_nonneg_left (hdp (.inl 1)) hP.ε_nonneg
      have hle3 := mul_le_mul_of_nonneg_left (hdp (.inl 3)) hP.ε₁_nonneg
      have hle4 := mul_le_mul_of_nonneg_left (hdx (.inr 2)) hk₅
      have hle5 := mul_le_mul_of_nonneg_right hK_ge hnn
      have hLam_nn : 0 ≤ (LamLip * R + LamMax) * ‖x - y‖ :=
        mul_nonneg (add_nonneg (mul_nonneg hLamLip_nn hR) hLamMax_nn) hnn
      dsimp [L_r]
      linarith only [h1, h2, h3, h4, hle0, hle1, hle2, hle3, hle4, hle5, hLam_nn]
    · have hsp : P.γ₁ * posPart (x (.inl 0)) + P.γ₂ * posPart (x (.inl 1)) +
          P.γ₃ * posPart (x (.inr 2)) + P.γ₄ * posPart (x (.inl 2)) +
          P.γ₅ * posPart (x (.inl 3)) - (P.ω + P.μ) * x (.inr 3) -
          (P.γ₁ * posPart (y (.inl 0)) + P.γ₂ * posPart (y (.inl 1)) +
            P.γ₃ * posPart (y (.inr 2)) + P.γ₄ * posPart (y (.inl 2)) +
            P.γ₅ * posPart (y (.inl 3)) - (P.ω + P.μ) * y (.inr 3)) =
          P.γ₁ * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
            P.γ₂ * (posPart (x (.inl 1)) - posPart (y (.inl 1))) +
            P.γ₃ * (posPart (x (.inr 2)) - posPart (y (.inr 2))) +
            P.γ₄ * (posPart (x (.inl 2)) - posPart (y (.inl 2))) +
            P.γ₅ * (posPart (x (.inl 3)) - posPart (y (.inl 3))) -
            (P.ω + P.μ) * (x (.inr 3) - y (.inr 3)) := by ring
      rw [hsp]
      have h1 := abs_sub
        (P.γ₁ * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
          P.γ₂ * (posPart (x (.inl 1)) - posPart (y (.inl 1))) +
          P.γ₃ * (posPart (x (.inr 2)) - posPart (y (.inr 2))) +
          P.γ₄ * (posPart (x (.inl 2)) - posPart (y (.inl 2))) +
          P.γ₅ * (posPart (x (.inl 3)) - posPart (y (.inl 3))))
        ((P.ω + P.μ) * (x (.inr 3) - y (.inr 3)))
      have h2 := abs_add_le
        (P.γ₁ * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
          P.γ₂ * (posPart (x (.inl 1)) - posPart (y (.inl 1))) +
          P.γ₃ * (posPart (x (.inr 2)) - posPart (y (.inr 2))) +
          P.γ₄ * (posPart (x (.inl 2)) - posPart (y (.inl 2))))
        (P.γ₅ * (posPart (x (.inl 3)) - posPart (y (.inl 3))))
      have h3 := abs_add_le
        (P.γ₁ * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
          P.γ₂ * (posPart (x (.inl 1)) - posPart (y (.inl 1))) +
          P.γ₃ * (posPart (x (.inr 2)) - posPart (y (.inr 2))))
        (P.γ₄ * (posPart (x (.inl 2)) - posPart (y (.inl 2))))
      have h4 := abs_add_le
        (P.γ₁ * (posPart (x (.inl 0)) - posPart (y (.inl 0))) +
          P.γ₂ * (posPart (x (.inl 1)) - posPart (y (.inl 1))))
        (P.γ₃ * (posPart (x (.inr 2)) - posPart (y (.inr 2))))
      have h5 := abs_add_le (P.γ₁ * (posPart (x (.inl 0)) - posPart (y (.inl 0))))
        (P.γ₂ * (posPart (x (.inl 1)) - posPart (y (.inl 1))))
      rw [abs_mul, abs_of_nonneg (add_nonneg hω hP.μ_pos.le)] at h1
      rw [abs_mul, abs_of_nonneg hP.γ₅_nonneg] at h2
      rw [abs_mul, abs_of_nonneg hP.γ₄_nonneg] at h3
      rw [abs_mul, abs_of_nonneg hP.γ₃_nonneg] at h4
      rw [abs_mul, abs_mul, abs_of_nonneg hP.γ₁_nonneg, abs_of_nonneg hP.γ₂_nonneg] at h5
      have hK_ge : P.γ₁ + P.γ₂ + P.γ₃ + P.γ₄ + P.γ₅ + (P.ω + P.μ) ≤ Ksum := by
        dsimp [Ksum]
        linarith [hk₁, hk₂, hk₃, hk₄, hk₅, hP.σ_nonneg, hP.φ_nonneg,
          hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg]
      have hle0 := mul_le_mul_of_nonneg_left (hdp (.inl 0)) hP.γ₁_nonneg
      have hle1 := mul_le_mul_of_nonneg_left (hdp (.inl 1)) hP.γ₂_nonneg
      have hle2 := mul_le_mul_of_nonneg_left (hdp (.inr 2)) hP.γ₃_nonneg
      have hle3 := mul_le_mul_of_nonneg_left (hdp (.inl 2)) hP.γ₄_nonneg
      have hle4 := mul_le_mul_of_nonneg_left (hdp (.inl 3)) hP.γ₅_nonneg
      have hle5 := mul_le_mul_of_nonneg_left (hdx (.inr 3)) (add_nonneg hω hP.μ_pos.le)
      have hle6 := mul_le_mul_of_nonneg_right hK_ge hnn
      have hLam_nn : 0 ≤ (LamLip * R + LamMax) * ‖x - y‖ :=
        mul_nonneg (add_nonneg (mul_nonneg hLamLip_nn hR) hLamMax_nn) hnn
      dsimp [L_r]
      linarith only [h1, h2, h3, h4, h5, hle0, hle1, hle2, hle3, hle4, hle5, hle6, hLam_nn]

private lemma field_lip {P : Params} (hP : P.Valid) {c R : ℝ} (hc : 0 < c) (hR : 0 ≤ R) :
    ∃ Lf : ℝ≥0, LipschitzOnWith Lf (field P) {x | c ≤ totalPopulation x ∧ ‖x‖ ≤ R} := by
  let LamMax : ℝ := P.β * ((1 + P.ν + P.ν₁ + P.κ) * R) / c
  let LamLip : ℝ := P.β * (1 + P.ν + P.ν₁ + P.κ) * (16 * R) / c ^ 2
  have hC : 0 ≤ 1 + P.ν + P.ν₁ + P.κ := by
    linarith [hP.ν_nonneg, hP.ν₁_nonneg, hP.κ_nonneg]
  have hLamMax_nn : 0 ≤ LamMax := by have := hP.β_nonneg; dsimp [LamMax]; positivity
  have hLamLip_nn : 0 ≤ LamLip := by have := hP.β_nonneg; dsimp [LamLip]; positivity
  have h1ρ : 0 ≤ 1 - P.ρ := sub_nonneg.mpr hP.ρ_le_one
  have h1η : 0 ≤ 1 - P.η := sub_nonneg.mpr hP.η_le_one
  have h1ϕ : 0 ≤ 1 - P.ϕ := sub_nonneg.mpr hP.ϕ_le_one
  have hωφ : 0 ≤ P.ω - P.φ := sub_nonneg.mpr hP.φ_le_ω
  have hω : 0 ≤ P.ω := le_trans hP.φ_nonneg hP.φ_le_ω
  have hk₁ : 0 ≤ P.k₁ := by dsimp [Params.k₁]; linarith [hP.θ_nonneg, hP.γ₁_nonneg, hP.μ_pos]
  have hk₂ : 0 ≤ P.k₂ := by
    dsimp [Params.k₂]; linarith [hP.ε_nonneg, hP.γ₂_nonneg, hP.δ_nonneg, hP.μ_pos]
  have hk₃ : 0 ≤ P.k₃ := by dsimp [Params.k₃]; linarith [hP.θ₁_nonneg, hP.γ₄_nonneg, hP.μ_pos]
  have hk₄ : 0 ≤ P.k₄ := by
    dsimp [Params.k₄]; linarith [hP.ε₁_nonneg, hP.γ₅_nonneg, hP.δ₁_nonneg, hP.μ_pos]
  have hk₅ : 0 ≤ P.k₅ := by dsimp [Params.k₅]; linarith [hP.γ₃_nonneg, hP.δ_nonneg, hP.μ_pos]
  let Ksum : ℝ := P.k₁ + P.k₂ + P.k₃ + P.k₄ + P.k₅ + P.σ + P.μ + P.ω + P.φ +
    P.θ + P.θ₁ + P.ε + P.ε₁ + P.γ₁ + P.γ₂ + P.γ₃ + P.γ₄ + P.γ₅
  have hKsum_nn : 0 ≤ Ksum := by
    dsimp [Ksum]
    linarith [hP.σ_nonneg, hP.μ_pos, hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg,
      hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
  let L_r : ℝ := LamLip * R + LamMax + Ksum
  have hL_nn : 0 ≤ L_r := by dsimp [L_r]; linarith [mul_nonneg hLamLip_nn hR]
  have hload_le : ∀ z : Fin 4 ⊕ Fin 4 → ℝ, ‖z‖ ≤ R →
      |infectiousLoad P z| ≤ (1 + P.ν + P.ν₁ + P.κ) * R := by
    intro z hz
    dsimp [infectiousLoad]
    have h0 : |z (.inl 0)| ≤ R := le_trans (abs_coord_le_norm z _) hz
    have h1 : |z (.inl 1)| ≤ R := le_trans (abs_coord_le_norm z _) hz
    have h2 : |z (.inl 2)| ≤ R := le_trans (abs_coord_le_norm z _) hz
    have h3 : |z (.inl 3)| ≤ R := le_trans (abs_coord_le_norm z _) hz
    have htri1 := abs_add_le (z (.inl 1) + P.ν * z (.inl 0) + P.ν₁ * z (.inl 2)) (P.κ * z (.inl 3))
    have htri2 := abs_add_le (z (.inl 1) + P.ν * z (.inl 0)) (P.ν₁ * z (.inl 2))
    have htri3 := abs_add_le (z (.inl 1)) (P.ν * z (.inl 0))
    rw [abs_mul, abs_of_nonneg hP.κ_nonneg] at htri1
    rw [abs_mul, abs_of_nonneg hP.ν₁_nonneg] at htri2
    rw [abs_mul, abs_of_nonneg hP.ν_nonneg] at htri3
    nlinarith [hP.ν_nonneg, hP.ν₁_nonneg, hP.κ_nonneg, h0, h1, h2, h3, htri1, htri2, htri3]
  have hload_sub : ∀ x y : Fin 4 ⊕ Fin 4 → ℝ,
      |infectiousLoad P x - infectiousLoad P y| ≤ (1 + P.ν + P.ν₁ + P.κ) * ‖x - y‖ := by
    intro x y
    have hsplit : infectiousLoad P x - infectiousLoad P y =
        (x (.inl 1) - y (.inl 1)) + P.ν * (x (.inl 0) - y (.inl 0)) +
          P.ν₁ * (x (.inl 2) - y (.inl 2)) + P.κ * (x (.inl 3) - y (.inl 3)) := by
      dsimp [infectiousLoad]; ring
    rw [hsplit]
    have htri1 := abs_add_le
      ((x (.inl 1) - y (.inl 1)) + P.ν * (x (.inl 0) - y (.inl 0)) +
        P.ν₁ * (x (.inl 2) - y (.inl 2))) (P.κ * (x (.inl 3) - y (.inl 3)))
    have htri2 := abs_add_le
      ((x (.inl 1) - y (.inl 1)) + P.ν * (x (.inl 0) - y (.inl 0)))
      (P.ν₁ * (x (.inl 2) - y (.inl 2)))
    have htri3 := abs_add_le (x (.inl 1) - y (.inl 1)) (P.ν * (x (.inl 0) - y (.inl 0)))
    rw [abs_mul, abs_of_nonneg hP.κ_nonneg] at htri1
    rw [abs_mul, abs_of_nonneg hP.ν₁_nonneg] at htri2
    rw [abs_mul, abs_of_nonneg hP.ν_nonneg] at htri3
    have h0 := abs_coord_le_norm (x - y) (.inl 0); have h1 := abs_coord_le_norm (x - y) (.inl 1)
    have h2 := abs_coord_le_norm (x - y) (.inl 2); have h3 := abs_coord_le_norm (x - y) (.inl 3)
    simp only [Pi.sub_apply] at h0 h1 h2 h3
    have hm0 := mul_le_mul_of_nonneg_left h0 hP.ν_nonneg
    have hm2 := mul_le_mul_of_nonneg_left h2 hP.ν₁_nonneg
    have hm3 := mul_le_mul_of_nonneg_left h3 hP.κ_nonneg
    linarith only [h1, hm0, hm2, hm3, htri1, htri2, htri3]
  refine ⟨⟨L_r, hL_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖field P x - field P y‖ ≤ L_r * ‖x - y‖
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (norm_nonneg _))]
  have hx0 : totalPopulation x ≠ 0 := (lt_of_lt_of_le hc hx.1).ne'
  have hy0 : totalPopulation y ≠ 0 := (lt_of_lt_of_le hc hy.1).ne'
  have hlam_x_le : |forceOfInfection P x| ≤ LamMax := by
    rw [forceOfInfection, abs_div, abs_mul, abs_of_nonneg hP.β_nonneg,
      abs_of_pos (lt_of_lt_of_le hc hx.1)]
    have hnum := mul_le_mul_of_nonneg_left (hload_le x hx.2) hP.β_nonneg
    exact le_trans (div_le_div_of_nonneg_left (mul_nonneg hP.β_nonneg (abs_nonneg _)) hc hx.1)
      (div_le_div_of_nonneg_right hnum hc.le)
  have hlam_diff : |forceOfInfection P x - forceOfInfection P y| ≤ LamLip * ‖x - y‖ := by
    have hdiv : forceOfInfection P x - forceOfInfection P y =
        P.β * ((infectiousLoad P x - infectiousLoad P y) * totalPopulation y +
          infectiousLoad P y * (totalPopulation y - totalPopulation x)) /
          (totalPopulation x * totalPopulation y) := by
      dsimp [forceOfInfection]; field_simp [hx0, hy0]; ring
    rw [hdiv, abs_div, abs_of_pos (mul_pos (lt_of_lt_of_le hc hx.1) (lt_of_lt_of_le hc hy.1)),
      abs_mul, abs_of_nonneg hP.β_nonneg]
    have hNy : |totalPopulation y| ≤ 8 * R :=
      le_trans (abs_totalPopulation_le y) (by linarith [hy.2])
    have hnum : |(infectiousLoad P x - infectiousLoad P y) * totalPopulation y +
        infectiousLoad P y * (totalPopulation y - totalPopulation x)| ≤
        (1 + P.ν + P.ν₁ + P.κ) * (16 * R) * ‖x - y‖ := by
      have htri := abs_add_le
        ((infectiousLoad P x - infectiousLoad P y) * totalPopulation y)
        (infectiousLoad P y * (totalPopulation y - totalPopulation x))
      rw [abs_mul, abs_mul, abs_sub_comm (totalPopulation y)] at htri
      have h1 := mul_le_mul (hload_sub x y) hNy (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hload_le y hy.2) (abs_totalPopulation_sub x y) (abs_nonneg _)
        (by positivity)
      linarith
    have hden : c ^ 2 ≤ totalPopulation x * totalPopulation y := by
      rw [sq]; exact mul_le_mul hx.1 hy.1 hc.le (le_trans hc.le hx.1)
    calc P.β * |(infectiousLoad P x - infectiousLoad P y) * totalPopulation y +
          infectiousLoad P y * (totalPopulation y - totalPopulation x)| /
          (totalPopulation x * totalPopulation y)
        ≤ P.β * ((1 + P.ν + P.ν₁ + P.κ) * (16 * R) * ‖x - y‖) /
          (totalPopulation x * totalPopulation y) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum hP.β_nonneg)
            (mul_pos (lt_of_lt_of_le hc hx.1) (lt_of_lt_of_le hc hy.1)).le
      _ ≤ P.β * ((1 + P.ν + P.ν₁ + P.κ) * (16 * R) * ‖x - y‖) / c ^ 2 :=
          div_le_div_of_nonneg_left (by have := hP.β_nonneg; positivity) (sq_pos_of_pos hc) hden
      _ = LamLip * ‖x - y‖ := by dsimp [LamLip]; ring
  have hdx : ∀ i, |x i - y i| ≤ ‖x - y‖ := fun i => abs_coord_le_norm (x - y) i
  have hprod : ∀ i, |forceOfInfection P x * x i - forceOfInfection P y * y i| ≤
      (LamLip * R + LamMax) * ‖x - y‖ := by
    intro i
    have hsp : forceOfInfection P x * x i - forceOfInfection P y * y i =
        forceOfInfection P x * (x i - y i) +
          (forceOfInfection P x - forceOfInfection P y) * y i := by
      ring
    rw [hsp]
    have htri := abs_add_le (forceOfInfection P x * (x i - y i))
      ((forceOfInfection P x - forceOfInfection P y) * y i)
    rw [abs_mul, abs_mul] at htri
    have h1 := mul_le_mul hlam_x_le (hdx i) (abs_nonneg _) hLamMax_nn
    have h2 := mul_le_mul hlam_diff (le_trans (abs_coord_le_norm y i) hy.2) (abs_nonneg _)
      (mul_nonneg hLamLip_nn (norm_nonneg _))
    linarith
  have hnn := norm_nonneg (x - y)
  have hcomb : ∀ a k d1 d2 : ℝ, 0 ≤ a → a ≤ 1 → k ≤ Ksum →
      d1 ≤ (LamLip * R + LamMax) * ‖x - y‖ → 0 ≤ d2 → d2 ≤ ‖x - y‖ →
      a * d1 + k * d2 ≤ L_r * ‖x - y‖ := by
    intro a k d1 d2 ha0 ha1 hk hd1 hd20 hd2
    have h1 : a * d1 ≤ (LamLip * R + LamMax) * ‖x - y‖ := by
      have h1' := mul_le_mul_of_nonneg_right ha1
        (mul_nonneg (add_nonneg (mul_nonneg hLamLip_nn hR) hLamMax_nn) hnn)
      rw [one_mul] at h1'
      exact le_trans (mul_le_mul_of_nonneg_left hd1 ha0) h1'
    have h2 : k * d2 ≤ Ksum * ‖x - y‖ := mul_le_mul hk hd2 hd20 hKsum_nn
    dsimp [L_r]; linarith only [h1, h2]
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  rcases i with i | i <;> fin_cases i <;>
    simp only [field, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · have hsp : P.η * forceOfInfection P x * x (.inr 0) - P.k₁ * x (.inl 0) -
        (P.η * forceOfInfection P y * y (.inr 0) - P.k₁ * y (.inl 0)) =
        P.η * (forceOfInfection P x * x (.inr 0) - forceOfInfection P y * y (.inr 0)) -
          P.k₁ * (x (.inl 0) - y (.inl 0)) := by ring
    rw [hsp]; refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hP.η_nonneg, abs_of_nonneg hk₁]
    exact hcomb P.η P.k₁ _ _ hP.η_nonneg hP.η_le_one
      (by dsimp [Ksum]; linarith [hk₂, hk₃, hk₄, hk₅, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
        hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg,
        hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg])
      (hprod (.inr 0)) (abs_nonneg _) (hdx (.inl 0))
  · have hsp : (1 - P.η) * forceOfInfection P x * x (.inr 0) - P.k₂ * x (.inl 1) -
        ((1 - P.η) * forceOfInfection P y * y (.inr 0) - P.k₂ * y (.inl 1)) =
        (1 - P.η) * (forceOfInfection P x * x (.inr 0) - forceOfInfection P y * y (.inr 0)) -
          P.k₂ * (x (.inl 1) - y (.inl 1)) := by ring
    rw [hsp]; refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h1η, abs_of_nonneg hk₂]
    exact hcomb (1 - P.η) P.k₂ _ _ h1η (by linarith [hP.η_nonneg])
      (by dsimp [Ksum]; linarith [hk₁, hk₃, hk₄, hk₅, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
        hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg,
        hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg])
      (hprod (.inr 0)) (abs_nonneg _) (hdx (.inl 1))
  · have hsp : P.ϕ * (1 - P.ρ) * forceOfInfection P x * x (.inr 1) - P.k₃ * x (.inl 2) -
        (P.ϕ * (1 - P.ρ) * forceOfInfection P y * y (.inr 1) - P.k₃ * y (.inl 2)) =
        P.ϕ * (1 - P.ρ) * (forceOfInfection P x * x (.inr 1) - forceOfInfection P y * y (.inr 1)) -
          P.k₃ * (x (.inl 2) - y (.inl 2)) := by ring
    rw [hsp]; refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hP.ϕ_nonneg, abs_of_nonneg h1ρ,
      abs_of_nonneg hk₃]
    exact hcomb (P.ϕ * (1 - P.ρ)) P.k₃ _ _ (mul_nonneg hP.ϕ_nonneg h1ρ)
      (by nlinarith [hP.ϕ_nonneg, hP.ϕ_le_one, hP.ρ_nonneg, hP.ρ_le_one])
      (by dsimp [Ksum]; linarith [hk₁, hk₂, hk₄, hk₅, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
        hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg,
        hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg])
      (hprod (.inr 1)) (abs_nonneg _) (hdx (.inl 2))
  · have hsp : (1 - P.ϕ) * (1 - P.ρ) * forceOfInfection P x * x (.inr 1) - P.k₄ * x (.inl 3) -
        ((1 - P.ϕ) * (1 - P.ρ) * forceOfInfection P y * y (.inr 1) - P.k₄ * y (.inl 3)) =
        (1 - P.ϕ) * (1 - P.ρ) *
          (forceOfInfection P x * x (.inr 1) - forceOfInfection P y * y (.inr 1)) -
          P.k₄ * (x (.inl 3) - y (.inl 3)) := by ring
    rw [hsp]; refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1ϕ, abs_of_nonneg h1ρ, abs_of_nonneg hk₄]
    exact hcomb ((1 - P.ϕ) * (1 - P.ρ)) P.k₄ _ _ (mul_nonneg h1ϕ h1ρ)
      (by nlinarith [hP.ϕ_nonneg, hP.ϕ_le_one, hP.ρ_nonneg, hP.ρ_le_one])
      (by dsimp [Ksum]; linarith [hk₁, hk₂, hk₃, hk₅, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
        hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg,
        hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg])
      (hprod (.inr 1)) (abs_nonneg _) (hdx (.inl 3))
  · have hsp : P.Λ - (forceOfInfection P x + P.σ + P.μ) * x (.inr 0) + P.φ * x (.inr 3) -
        (P.Λ - (forceOfInfection P y + P.σ + P.μ) * y (.inr 0) + P.φ * y (.inr 3)) =
        -(forceOfInfection P x * x (.inr 0) - forceOfInfection P y * y (.inr 0)) -
          (P.σ + P.μ) * (x (.inr 0) - y (.inr 0)) + P.φ * (x (.inr 3) - y (.inr 3)) := by ring
    rw [hsp]
    have h1 := abs_add_le
      (-(forceOfInfection P x * x (.inr 0) - forceOfInfection P y * y (.inr 0)) -
        (P.σ + P.μ) * (x (.inr 0) - y (.inr 0)))
      (P.φ * (x (.inr 3) - y (.inr 3)))
    have h2 := abs_sub (-(forceOfInfection P x * x (.inr 0) - forceOfInfection P y * y (.inr 0)))
      ((P.σ + P.μ) * (x (.inr 0) - y (.inr 0)))
    rw [abs_neg, abs_mul, abs_of_nonneg (add_nonneg hP.σ_nonneg hP.μ_pos.le)] at h2
    rw [abs_mul, abs_of_nonneg hP.φ_nonneg] at h1
    have h3 := hprod (.inr 0); have h4 := hdx (.inr 0); have h5 := hdx (.inr 3)
    have hK_ge : P.σ + P.μ + P.φ ≤ Ksum := by
      dsimp [Ksum]
      linarith [hk₁, hk₂, hk₃, hk₄, hk₅, hω, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg,
        hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
    have hle1 := mul_le_mul_of_nonneg_left h4 (add_nonneg hP.σ_nonneg hP.μ_pos.le)
    have hle2 := mul_le_mul_of_nonneg_left h5 hP.φ_nonneg
    have hle3 := mul_le_mul_of_nonneg_right hK_ge hnn
    dsimp [L_r]; linarith only [h1, h2, h3, hle1, hle2, hle3]
  · have hsp : P.σ * x (.inr 0) - ((1 - P.ρ) * forceOfInfection P x + P.μ) * x (.inr 1) +
        (P.ω - P.φ) * x (.inr 3) -
        (P.σ * y (.inr 0) - ((1 - P.ρ) * forceOfInfection P y + P.μ) * y (.inr 1) +
          (P.ω - P.φ) * y (.inr 3)) =
        P.σ * (x (.inr 0) - y (.inr 0)) -
          (1 - P.ρ) * (forceOfInfection P x * x (.inr 1) - forceOfInfection P y * y (.inr 1)) -
          P.μ * (x (.inr 1) - y (.inr 1)) + (P.ω - P.φ) * (x (.inr 3) - y (.inr 3)) := by ring
    rw [hsp]
    have h1 := abs_add_le
      (P.σ * (x (.inr 0) - y (.inr 0)) -
        (1 - P.ρ) * (forceOfInfection P x * x (.inr 1) - forceOfInfection P y * y (.inr 1)) -
        P.μ * (x (.inr 1) - y (.inr 1)))
      ((P.ω - P.φ) * (x (.inr 3) - y (.inr 3)))
    have h2 := abs_sub
      (P.σ * (x (.inr 0) - y (.inr 0)) -
        (1 - P.ρ) * (forceOfInfection P x * x (.inr 1) - forceOfInfection P y * y (.inr 1)))
      (P.μ * (x (.inr 1) - y (.inr 1)))
    have h3 := abs_sub (P.σ * (x (.inr 0) - y (.inr 0)))
      ((1 - P.ρ) * (forceOfInfection P x * x (.inr 1) - forceOfInfection P y * y (.inr 1)))
    rw [abs_mul, abs_of_nonneg hωφ] at h1
    rw [abs_mul, abs_of_nonneg hP.μ_pos.le] at h2
    rw [abs_mul, abs_mul, abs_of_nonneg hP.σ_nonneg, abs_of_nonneg h1ρ] at h3
    have h4 := hdx (.inr 0); have h5 := hprod (.inr 1)
    have h6 := hdx (.inr 1); have h7 := hdx (.inr 3)
    have hK_ge : P.σ + P.μ + (P.ω - P.φ) ≤ Ksum := by
      dsimp [Ksum]
      linarith [hk₁, hk₂, hk₃, hk₄, hk₅, hP.φ_nonneg, hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg,
        hP.ε₁_nonneg, hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
    have hle1 := mul_le_mul_of_nonneg_left h4 hP.σ_nonneg
    have hle2 : (1 - P.ρ) * |forceOfInfection P x * x (.inr 1) -
        forceOfInfection P y * y (.inr 1)| ≤ (LamLip * R + LamMax) * ‖x - y‖ := by
      calc (1 - P.ρ) * |forceOfInfection P x * x (.inr 1) -
            forceOfInfection P y * y (.inr 1)|
          ≤ (1 - P.ρ) * ((LamLip * R + LamMax) * ‖x - y‖) := mul_le_mul_of_nonneg_left h5 h1ρ
        _ ≤ 1 * ((LamLip * R + LamMax) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_right (by linarith [hP.ρ_nonneg])
              (mul_nonneg (add_nonneg (mul_nonneg hLamLip_nn hR) hLamMax_nn) hnn)
        _ = (LamLip * R + LamMax) * ‖x - y‖ := one_mul _
    have hle3 := mul_le_mul_of_nonneg_left h6 hP.μ_pos.le
    have hle4 := mul_le_mul_of_nonneg_left h7 hωφ
    have hle5 := mul_le_mul_of_nonneg_right hK_ge hnn
    dsimp [L_r]; linarith only [h1, h2, h3, hle1, hle2, hle3, hle4, hle5]
  · have hsp : P.θ * x (.inl 0) + P.θ₁ * x (.inl 2) + P.ε * x (.inl 1) + P.ε₁ * x (.inl 3) -
        P.k₅ * x (.inr 2) -
        (P.θ * y (.inl 0) + P.θ₁ * y (.inl 2) + P.ε * y (.inl 1) + P.ε₁ * y (.inl 3) -
          P.k₅ * y (.inr 2)) =
        P.θ * (x (.inl 0) - y (.inl 0)) + P.θ₁ * (x (.inl 2) - y (.inl 2)) +
          P.ε * (x (.inl 1) - y (.inl 1)) + P.ε₁ * (x (.inl 3) - y (.inl 3)) -
          P.k₅ * (x (.inr 2) - y (.inr 2)) := by ring
    rw [hsp]
    have h1 := abs_sub
      (P.θ * (x (.inl 0) - y (.inl 0)) + P.θ₁ * (x (.inl 2) - y (.inl 2)) +
        P.ε * (x (.inl 1) - y (.inl 1)) + P.ε₁ * (x (.inl 3) - y (.inl 3)))
      (P.k₅ * (x (.inr 2) - y (.inr 2)))
    have h2 := abs_add_le
      (P.θ * (x (.inl 0) - y (.inl 0)) + P.θ₁ * (x (.inl 2) - y (.inl 2)) +
        P.ε * (x (.inl 1) - y (.inl 1)))
      (P.ε₁ * (x (.inl 3) - y (.inl 3)))
    have h3 := abs_add_le
      (P.θ * (x (.inl 0) - y (.inl 0)) + P.θ₁ * (x (.inl 2) - y (.inl 2)))
      (P.ε * (x (.inl 1) - y (.inl 1)))
    have h4 := abs_add_le (P.θ * (x (.inl 0) - y (.inl 0))) (P.θ₁ * (x (.inl 2) - y (.inl 2)))
    rw [abs_mul, abs_of_nonneg hk₅] at h1
    rw [abs_mul, abs_of_nonneg hP.ε₁_nonneg] at h2
    rw [abs_mul, abs_of_nonneg hP.ε_nonneg] at h3
    rw [abs_mul, abs_mul, abs_of_nonneg hP.θ_nonneg, abs_of_nonneg hP.θ₁_nonneg] at h4
    have hK_ge : P.θ + P.θ₁ + P.ε + P.ε₁ + P.k₅ ≤ Ksum := by
      dsimp [Ksum]
      linarith [hk₁, hk₂, hk₃, hk₄, hP.σ_nonneg, hP.μ_pos, hω, hP.φ_nonneg,
        hP.γ₁_nonneg, hP.γ₂_nonneg, hP.γ₃_nonneg, hP.γ₄_nonneg, hP.γ₅_nonneg]
    have hle0 := mul_le_mul_of_nonneg_left (hdx (.inl 0)) hP.θ_nonneg
    have hle1 := mul_le_mul_of_nonneg_left (hdx (.inl 2)) hP.θ₁_nonneg
    have hle2 := mul_le_mul_of_nonneg_left (hdx (.inl 1)) hP.ε_nonneg
    have hle3 := mul_le_mul_of_nonneg_left (hdx (.inl 3)) hP.ε₁_nonneg
    have hle4 := mul_le_mul_of_nonneg_left (hdx (.inr 2)) hk₅
    have hle5 := mul_le_mul_of_nonneg_right hK_ge hnn
    have hLam_nn : 0 ≤ (LamLip * R + LamMax) * ‖x - y‖ :=
      mul_nonneg (add_nonneg (mul_nonneg hLamLip_nn hR) hLamMax_nn) hnn
    dsimp [L_r]
    linarith only [h1, h2, h3, h4, hle0, hle1, hle2, hle3, hle4, hle5, hLam_nn]
  · have hsp : P.γ₁ * x (.inl 0) + P.γ₂ * x (.inl 1) + P.γ₃ * x (.inr 2) + P.γ₄ * x (.inl 2) +
        P.γ₅ * x (.inl 3) - (P.ω + P.μ) * x (.inr 3) -
        (P.γ₁ * y (.inl 0) + P.γ₂ * y (.inl 1) + P.γ₃ * y (.inr 2) + P.γ₄ * y (.inl 2) +
          P.γ₅ * y (.inl 3) - (P.ω + P.μ) * y (.inr 3)) =
        P.γ₁ * (x (.inl 0) - y (.inl 0)) + P.γ₂ * (x (.inl 1) - y (.inl 1)) +
          P.γ₃ * (x (.inr 2) - y (.inr 2)) + P.γ₄ * (x (.inl 2) - y (.inl 2)) +
          P.γ₅ * (x (.inl 3) - y (.inl 3)) - (P.ω + P.μ) * (x (.inr 3) - y (.inr 3)) := by ring
    rw [hsp]
    have h1 := abs_sub
      (P.γ₁ * (x (.inl 0) - y (.inl 0)) + P.γ₂ * (x (.inl 1) - y (.inl 1)) +
        P.γ₃ * (x (.inr 2) - y (.inr 2)) + P.γ₄ * (x (.inl 2) - y (.inl 2)) +
        P.γ₅ * (x (.inl 3) - y (.inl 3)))
      ((P.ω + P.μ) * (x (.inr 3) - y (.inr 3)))
    have h2 := abs_add_le
      (P.γ₁ * (x (.inl 0) - y (.inl 0)) + P.γ₂ * (x (.inl 1) - y (.inl 1)) +
        P.γ₃ * (x (.inr 2) - y (.inr 2)) + P.γ₄ * (x (.inl 2) - y (.inl 2)))
      (P.γ₅ * (x (.inl 3) - y (.inl 3)))
    have h3 := abs_add_le
      (P.γ₁ * (x (.inl 0) - y (.inl 0)) + P.γ₂ * (x (.inl 1) - y (.inl 1)) +
        P.γ₃ * (x (.inr 2) - y (.inr 2)))
      (P.γ₄ * (x (.inl 2) - y (.inl 2)))
    have h4 := abs_add_le
      (P.γ₁ * (x (.inl 0) - y (.inl 0)) + P.γ₂ * (x (.inl 1) - y (.inl 1)))
      (P.γ₃ * (x (.inr 2) - y (.inr 2)))
    have h5 := abs_add_le (P.γ₁ * (x (.inl 0) - y (.inl 0))) (P.γ₂ * (x (.inl 1) - y (.inl 1)))
    rw [abs_mul, abs_of_nonneg (add_nonneg hω hP.μ_pos.le)] at h1
    rw [abs_mul, abs_of_nonneg hP.γ₅_nonneg] at h2
    rw [abs_mul, abs_of_nonneg hP.γ₄_nonneg] at h3
    rw [abs_mul, abs_of_nonneg hP.γ₃_nonneg] at h4
    rw [abs_mul, abs_mul, abs_of_nonneg hP.γ₁_nonneg, abs_of_nonneg hP.γ₂_nonneg] at h5
    have hK_ge : P.γ₁ + P.γ₂ + P.γ₃ + P.γ₄ + P.γ₅ + (P.ω + P.μ) ≤ Ksum := by
      dsimp [Ksum]
      linarith [hk₁, hk₂, hk₃, hk₄, hk₅, hP.σ_nonneg, hP.φ_nonneg,
        hP.θ_nonneg, hP.θ₁_nonneg, hP.ε_nonneg, hP.ε₁_nonneg]
    have hle0 := mul_le_mul_of_nonneg_left (hdx (.inl 0)) hP.γ₁_nonneg
    have hle1 := mul_le_mul_of_nonneg_left (hdx (.inl 1)) hP.γ₂_nonneg
    have hle2 := mul_le_mul_of_nonneg_left (hdx (.inr 2)) hP.γ₃_nonneg
    have hle3 := mul_le_mul_of_nonneg_left (hdx (.inl 2)) hP.γ₄_nonneg
    have hle4 := mul_le_mul_of_nonneg_left (hdx (.inl 3)) hP.γ₅_nonneg
    have hle5 := mul_le_mul_of_nonneg_left (hdx (.inr 3)) (add_nonneg hω hP.μ_pos.le)
    have hle6 := mul_le_mul_of_nonneg_right hK_ge hnn
    have hLam_nn : 0 ≤ (LamLip * R + LamMax) * ‖x - y‖ :=
      mul_nonneg (add_nonneg (mul_nonneg hLamLip_nn hR) hLamMax_nn) hnn
    dsimp [L_r]
    linarith only [h1, h2, h3, h4, h5, hle0, hle1, hle2, hle3, hle4, hle5, hle6, hLam_nn]

/-! ### Positive invariance of local solutions of `fieldPos` -/

private lemma nonneg_of_ode_inflow {a b : ℝ} (hab : a ≤ b) {z r g : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Icc a b))
    (hr_cont : ContinuousOn r (Icc a b))
    (hz_deriv : ∀ t ∈ Ioo a b, HasDerivAt z (g t - r t * z t) t)
    (hg_nn : ∀ t ∈ Ioo a b, 0 ≤ g t)
    (hza : 0 ≤ z a) :
    ∀ t ∈ Icc a b, 0 ≤ z t := by
  let F : ℝ → ℝ := fun t => z t * exp (∫ s in a..t, r s)
  have hI_cont : ContinuousOn (fun t => ∫ s in a..t, r s) (Icc a b) := by
    have hint : IntegrableOn r (uIcc a b) volume := by
      rw [uIcc_of_le hab]; exact hr_cont.integrableOn_Icc
    have := intervalIntegral.continuousOn_primitive_interval hint
    rwa [uIcc_of_le hab] at this
  have hF_cont : ContinuousOn F (Icc a b) := hz_cont.mul (continuous_exp.comp_continuousOn hI_cont)
  have hI_deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun u => ∫ s in a..u, r s) (r t) t := by
    intro t ht
    have h1 : IntervalIntegrable r volume a t :=
      (hr_cont.mono (Icc_subset_Icc le_rfl ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have h2 : ContinuousAt r t :=
      hr_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
    have h3 : StronglyMeasurableAtFilter r (𝓝 t) volume :=
      (hr_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
    exact intervalIntegral.integral_hasDerivAt_right h1 h3 h2
  have hF_mono : MonotoneOn F (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hF_cont ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact ((hz_deriv t ht).mul (hI_deriv t ht).exp).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hd : HasDerivAt F (g t * exp (∫ s in a..t, r s)) t := by
        have h1 := (hz_deriv t ht).mul (hI_deriv t ht).exp
        convert h1 using 1
        ring
      rw [hd.deriv]
      exact mul_nonneg (hg_nn t ht) (exp_pos _).le
  intro t ht
  have hle := hF_mono ⟨le_rfl, hab⟩ ht ht.1
  dsimp [F] at hle
  simp only [intervalIntegral.integral_same, exp_zero, mul_one] at hle
  exact nonneg_of_mul_nonneg_left (le_trans hza hle) (exp_pos _)

private lemma local_solution_invariance {P : Params} (hP : P.Valid) {c₀ : ℝ}
    (_hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ P.Λ / (P.μ + P.δ + P.δ₁))
    {a b : ℝ} (hab : a ≤ b) {α : ℝ → Fin 4 ⊕ Fin 4 → ℝ}
    (hα_cont : ContinuousOn α (Icc a b))
    (hα_deriv : ∀ t ∈ Ioo a b, HasDerivAt α (fieldPos P (α t)) t)
    (hα_Npos : ∀ t ∈ Icc a b, 0 < totalPopulation (α t))
    (hα_a_nn : ∀ i, 0 ≤ α a i)
    (hα_a_low : c₀ ≤ totalPopulation (α a))
    (hα_a_up : totalPopulation (α a) ≤ P.Λ / P.μ) :
    ∀ t ∈ Icc a b, (∀ i, 0 ≤ α t i) ∧
      c₀ ≤ totalPopulation (α t) ∧ totalPopulation (α t) ≤ P.Λ / P.μ := by
  have hlam_cont : ContinuousOn (fun t => forceOfInfectionPos P (α t)) (Icc a b) := by
    have hcoord : ∀ i, ContinuousOn (fun t => α t i) (Icc a b) := fun i =>
      (continuous_apply i).comp_continuousOn hα_cont
    have hpos_c : ∀ i, ContinuousOn (fun t => posPart (α t i)) (Icc a b) := fun i =>
      continuous_max.comp_continuousOn ((hcoord i).prodMk continuousOn_const)
    have hload_c : ContinuousOn (fun t => infectiousLoadPos P (α t)) (Icc a b) :=
      (((hpos_c (.inl 1)).add (continuousOn_const.mul (hpos_c (.inl 0)))).add
        (continuousOn_const.mul (hpos_c (.inl 2)))).add
        (continuousOn_const.mul (hpos_c (.inl 3)))
    have hN_c : ContinuousOn (fun t => totalPopulation (α t)) (Icc a b) := by
      simp only [totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four]
      exact (((((hcoord (.inl 0)).add (hcoord (.inl 1))).add (hcoord (.inl 2))).add
        (hcoord (.inl 3))).add
        ((((hcoord (.inr 0)).add (hcoord (.inr 1))).add (hcoord (.inr 2))).add (hcoord (.inr 3))))
    exact (continuousOn_const.mul hload_c).div hN_c fun t ht => (hα_Npos t ht).ne'
  have hlam_nn : ∀ t ∈ Ioo a b, 0 ≤ forceOfInfectionPos P (α t) := fun t ht =>
    forceOfInfectionPos_nonneg hP (hα_Npos t (Ioo_subset_Icc_self ht)).le
  have hnn : ∀ i, ∀ t ∈ Icc a b, 0 ≤ α t i := by
    intro i
    have hz_c : ContinuousOn (fun t => α t i) (Icc a b) :=
      (continuous_apply i).comp_continuousOn hα_cont
    have hz_d : ∀ t ∈ Ioo a b, HasDerivAt (fun s => α s i) (fieldPos P (α t) i) t := fun t ht =>
      hasDerivAt_pi.1 (hα_deriv t ht) i
    have h1ρ : 0 ≤ 1 - P.ρ := sub_nonneg.mpr hP.ρ_le_one
    have h1η : 0 ≤ 1 - P.η := sub_nonneg.mpr hP.η_le_one
    have h1ϕ : 0 ≤ 1 - P.ϕ := sub_nonneg.mpr hP.ϕ_le_one
    have hωφ : 0 ≤ P.ω - P.φ := sub_nonneg.mpr hP.φ_le_ω
    rcases i with i | i <;> fin_cases i
    · exact nonneg_of_ode_inflow hab hz_c continuousOn_const
        (fun t ht => by simpa [fieldPos] using hz_d t ht)
        (fun t ht => mul_nonneg (mul_nonneg hP.η_nonneg (hlam_nn t ht)) (posPart_nonneg _))
        (hα_a_nn _)
    · exact nonneg_of_ode_inflow hab hz_c continuousOn_const
        (fun t ht => by simpa [fieldPos] using hz_d t ht)
        (fun t ht => mul_nonneg (mul_nonneg h1η (hlam_nn t ht)) (posPart_nonneg _))
        (hα_a_nn _)
    · exact nonneg_of_ode_inflow hab hz_c continuousOn_const
        (fun t ht => by simpa [fieldPos] using hz_d t ht)
        (fun t ht => mul_nonneg (mul_nonneg (mul_nonneg hP.ϕ_nonneg h1ρ) (hlam_nn t ht))
          (posPart_nonneg _))
        (hα_a_nn _)
    · exact nonneg_of_ode_inflow hab hz_c continuousOn_const
        (fun t ht => by simpa [fieldPos] using hz_d t ht)
        (fun t ht => mul_nonneg (mul_nonneg (mul_nonneg h1ϕ h1ρ) (hlam_nn t ht))
          (posPart_nonneg _))
        (hα_a_nn _)
    · exact nonneg_of_ode_inflow hab hz_c
        (r := fun t => forceOfInfectionPos P (α t) + P.σ + P.μ)
        (g := fun t => P.Λ + P.φ * posPart (α t (.inr 3)))
        ((hlam_cont.add continuousOn_const).add continuousOn_const)
        (fun t ht => by
          have hd := hz_d t ht
          simp only [fieldPos, Sum.elim_inr, Matrix.cons_val,
            Fin.zero_eta, Fin.isValue] at hd ⊢
          convert hd using 1; ring)
        (fun t _ => add_nonneg hP.Λ_pos.le (mul_nonneg hP.φ_nonneg (posPart_nonneg _)))
        (hα_a_nn _)
    · exact nonneg_of_ode_inflow hab hz_c
        (r := fun t => (1 - P.ρ) * forceOfInfectionPos P (α t) + P.μ)
        (g := fun t => P.σ * posPart (α t (.inr 0)) + (P.ω - P.φ) * posPart (α t (.inr 3)))
        ((continuousOn_const.mul hlam_cont).add continuousOn_const)
        (fun t ht => by
          have hd := hz_d t ht
          simp only [fieldPos, Sum.elim_inr, Matrix.cons_val,
            Fin.mk_one, Fin.isValue] at hd ⊢
          convert hd using 1; ring)
        (fun t _ => add_nonneg (mul_nonneg hP.σ_nonneg (posPart_nonneg _))
          (mul_nonneg hωφ (posPart_nonneg _)))
        (hα_a_nn _)
    · exact nonneg_of_ode_inflow hab hz_c continuousOn_const
        (fun t ht => by simpa [fieldPos] using hz_d t ht)
        (fun t _ => add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg hP.θ_nonneg (posPart_nonneg _))
          (mul_nonneg hP.θ₁_nonneg (posPart_nonneg _)))
          (mul_nonneg hP.ε_nonneg (posPart_nonneg _)))
          (mul_nonneg hP.ε₁_nonneg (posPart_nonneg _)))
        (hα_a_nn _)
    · exact nonneg_of_ode_inflow hab hz_c continuousOn_const
        (fun t ht => by simpa [fieldPos] using hz_d t ht)
        (fun t _ => add_nonneg (add_nonneg (add_nonneg (add_nonneg
          (mul_nonneg hP.γ₁_nonneg (posPart_nonneg _))
          (mul_nonneg hP.γ₂_nonneg (posPart_nonneg _)))
          (mul_nonneg hP.γ₃_nonneg (posPart_nonneg _)))
          (mul_nonneg hP.γ₄_nonneg (posPart_nonneg _)))
          (mul_nonneg hP.γ₅_nonneg (posPart_nonneg _)))
        (hα_a_nn _)
  have hN_cont : ContinuousOn (fun t => totalPopulation (α t)) (Icc a b) := by
    have hcoord : ∀ i, ContinuousOn (fun t => α t i) (Icc a b) := fun i =>
      (continuous_apply i).comp_continuousOn hα_cont
    simp only [totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four]
    exact (((((hcoord (.inl 0)).add (hcoord (.inl 1))).add (hcoord (.inl 2))).add
      (hcoord (.inl 3))).add
      ((((hcoord (.inr 0)).add (hcoord (.inr 1))).add (hcoord (.inr 2))).add (hcoord (.inr 3))))
  have hN_deriv : ∀ t ∈ Ioo a b, HasDerivAt (fun s => totalPopulation (α s))
      (P.Λ - P.μ * totalPopulation (α t) - P.δ * (α t (.inl 1) + α t (.inr 2)) -
        P.δ₁ * α t (.inl 3)) t := by
    intro t ht
    have hd : HasDerivAt (fun s => totalPopulation (α s)) (∑ i, fieldPos P (α t) i) t :=
      HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 (hα_deriv t ht) i
    rw [fieldPos_eq_field (fun i => hnn i t (Ioo_subset_Icc_self ht)), sum_field] at hd
    exact hd
  have hup : ∀ t ∈ Icc a b, totalPopulation (α t) ≤ P.Λ / P.μ := by
    let g : ℝ → ℝ := fun t => (totalPopulation (α t) - P.Λ / P.μ) * exp (P.μ * t)
    have hg_anti : AntitoneOn g (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
        ((hN_cont.sub continuousOn_const).mul
          (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact (((hN_deriv t ht).sub_const _).mul
          ((hasDerivAt_id t).const_mul P.μ).exp).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hd : HasDerivAt g (-(P.δ * (α t (.inl 1) + α t (.inr 2)) + P.δ₁ * α t (.inl 3)) *
            exp (P.μ * t)) t := by
          have h1 := ((hN_deriv t ht).sub_const (P.Λ / P.μ)).mul
            ((hasDerivAt_id t).const_mul P.μ).exp
          convert h1 using 1
          · funext s; rfl
          · have hμ := hP.μ_pos.ne'
            simp only [id]; field_simp [hμ]; ring
        rw [hd.deriv]
        have hnn1 := hnn (.inl 1) t (Ioo_subset_Icc_self ht)
        have hnn2 := hnn (.inr 2) t (Ioo_subset_Icc_self ht)
        have hnn3 := hnn (.inl 3) t (Ioo_subset_Icc_self ht)
        have hterm : 0 ≤ P.δ * (α t (.inl 1) + α t (.inr 2)) + P.δ₁ * α t (.inl 3) :=
          add_nonneg (mul_nonneg hP.δ_nonneg (add_nonneg hnn1 hnn2))
            (mul_nonneg hP.δ₁_nonneg hnn3)
        nlinarith [exp_pos (P.μ * t)]
    intro t ht
    have hle := hg_anti ⟨le_rfl, hab⟩ ht ht.1
    dsimp [g] at hle
    have ha_le : (totalPopulation (α a) - P.Λ / P.μ) * exp (P.μ * a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hα_a_up) (exp_pos _).le
    have ht_le : totalPopulation (α t) - P.Λ / P.μ ≤ 0 :=
      nonpos_of_mul_nonpos_left (le_trans hle ha_le) (exp_pos _)
    linarith
  have hlow : ∀ t ∈ Icc a b, c₀ ≤ totalPopulation (α t) := by
    let γ : ℝ := P.μ + P.δ + P.δ₁
    have hγ : 0 < γ := by dsimp [γ]; linarith [hP.μ_pos, hP.δ_nonneg, hP.δ₁_nonneg]
    let g : ℝ → ℝ := fun t => (totalPopulation (α t) - c₀) * exp (γ * t)
    have hg_mono : MonotoneOn g (Icc a b) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
        ((hN_cont.sub continuousOn_const).mul
          (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_ ?_
      · intro t ht; rw [interior_Icc] at ht
        exact (((hN_deriv t ht).sub_const _).mul
          ((hasDerivAt_id t).const_mul γ).exp).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht
        have hd : HasDerivAt g ((P.Λ - γ * c₀ +
            P.δ * (totalPopulation (α t) - (α t (.inl 1) + α t (.inr 2))) +
            P.δ₁ * (totalPopulation (α t) - α t (.inl 3))) * exp (γ * t)) t := by
          have h1 := ((hN_deriv t ht).sub_const c₀).mul
            ((hasDerivAt_id t).const_mul γ).exp
          convert h1 using 1
          · funext s; rfl
          · dsimp [γ]; ring
        rw [hd.deriv]
        have hΛγ : 0 ≤ P.Λ - γ * c₀ := by
          have := (le_div_iff₀ hγ).mp hc₀_le; linarith
        have hsum_ge1 : α t (.inl 1) + α t (.inr 2) ≤ totalPopulation (α t) := by
          have hsub : ({.inl 1, .inr 2} : Finset (Fin 4 ⊕ Fin 4)) ⊆ Finset.univ :=
            Finset.subset_univ _
          have := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
            hnn i t (Ioo_subset_Icc_self ht)
          rw [Finset.sum_pair (by decide)] at this
          exact this
        have hsum_ge2 : α t (.inl 3) ≤ totalPopulation (α t) :=
          Finset.single_le_sum (fun i _ => hnn i t (Ioo_subset_Icc_self ht)) (Finset.mem_univ _)
        have hcoef : 0 ≤ P.Λ - γ * c₀ +
            P.δ * (totalPopulation (α t) - (α t (.inl 1) + α t (.inr 2))) +
            P.δ₁ * (totalPopulation (α t) - α t (.inl 3)) :=
          add_nonneg (add_nonneg hΛγ (mul_nonneg hP.δ_nonneg (sub_nonneg.mpr hsum_ge1)))
            (mul_nonneg hP.δ₁_nonneg (sub_nonneg.mpr hsum_ge2))
        exact mul_nonneg hcoef (exp_pos _).le
    intro t ht
    have hge := hg_mono ⟨le_rfl, hab⟩ ht ht.1
    dsimp [g] at hge
    have ha_ge : 0 ≤ (totalPopulation (α a) - c₀) * exp (γ * a) :=
      mul_nonneg (sub_nonneg.mpr hα_a_low) (exp_pos _).le
    have ht_ge : 0 ≤ totalPopulation (α t) - c₀ :=
      nonneg_of_mul_nonneg_left (le_trans ha_ge hge) (exp_pos _)
    linarith
  exact fun t ht => ⟨fun i => hnn i t ht, hlow t ht, hup t ht⟩

/-! ### Theorem 1: Global existence, positive invariance, and uniqueness -/

/-- **Positive invariance and well-posedness.** For admissible parameters and an initial state
`x₀` with nonnegative entries and `0 < N(x₀) ≤ Λ / μ`, there is a solution `x` on `[0, ∞)` with
`x 0 = x₀` whose entries stay nonnegative and whose total population stays at most `Λ / μ`, and
every solution `y` on `[0, ∞)` with `y 0 = x₀` equals `x` on `[0, ∞)`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.1, and Appendix A. -/
theorem exists_unique_solution {P : Params} (hP : P.Valid)
    {x₀ : Fin 4 ⊕ Fin 4 → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) (hN₀ : 0 < totalPopulation x₀)
    (hN₀' : totalPopulation x₀ ≤ P.Λ / P.μ) :
    ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧
      (∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t) ∧
      (∀ t, 0 ≤ t → (∀ i, 0 ≤ x t i) ∧ totalPopulation (x t) ≤ P.Λ / P.μ) ∧
      ∀ y : ℝ → Fin 4 ⊕ Fin 4 → ℝ, y 0 = x₀ → (∀ t, 0 ≤ t → HasDerivAt y (field P (y t)) t) →
        ∀ t, 0 ≤ t → y t = x t := by
  let M : ℝ := P.Λ / P.μ
  have hM : 0 < M := div_pos hP.Λ_pos hP.μ_pos
  let γ : ℝ := P.μ + P.δ + P.δ₁
  have hγ : 0 < γ := by dsimp [γ]; linarith [hP.μ_pos, hP.δ_nonneg, hP.δ₁_nonneg]
  let c₀ : ℝ := min (totalPopulation x₀) (P.Λ / γ)
  have hc₀ : 0 < c₀ := lt_min hN₀ (div_pos hP.Λ_pos hγ)
  have hc₀_le : c₀ ≤ P.Λ / γ := min_le_right _ _
  let rad : ℝ≥0 := ⟨c₀ / 16, by positivity⟩
  let R : ℝ := M + (rad : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨B, hB⟩ := fieldPos_bound hP (c := c₀ / 2) (R := R) (half_pos hc₀) hR
  obtain ⟨L, hL⟩ := fieldPos_lip hP (c := c₀ / 2) (R := R) (half_pos hc₀) hR
  let Δ : ℝ := (rad : ℝ) / ((B : ℝ) + 1)
  have hrad_pos : 0 < (rad : ℝ) := div_pos hc₀ (by norm_num)
  have hΔ : 0 < Δ := div_pos hrad_pos (add_pos_of_nonneg_of_pos B.2 zero_lt_one)
  let U : Set (Fin 4 ⊕ Fin 4 → ℝ) := {y | c₀ / 2 ≤ totalPopulation y ∧ ‖y‖ ≤ R}
  let K : Set (Fin 4 ⊕ Fin 4 → ℝ) :=
    {y | (∀ i, 0 ≤ y i) ∧ c₀ ≤ totalPopulation y ∧ totalPopulation y ≤ M}
  have hK_ball_sub : ∀ y ∈ K, closedBall y (rad : ℝ) ⊆ U := by
    intro y hy z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hy_norm : ‖y‖ ≤ M := by
      rw [pi_norm_le_iff_of_nonneg hM.le]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hy.1 i)]
      exact le_trans (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)) hy.2.2
    refine ⟨?_, ?_⟩
    · have hdiff := abs_totalPopulation_sub z y
      have h1 : totalPopulation y - totalPopulation z ≤ 8 * (rad : ℝ) :=
        le_trans (le_trans (by rw [abs_sub_comm]; exact le_abs_self _) hdiff) (by nlinarith)
      have hrad_eq : (rad : ℝ) = c₀ / 16 := rfl
      rw [hrad_eq] at h1
      linarith [hy.2.1]
    · have htri := norm_add_le y (z - y)
      rw [add_sub_cancel] at htri
      dsimp [R]; linarith
  have hstep_pl : ∀ (t₀ : ℝ) (y : Fin 4 ⊕ Fin 4 → ℝ), y ∈ K →
      ∃ α : ℝ → Fin 4 ⊕ Fin 4 → ℝ, α t₀ = y ∧
        (∀ t ∈ Icc (t₀ - Δ) (t₀ + Δ),
          HasDerivWithinAt α (fieldPos P (α t)) (Icc (t₀ - Δ) (t₀ + Δ)) t) ∧
        (∀ t ∈ Icc (t₀ - Δ) (t₀ + Δ), α t ∈ U) ∧
        (∀ t ∈ Icc t₀ (t₀ + Δ), α t ∈ K) := by
    intro t₀ y hy
    have hpl : IsPicardLindelof (fun _ => fieldPos P)
        (⟨t₀, by linarith, by linarith⟩ : Icc (t₀ - Δ) (t₀ + Δ)) y rad 0 B L := {
      lipschitzOnWith := fun _ _ => hL.mono (hK_ball_sub y hy)
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ z hz =>
        let hzU := hK_ball_sub y hy hz
        hB z hzU.1 hzU.2
      mul_max_le := by
        have hmax : max (t₀ + Δ - t₀) (t₀ - (t₀ - Δ)) = Δ := by
          rw [show t₀ + Δ - t₀ = Δ by ring, show t₀ - (t₀ - Δ) = Δ by ring, max_self]
        rw [hmax]
        change (B : ℝ) * Δ ≤ (rad : ℝ) - (0 : ℝ)
        rw [sub_zero]
        dsimp [Δ]
        have hB1 : (0 : ℝ) < (B : ℝ) + 1 := add_pos_of_nonneg_of_pos B.2 zero_lt_one
        rw [mul_div_assoc', div_le_iff₀ hB1]
        nlinarith [show (0 : ℝ) ≤ (rad : ℝ) from rad.2]
    }
    obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    dsimp only at hα0
    have hα_cont : ContinuousOn α (Icc (t₀ - Δ) (t₀ + Δ)) :=
      fun t ht => (hαd t ht).continuousWithinAt
    have hα_ball : ∀ t ∈ Icc (t₀ - Δ) (t₀ + Δ), α t ∈ closedBall y (rad : ℝ) := by
      intro t ht
      by_cases hle : t₀ ≤ t
      · have hball_r : ∀ s ∈ Icc t₀ t, α s ∈ closedBall y (rad : ℝ) := by
          have hsub : Icc t₀ t ⊆ Icc (t₀ - Δ) (t₀ + Δ) := Icc_subset_Icc (by linarith) ht.2
          have hnorm : ∀ s ∈ Ico t₀ t, ‖α s - y‖ ≤ (rad : ℝ) → ‖fieldPos P (α s)‖ ≤ (B : ℝ) :=
            fun s hs hny =>
              let hz := hK_ball_sub y hy (by rwa [mem_closedBall, dist_eq_norm])
              hB (α s) hz.1 hz.2
          -- Actually use mean value / Gronwall directly via `norm_le_gronwallBound`?
          -- Wait: we need α s ∈ closedBall y rad on Icc (t₀ - Δ) (t₀ + Δ) FIRST.
          -- Let's prove α s ∈ closedBall y rad by contradiction using the first exit time!
          by_contra hnot
          push Not at hnot
          let S_out := {s ∈ Icc t₀ t | (rad : ℝ) < ‖α s - y‖}
          have hne : S_out.Nonempty := by
            obtain ⟨s, hs, hns⟩ := hnot
            exact ⟨s, hs, by simpa [mem_closedBall, dist_eq_norm] using hns⟩
          let s₁ := sInf S_out
          have hs₁_ge : t₀ ≤ s₁ := le_csInf hne fun s hs => hs.1.1
          have hs₁_le : s₁ ≤ t :=
            le_trans (csInf_le ⟨t₀, fun s hs => hs.1.1⟩ hne.some_mem) hne.some_mem.1.2
          have hsub1 : Icc t₀ s₁ ⊆ Icc (t₀ - Δ) (t₀ + Δ) :=
            Icc_subset_Icc (by linarith) (le_trans hs₁_le ht.2)
          have hinside : ∀ s ∈ Ico t₀ s₁, ‖α s - y‖ ≤ (rad : ℝ) := by
            intro s hs
            by_contra hgt; push Not at hgt
            have : s₁ ≤ s :=
              csInf_le ⟨t₀, fun u hu => hu.1.1⟩ ⟨⟨hs.1, le_trans hs.2.le hs₁_le⟩, hgt⟩
            linarith [hs.2]
          have hbd : ∀ s ∈ Ico t₀ s₁, ‖fieldPos P (α s)‖ ≤ 0 * ‖α s - y‖ + (B : ℝ) := by
            intro s hs
            rw [zero_mul, zero_add]
            have hz := hK_ball_sub y hy (by rw [mem_closedBall, dist_eq_norm]; exact hinside s hs)
            exact hB (α s) hz.1 hz.2
          have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0)
            ((hα_cont.mono hsub1).sub continuousOn_const)
            (fun s hs => ((hαd s (hsub1 (Ico_subset_Icc_self hs))).mono_of_mem_nhdsWithin
              (mem_nhdsWithin.mpr ⟨Iio (t₀ + Δ), isOpen_Iio,
                lt_of_lt_of_le hs.2 (le_trans hs₁_le ht.2),
                fun u hu => ⟨by linarith [show s ≤ u from hu.2, hs.1, hΔ], hu.1.le⟩⟩)).sub_const y)
            (by simp only [Pi.sub_apply, hα0, sub_self, norm_zero, le_rfl]) hbd s₁ ⟨hs₁_ge, le_rfl⟩
          rw [gronwallBound, ite_eq_left rfl, zero_add] at hgron
          have hlt_rad : (B : ℝ) * (s₁ - t₀) < (rad : ℝ) := by
            have h1 : s₁ - t₀ ≤ Δ := by linarith [ht.2]
            have h2 : (B : ℝ) * (s₁ - t₀) ≤ (B : ℝ) * Δ :=
              mul_le_mul_of_nonneg_left h1 B.2
            have h3 : (B : ℝ) * Δ < (rad : ℝ) := by
              dsimp [Δ]
              have hB1 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
              rw [mul_div_assoc', div_lt_iff₀ hB1]
              nlinarith [show (0 : ℝ) < (rad : ℝ) by dsimp [rad]; positivity]
            linarith
          have hlt_s₁ : ‖α s₁ - y‖ < (rad : ℝ) := lt_of_le_of_lt hgron hlt_rad
          have hc_s₁ : ContinuousWithinAt (fun s => ‖α s - y‖) (Icc t₀ t) s₁ :=
            ((hα_cont.mono hsub).sub continuousOn_const).norm s₁ ⟨hs₁_ge, hs₁_le⟩
          have hnhds := hc_s₁.tendsto.eventually (gt_mem_nhds hlt_s₁)
          rw [eventually_nhdsWithin_iff] at hnhds
          obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hnhds
          obtain ⟨s, hs_out, hs_lt⟩ := exists_lt_of_csInf_lt hne (show s₁ < s₁ + δ by linarith)
          have hs_ge : s₁ ≤ s := csInf_le ⟨t₀, fun u hu => hu.1.1⟩ hs_out
          have hdist : dist s s₁ < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
          linarith [hδ' hdist hs_out.1, hs_out.2]
        exact hball_r t ⟨hle, le_rfl⟩
      · push Not at hle
        have hball_l : ∀ s ∈ Icc t t₀, α s ∈ closedBall y (rad : ℝ) := by
          by_contra hnot
          push Not at hnot
          let S_out := {s ∈ Icc t t₀ | (rad : ℝ) < ‖α s - y‖}
          have hne : S_out.Nonempty := by
            obtain ⟨s, hs, hns⟩ := hnot
            exact ⟨s, hs, by simpa [mem_closedBall, dist_eq_norm] using hns⟩
          let s₁ := sSup S_out
          have hs₁_ge : t ≤ s₁ :=
            le_trans hne.some_mem.1.1 (le_csSup ⟨t₀, fun s hs => hs.1.2⟩ hne.some_mem)
          have hs₁_le : s₁ ≤ t₀ := csSup_le hne fun s hs => hs.1.2
          have hsub : Icc t t₀ ⊆ Icc (t₀ - Δ) (t₀ + Δ) := Icc_subset_Icc ht.1 (by linarith)
          let β : ℝ → Fin 4 ⊕ Fin 4 → ℝ := fun u => α (t₀ - u) - y
          have hβ_cont : ContinuousOn β (Icc 0 (t₀ - s₁)) := by
            have hmaps : MapsTo (fun u => t₀ - u) (Icc 0 (t₀ - s₁)) (Icc (t₀ - Δ) (t₀ + Δ)) :=
              fun u hu => ⟨by linarith [hu.2, hs₁_ge, ht.1], by linarith [hu.1]⟩
            exact (hα_cont.comp (continuous_const.sub continuous_id).continuousOn hmaps).sub
              continuousOn_const
          have hinside : ∀ u ∈ Ico 0 (t₀ - s₁), ‖β u‖ ≤ (rad : ℝ) := by
            intro u hu
            by_contra hgt; push Not at hgt
            have : t₀ - u ≤ s₁ := le_csSup ⟨t₀, fun s hs => hs.1.2⟩
              ⟨⟨by linarith [hu.2, hs₁_ge], by linarith [hu.1]⟩, hgt⟩
            linarith [hu.2]
          have hβ_deriv : ∀ u ∈ Ico 0 (t₀ - s₁),
              HasDerivWithinAt β (-(fieldPos P (α (t₀ - u)))) (Ici u) u := by
            intro u hu
            have hmem : t₀ - u ∈ Icc (t₀ - Δ) (t₀ + Δ) :=
              ⟨by linarith [hu.2, hs₁_ge, ht.1], by linarith [hu.1]⟩
            have hd1 : HasDerivWithinAt α (fieldPos P (α (t₀ - u))) (Iic (t₀ - u)) (t₀ - u) :=
              (hαd (t₀ - u) hmem).mono_of_mem_nhdsWithin
                (mem_nhdsWithin.mpr ⟨Ioi (t₀ - Δ), isOpen_Ioi,
                  show t₀ - Δ < t₀ - u by linarith [hu.2, hs₁_ge, ht.1],
                  fun w hw => ⟨hw.1.le, by linarith [show w ≤ t₀ - u from hw.2, hu.1, hΔ]⟩⟩)
            have hd2 : HasDerivWithinAt (fun v => t₀ - v) (-1) (Ici u) u := by
              convert ((hasDerivAt_const u t₀).sub (hasDerivAt_id u)).hasDerivWithinAt using 1
              · ext v; rfl
              · ring
            have hmaps : MapsTo (fun v => t₀ - v) (Ici u) (Iic (t₀ - u)) :=
              fun v hv => show t₀ - v ≤ t₀ - u by linarith [show u ≤ v from hv]
            have hd3 := HasDerivWithinAt.scomp u hd1 hd2 hmaps
            simpa [β, Function.comp_def, neg_one_smul] using hd3.sub_const y
          have hbd : ∀ u ∈ Ico 0 (t₀ - s₁), ‖-(fieldPos P (α (t₀ - u)))‖ ≤ 0 * ‖β u‖ + (B : ℝ) := by
            intro u hu
            rw [zero_mul, zero_add, norm_neg]
            have hz := hK_ball_sub y hy (by rw [mem_closedBall, dist_eq_norm]; exact hinside u hu)
            exact hB (α (t₀ - u)) hz.1 hz.2
          have hgron := norm_le_gronwallBound_of_norm_deriv_right_le (δ := 0) hβ_cont hβ_deriv
            (by simp only [β, sub_zero, hα0, sub_self, norm_zero, le_rfl])
            hbd (t₀ - s₁) ⟨by linarith [hs₁_le], le_rfl⟩
          rw [gronwallBound, ite_eq_left rfl, zero_add, sub_zero] at hgron
          simp only [β, sub_sub_cancel] at hgron
          have hlt_rad : (B : ℝ) * (t₀ - s₁) < (rad : ℝ) := by
            have h1 : t₀ - s₁ ≤ Δ := by linarith [ht.1]
            have h2 : (B : ℝ) * (t₀ - s₁) ≤ (B : ℝ) * Δ := mul_le_mul_of_nonneg_left h1 B.2
            have h3 : (B : ℝ) * Δ < (rad : ℝ) := by
              dsimp [Δ]
              have hB1 : (0 : ℝ) < (B : ℝ) + 1 := by positivity
              rw [mul_div_assoc', div_lt_iff₀ hB1]
              nlinarith [show (0 : ℝ) < (rad : ℝ) by dsimp [rad]; positivity]
            linarith
          have hlt_s₁ : ‖α s₁ - y‖ < (rad : ℝ) := lt_of_le_of_lt hgron hlt_rad
          have hc_s₁ : ContinuousWithinAt (fun s => ‖α s - y‖) (Icc t t₀) s₁ :=
            ((hα_cont.mono hsub).sub continuousOn_const).norm s₁ ⟨hs₁_ge, hs₁_le⟩
          have hnhds := hc_s₁.tendsto.eventually (gt_mem_nhds hlt_s₁)
          rw [eventually_nhdsWithin_iff] at hnhds
          obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hnhds
          obtain ⟨s, hs_out, hs_gt⟩ := exists_lt_of_lt_csSup hne (show s₁ - δ < s₁ by linarith)
          have hs_le : s ≤ s₁ := le_csSup ⟨t₀, fun u hu => hu.1.2⟩ hs_out
          have hdist : dist s s₁ < δ := by
            rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
          linarith [hδ' hdist hs_out.1, hs_out.2]
        exact hball_l t ⟨le_rfl, hle.le⟩
    have hα_U : ∀ t ∈ Icc (t₀ - Δ) (t₀ + Δ), α t ∈ U := fun t ht =>
      hK_ball_sub y hy (hα_ball t ht)
    have hα_K : ∀ t ∈ Icc t₀ (t₀ + Δ), α t ∈ K := by
      have hsub : Icc t₀ (t₀ + Δ) ⊆ Icc (t₀ - Δ) (t₀ + Δ) := Icc_subset_Icc (by linarith) le_rfl
      exact local_solution_invariance hP hc₀ hc₀_le (by linarith) (hα_cont.mono hsub)
        (fun t ht => (hαd t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds (by linarith [ht.1]) ht.2))
        (fun t ht => lt_of_lt_of_le (half_pos hc₀) (hα_U t (hsub ht)).1)
        (hα0.symm ▸ hy.1) (hα0.symm ▸ hy.2.1) (hα0.symm ▸ hy.2.2)
    exact ⟨α, hα0, hαd, hα_U, hα_K⟩
  -- Build the sequence of local solutions `α_n` centered at `n * Δ` by recursion on `n : ℕ`.
  choose stepFn hstep_init hstep_deriv hstep_U hstep_K using hstep_pl
  let chain : ℕ → {y : Fin 4 ⊕ Fin 4 → ℝ // y ∈ K} := fun n =>
    Nat.rec ⟨x₀, ⟨hx₀, min_le_left _ _, hN₀'⟩⟩
      (fun k cur => ⟨stepFn ((k : ℝ) * Δ) cur.1 cur.2 (((k : ℝ) + 1) * Δ),
        hstep_K ((k : ℝ) * Δ) cur.1 cur.2 (((k : ℝ) + 1) * Δ)
          ⟨by nlinarith, by rw [add_mul, one_mul]⟩⟩) n
  let α : ℕ → ℝ → Fin 4 ⊕ Fin 4 → ℝ := fun n => stepFn ((n : ℝ) * Δ) (chain n).1 (chain n).2
  have hα_init : ∀ n, α n ((n : ℝ) * Δ) = (chain n).1 := fun n =>
    hstep_init ((n : ℝ) * Δ) (chain n).1 (chain n).2
  have hα_next : ∀ n, α (n + 1) (((n : ℝ) + 1) * Δ) = α n (((n : ℝ) + 1) * Δ) := by
    intro n
    have h1 := hα_init (n + 1)
    push_cast at h1
    exact h1
  have hα_deriv : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * Δ - Δ) ((n : ℝ) * Δ + Δ),
      HasDerivWithinAt (α n) (fieldPos P (α n t)) (Icc ((n : ℝ) * Δ - Δ) ((n : ℝ) * Δ + Δ)) t :=
    fun n => hstep_deriv ((n : ℝ) * Δ) (chain n).1 (chain n).2
  have hα_U : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * Δ - Δ) ((n : ℝ) * Δ + Δ), α n t ∈ U :=
    fun n => hstep_U ((n : ℝ) * Δ) (chain n).1 (chain n).2
  have hα_K : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ), α n t ∈ K := by
    intro n t ht
    rw [add_mul, one_mul] at ht
    exact hstep_K ((n : ℝ) * Δ) (chain n).1 (chain n).2 t ht
  have hα_agree : ∀ n : ℕ, EqOn (α n) (α (n + 1)) (Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ)) := by
    intro n
    have hsub1 : Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ) ⊆
        Icc ((n : ℝ) * Δ - Δ) ((n : ℝ) * Δ + Δ) :=
      Icc_subset_Icc (by linarith) (by rw [add_mul, one_mul])
    have hsub2 : Icc ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ) ⊆
        Icc (((n + 1 : ℕ) : ℝ) * Δ - Δ) (((n + 1 : ℕ) : ℝ) * Δ + Δ) :=
      Icc_subset_Icc (by push_cast; linarith) (by push_cast; linarith)
    refine ODE_solution_unique_of_mem_Icc_left (v := fun _ => fieldPos P) (s := fun _ => U)
      (K := L) (fun _ _ => hL)
      (fun t ht => (hα_deriv n t (hsub1 ht)).continuousWithinAt.mono hsub1)
      (fun t ht => (hα_deriv n t (hsub1 (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi ((n : ℝ) * Δ - Δ), isOpen_Ioi,
          show (n : ℝ) * Δ - Δ < t by linarith [ht.1, hΔ],
          fun u hu => ⟨hu.1.le, le_trans (show u ≤ t from hu.2) (by linarith [ht.2])⟩⟩))
      (fun t ht => hα_U n t (hsub1 (Ioc_subset_Icc_self ht)))
      (fun t ht => (hα_deriv (n + 1) t (hsub2 ht)).continuousWithinAt.mono hsub2)
      (fun t ht => (hα_deriv (n + 1) t (hsub2 (Ioc_subset_Icc_self ht))).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi ((n : ℝ) * Δ), isOpen_Ioi, ht.1,
          fun u hu => ⟨by push_cast; linarith [show (n : ℝ) * Δ < u from hu.1],
            by push_cast; linarith [show u ≤ t from hu.2, ht.2, hΔ]⟩⟩))
      (fun t ht => hα_U (n + 1) t (hsub2 (Ioc_subset_Icc_self ht)))
      (hα_next n).symm
  let x : ℝ → Fin 4 ⊕ Fin 4 → ℝ := fun t => if t < 0 then α 0 t else α ⌊t / Δ⌋₊ t
  have hx_eq_on : ∀ n : ℕ, ∀ t ∈ Ico ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ), x t = α n t := by
    intro n t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    have hfl : ⌊t / Δ⌋₊ = n := by
      rw [Nat.floor_eq_iff (div_nonneg ht0 hΔ.le)]
      exact ⟨(le_div_iff₀ hΔ).mpr ht.1, (div_lt_iff₀ hΔ).mpr ht.2⟩
    simp [x, not_lt.mpr ht0, hfl]
  have hx0 : x 0 = x₀ := by
    have h1 := hx_eq_on 0 0 ⟨by simp, by simpa using hΔ⟩
    rw [h1]
    simpa [chain] using hα_init 0
  have hx_K : ∀ t, 0 ≤ t → x t ∈ K := by
    intro t ht
    set n := ⌊t / Δ⌋₊
    have hmem : t ∈ Ico ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ) :=
      ⟨(le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg ht hΔ.le)),
        (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (t / Δ))⟩
    rw [hx_eq_on n t hmem]
    exact hα_K n t (Ico_subset_Icc_self hmem)
  have hx_deriv : ∀ t, 0 ≤ t → HasDerivAt x (field P (x t)) t := by
    intro t ht
    set n := ⌊t / Δ⌋₊
    have hmem : t ∈ Ico ((n : ℝ) * Δ) (((n : ℝ) + 1) * Δ) :=
      ⟨(le_div_iff₀ hΔ).mp (Nat.floor_le (div_nonneg ht hΔ.le)),
        (div_lt_iff₀ hΔ).mp (Nat.lt_floor_add_one (t / Δ))⟩
    have hfield : fieldPos P (x t) = field P (x t) := fieldPos_eq_field (hx_K t ht).1
    rw [← hfield]
    by_cases hgt : (n : ℝ) * Δ < t
    · have hfeq : x =ᶠ[𝓝 t] α n := by
        filter_upwards [Ioo_mem_nhds hgt hmem.2] with s hs
        exact hx_eq_on n s ⟨hs.1.le, hs.2⟩
      have hd := (hα_deriv n t ⟨by linarith [hmem.1], by linarith [hmem.2]⟩).hasDerivAt
        (Icc_mem_nhds (by linarith [hmem.1]) (by linarith [hmem.2]))
      rw [hx_eq_on n t hmem]
      exact hd.congr_of_eventuallyEq hfeq
    · have ht_eq : t = (n : ℝ) * Δ := le_antisymm (le_of_not_gt hgt) hmem.1
      cases hn : n with
      | zero =>
        have ht0 : t = 0 := by rw [ht_eq, hn]; simp
        subst ht0
        have hfeq : x =ᶠ[𝓝 0] α 0 := by
          filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hΔ) hΔ] with s hs
          by_cases hs0 : s < 0
          · simp [x, hs0]
          · exact hx_eq_on 0 s ⟨by simpa using not_lt.mp hs0, by simpa using hs.2⟩
        have hd := (hα_deriv 0 0 ⟨by simp [hΔ.le], by simp [hΔ.le]⟩).hasDerivAt
          (Icc_mem_nhds (by simp [hΔ]) (by simp [hΔ]))
        have hx0' : x 0 = α 0 0 := hx_eq_on 0 0 ⟨by simp, by simpa using hΔ⟩
        rw [hx0']
        exact hd.congr_of_eventuallyEq hfeq
      | succ k =>
        rw [hn] at ht_eq hmem
        have hfeq : x =ᶠ[𝓝 t] α (k + 1) := by
          filter_upwards [Ioo_mem_nhds (show (k : ℝ) * Δ < t by rw [ht_eq]; push_cast; linarith)
            (show t < ((k + 1 : ℕ) : ℝ) * Δ + Δ by rw [ht_eq]; linarith)] with s hs
          by_cases hsk : s < ((k : ℝ) + 1) * Δ
          · rw [hx_eq_on k s ⟨hs.1.le, hsk⟩]
            exact hα_agree k ⟨hs.1.le, hsk.le⟩
          · push Not at hsk
            exact hx_eq_on (k + 1) s ⟨by push_cast; linarith,
              by push_cast at hs ⊢; linarith [hs.2]⟩
        have hd := (hα_deriv (k + 1) t
            ⟨by rw [ht_eq]; linarith, by rw [ht_eq]; linarith⟩).hasDerivAt
          (Icc_mem_nhds (by rw [ht_eq]; linarith) (by rw [ht_eq]; linarith))
        rw [hx_eq_on (k + 1) t hmem]
        exact hd.congr_of_eventuallyEq hfeq
  refine ⟨x, hx0, hx_deriv, fun t ht => ⟨(hx_K t ht).1, (hx_K t ht).2.2⟩, ?_⟩
  -- Global uniqueness on `[0, ∞)` via local Lipschitzness of `field P` on `U`!
  intro y hy0 hy_deriv
  by_contra hnot
  push Not at hnot
  let S_neq : Set ℝ := {t | 0 ≤ t ∧ y t ≠ x t}
  have hne : S_neq.Nonempty := hnot
  let tstar : ℝ := sInf S_neq
  have htstar0 : 0 ≤ tstar := le_csInf hne fun t ht => ht.1
  have hagree_before : ∀ t ∈ Ico 0 tstar, y t = x t := by
    intro t ht
    by_contra hneq
    have : tstar ≤ t := csInf_le ⟨0, fun u hu => hu.1⟩ ⟨ht.1, hneq⟩
    linarith [ht.2]
  have hy_cont : ContinuousOn y (Ici 0) :=
    fun t ht => (hy_deriv t ht).continuousAt.continuousWithinAt
  have hx_cont : ContinuousOn x (Ici 0) :=
    fun t ht => (hx_deriv t ht).continuousAt.continuousWithinAt
  have hytstar : y tstar = x tstar := by
    by_cases h0 : tstar = 0
    · rw [h0, hy0, hx0]
    · have htstar_pos : 0 < tstar := lt_of_le_of_ne htstar0 (Ne.symm h0)
      have hlim_y : Tendsto y (𝓝[Ioo 0 tstar] tstar) (𝓝 (y tstar)) :=
        (hy_cont tstar htstar0).tendsto.mono_left
          (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
      have hlim_x : Tendsto x (𝓝[Ioo 0 tstar] tstar) (𝓝 (x tstar)) :=
        (hx_cont tstar htstar0).tendsto.mono_left
          (nhdsWithin_mono _ (Ioo_subset_Icc_self.trans Icc_subset_Ici_self))
      have hne_f : NeBot (𝓝[Ioo 0 tstar] tstar) := mem_closure_iff_nhdsWithin_neBot.mp
        ((closure_Ioo (ne_of_lt htstar_pos)).symm ▸ right_mem_Icc.mpr htstar0)
      have hlim_y' : Tendsto x (𝓝[Ioo 0 tstar] tstar) (𝓝 (y tstar)) :=
        hlim_y.congr' (by
          filter_upwards [self_mem_nhdsWithin] with t ht
          exact hagree_before t ⟨ht.1.le, ht.2⟩)
      exact tendsto_nhds_unique hlim_y' hlim_x
  have hxtstar_K : x tstar ∈ K := hx_K tstar htstar0
  have hy_nhds : ∀ᶠ t in 𝓝[Ici 0] tstar, y t ∈ closedBall (x tstar) (rad : ℝ) := by
    have h1 := (hy_cont tstar htstar0).tendsto.eventually
      (closedBall_mem_nhds (y tstar) hrad_pos)
    rwa [hytstar] at h1
  rw [eventually_nhdsWithin_iff] at hy_nhds
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp hy_nhds
  obtain ⟨Lf, hLf⟩ := field_lip hP (half_pos hc₀) hR
  have heq_on : EqOn y x (Icc tstar (tstar + δ / 2)) :=
    ODE_solution_unique_of_mem_Icc_right (v := fun _ => field P) (s := fun _ => U) (K := Lf)
      (fun _ _ => hLf)
      (hy_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htstar0)))
      (fun t ht => (hy_deriv t (le_trans htstar0 ht.1)).hasDerivWithinAt)
      (fun t ht => hK_ball_sub (x tstar) hxtstar_K (hδ'
        (by rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
        (le_trans htstar0 ht.1)))
      (hx_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr htstar0)))
      (fun t ht => (hx_deriv t (le_trans htstar0 ht.1)).hasDerivWithinAt)
      (fun t ht => hK_ball_sub (x t) (hx_K t (le_trans htstar0 ht.1))
        (mem_closedBall_self rad.2))
      hytstar
  obtain ⟨t, ht_neq, ht_lt⟩ := exists_lt_of_csInf_lt hne (show tstar < tstar + δ / 2 by linarith)
  have ht_ge : tstar ≤ t := csInf_le ⟨0, fun u hu => hu.1⟩ ht_neq
  exact ht_neq.2 (heq_on ⟨ht_ge, ht_lt.le⟩)

/-! ### Theorem 2: Backward bifurcation in the `bistableParams` family -/

private noncomputable def bfDet (L : ℝ) : ℝ :=
  61 / 400 + 201 / 400 * L + 3 / 20 * L ^ 2

private noncomputable def bfS (L : ℝ) : ℝ := 2 * (1 / 20 + 11 / 60 * L) / bfDet L

private noncomputable def bfV (L : ℝ) : ℝ := 2 * (3 + 4 / 15 * L) / bfDet L

private noncomputable def bfState (L : ℝ) : Fin 4 ⊕ Fin 4 → ℝ :=
  Sum.elim
    ![L * bfS L, 3 * L * bfS L, 1 / 7 * L * bfV L, 2 / 21 * L * bfV L]
    ![bfS L, bfV L, 3 / 2 * L * bfS L + 5 / 28 * L * bfV L,
      2 * L * bfS L + 1 / 2 * L * bfV L]

private noncomputable def bfBeta (L : ℝ) : ℝ :=
  ((1 + 15 / 2 * L) * (1 / 20 + 11 / 60 * L) + (1 + 11 / 12 * L) * (3 + 4 / 15 * L)) /
    ((11 / 3) * (1 / 20 + 11 / 60 * L) +
      ((1 / 20) * (1 / 7) + (1583 / 98885) * (2 / 21)) * (3 + 4 / 15 * L))

private lemma bfDet_pos {L : ℝ} (hL : 0 ≤ L) : 0 < bfDet L := by
  dsimp [bfDet]; positivity

private lemma bfDen_pos {L : ℝ} (hL : 0 ≤ L) :
    0 < (11 / 3 : ℝ) * (1 / 20 + 11 / 60 * L) +
      ((1 / 20) * (1 / 7) + (1583 / 98885) * (2 / 21)) * (3 + 4 / 15 * L) := by
  positivity

private lemma bfState_zero : bfState 0 = dfe bistableParams := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    norm_num [bfState, bfS, bfV, bfDet, dfe, bistableParams]

private lemma bfState_pos {L : ℝ} (hL : 0 < L) (i : Fin 4 ⊕ Fin 4) : 0 < bfState L i := by
  have hdet := bfDet_pos hL.le
  have hS : 0 < bfS L := div_pos (by positivity) hdet
  have hV : 0 < bfV L := div_pos (by positivity) hdet
  rcases i with i | i <;> fin_cases i <;>
    simp only [bfState, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> positivity

private lemma bf_forceOfInfection {L : ℝ} (hL : 0 < L) :
    forceOfInfection { bistableParams with β := bfBeta L } (bfState L) = L := by
  have hdet := (bfDet_pos hL.le).ne'
  have hden := (bfDen_pos hL.le).ne'
  have hN : totalPopulation (bfState L) =
      2 * ((1 + 15 / 2 * L) * (1 / 20 + 11 / 60 * L) +
        (1 + 11 / 12 * L) * (3 + 4 / 15 * L)) / bfDet L := by
    simp only [totalPopulation, Fintype.sum_sum_type, Fin.sum_univ_four, bfState, bfS, bfV,
      Sum.elim_inl, Sum.elim_inr, Matrix.cons_val]
    field_simp [hdet]
    ring
  have hload : infectiousLoad { bistableParams with β := bfBeta L } (bfState L) =
      2 * L * ((11 / 3) * (1 / 20 + 11 / 60 * L) +
        ((1 / 20) * (1 / 7) + (1583 / 98885) * (2 / 21)) * (3 + 4 / 15 * L)) / bfDet L := by
    simp only [infectiousLoad, bfState, bfS, bfV, bistableParams, Sum.elim_inl, Matrix.cons_val]
    field_simp [hdet]
    ring
  have hN_pos : 0 < totalPopulation (bfState L) := by
    rw [hN]; exact div_pos (by positivity) (bfDet_pos hL.le)
  rw [forceOfInfection, hload, hN]
  change bfBeta L * _ / _ = L
  dsimp [bfBeta]
  have hnum_pos : 0 < (1 + 15 / 2 * L) * (1 / 20 + 11 / 60 * L) +
      (1 + 11 / 12 * L) * (3 + 4 / 15 * L) := by positivity
  field_simp [hdet, hden, hnum_pos.ne']

private lemma bf_field_eq_zero {L : ℝ} (hL : 0 < L) :
    field { bistableParams with β := bfBeta L } (bfState L) = 0 := by
  have hdet := (bfDet_pos hL.le).ne'
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp only [field, bf_forceOfInfection hL, Pi.zero_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    simp only [bfState, bfS, bfV, bfDet, bistableParams, Params.k₁, Params.k₂,
      Params.k₃, Params.k₄, Params.k₅, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val,
      Fin.isValue] <;>
    field_simp [hdet] <;> ring

private lemma bf_reproductionNumber_eq (L : ℝ) :
    reproductionNumber { bistableParams with β := bfBeta L } =
      (248402 / 3619191) * bfBeta L := by
  simp only [reproductionNumber, bistableParams, Params.k₁, Params.k₂, Params.k₃, Params.k₄]
  ring

private lemma bf_reproductionNumber_lt_one {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) :
    reproductionNumber { bistableParams with β := bfBeta L } < 1 := by
  rw [bf_reproductionNumber_eq]
  dsimp [bfBeta]
  have hden := bfDen_pos hL0.le
  rw [mul_div_assoc', div_lt_one hden]
  have hdiff : ((11 / 3 : ℝ) * (1 / 20 + 11 / 60 * L) +
      ((1 / 20) * (1 / 7) + (1583 / 98885) * (2 / 21)) * (3 + 4 / 15 * L)) -
      (248402 / 3619191) * ((1 + 15 / 2 * L) * (1 / 20 + 11 / 60 * L) +
        (1 + 11 / 12 * L) * (3 + 4 / 15 * L)) =
      L * (7766143 / 18095955 - 72409183 / 651454380 * L) := by ring
  have hpos : 0 < L * (7766143 / 18095955 - 72409183 / 651454380 * L) :=
    mul_pos hL0 (by nlinarith)
  linarith

private lemma bf_reproductionNumber_zero :
    reproductionNumber { bistableParams with β := bfBeta 0 } = 1 := by
  rw [bf_reproductionNumber_eq]
  norm_num [bfBeta]

/-- **Backward bifurcation in the `bistableParams` family.** For every `ε > 0` there are a
transmission rate `β` with `1 - ε < R₀ < 1` for `bistableParams` with that `β`, and an
equilibrium of that model whose entries are all positive and whose sup-norm distance to the
disease-free state is less than `ε`.

Source: Tegegn and Terefe, arXiv:2311.18369v3 (2025), Section 3, Theorem 3.7, and Appendix C. -/
theorem backwardBifurcation_bistableParams {ε : ℝ} (hε : 0 < ε) :
    ∃ β : ℝ, 1 - ε < reproductionNumber { bistableParams with β := β } ∧
      reproductionNumber { bistableParams with β := β } < 1 ∧
      ∃ x : Fin 4 ⊕ Fin 4 → ℝ, (∀ i, 0 < x i) ∧ field { bistableParams with β := β } x = 0 ∧
        ‖x - dfe bistableParams‖ < ε := by
  have hdet0 : bfDet 0 ≠ 0 := (bfDet_pos le_rfl).ne'
  have hden0 : (11 / 3 : ℝ) * (1 / 20 + 11 / 60 * 0) +
      ((1 / 20) * (1 / 7) + (1583 / 98885) * (2 / 21)) * (3 + 4 / 15 * 0) ≠ 0 :=
    (bfDen_pos le_rfl).ne'
  have hS_cont : ContinuousAt bfS 0 := by
    unfold bfS bfDet; fun_prop (disch := assumption)
  have hV_cont : ContinuousAt bfV 0 := by
    unfold bfV bfDet; fun_prop (disch := assumption)
  have hx_cont : ContinuousAt bfState 0 := by
    rw [continuousAt_pi]
    intro i
    rcases i with i | i <;> fin_cases i <;>
      simp only [bfState, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      fun_prop (disch := assumption)
  have hR_cont :
      ContinuousAt (fun L => reproductionNumber { bistableParams with β := bfBeta L }) 0 := by
    simp_rw [bf_reproductionNumber_eq]
    unfold bfBeta
    fun_prop (disch := assumption)
  have hR_ev : ∀ᶠ L in 𝓝 (0 : ℝ),
      1 - ε < reproductionNumber { bistableParams with β := bfBeta L } :=
    hR_cont.eventually (lt_mem_nhds (by dsimp only; rw [bf_reproductionNumber_zero]; linarith))
  have hx_ev : ∀ᶠ L in 𝓝 (0 : ℝ), ‖bfState L - dfe bistableParams‖ < ε := by
    have h1 := hx_cont.eventually (Metric.ball_mem_nhds (bfState 0) hε)
    filter_upwards [h1] with L hL
    rwa [dist_eq_norm, bfState_zero] at hL
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hR_ev.and hx_ev)
  let L : ℝ := min (r / 2) 1
  have hL0 : 0 < L := lt_min (half_pos hr) zero_lt_one
  have hL1 : L ≤ 1 := min_le_right _ _
  have hLdist : dist L 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hL0]
    linarith [min_le_left (r / 2) 1]
  obtain ⟨hR_gt, hx_close⟩ := hball hLdist
  exact ⟨bfBeta L, hR_gt, bf_reproductionNumber_lt_one hL0 hL1,
    bfState L, bfState_pos hL0, bf_field_eq_zero hL0, hx_close⟩

end WantedExt.Biology.Epidemiology.LeakyVaccineBackwardBifurcationWanted
