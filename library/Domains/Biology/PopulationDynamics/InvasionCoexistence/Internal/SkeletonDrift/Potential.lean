/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Semigroup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The potential `β log U - ∑ pᵢ log xᵢ` and its generator
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ} {β e : ℝ}

private theorem generator_sum (hd : Regular d) {V : Fin n → (Fin n → ℝ) → ℝ} {z : State n m}
    (hV : ∀ i, ContDiffAt ℝ 2 (V i) (coords z.1)) :
    d.generator (fun _ x => ∑ i, V i x) z = ∑ i, d.generator (fun _ => V i) z := by
  suffices h : ∀ s : Finset (Fin n),
      d.generator (fun _ x => ∑ i ∈ s, V i x) z = ∑ i ∈ s, d.generator (fun _ => V i) z from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using generator_const hd 0 z
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [generator_add hd (hV i) (ContDiffAt.sum fun j _ => hV j), ih]

/- The potential `β log U - ∑ pᵢ log (xᵢ + e)`. -/
noncomputable def potential (U : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) (β e : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  β * Real.log (U x) - ∑ i, p i * Real.log (x i + e)

/- The generator of the potential, as a function of the ratios `aᵢ = xᵢ / (xᵢ + e)`. -/
noncomputable def rate (d : EcologicalCoefficients n m) (U : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ)
    (β : ℝ) (a : Fin n → ℝ) (z : State n m) : ℝ :=
  β * d.generator (fun _ x => Real.log (U x)) z -
    ∑ i, p i * (a i * d.f i z - (d.Γ.transpose * d.Γ) i i * (a i * d.g i z) ^ 2 / 2)

theorem lyapunov_pos (hU : IsLyapunov d U) (x : Fin n → ℝ≥0) : 0 < U (coords x) :=
  one_pos.trans_le (hU.one_le x)

private theorem log_lyapunov_contDiffAt (hU : IsLyapunov d U) (x : Fin n → ℝ≥0) :
    ContDiffAt ℝ 2 (fun y => Real.log (U y)) (coords x) :=
  (hU.smooth x).log (lyapunov_pos hU x).ne'

theorem potential_contDiffAt (hU : IsLyapunov d U) (he : 0 < e) (x : Fin n → ℝ≥0) :
    ContDiffAt ℝ 2 (potential U p β e) (coords x) :=
  (contDiffAt_const.mul (log_lyapunov_contDiffAt hU x)).sub
    (ContDiffAt.sum fun i _ => contDiffAt_const.mul (log_coord_contDiffAt he x i))

private theorem generator_potential (hd : Regular d) (hU : IsLyapunov d U) (he : 0 < e)
    (z : State n m) :
    d.generator (fun _ => potential U p β e) z = rate d U p β (ratio e z) z := by
  have h : potential U p β e =
      fun x => β * Real.log (U x) + ∑ i, -p i * Real.log (x i + e) := by
    funext x
    simp [potential, sub_eq_add_neg]
  rw [h, generator_add hd (contDiffAt_const.mul (log_lyapunov_contDiffAt hU z.1))
    (ContDiffAt.sum fun i _ => contDiffAt_const.mul (log_coord_contDiffAt he z.1 i)),
    generator_const_mul hd (log_lyapunov_contDiffAt hU z.1),
    generator_sum hd fun i => contDiffAt_const.mul (log_coord_contDiffAt he z.1 i)]
  rw [rate, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [generator_const_mul hd (log_coord_contDiffAt he z.1 i), generator_log_coord hd he, neg_mul]

private theorem fderiv_potential (hU : IsLyapunov d U) (he : 0 < e) (x : Fin n → ℝ≥0)
    (i : Fin n) : fderiv ℝ (potential U p β e) (coords x) (Pi.single i 1) =
      β * (fderiv ℝ U (coords x) (Pi.single i 1) / U (coords x)) - p i / (coords x i + e) := by
  have h₁ := (((hU.smooth x).differentiableAt two_ne_zero).hasFDerivAt.log
    (lyapunov_pos hU x).ne').const_mul β
  have h₂ : HasFDerivAt (fun y : Fin n → ℝ => ∑ i, p i * Real.log (y i + e)) _ (coords x) :=
    HasFDerivAt.fun_sum fun j _ => (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ => ℝ) j
      (coords x)).add_const e).log (add_pos_coords he x j).ne').const_mul (p j)
  have h : HasFDerivAt (potential U p β e) _ (coords x) := h₁.fun_sub h₂
  rw [h.fderiv]
  simp [Pi.single_apply, div_eq_inv_mul, mul_comm]

private theorem sum_sq_noise_le (d : EcologicalCoefficients n m) (z : State n m) :
    ∑ i, d.g i z ^ 2 ≤ control d z := by
  unfold control
  rw [Finset.sum_add_distrib]
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (d.f i z)]

/- The covariance form of the potential is at most a multiple of the control, whatever the
regularization. -/
theorem carre_potential_le (hU : IsLyapunov d U) (p : Fin n → ℝ) (β : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ e : ℝ, 0 < e → ∀ z : State n m,
      carre d (potential U p β e) z ≤ C * control d z := by
  obtain ⟨C₁, hC₁, hG⟩ := hU.noise
  let A : ℝ := ∑ k, ∑ i, (d.Γ k i * p i) ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨2 * β ^ 2 * C₁ + 2 * A + 1, by positivity, fun e he z => ?_⟩
  have hu := lyapunov_pos hU z.1
  have hc := one_le_control d z
  let a (k : Fin n) := ∑ i, d.Γ k i *
    ((z.1 i : ℝ) * d.g i z * fderiv ℝ U (coords z.1) (Pi.single i 1))
  let b (k : Fin n) := ∑ i, d.Γ k i * p i * (ratio e z i * d.g i z)
  have h₁ (k : Fin n) : ∑ i, d.Γ k i * ((z.1 i : ℝ) * d.g i z *
      fderiv ℝ (potential U p β e) (coords z.1) (Pi.single i 1)) =
        β / U (coords z.1) * a k - b k := by
    simp only [a, b, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_potential hU he, ratio]
    change _ = _ - d.Γ k i * p i * ((z.1 i : ℝ) / (coords z.1 i + e) * d.g i z)
    ring
  have h₂ (k : Fin n) : b k ^ 2 ≤ (∑ i, (d.Γ k i * p i) ^ 2) * control d z := by
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ => ?_).trans (sum_sq_noise_le d z))
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (ratio_mem he z i).1 (ratio_mem he z i).2)
  have h₃ : ∑ k, a k ^ 2 ≤ C₁ * U (coords z.1) ^ 2 * control d z :=
    (carre_sum_sq d U z).symm.trans_le (hG z)
  rw [carre_sum_sq]
  simp only [h₁]
  calc ∑ k, (β / U (coords z.1) * a k - b k) ^ 2
      ≤ ∑ k, (2 * (β / U (coords z.1)) ^ 2 * a k ^ 2 + 2 * b k ^ 2) :=
        Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (β / U (coords z.1) * a k + b k)]
    _ = 2 * (β / U (coords z.1)) ^ 2 * ∑ k, a k ^ 2 + 2 * ∑ k, b k ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (β / U (coords z.1)) ^ 2 * (C₁ * U (coords z.1) ^ 2 * control d z) +
          2 * (A * control d z) := by
        refine add_le_add (mul_le_mul_of_nonneg_left h₃ (by positivity))
          (mul_le_mul_of_nonneg_left ?_ zero_le_two)
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k _ => h₂ k
    _ = (2 * β ^ 2 * C₁ + 2 * A) * control d z := by
        field_simp
    _ ≤ _ := by nlinarith

/- The generator of `log U` is at most a multiple of `1 / U`, less a multiple of the control. -/
private theorem generator_log_le (hd : Regular d) (hU : IsLyapunov d U) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ z : State n m,
      d.generator (fun _ x => Real.log (U x)) z ≤ C / U (coords z.1) - γ * control d z := by
  obtain ⟨C, γ, hC, hγ, h⟩ := hU.drift
  refine ⟨C, γ, hC, hγ, fun z => ?_⟩
  have hu := lyapunov_pos hU z.1
  rw [generator_comp hd (V := U) (ρ := Real.log) (hU.smooth z.1)
    (Real.contDiffAt_log.mpr hu.ne'), Real.deriv_log', deriv_inv]
  have h₁ : -(U (coords z.1) ^ 2)⁻¹ / 2 * carre d U z ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by
      have : 0 ≤ (U (coords z.1) ^ 2)⁻¹ := by positivity
      linarith) (carre_nonneg d U z)
  have h₂ : (U (coords z.1))⁻¹ * d.generator (fun _ => U) z ≤
      (U (coords z.1))⁻¹ * (C - γ * U (coords z.1) * control d z) :=
    mul_le_mul_of_nonneg_left (h z) (inv_nonneg.mpr hu.le)
  have h₃ : (U (coords z.1))⁻¹ * (C - γ * U (coords z.1) * control d z) =
      C / U (coords z.1) - γ * control d z := by
    field_simp
  linarith

/- For large `β` the drift of `β log U` absorbs the growth of the species and twice the control. -/
theorem rate_le (hd : Regular d) (hU : IsLyapunov d U) (hp : ∀ i, 0 < p i) :
    ∃ β₀ C : ℝ, 0 < β₀ ∧ 0 < C ∧ ∀ β, β₀ ≤ β → ∀ a : Fin n → ℝ, (∀ i, a i ∈ Icc (0 : ℝ) 1) →
      ∀ z : State n m, rate d U p β a z + 2 * control d z ≤ β * C / U (coords z.1) := by
  obtain ⟨C, γ, hC, hγ, h⟩ := generator_log_le hd hU
  let P : ℝ := ∑ i, p i * (1 + |(d.Γ.transpose * d.Γ) i i|)
  have hP : 0 ≤ P := Finset.sum_nonneg fun i _ => mul_nonneg (hp i).le (by positivity)
  refine ⟨(P + 2) / γ, C, by positivity, hC, fun β hβ a ha z => ?_⟩
  have hc := one_le_control d z
  have hβ₀ : 0 < β := lt_of_lt_of_le (by positivity) hβ
  have h₁ : -(∑ i, p i * (a i * d.f i z - (d.Γ.transpose * d.Γ) i i * (a i * d.g i z) ^ 2 / 2)) ≤
      P * control d z := by
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (abs_growth_le d z i (ha i))) (hp i).le
  have h₂ := mul_le_mul_of_nonneg_left (h z) hβ₀.le
  have h₃ : P + 2 ≤ β * γ := (div_le_iff₀ hγ).mp hβ
  have h₄ := mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans hc)
  have h₅ : β * (C / U (coords z.1) - γ * control d z) =
      β * C / U (coords z.1) - β * γ * control d z := by ring
  unfold rate
  linarith

/- The generator of an exponential of the potential. The noise costs a term of second order. -/
theorem generator_exp_le (hd : Regular d) (hU : IsLyapunov d U) (he : 0 < e) {θ C : ℝ}
    (hθ : 0 < θ) {z : State n m} (hC : carre d (potential U p β e) z ≤ C * control d z) :
    d.generator (fun _ x => Real.exp (θ * potential U p β e x)) z ≤
      θ * Real.exp (θ * potential U p β e (coords z.1)) *
        (rate d U p β (ratio e z) z + θ * C * control d z) := by
  have h₁ (s : ℝ) : HasDerivAt (fun s => Real.exp (θ * s)) (θ * Real.exp (θ * s)) s := by
    simpa [mul_comm] using ((hasDerivAt_id s).const_mul θ).exp
  have h₂ : deriv (fun s => Real.exp (θ * s)) = fun s => θ * Real.exp (θ * s) :=
    funext fun s => (h₁ s).deriv
  have h₃ (s : ℝ) : deriv (fun s => θ * Real.exp (θ * s)) s = θ * (θ * Real.exp (θ * s)) :=
    ((h₁ s).const_mul θ).deriv
  rw [generator_comp hd (V := potential U p β e) (ρ := fun s => Real.exp (θ * s))
    (potential_contDiffAt hU he z.1) (contDiffAt_const.mul contDiffAt_id).exp, h₂, h₃,
    generator_potential hd hU he]
  have hE := Real.exp_pos (θ * potential U p β e (coords z.1))
  have h₄ := carre_nonneg d (potential U p β e) z
  have h₅ := mul_le_mul_of_nonneg_left hC (mul_pos hθ (mul_pos hθ hE)).le
  have h₆ := mul_nonneg (mul_pos hθ (mul_pos hθ hE)).le h₄
  nlinarith

theorem continuous_rate (hd : Regular d) (hU : IsLyapunov d U) {a : State n m → Fin n → ℝ}
    (ha : Continuous a) : Continuous fun z => rate d U p β (a z) z := by
  have h₁ : Continuous (d.generator fun _ x => Real.log (U x)) :=
    generator_continuous_of_smooth hd fun _ x => log_lyapunov_contDiffAt hU x
  have h₂ := hd.continuous_drift
  have h₃ := hd.continuous_noise
  have h₄ (i : Fin n) : Continuous fun z => a z i := (continuous_apply i).comp ha
  unfold rate
  fun_prop

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
