/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.Faces
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.SkeletonDrift.Potential
public import Domains.Biology.PopulationDynamics.InvasionCoexistence.Internal.SkeletonDrift.Time

/-!
# Moments of the drift function over bounded times
-/

@[expose] public section

namespace PopulationDynamics.Invasion.EcologicalCoefficients.Internal

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

variable {n m : ℕ} {d : EcologicalCoefficients n m} {K : ℝ≥0 → Kernel (State n m) (State n m)}
  {U : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ} {β e : ℝ}

/- The integrated generator inequality for a proper function `V`, with any continuous bound `B`
of its generator that is bounded above and, below, by a multiple of `V`. -/
private theorem dynkin_le (hd : Regular d) (hK : Solves d K) {V : (Fin n → ℝ) → ℝ}
    (hs : ∀ x : Fin n → ℝ≥0, ContDiffAt ℝ 2 V (coords x)) (h₀ : ∀ x : Fin n → ℝ≥0, 0 ≤ V (coords x))
    (hp : ∀ R : ℝ, ∃ r : ℝ, ∀ x : Fin n → ℝ≥0, r ≤ ‖coords x‖ → R < V (coords x))
    {B : State n m → ℝ} (hB : Continuous B) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hBA : ∀ z, B z ≤ A) (hBV : ∀ z, |B z| ≤ C * V (coords z.1))
    (hL : ∀ z, d.generator (fun _ => V) z ≤ B z) (t : ℝ≥0) (z : State n m) :
    Integrable (fun y : State n m => V (coords y.1)) (K t z) ∧
      (∫ y, V (coords y.1) ∂K t z) ≤ V (coords z.1) + A * t ∧
      (∫ y, V (coords y.1) ∂K t z) ≤
        V (coords z.1) + ∫ s in (0 : ℝ)..(t : ℝ), ∫ y, B y ∂K s.toNNReal z := by
  have hm := fun s => lyapunov_mean hd hK hs h₀ hp hA (fun y => (hL y).trans (hBA y)) s z
  have hi := fun s => (hm s).1
  have hle := fun s => (hm s).2
  refine ⟨hi t, hle t, ?_⟩
  have hBi (s : ℝ≥0) : Integrable B (K s z) :=
    ((hi s).const_mul C).mono' hB.aestronglyMeasurable (.of_forall hBV)
  have hbd : ∀ s ∈ uIoc (0 : ℝ) t, |∫ y, B y ∂K s.toNNReal z| ≤ C * (V (coords z.1) + A * t) := by
    intro s hs
    rw [uIoc_of_le t.coe_nonneg] at hs
    calc |∫ y, B y ∂K s.toNNReal z| ≤ ∫ y, |B y| ∂K s.toNNReal z := abs_integral_le_integral_abs
      _ ≤ ∫ y, C * V (coords y.1) ∂K s.toNNReal z :=
          integral_mono (hBi _).abs ((hi _).const_mul C) hBV
      _ = C * ∫ y, V (coords y.1) ∂K s.toNNReal z := integral_const_mul _ _
      _ ≤ C * (V (coords z.1) + A * t) := by
          refine mul_le_mul_of_nonneg_left ((hle _).trans ?_) hC
          rw [Real.coe_toNNReal _ hs.1.le]
          linarith [mul_le_mul_of_nonneg_left hs.2 hA]
  have hI := intervalIntegrable_time hd hK z hB.measurable hbd
  have h₁ : (∫⁻ s in Ioc (0 : ℝ) t, ∫⁻ y, ENNReal.ofReal (A - B y) ∂K s.toNNReal z) =
      ENNReal.ofReal (A * t - ∫ s in (0 : ℝ)..(t : ℝ), ∫ y, B y ∂K s.toNNReal z) := by
    have h₂ (s : ℝ) : (∫⁻ y, ENNReal.ofReal (A - B y) ∂K s.toNNReal z) =
        ENNReal.ofReal (A - ∫ y, B y ∂K s.toNNReal z) := by
      have := hK.markov s.toNNReal
      have h₄ : Integrable (fun y => A - B y) (K s.toNNReal z) :=
        (integrable_const A).sub (hBi _)
      rw [← ofReal_integral_eq_lintegral_ofReal h₄ (.of_forall fun y => sub_nonneg.mpr (hBA y)),
        integral_sub (integrable_const A) (hBi _)]
      simp
    have h₃ (s : ℝ) : 0 ≤ A - ∫ y, B y ∂K s.toNNReal z := by
      have := hK.markov s.toNNReal
      rw [sub_nonneg]
      simpa using integral_mono (hBi s.toNNReal) (integrable_const A) hBA
    simp only [h₂]
    rw [← ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall h₃),
      ← intervalIntegral.integral_of_le t.coe_nonneg, intervalIntegral.integral_sub (by simp) hI]
    · simp [mul_comm]
    · exact (integrableOn_const (by simp)).sub
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp hI)
  have h₂ := lyapunov_bound hd hK hs h₀ hp (k := fun y => A - B y) (continuous_const.sub hB)
    (fun y => sub_nonneg.mpr (hBA y)) hA (fun y => by linarith [hL y]) t z
  have h₃ : 0 ≤ A * t - ∫ s in (0 : ℝ)..(t : ℝ), ∫ y, B y ∂K s.toNNReal z := by
    rw [sub_nonneg]
    calc (∫ s in (0 : ℝ)..(t : ℝ), ∫ y, B y ∂K s.toNNReal z) ≤ ∫ s in (0 : ℝ)..(t : ℝ), A := by
          refine intervalIntegral.integral_mono t.coe_nonneg hI (by simp) fun s => ?_
          have := hK.markov s.toNNReal
          simpa using integral_mono (hBi s.toNNReal) (integrable_const A) hBA
      _ = A * t := by simp [mul_comm]
  have h₄ : 0 ≤ ∫ y : State n m, V (coords y.1) ∂K t z := integral_nonneg fun y => h₀ y.1
  rw [h₁, ← ofReal_integral_eq_lintegral_ofReal (hi t) (.of_forall fun y : State n m => h₀ y.1),
    ← ENNReal.ofReal_add h₄ h₃, ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (h₀ z.1) (mul_nonneg hA t.coe_nonneg))] at h₂
  linarith

/- The parameters fixed once and for all: `β` is so large that the generator of the potential,
plus twice the control, is at most `c / U`, and that the potential is proper. -/
structure Tuned (d : EcologicalCoefficients n m) (U : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ)
    (β c C : ℝ) : Prop where
  weight_pos : ∀ i, 0 < p i
  beta_pos : 0 < β
  one_le : 1 ≤ c
  carre_pos : 0 < C
  rate_le : ∀ a : Fin n → ℝ, (∀ i, a i ∈ Icc (0 : ℝ) 1) → ∀ z : State n m,
    rate d U p β a z + 2 * control d z ≤ c / U (coords z.1)
  carre_le : ∀ e : ℝ, 0 < e → ∀ z : State n m, carre d (potential U p β e) z ≤ C * control d z
  proper : ∀ r : ℝ, ∃ s : ℝ, ∀ e : ℝ, 0 ≤ e → e ≤ 1 → ∀ x : Fin n → ℝ≥0,
    potential U p β e (coords x) ≤ r → ‖coords x‖ ≤ s

theorem Tuned.c_pos {c C : ℝ} (h : Tuned d U p β c C) : 0 < c := one_pos.trans_le h.one_le

/- The drift function `exp (θ (β log U - ∑ pᵢ log xᵢ))` on the interior, and zero elsewhere. -/
noncomputable def weight (U : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) (β θ : ℝ) : State n m → ℝ :=
  (inner n m).indicator fun z => Real.exp (θ * potential U p β 0 (coords z.1))

/- The generator rate of the potential plus `ε` times the growth control, cut off below at `-M`. -/
noncomputable def cutRate (d : EcologicalCoefficients n m) (U : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ)
    (β ε M : ℝ) (a : Fin n → ℝ) (z : State n m) : ℝ :=
  max (rate d U p β a z + ε * control d z) (-M)

/- The truncated rate is at most `c / U - 1`, so it is negative where `U` is large. -/
theorem cutRate_add_one_le {c C : ℝ} (h : Tuned d U p β c C) (hU : IsLyapunov d U) {ε M : ℝ}
    (hε : ε ≤ 1) (hM : 1 ≤ M) {a : Fin n → ℝ} (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (z : State n m) :
    cutRate d U p β ε M a z + 1 ≤ c / U (coords z.1) := by
  have h₁ := h.rate_le a ha z
  have h₂ := one_le_control d z
  have h₃ : 0 ≤ c / U (coords z.1) := (div_pos h.c_pos (lyapunov_pos hU z.1)).le
  have h₄ : ε * control d z ≤ control d z := mul_le_of_le_one_left (zero_le_one.trans h₂) hε
  rw [← le_sub_iff_add_le]
  exact max_le (by linarith) (by linarith)

private theorem div_lyapunov_le (hU : IsLyapunov d U) {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ≥0) :
    c / U (coords x) ≤ c :=
  div_le_self hc (hU.one_le x)

theorem abs_cutRate_le {c C : ℝ} (h : Tuned d U p β c C) (hU : IsLyapunov d U) {ε M : ℝ}
    (hε : ε ≤ 1) (hM : 1 ≤ M) {a : Fin n → ℝ} (ha : ∀ i, a i ∈ Icc (0 : ℝ) 1) (z : State n m) :
    |cutRate d U p β ε M a z| ≤ max c M := by
  refine abs_le.mpr ⟨(neg_le_neg (le_max_right c M)).trans (le_max_right _ _), ?_⟩
  have h₁ := cutRate_add_one_le h hU hε hM ha z
  have h₂ := div_lyapunov_le hU h.c_pos.le z.1
  linarith [le_max_left c M]

theorem continuous_cutRate (hd : Regular d) (hU : IsLyapunov d U) (p : Fin n → ℝ) (β ε M : ℝ)
    {a : State n m → Fin n → ℝ} (ha : Continuous a) :
    Continuous fun z => cutRate d U p β ε M (a z) z :=
  ((continuous_rate hd hU ha).add (continuous_const.mul (continuous_control hd))).max
    continuous_const

private theorem continuous_ratio (he : 0 < e) : Continuous (ratio (n := n) (m := m) e) := by
  refine continuous_pi fun i => ?_
  have h : Continuous fun z : State n m => (z.1 i : ℝ) :=
    NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_fst)
  exact h.div (h.add continuous_const) fun z => (add_pos_of_nonneg_of_pos (z.1 i).coe_nonneg he).ne'

private theorem continuous_exp_potential (hU : IsLyapunov d U) (p : Fin n → ℝ) (β θ : ℝ)
    (he : 0 < e) :
    Continuous fun y : State n m => Real.exp (θ * potential U p β e (coords y.1)) :=
  Real.continuous_exp.comp (continuous_const.mul
    ((continuous_comp_coords fun x => potential_contDiffAt hU he x).comp continuous_fst))

/- `dynkin_le` for the drift function with its densities raised by `e`, which is proper and `C²` on
the whole orthant. -/
private theorem smooth_dynkin (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) {c C : ℝ}
    (h : Tuned d U p β c C) {θ ε M : ℝ} (hθ : 0 < θ) (hθε : θ * C ≤ ε) (hε : ε ≤ 1)
    (hθβ : θ * β ≤ 1) (hM : 1 ≤ M) (he : 0 < e) (he₁ : e ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ≥0) (z : State n m),
      Integrable (fun y : State n m => Real.exp (θ * potential U p β e (coords y.1))) (K t z) ∧
      (∫ y, Real.exp (θ * potential U p β e (coords y.1)) ∂K t z) ≤
        Real.exp (θ * potential U p β e (coords z.1)) + A * t ∧
      (∫ y, Real.exp (θ * potential U p β e (coords y.1)) ∂K t z) ≤
        Real.exp (θ * potential U p β e (coords z.1)) + ∫ s in (0 : ℝ)..(t : ℝ),
          ∫ y, θ * (Real.exp (θ * potential U p β e (coords y.1)) *
            cutRate d U p β ε M (ratio e y) y) ∂K s.toNNReal z := by
  let V (x : Fin n → ℝ) : ℝ := Real.exp (θ * potential U p β e x)
  have hV (x : Fin n → ℝ≥0) : 0 < V (coords x) := Real.exp_pos _
  have hs (x : Fin n → ℝ≥0) : ContDiffAt ℝ 2 V (coords x) :=
    (contDiffAt_const.mul (potential_contDiffAt hU he x)).exp
  have hp (R : ℝ) : ∃ r : ℝ, ∀ x : Fin n → ℝ≥0, r ≤ ‖coords x‖ → R < V (coords x) := by
    obtain ⟨s, hs⟩ := h.proper (Real.log (max R 1) / θ)
    refine ⟨s + 1, fun x hx => ?_⟩
    have h₁ : Real.log (max R 1) / θ < potential U p β e (coords x) := by
      by_contra! h₂
      linarith [hs e he.le he₁ x h₂]
    rw [div_lt_iff₀ hθ] at h₁
    calc R ≤ max R 1 := le_max_left _ _
      _ = Real.exp (Real.log (max R 1)) := (Real.exp_log (by positivity)).symm
      _ < V (coords x) := Real.exp_lt_exp.mpr (by linarith)
  have hB : Continuous fun y : State n m => θ * (V (coords y.1) *
      cutRate d U p β ε M (ratio e y) y) :=
    continuous_const.mul ((continuous_exp_potential hU p β θ he).mul
      (continuous_cutRate hd hU p β ε M (continuous_ratio he)))
  have hE (x : Fin n → ℝ≥0) :
      V (coords x) ≤ Real.exp (-(θ * ∑ i, p i * Real.log e)) * U (coords x) := by
    have hu := lyapunov_pos hU x
    have h₁ : Real.exp (-(θ * ∑ i, p i * Real.log e)) * U (coords x) =
        Real.exp (-(θ * ∑ i, p i * Real.log e) + Real.log (U (coords x))) := by
      rw [Real.exp_add, Real.exp_log hu]
    rw [h₁]
    refine Real.exp_le_exp.mpr ?_
    have h₂ : ∑ i, p i * Real.log e ≤ ∑ i, p i * Real.log (coords x i + e) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.log_le_log he
        (le_add_of_nonneg_left (x i).coe_nonneg)) (h.weight_pos i).le
    have h₃ := mul_le_mul_of_nonneg_left h₂ hθ.le
    have h₄ := mul_le_mul_of_nonneg_right hθβ (Real.log_nonneg (hU.one_le x))
    unfold potential
    nlinarith
  refine ⟨θ * (Real.exp (-(θ * ∑ i, p i * Real.log e)) * c),
    mul_nonneg hθ.le (mul_nonneg (Real.exp_pos _).le h.c_pos.le), fun t z =>
      dynkin_le hd hK hs (fun x => (hV x).le) hp hB
        (mul_nonneg hθ.le (mul_nonneg (Real.exp_pos _).le h.c_pos.le))
        (C := θ * max c M) (mul_nonneg hθ.le (h.c_pos.le.trans (le_max_left _ _)))
        (fun y => ?_) (fun y => ?_) (fun y => ?_) t z⟩
  · have hu := lyapunov_pos hU y.1
    refine mul_le_mul_of_nonneg_left ?_ hθ.le
    have h₁ : cutRate d U p β ε M (ratio e y) y ≤ c / U (coords y.1) := by
      linarith [cutRate_add_one_le h hU hε hM (ratio_mem he y) y]
    calc V (coords y.1) * cutRate d U p β ε M (ratio e y) y
        ≤ V (coords y.1) * (c / U (coords y.1)) := mul_le_mul_of_nonneg_left h₁ (hV _).le
      _ ≤ Real.exp (-(θ * ∑ i, p i * Real.log e)) * U (coords y.1) * (c / U (coords y.1)) :=
          mul_le_mul_of_nonneg_right (hE _) (div_pos h.c_pos hu).le
      _ = Real.exp (-(θ * ∑ i, p i * Real.log e)) * c := by
          rw [mul_assoc]
          congr 1
          field_simp
  · rw [abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos (hV _), mul_assoc, mul_comm (max c M)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (abs_cutRate_le h hU hε hM (ratio_mem he y) y) (hV _).le) hθ.le
  · refine (generator_exp_le hd hU he hθ (h.carre_le e he y)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hV _).le) hθ.le
    refine le_trans ?_ (le_max_left _ _)
    have h₁ := mul_le_mul_of_nonneg_right hθε (zero_le_one.trans (one_le_control d y))
    linarith

/- Up to a time `T` with `θ c T < 1` the moments stay within a fixed factor, uniformly in `e`. -/
private theorem smooth_moment (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) {c C : ℝ}
    (h : Tuned d U p β c C) {θ : ℝ} (hθ : 0 < θ) (hθC : θ * C ≤ 1) (hθβ : θ * β ≤ 1)
    (he : 0 < e) (he₁ : e ≤ 1) {T : ℝ≥0} (hT : θ * c * T < 1) {t : ℝ≥0} (ht : t ≤ T)
    (z : State n m) :
    (∫ y, Real.exp (θ * potential U p β e (coords y.1)) ∂K t z) ≤
      Real.exp (θ * potential U p β e (coords z.1)) / (1 - θ * c * T) := by
  obtain ⟨A, hA, hD⟩ := smooth_dynkin hd hK hU h hθ hθC le_rfl hθβ h.one_le he he₁
  have hθc : 0 ≤ θ * c := mul_nonneg hθ.le h.c_pos.le
  let v : ℝ := Real.exp (θ * potential U p β e (coords z.1))
  let u (s : ℝ≥0) : ℝ := ∫ y, Real.exp (θ * potential U p β e (coords y.1)) ∂K s z
  have hu₀ (s : ℝ≥0) : 0 ≤ u s := integral_nonneg fun y => (Real.exp_pos _).le
  have hb : BddAbove (u '' Iic T) := by
    refine ⟨v + A * T, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    refine (hD s z).2.1.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hA) _)
    exact_mod_cast hs
  let S : ℝ := sSup (u '' Iic T)
  have hS (s : ℝ≥0) (hs : s ≤ T) : u s ≤ S := le_csSup hb ⟨s, hs, rfl⟩
  have hS₀ : 0 ≤ S := (hu₀ 0).trans (hS 0 bot_le)
  have hstep (s : ℝ≥0) (hs : s ≤ T) : u s ≤ v + θ * c * T * S := by
    refine (hD s z).2.2.trans (add_le_add_right ?_ v)
    refine (Real.le_norm_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const
      (C := θ * c * S) fun r hr => ?_).trans ?_)
    · rw [uIoc_of_le s.coe_nonneg] at hr
      refine (norm_integral_le_integral_norm _).trans ?_
      calc (∫ y, ‖θ * (Real.exp (θ * potential U p β e (coords y.1)) *
              cutRate d U p β 1 c (ratio e y) y)‖ ∂K r.toNNReal z)
          ≤ ∫ y, θ * c * Real.exp (θ * potential U p β e (coords y.1)) ∂K r.toNNReal z := by
            refine integral_mono_of_nonneg (.of_forall fun y => norm_nonneg _)
              ((hD _ z).1.const_mul _) (.of_forall fun y => ?_)
            have h₁ := abs_cutRate_le h hU le_rfl h.one_le (ratio_mem he y) y
            rw [max_self] at h₁
            change ‖_‖ ≤ θ * c * Real.exp (θ * potential U p β e (coords y.1))
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos (Real.exp_pos _),
              mul_assoc θ c, mul_comm c]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le) hθ.le
        _ = θ * c * u r.toNNReal := integral_const_mul _ _
        _ ≤ θ * c * S := by
            refine mul_le_mul_of_nonneg_left (hS _ ?_) hθc
            exact (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans hs
    · rw [sub_zero, abs_of_nonneg s.coe_nonneg, mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) hθc) hS₀
  have h₁ : S ≤ v + θ * c * T * S := by
    refine csSup_le (Set.Nonempty.image u ⟨T, le_rfl⟩) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hstep s hs
  rw [le_div_iff₀ (sub_pos.mpr hT)]
  have h₂ : S * (1 - θ * c * T) ≤ v := by linarith
  exact (mul_le_mul_of_nonneg_right (hS t ht) (sub_pos.mpr hT).le).trans h₂

theorem continuous_lyapunov (hU : IsLyapunov d U) :
    Continuous fun z : State n m => U (coords z.1) :=
  (continuous_comp_coords hU.smooth).comp continuous_fst

theorem continuousOn_potential (hU : IsLyapunov d U) (p : Fin n → ℝ) (β : ℝ) :
    ContinuousOn (fun z : State n m => potential U p β 0 (coords z.1)) (inner n m) := by
  have h (i : Fin n) : Continuous fun z : State n m => coords z.1 i :=
    (continuous_apply i).comp (continuous_coords.comp continuous_fst)
  refine (continuousOn_const.mul ((continuous_lyapunov hU).continuousOn.log fun z _ =>
    (lyapunov_pos hU z.1).ne')).sub (continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      (((h i).add continuous_const).continuousOn.log fun z hz => ?_))
  have : 0 < coords z.1 i := NNReal.coe_pos.mpr (hz i)
  simpa using this.ne'

theorem weight_of_mem {z : State n m} (hz : z ∈ inner n m) (θ : ℝ) :
    weight U p β θ z = Real.exp (θ * potential U p β 0 (coords z.1)) :=
  indicator_of_mem hz _

theorem weight_nonneg (θ : ℝ) (z : State n m) : 0 ≤ weight U p β θ z :=
  indicator_nonneg (fun _ _ => (Real.exp_pos _).le) z

theorem measurable_weight (hU : IsLyapunov d U) (p : Fin n → ℝ) (β θ : ℝ) :
    Measurable (weight (m := m) U p β θ) := by
  have h (i : Fin n) : Continuous fun z : State n m => coords z.1 i :=
    (continuous_apply i).comp (continuous_coords.comp continuous_fst)
  refine Measurable.indicator (Real.measurable_exp.comp (measurable_const.mul ?_))
    isOpen_inner.measurableSet
  exact ((Real.measurable_log.comp (continuous_lyapunov hU).measurable).const_mul β).sub
    (Finset.measurable_fun_sum _ fun i _ =>
      (Real.measurable_log.comp ((h i).measurable.add_const 0)).const_mul (p i))

/- On the interior the potential decreases with the regularization, and converges as it vanishes. -/
private theorem potential_le (hp : ∀ i, 0 < p i) {z : State n m} (hz : z ∈ inner n m)
    (he : 0 ≤ e) :
    potential U p β e (coords z.1) ≤ potential U p β 0 (coords z.1) := by
  refine sub_le_sub_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) (hp i).le) _
  · rw [add_zero]
    exact NNReal.coe_pos.mpr (hz i)
  · linarith

private theorem tendsto_potential {z : State n m} (hz : z ∈ inner n m) :
    Tendsto (fun e => potential U p β e (coords z.1)) (𝓝 0)
      (𝓝 (potential U p β 0 (coords z.1))) := by
  refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_)
  have h : coords z.1 i + 0 ≠ 0 := by
    rw [add_zero]
    exact (NNReal.coe_pos.mpr (hz i)).ne'
  exact (Real.continuousAt_log h).tendsto.comp (tendsto_const_nhds.add tendsto_id)

private theorem tendsto_cutRate {z : State n m} (hz : z ∈ inner n m) (ε M : ℝ) :
    Tendsto (fun e => cutRate d U p β ε M (ratio e z) z) (𝓝 0)
      (𝓝 (cutRate d U p β ε M (fun _ => 1) z)) := by
  have h₁ : Tendsto (fun e => ratio e z) (𝓝 0) (𝓝 fun _ => 1) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have h : (z.1 i : ℝ) ≠ 0 := (NNReal.coe_pos.mpr (hz i)).ne'
    have h₂ : Tendsto (fun e : ℝ => (z.1 i : ℝ) / (z.1 i + e)) (𝓝 0)
        (𝓝 ((z.1 i : ℝ) / (z.1 i + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by rwa [add_zero])
    rwa [add_zero, div_self h] at h₂
  have h₂ : Continuous fun a : Fin n → ℝ => cutRate d U p β ε M a z := by
    unfold cutRate rate
    fun_prop
  exact (h₂.tendsto _).comp h₁

/- The same bound for the drift function itself, as `e` tends to zero, from interior starts. -/
theorem weight_moment (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) {c C : ℝ}
    (h : Tuned d U p β c C) {θ : ℝ} (hθ : 0 < θ) (hθC : θ * C ≤ 1) (hθβ : θ * β ≤ 1) {T : ℝ≥0}
    (hT : θ * c * T < 1) {t : ℝ≥0} (ht : t ≤ T) {z : State n m} (hz : z ∈ inner n m) :
    Integrable (weight U p β θ) (K t z) ∧
      (∫ y, weight U p β θ y ∂K t z) ≤ weight U p β θ z / (1 - θ * c * T) := by
  have hT₀ : 0 < 1 - θ * c * T := sub_pos.mpr hT
  have hae : ∀ᵐ y ∂K t z, y ∈ inner n m := by
    rw [ae_iff]
    exact inner_preserved hd hK hU t hz
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with e he using he
  have hm := measurable_weight (m := m) hU p β θ
  have h₁ : ∀ᶠ e : ℝ in 𝓝[>] 0,
      (∫⁻ y, ENNReal.ofReal (Real.exp (θ * potential U p β e (coords y.1))) ∂K t z) ≤
        ENNReal.ofReal (weight U p β θ z / (1 - θ * c * T)) := by
    filter_upwards [hsmall] with e he
    obtain ⟨A, _, hD⟩ := smooth_dynkin hd hK hU h hθ hθC le_rfl hθβ le_rfl he.1 he.2
    rw [← ofReal_integral_eq_lintegral_ofReal (hD t z).1 (.of_forall fun y => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal
      ((smooth_moment hd hK hU h hθ hθC hθβ he.1 he.2 hT ht z).trans ?_)
    rw [weight_of_mem hz]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (potential_le h.weight_pos hz he.1.le) hθ.le)) hT₀.le
  have h₂ : (∫⁻ y, ENNReal.ofReal (weight U p β θ y) ∂K t z) ≤
      ENNReal.ofReal (weight U p β θ z / (1 - θ * c * T)) := by
    calc (∫⁻ y, ENNReal.ofReal (weight U p β θ y) ∂K t z)
        = ∫⁻ y, liminf (fun e : ℝ => if 0 < e then
            ENNReal.ofReal (Real.exp (θ * potential U p β e (coords y.1))) else 0) (𝓝[>] 0)
              ∂K t z := by
          refine lintegral_congr_ae (hae.mono fun y hy => ?_)
          have h₃ : Tendsto (fun e : ℝ => ENNReal.ofReal
              (Real.exp (θ * potential U p β e (coords y.1)))) (𝓝[>] 0)
                (𝓝 (ENNReal.ofReal (weight U p β θ y))) := by
            rw [weight_of_mem hy]
            exact (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
              ((tendsto_potential hy).const_mul θ))).mono_left nhdsWithin_le_nhds
          refine (Tendsto.liminf_eq (h₃.congr' ?_)).symm
          filter_upwards [hsmall] with e he
          rw [ite_eq_left he.1]
      _ ≤ liminf (fun e : ℝ => ∫⁻ y, (if 0 < e then
            ENNReal.ofReal (Real.exp (θ * potential U p β e (coords y.1))) else 0) ∂K t z)
              (𝓝[>] 0) := by
          refine lintegral_liminf_le fun e => ?_
          split_ifs with he
          · exact (continuous_exp_potential hU p β θ he).measurable.ennreal_ofReal
          · exact measurable_const
      _ ≤ liminf (fun _ : ℝ => ENNReal.ofReal (weight U p β θ z / (1 - θ * c * T))) (𝓝[>] 0) := by
          refine liminf_le_liminf ?_
          filter_upwards [h₁, hsmall] with e he he'
          simpa only [ite_eq_left he'.1] using he
      _ = _ := liminf_const _
  have h₃ : Integrable (weight U p β θ) (K t z) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => weight_nonneg θ y)]
    exact h₂.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h₃, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal h₃ (.of_forall fun y => weight_nonneg θ y)] at h₂
  exact (ENNReal.ofReal_le_ofReal_iff (div_nonneg (weight_nonneg θ z) hT₀.le)).mp h₂

/- The integrated generator inequality for the drift function, with the truncated rate. -/
theorem weight_dynkin (hd : Regular d) (hK : Solves d K) (hU : IsLyapunov d U) {c C : ℝ}
    (h : Tuned d U p β c C) {θ ε M : ℝ} (hθ : 0 < θ) (hθε : θ * C ≤ ε) (hε : ε ≤ 1)
    (hθβ : θ * β ≤ 1) (hM : 1 ≤ M) {T : ℝ≥0} (hT : θ * c * T < 1) {z : State n m}
    (hz : z ∈ inner n m) :
    (∫ y, weight U p β θ y ∂K T z) ≤ weight U p β θ z +
      θ * ∫ s in (0 : ℝ)..(T : ℝ), ∫ y, weight U p β θ y * cutRate d U p β ε M (fun _ => 1) y
        ∂K s.toNNReal z := by
  have hθC := hθε.trans hε
  have hR : 0 ≤ θ * max c M := mul_nonneg hθ.le (h.c_pos.le.trans (le_max_left _ _))
  have hae (t : ℝ≥0) : ∀ᵐ y ∂K t z, y ∈ inner n m := by
    rw [ae_iff]
    exact inner_preserved hd hK hU t hz
  have hsmall : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with e he using he
  have hle {e : ℝ} (he : 0 < e) {y : State n m} (hy : y ∈ inner n m) :
      Real.exp (θ * potential U p β e (coords y.1)) ≤ weight U p β θ y := by
    rw [weight_of_mem hy]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (potential_le h.weight_pos hy he.le) hθ.le)
  have hl {y : State n m} (hy : y ∈ inner n m) :
      Tendsto (fun e => Real.exp (θ * potential U p β e (coords y.1))) (𝓝[>] 0)
        (𝓝 (weight U p β θ y)) := by
    rw [weight_of_mem hy]
    exact ((Real.continuous_exp.tendsto _).comp ((tendsto_potential hy).const_mul θ)).mono_left
      nhdsWithin_le_nhds
  have l₁ : Tendsto (fun e => ∫ y, Real.exp (θ * potential U p β e (coords y.1)) ∂K T z) (𝓝[>] 0)
      (𝓝 (∫ y, weight U p β θ y ∂K T z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (weight U p β θ) ?_ ?_
      (weight_moment hd hK hU h hθ hθC hθβ hT le_rfl hz).1 ((hae T).mono fun y hy => hl hy)
    · filter_upwards [hsmall] with e he
      exact (continuous_exp_potential hU p β θ he.1).aestronglyMeasurable
    · filter_upwards [hsmall] with e he
      refine (hae T).mono fun y hy => ?_
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact hle he.1 hy
  have hB {e : ℝ} (he : 0 < e) {y : State n m} (hy : y ∈ inner n m) :
      ‖θ * (Real.exp (θ * potential U p β e (coords y.1)) *
        cutRate d U p β ε M (ratio e y) y)‖ ≤ θ * max c M * weight U p β θ y := by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hθ, abs_of_pos (Real.exp_pos _),
      mul_assoc θ, mul_comm (max c M)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hle he hy)
      (abs_cutRate_le h hU hε hM (ratio_mem he y) y) (abs_nonneg _) (weight_nonneg θ y)) hθ.le
  have l₃ : Tendsto (fun e => ∫ s in (0 : ℝ)..(T : ℝ), ∫ y, θ *
      (Real.exp (θ * potential U p β e (coords y.1)) * cutRate d U p β ε M (ratio e y) y)
        ∂K s.toNNReal z) (𝓝[>] 0) (𝓝 (∫ s in (0 : ℝ)..(T : ℝ), ∫ y, θ *
          (weight U p β θ y * cutRate d U p β ε M (fun _ => 1) y) ∂K s.toNNReal z)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => θ * max c M * (weight U p β θ z / (1 - θ * c * T))) ?_ ?_ (by simp) ?_
    · filter_upwards [hsmall] with e he
      refine (stronglyMeasurable_time hd hK z ?_).aestronglyMeasurable
      exact (continuous_const.mul ((continuous_exp_potential hU p β θ he.1).mul
        (continuous_cutRate hd hU p β ε M (continuous_ratio he.1)))).measurable
    · filter_upwards [hsmall] with e he
      refine .of_forall fun s hs => ?_
      rw [uIoc_of_le T.coe_nonneg] at hs
      have h₁ := weight_moment hd hK hU h hθ hθC hθβ hT (Real.toNNReal_le_iff_le_coe.mpr hs.2) hz
      refine (norm_integral_le_of_norm_le (h₁.1.const_mul (θ * max c M))
        ((hae _).mono fun y hy => hB he.1 hy)).trans ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left h₁.2 hR
    · refine .of_forall fun s hs => ?_
      rw [uIoc_of_le T.coe_nonneg] at hs
      have h₁ := weight_moment hd hK hU h hθ hθC hθβ hT (Real.toNNReal_le_iff_le_coe.mpr hs.2) hz
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => θ * max c M * weight U p β θ y) ?_ ?_ (h₁.1.const_mul _) ?_
      · filter_upwards [hsmall] with e he
        exact (continuous_const.mul ((continuous_exp_potential hU p β θ he.1).mul
          (continuous_cutRate hd hU p β ε M (continuous_ratio he.1)))).aestronglyMeasurable
      · filter_upwards [hsmall] with e he
        exact (hae _).mono fun y hy => hB he.1 hy
      · exact (hae _).mono fun y hy => ((hl hy).mul ((tendsto_cutRate hy ε M).mono_left
          nhdsWithin_le_nhds)).const_mul θ
  have hfin := le_of_tendsto_of_tendsto l₁ ((hl hz).add l₃) (by
    filter_upwards [hsmall] with e he
    obtain ⟨A, _, hD⟩ := smooth_dynkin hd hK hU h hθ hθε hε hθβ hM he.1 he.2
    exact (hD T z).2.2)
  simpa only [integral_const_mul, intervalIntegral.integral_const_mul] using hfin

end PopulationDynamics.Invasion.EcologicalCoefficients.Internal
