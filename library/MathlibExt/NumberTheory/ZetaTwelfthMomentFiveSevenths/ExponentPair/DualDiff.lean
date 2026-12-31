/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.BAAB
public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.LogDual
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Extension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The differenced dual sums

For `K, h > 0`, `r ≥ 1`, `0 < a < b ≤ 4a`, `100 r ≤ a` and `h² ≤ K/(100 (b + r))`, a phase of class
`C⁴` on `ℝ` that agrees near `[a, b]` with `f(u) = φ(u + r) - φ(u)`, where
`φ(u) = (K/h) log(1 + h/X(u)) + u X(u)` is the dual phase of the differenced logarithmic phase,
satisfies the hypotheses of `norm_sum_exp_BAAB` (by `diff_bounds`, `Q_bound_at` and a positivity
argument), which bounds the sum of `e(f(u))` over the integers of `(a, b]`
(`norm_sum_dual_diff_raw`).
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex Set
open scoped Real Topology

/- A function with four successive derivatives on an open set, the last continuous. -/
public lemma contDiffOn_four_of_hasDerivAt {U : Set ℝ} (hU : IsOpen U) {d0 d1 d2 d3 d4 : ℝ → ℝ}
    (h0 : ∀ x ∈ U, HasDerivAt d0 (d1 x) x) (h1 : ∀ x ∈ U, HasDerivAt d1 (d2 x) x)
    (h2 : ∀ x ∈ U, HasDerivAt d2 (d3 x) x) (h3 : ∀ x ∈ U, HasDerivAt d3 (d4 x) x)
    (h4 : ContinuousOn d4 U) :
    ContDiffOn ℝ 4 d0 U ∧ ∀ x ∈ U, deriv^[2] d0 x = d2 x ∧ deriv^[3] d0 x = d3 x ∧
      deriv^[4] d0 x = d4 x := by
  have hderiv : ∀ {u v : ℝ → ℝ}, (∀ x ∈ U, HasDerivAt u (v x) x) → ∀ x ∈ U, deriv u =ᶠ[𝓝 x] v := by
    intro u v huv x hx
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (huv y hy).deriv
  have e1 := hderiv h0
  have e2 := hderiv h1
  have e3 := hderiv h2
  have e4 := hderiv h3
  constructor
  · rw [show (4 : WithTop ℕ∞) = 3 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun x hx => (h0 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun x hx => (e1 x hx).eq_of_nhds
    rw [show (3 : WithTop ℕ∞) = 2 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun x hx => (e2 x hx).eq_of_nhds
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun x hx => (h2 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun x hx => (e3 x hx).eq_of_nhds
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen hU]
    refine ⟨fun x hx => (h3 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr ?_ fun x hx => (e4 x hx).eq_of_nhds
    exact contDiffOn_zero.mpr h4
  · have s1 : ∀ x ∈ U, deriv d0 =ᶠ[𝓝 x] d1 := e1
    have s2 : ∀ x ∈ U, deriv (deriv d0) =ᶠ[𝓝 x] d2 := by
      intro x hx
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [(s1 y hy).deriv_eq]; exact (h1 y hy).deriv
    have s3 : ∀ x ∈ U, deriv (deriv (deriv d0)) =ᶠ[𝓝 x] d3 := by
      intro x hx
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [(s2 y hy).deriv_eq]; exact (h2 y hy).deriv
    intro x hx
    refine ⟨(s2 x hx).eq_of_nhds, (s3 x hx).eq_of_nhds, ?_⟩
    show deriv (deriv (deriv (deriv d0))) x = d4 x
    rw [(s3 x hx).deriv_eq]; exact (h3 x hx).deriv

/- The dual phase. -/
@[expose] public def dPhi (K h u : ℝ) : ℝ := K / h * Real.log (1 + h / dX K h u) + u * dX K h u

/- For `K, h, r > 0`, the differenced dual phase is of class `C⁴` on `(0, ∞)`, with the following
derivatives. -/
private lemma diff_phase_derivs {K h r : ℝ} (hK : 0 < K) (hh : 0 < h) (hr : 0 < r) :
    ContDiffOn ℝ 4 (fun u => dPhi K h (u + r) - dPhi K h u) (Ioi 0) ∧
    ∀ x ∈ Ioi (0 : ℝ),
      deriv (fun u => dPhi K h (u + r) - dPhi K h u) x = dX K h (x + r) - dX K h x ∧
      deriv^[2] (fun u => dPhi K h (u + r) - dPhi K h u) x =
        dR1 K h (dX K h (x + r)) - dR1 K h (dX K h x) ∧
      deriv^[3] (fun u => dPhi K h (u + r) - dPhi K h u) x =
        dR2 K h (dX K h (x + r)) - dR2 K h (dX K h x) ∧
      deriv^[4] (fun u => dPhi K h (u + r) - dPhi K h u) x =
        dR3 K h (dX K h (x + r)) - dR3 K h (dX K h x) := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < x + r := fun x hx => by
    simp only [Set.mem_Ioi] at hx; linarith
  have shift : ∀ {F G : ℝ → ℝ}, (∀ v, 0 < v → HasDerivAt F (G v) v) → ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (fun u => F (u + r) - F u) (G (x + r) - G x) x := by
    intro F G hFG x hx
    have h1 := (hFG (x + r) (hpos x hx)).comp_add_const x r
    exact h1.sub (hFG x hx)
  have d0 := shift (F := dPhi K h) (G := dX K h) fun v hv => by
    have := hasDerivAt_dPhi hK hh.le hv hh
    exact this
  have d1 := shift (F := dX K h) (G := fun v => dR1 K h (dX K h v)) fun v hv =>
    hasDerivAt_dX hK hh.le hv
  have d2 := shift (F := fun v => dR1 K h (dX K h v)) (G := fun v => dR2 K h (dX K h v))
    fun v hv => hasDerivAt_dR1_dX hK hh.le hv
  have d3 := shift (F := fun v => dR2 K h (dX K h v)) (G := fun v => dR3 K h (dX K h v))
    fun v hv => hasDerivAt_dR2_dX hK hh.le hv
  have d4c : ContinuousOn (fun u => dR3 K h (dX K h (u + r)) - dR3 K h (dX K h u)) (Ioi 0) := by
    intro x hx
    have c1 : ContinuousAt (fun u => dR3 K h (dX K h (u + r))) x :=
      ((hasDerivAt_dR3_dX hK hh.le (hpos x hx)).continuousAt).comp (f := fun u => u + r)
        (continuous_id.add continuous_const).continuousAt
    have c2 : ContinuousAt (fun u => dR3 K h (dX K h u)) x :=
      (hasDerivAt_dR3_dX hK hh.le hx).continuousAt
    exact (c1.sub c2).continuousWithinAt
  obtain ⟨hc, hd⟩ := contDiffOn_four_of_hasDerivAt isOpen_Ioi d0 d1 d2 d3 d4c
  exact ⟨hc, fun x hx => ⟨(d0 x hx).deriv, hd x hx⟩⟩


/- The quotient identity behind `Q_alg`. -/
private lemma Q_identity {K r B α₂ α₃ α₄ : ℝ} (hK : 0 < K) (hr : 0 < r) (hB : 0 < B) (hα : 0 < α₂) :
    (3 * (-(α₃ * (r * (15 * B ^ 7 / (8 * K ^ 3))))) ^ 2 - (α₂ * (r * (3 * B ^ 5 / (4 * K ^ 2)))) *
        (α₄ * (r * (105 * B ^ 9 / (16 * K ^ 4))))) / (α₂ * (r * (3 * B ^ 5 / (4 * K ^ 2)))) ^ 5 =
      K ^ 4 / (r ^ 3 * B ^ 11) * ((400 / 9 * α₃ ^ 2 - 560 / 27 * (α₂ * α₄)) / α₂ ^ 5) := by
  field_simp
  ring

/- The bound for the quotient of `norm_sum_exp_BAAB` at one point. -/
private lemma Q_bound_at {K r B Ba Bb F₂ F₃ F₄ : ℝ} (hK : 0 < K) (hr0 : 0 < r) (hB0 : 0 < B)
    (hBb0 : 0 < Bb) (hBa : B ≤ Ba) (hBb : Bb ≤ B) (hab11 : Ba ^ 11 ≤ 2048 * Bb ^ 11)
    (a1 : 9 / 10 * (r * (3 * B ^ 5 / (4 * K ^ 2))) ≤ F₂)
    (a2 : F₂ ≤ 21 / 20 * (r * (3 * B ^ 5 / (4 * K ^ 2))))
    (b1 : 9 / 10 * (r * (15 * B ^ 7 / (8 * K ^ 3))) ≤ -F₃)
    (b2 : -F₃ ≤ 21 / 20 * (r * (15 * B ^ 7 / (8 * K ^ 3))))
    (c1 : 9 / 10 * (r * (105 * B ^ 9 / (16 * K ^ 4))) ≤ F₄)
    (c2 : F₄ ≤ 21 / 20 * (r * (105 * B ^ 9 / (16 * K ^ 4)))) :
    10 * K ^ 4 / (r ^ 3 * Ba ^ 11) ≤ |3 * F₃ ^ 2 - F₂ * F₄| / F₂ ^ 5 ∧
      |3 * F₃ ^ 2 - F₂ * F₄| / F₂ ^ 5 ≤ 20000 * (10 * K ^ 4 / (r ^ 3 * Ba ^ 11)) := by
  set P₂ := r * (3 * B ^ 5 / (4 * K ^ 2)) with hP₂
  set P₃ := r * (15 * B ^ 7 / (8 * K ^ 3)) with hP₃
  set P₄ := r * (105 * B ^ 9 / (16 * K ^ 4)) with hP₄
  have hP₂0 : 0 < P₂ := by positivity
  have hP₃0 : 0 < P₃ := by positivity
  have hP₄0 : 0 < P₄ := by positivity
  set α₂ := F₂ / P₂ with hα₂
  set α₃ := -F₃ / P₃ with hα₃
  set α₄ := F₄ / P₄ with hα₄
  have e₂ : F₂ = α₂ * P₂ := by rw [hα₂]; field_simp
  have e₃ : F₃ = -(α₃ * P₃) := by rw [hα₃]; field_simp
  have e₄ : F₄ = α₄ * P₄ := by rw [hα₄]; field_simp
  have r₂ : 9 / 10 ≤ α₂ ∧ α₂ ≤ 21 / 20 := ⟨by rw [hα₂, le_div_iff₀ hP₂0]; linarith,
    by rw [hα₂, div_le_iff₀ hP₂0]; linarith⟩
  have r₃ : 9 / 10 ≤ α₃ ∧ α₃ ≤ 21 / 20 := ⟨by rw [hα₃, le_div_iff₀ hP₃0]; linarith,
    by rw [hα₃, div_le_iff₀ hP₃0]; linarith⟩
  have r₄ : 9 / 10 ≤ α₄ ∧ α₄ ≤ 21 / 20 := ⟨by rw [hα₄, le_div_iff₀ hP₄0]; linarith,
    by rw [hα₄, div_le_iff₀ hP₄0]; linarith⟩
  obtain ⟨q1, q2⟩ := Q_alg r₂.1 r₂.2 r₃.1 r₃.2 r₄.1 r₄.2
  have hα₂0 : 0 < α₂ := by linarith [r₂.1]
  have hid := Q_identity (K := K) (r := r) (B := B) (α₂ := α₂) (α₃ := α₃) (α₄ := α₄) hK hr0 hB0 hα₂0
  have hF₂0 : 0 < F₂ := by rw [e₂]; positivity
  rw [← abs_of_pos (pow_pos hF₂0 5), ← abs_div, e₂, e₃, e₄, hid]
  have hc : 0 < K ^ 4 / (r ^ 3 * B ^ 11) := by positivity
  rw [abs_of_pos (mul_pos hc (by linarith))]
  have hB11 : B ^ 11 ≤ Ba ^ 11 := pow_le_pow_left₀ hB0.le hBa 11
  have hB11' : Bb ^ 11 ≤ B ^ 11 := pow_le_pow_left₀ hBb0.le hBb 11
  have hBa0 : 0 < Ba := lt_of_lt_of_le hB0 hBa
  constructor
  · calc 10 * K ^ 4 / (r ^ 3 * Ba ^ 11) = K ^ 4 / (r ^ 3 * Ba ^ 11) * 10 := by ring
      _ ≤ K ^ 4 / (r ^ 3 * B ^ 11) * 10 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hB11 (by positivity))) (by norm_num)
      _ ≤ K ^ 4 / (r ^ 3 * B ^ 11) * ((400 / 9 * α₃ ^ 2 - 560 / 27 * (α₂ * α₄)) / α₂ ^ 5) :=
          mul_le_mul_of_nonneg_left q1 hc.le
  · have hinv : 1 / Bb ^ 11 ≤ 2048 / Ba ^ 11 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    calc K ^ 4 / (r ^ 3 * B ^ 11) * ((400 / 9 * α₃ ^ 2 - 560 / 27 * (α₂ * α₄)) / α₂ ^ 5)
        ≤ K ^ 4 / (r ^ 3 * B ^ 11) * 55 := mul_le_mul_of_nonneg_left q2 hc.le
      _ ≤ K ^ 4 / (r ^ 3 * Bb ^ 11) * 55 :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left hB11' (by positivity))) (by norm_num)
      _ = 55 * K ^ 4 / r ^ 3 * (1 / Bb ^ 11) := by field_simp
      _ ≤ 55 * K ^ 4 / r ^ 3 * (2048 / Ba ^ 11) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 112640 * (K ^ 4 / (r ^ 3 * Ba ^ 11)) := by field_simp; ring
      _ ≤ 20000 * (10 * K ^ 4 / (r ^ 3 * Ba ^ 11)) := by
          rw [show 20000 * (10 * K ^ 4 / (r ^ 3 * Ba ^ 11)) = 200000 * (K ^ 4 / (r ^ 3 * Ba ^ 11))
              by
            ring]
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/- The raw bound for the differenced dual sums, from `norm_sum_exp_BAAB`. -/
public theorem norm_sum_dual_diff_raw : ∃ C : ℝ, ∀ {K h a b r : ℝ}, 0 < K → 0 < h → 1 ≤ r →
    0 < a → a < b → b ≤ 4 * a → 100 * r ≤ a → h ^ 2 ≤ 1 / 100 * (K / (b + r)) →
    ‖∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * (dPhi K h (n + r) - dPhi K h n) * I)‖ ≤
      C * ((27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2) ^ (-(1 / 2 : ℝ)) *
          ((dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) + 1) *
              (10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11)) ^ (1 / 14 : ℝ) +
            (dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) + 1) ^ (3 / 4 : ℝ) *
              (10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11)) ^ (-(1 / 14 : ℝ)) +
            (10 * K ^ 4 / (r ^ 3 * Real.sqrt (K / a) ^ 11)) ^ (-(1 / 3 : ℝ)) + 1) +
        (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2) ^ (-(4 / 5 : ℝ)) *
          (63 / 32 * r * Real.sqrt (K / a) ^ 7 / K ^ 3) ^ (1 / 5 : ℝ) +
        Real.log (2 + (b - a) * (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2)) +
        (b - a) * (27 / 40 * r * Real.sqrt (K / b) ^ 5 / K ^ 2) ^ (1 / 5 : ℝ) *
          (63 / 32 * r * Real.sqrt (K / a) ^ 7 / K ^ 3) ^ (1 / 5 : ℝ)) := by
  obtain ⟨C, hC⟩ := norm_sum_exp_BAAB 20000 (by norm_num)
  refine ⟨C, fun {K h a b r} hK hh hr ha hab hb4 hra hρ => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hFc, hFd⟩ := diff_phase_derivs hK hh hr0
  obtain ⟨f, hf, hfeq⟩ := exists_contDiff_extend_Ioi (n := 4) (by linarith : (0 : ℝ) < a / 2) hFc
  have hU : ∀ x ∈ Ioi (a / 2), (fun u => dPhi K h (u + r) - dPhi K h u) =ᶠ[𝓝 x] f :=
    fun x hx => (hfeq x hx).symm
  have hk : ∀ k : ℕ, ∀ x ∈ Ioi (a / 2), deriv^[k] f x =
      deriv^[k] (fun u => dPhi K h (u + r) - dPhi K h u) x := fun k x hx =>
    ((iterate_deriv_eq_of_eventuallyEq isOpen_Ioi hU k x hx).eq_of_nhds).symm
  have hx0 : ∀ x ∈ Icc a b, x ∈ Ioi (a / 2) := fun x hx => by
    simp only [Set.mem_Ioi]; linarith [hx.1]
  have hx0' : ∀ x ∈ Icc a b, x ∈ Ioi (0 : ℝ) := fun x hx => by
    simp only [Set.mem_Ioi]; linarith [hx.1]
  -- the pointwise bounds
  have hdb : ∀ x ∈ Icc a b, _ := fun x hx => by
    have hxpos : 0 < x := by linarith [hx.1]
    exact diff_bounds hK hh.le hxpos hr0 (by linarith [hx.1]) (hρ.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hK.le (by linarith) (by linarith [hx.2])) (by norm_num)))
  have hBa : ∀ x ∈ Icc a b, Real.sqrt (K / b) ≤ Real.sqrt (K / x) ∧
      Real.sqrt (K / x) ≤ Real.sqrt (K / a) := fun x hx =>
    ⟨Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hK.le (hx0' x hx) hx.2),
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hK.le ha hx.1)⟩
  have hab2 : Real.sqrt (K / a) ≤ 2 * Real.sqrt (K / b) := by
    rw [show 2 * Real.sqrt (K / b) = Real.sqrt (4 * (K / b)) by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    apply Real.sqrt_le_sqrt
    rw [show 4 * (K / b) = K / (b / 4) by field_simp]
    exact div_le_div_of_nonneg_left hK.le (by linarith) (by linarith)
  have hBb0 : 0 < Real.sqrt (K / b) := Real.sqrt_pos.mpr (div_pos hK (by linarith))
  set Ba := Real.sqrt (K / a) with hBadef
  set Bb := Real.sqrt (K / b) with hBbdef
  have hBa0 : 0 < Ba := Real.sqrt_pos.mpr (div_pos hK ha)
  -- the derivatives of `f` on `[a, b]`
  have hD2 : ∀ x ∈ Icc a b, deriv^[2] f x = dR1 K h (dX K h (x + r)) - dR1 K h (dX K h x) :=
    fun x hx => by rw [hk 2 x (hx0 x hx)]; exact (hFd x (hx0' x hx)).2.1
  have hD3 : ∀ x ∈ Icc a b, deriv^[3] f x = dR2 K h (dX K h (x + r)) - dR2 K h (dX K h x) :=
    fun x hx => by rw [hk 3 x (hx0 x hx)]; exact (hFd x (hx0' x hx)).2.2.1
  have hD4 : ∀ x ∈ Icc a b, deriv^[4] f x = dR3 K h (dX K h (x + r)) - dR3 K h (dX K h x) :=
    fun x hx => by rw [hk 4 x (hx0 x hx)]; exact (hFd x (hx0' x hx)).2.2.2
  -- positivity of `f''` near `[a, b]`
  have hpos : ∀ x ∈ Ioo (a / 2) (b + 1), 0 < deriv^[2] f x := by
    intro x hx
    have hxp : x ∈ Ioi (a / 2) := hx.1
    have hx0'' : 0 < x := by linarith [hx.1]
    rw [hk 2 x hxp, (hFd x hx0'').2.1]
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope (fun v => dR1 K h (dX K h v))
      (fun v => dR2 K h (dX K h v)) (by linarith : x < x + r)
      (fun v hv => (hasDerivAt_dR1_dX hK hh.le (by linarith
          [hv.1])).continuousAt.continuousWithinAt)
      (fun v hv => hasDerivAt_dR1_dX hK hh.le (by linarith [hv.1]))
    have hp := dR2_pos hK hh.le (dX_pos hK hh.le (by linarith [hξ.1] : 0 < ξ))
    rw [eq_div_iff (by linarith), show x + r - x = r by ring] at e
    rw [← e]; exact mul_pos hp hr0
  -- `B(x)`-powers
  have hpowB : ∀ x ∈ Icc a b, ∀ m : ℕ, Bb ^ m ≤ Real.sqrt (K / x) ^ m ∧
      Real.sqrt (K / x) ^ m ≤ Ba ^ m := fun x hx m =>
    ⟨pow_le_pow_left₀ hBb0.le (hBa x hx).1 m, pow_le_pow_left₀ (Real.sqrt_nonneg _) (hBa x hx).2 m⟩
  have hab5 : Ba ^ 5 ≤ 32 * Bb ^ 5 := by
    have := pow_le_pow_left₀ hBa0.le hab2 5; nlinarith
  have hab11 : Ba ^ 11 ≤ 2048 * Bb ^ 11 := by
    have := pow_le_pow_left₀ hBa0.le hab2 11; nlinarith
  have hl₂ : 0 < 27 / 40 * r * Bb ^ 5 / K ^ 2 := by positivity
  have hl₃ : 0 < 63 / 32 * r * Ba ^ 7 / K ^ 3 := by positivity
  have hl : 0 < 10 * K ^ 4 / (r ^ 3 * Ba ^ 11) := by positivity
  have hb2 : ∀ x ∈ Icc a b, 27 / 40 * r * Bb ^ 5 / K ^ 2 ≤ deriv^[2] f x ∧
      deriv^[2] f x ≤ 20000 * (27 / 40 * r * Bb ^ 5 / K ^ 2) := by
    intro x hx
    rw [hD2 x hx]
    obtain ⟨h1, h2⟩ := (hdb x hx).1
    obtain ⟨p1, p2⟩ := hpowB x hx 5
    constructor
    · refine le_trans ?_ h1
      rw [show 27 / 40 * r * Bb ^ 5 / K ^ 2 = 9 / 10 * (r * (3 * Bb ^ 5 / (4 * K ^ 2))) by ring]
      gcongr
    · refine h2.trans ?_
      calc 21 / 20 * (r * (3 * Real.sqrt (K / x) ^ 5 / (4 * K ^ 2)))
          ≤ 21 / 20 * (r * (3 * (32 * Bb ^ 5) / (4 * K ^ 2))) := by gcongr; exact p2.trans hab5
        _ ≤ 20000 * (27 / 40 * r * Bb ^ 5 / K ^ 2) := by
            rw [show 21 / 20 * (r * (3 * (32 * Bb ^ 5) / (4 * K ^ 2))) = 126 / 5 * (r * Bb ^ 5 / K
                ^ 2)
              by ring, show 20000 * (27 / 40 * r * Bb ^ 5 / K ^ 2) = 13500 * (r * Bb ^ 5 / K ^ 2)
              by ring]
            exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hb3 : ∀ x ∈ Icc a b, deriv^[3] f x ≤ 0 ∧ -deriv^[3] f x ≤ 63 / 32 * r * Ba ^ 7 / K ^ 3 := by
    intro x hx
    rw [hD3 x hx]
    obtain ⟨h1, h2⟩ := (hdb x hx).2.1
    obtain ⟨p1, p2⟩ := hpowB x hx 7
    have h0 : 0 ≤ 9 / 10 * (r * (15 * Real.sqrt (K / x) ^ 7 / (8 * K ^ 3))) := by positivity
    refine ⟨by linarith, h2.trans ?_⟩
    rw [show 63 / 32 * r * Ba ^ 7 / K ^ 3 = 21 / 20 * (r * (15 * Ba ^ 7 / (8 * K ^ 3))) by ring]
    gcongr
  have hb4 : ∀ x ∈ Icc a b,
      10 * K ^ 4 / (r ^ 3 * Ba ^ 11) ≤
        |3 * deriv^[3] f x ^ 2 - deriv^[2] f x * deriv^[4] f x| / deriv^[2] f x ^ 5 ∧
      |3 * deriv^[3] f x ^ 2 - deriv^[2] f x * deriv^[4] f x| / deriv^[2] f x ^ 5 ≤
        20000 * (10 * K ^ 4 / (r ^ 3 * Ba ^ 11)) := by
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1]
    obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := hdb x hx
    rw [hD2 x hx, hD3 x hx, hD4 x hx]
    exact Q_bound_at hK hr0 (Real.sqrt_pos.mpr (div_pos hK hxpos)) hBb0 (hBa x hx).2 (hBa x hx).1
      hab11 a1 a2 b1 b2 c1 c2
  -- apply process B followed by the fourth derivative test
  have hmain := hC (f := f) (p := a / 2) (q := b + 1) (by linarith) hab (by linarith) hl₂ hl₃ hl hf
    hpos hb2 hb3 hb4
  have hsum : ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) =
      ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * (dPhi K h (n + r) - dPhi K h n) * I) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ioc] at hn
    have hna : a < n := Int.floor_lt.mp hn.1
    have : f n = dPhi K h (n + r) - dPhi K h n :=
      ((hU n (by simp only [Set.mem_Ioi]; linarith)).eq_of_nhds).symm
    rw [this]; push_cast; ring_nf
  have hΛ : deriv f b - deriv f a = dX K h (b + r) - dX K h b - (dX K h (a + r) - dX K h a) := by
    have h1 := hk 1 b (hx0 b ⟨hab.le, le_rfl⟩)
    have h2 := hk 1 a (hx0 a ⟨le_rfl, hab.le⟩)
    simp only [Function.iterate_one] at h1 h2
    rw [h1, h2, (hFd b (hx0' b ⟨hab.le, le_rfl⟩)).1, (hFd a (hx0' a ⟨le_rfl, hab.le⟩)).1]
  rw [hsum, hΛ] at hmain
  exact hmain

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
