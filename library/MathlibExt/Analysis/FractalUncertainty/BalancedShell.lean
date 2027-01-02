/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.AnnularCancellation
public import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balancing the moments of a shell

A correction of fixed sign makes the inverse-square moment radial without enlarging
the annulus. Its size on each line then controls the integrated transverse Hessian.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace FractalUncertainty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {f q : E → ℝ} {a b : ℝ}

/-- The inverse-square moment of `f` along the full line parametrized by `u`. -/
@[expose] public noncomputable def lineMoment (f : E → ℝ) (u : E) : ℝ :=
  ∫ t : ℝ, f (t • u) / t ^ 2

/-- Scaling the direction by a nonzero real number multiplies the moment by its absolute
value. This also holds without integrability, with the Bochner integral convention. -/
public theorem lineMoment_smul (f : E → ℝ) {r : ℝ} (hr : r ≠ 0) (u : E) :
    lineMoment f (r • u) = |r| * lineMoment f u := by
  let g := fun t : ℝ ↦ f (t • u) / t ^ 2
  have h (t : ℝ) : f (t • r • u) / t ^ 2 = r ^ 2 * g (t * r) := by
    dsimp only [g]
    rw [smul_smul, mul_pow, div_mul_eq_div_div, mul_div_cancel₀ _ (pow_ne_zero 2 hr)]
  unfold lineMoment
  simp_rw [h]
  rw [integral_const_mul, Measure.integral_comp_mul_right, smul_eq_mul, ← mul_assoc,
    abs_inv, ← sq_abs, sq, mul_inv_cancel_right₀ (abs_ne_zero.mpr hr)]

private lemma uniform_ray_window (ha : 0 < a) (hs : tsupport f ⊆ {x | ‖x‖ ∈ Icc a b})
    {x : E} (hx : x ≠ 0) :
    ∃ (U : Set E) (K : Set ℝ), IsOpen U ∧ x ∈ U ∧ IsCompact K ∧ (∀ t ∈ K, t ≠ 0) ∧
      ∀ u ∈ U, ∀ t ∉ K, f (t • u) = 0 := by
  let U := {u : E | ‖u‖ ∈ Ioo (‖x‖ / 2) (2 * ‖x‖)}
  let K := Icc (-(2 * b / ‖x‖)) (2 * b / ‖x‖) ∩ {r : ℝ | a / (2 * ‖x‖) ≤ |r|}
  have hx' := norm_pos_iff.mpr hx
  refine ⟨U, K, isOpen_Ioo.preimage continuous_norm, ⟨half_lt_self hx', by linarith⟩,
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs), ?_, ?_⟩
  · exact fun t ht ↦ abs_pos.mp ((div_pos ha (by positivity : 0 < 2 * ‖x‖)).trans_le ht.2)
  intro u hu t ht
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have htu : ‖t • u‖ ∈ Icc a b := hs h
  rw [norm_smul, Real.norm_eq_abs] at htu
  apply ht
  exact ⟨abs_le.mp ((le_div_iff₀ hx').mpr (by
    linarith [htu.2, mul_le_mul_of_nonneg_left hu.1.le (abs_nonneg t)])),
    (div_le_iff₀ (by positivity : 0 < 2 * ‖x‖)).mpr
      (htu.1.trans (mul_le_mul_of_nonneg_left hu.2.le (abs_nonneg t)))⟩

private lemma lineMoment_smooth (ha : 0 < a) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ {x | ‖x‖ ∈ Icc a b}) {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (lineMoment f) x := by
  obtain ⟨U, K, hU, hxu, hK, h0, hsupp⟩ := uniform_ray_window ha hs hx
  let F := fun (y : E) (t : ℝ) ↦ f (t • y) / t ^ 2
  have hc : ContDiffOn ℝ ∞ F.uncurry (U ×ˢ K) :=
    (hf.comp (contDiff_snd.smul contDiff_fst)).contDiffOn.div (contDiff_snd.pow 2).contDiffOn
      fun p hp ↦ pow_ne_zero _ (h0 p.2 hp.2)
  have h := hc.parametric_integral (f := F) (μ := volume) hU hK Subset.rfl hK.measure_ne_top
  apply (h.contDiffAt (hU.mem_nhds hxu)).congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hxu] with y hy
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := F y) (s := K) fun t ht ↦ by simp only [F, hsupp y hy t ht, zero_div]).symm

private lemma integrable_ray (ha : 0 < a) (hf : Continuous f)
    (hs : tsupport f ⊆ {x | ‖x‖ ∈ Icc a b}) {x : E} (hx : x ≠ 0) (g : ℝ → ℝ)
    (hg : Continuous g) : Integrable fun t : ℝ ↦ f (t • x) * g t / t ^ 2 := by
  obtain ⟨U, K, _, hxu, hK, h0, hsupp⟩ := uniform_ray_window ha hs hx
  have hc : ContinuousOn (fun t : ℝ ↦ f (t • x) * g t / t ^ 2) K :=
    ((hf.comp (continuous_id.smul continuous_const)).mul hg).continuousOn.div
      (continuous_id.pow 2).continuousOn fun t ht ↦ pow_ne_zero _ (h0 t ht)
  exact (hc.integrableOn_compact hK).integrable_of_forall_notMem_eq_zero
    fun t ht ↦ by simp only [hsupp x hxu t ht, zero_mul, zero_div]

/-- Subtract the profile `q` times the deficit between `m * ‖x‖` and the line moment
of `f` from `-f`. -/
@[expose] public noncomputable def balance (f q : E → ℝ) (m : ℝ) (x : E) : ℝ :=
  -f x - q x * (m * ‖x‖ - lineMoment f x)

/-- Balancing with a nonnegative profile only decreases `-f` if the prescribed moment
magnitude dominates the original moment in every direction. -/
public theorem balance_le_neg {m : ℝ} (hq : ∀ x, 0 ≤ q x)
    (hm : ∀ x, lineMoment f x ≤ m * ‖x‖) (x : E) : balance f q m x ≤ -f x :=
  sub_le_self _ (mul_nonneg (hq x) (sub_nonneg.mpr (hm x)))

/-- The correction has support in the union of the two input supports. -/
public theorem tsupport_balance (f q : E → ℝ) (m : ℝ) :
    tsupport (balance f q m) ⊆ tsupport f ∪ tsupport q := by
  unfold balance
  exact (tsupport_sub (-f) _).trans (union_subset_union (tsupport_neg f).subset
    tsupport_mul_subset_left)

/-- If both inputs are smooth and supported in an annulus of positive inner radius,
the balanced weight is smooth, including at the origin. -/
public theorem contDiff_balance (ha : 0 < a) (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)
    (hs : tsupport f ⊆ {x | ‖x‖ ∈ Icc a b}) (ht : tsupport q ⊆ {x | ‖x‖ ∈ Icc a b})
    (m : ℝ) : ContDiff ℝ ∞ (balance f q m) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have h : (0 : E) ∉ tsupport (balance f q m) := by
      intro hmem
      have hle : a ≤ ‖(0 : E)‖ := ((union_subset hs ht) (tsupport_balance f q m hmem)).1
      exact ha.not_ge (by simpa using hle)
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp h)
  exact hf.contDiffAt.neg.sub (hq.contDiffAt.mul
    ((contDiffAt_const.mul (contDiffAt_id.norm ℝ hx)).sub (lineMoment_smooth ha hf hs hx)))

/-- For continuous `f,q` supported in the same annulus of positive inner radius, with
`q` of unit logarithmic integral on each nonzero line, the balanced moment in direction
`u` equals `-m * ‖u‖`. -/
public theorem lineMoment_balance (ha : 0 < a) (hf : Continuous f) (hq : Continuous q)
    (hs : tsupport f ⊆ {x | ‖x‖ ∈ Icc a b}) (ht : tsupport q ⊆ {x | ‖x‖ ∈ Icc a b})
    (hlog : ∀ u : E, u ≠ 0 → (∫ t : ℝ, q (t • u) * |t| / t ^ 2) = 1) (m : ℝ) (u : E) :
    lineMoment (balance f q m) u = -m * ‖u‖ := by
  by_cases hu : u = 0
  · subst u
    have h : (0 : E) ∉ tsupport (balance f q m) := by
      intro hmem
      have hle : a ≤ ‖(0 : E)‖ := ((union_subset hs ht) (tsupport_balance f q m hmem)).1
      exact ha.not_ge (by simpa using hle)
    simp [lineMoment, image_eq_zero_of_notMem_tsupport h]
  have hi : Integrable fun t : ℝ ↦ f (t • u) / t ^ 2 := by
    simpa using integrable_ray ha hf hs hu (fun _ ↦ 1) continuous_const
  have hj := integrable_ray ha hq ht hu _ continuous_abs
  let c := m * ‖u‖ - lineMoment f u
  have he (t : ℝ) : balance f q m (t • u) / t ^ 2 =
      -(f (t • u) / t ^ 2) - q (t • u) * |t| / t ^ 2 * c := by
    by_cases ht : t = 0
    · simp [ht]
    rw [balance, lineMoment_smul f ht, norm_smul, Real.norm_eq_abs]
    dsimp only [c]
    ring
  change (∫ t : ℝ, balance f q m (t • u) / t ^ 2) = _
  simp_rw [he]
  have hneg : Integrable fun t : ℝ ↦ -(f (t • u) / t ^ 2) := hi.neg
  rw [integral_sub hneg (hj.mul_const c), integral_neg, integral_mul_const, hlog u hu]
  unfold c lineMoment
  ring

end FractalUncertainty
