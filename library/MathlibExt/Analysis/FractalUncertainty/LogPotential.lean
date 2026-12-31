/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.FractalUncertainty.ComplexWeight
import MathlibExt.Analysis.InnerProductSpace.NormSqHessian
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Logarithmic weights on a complexified inner product space

Adding the logarithm of one plus the squared radius gives a strict lower bound on the
Levi form. A second logarithm with a smaller positive constant does not spoil it.
-/

open Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace FractalUncertainty

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared Euclidean length in real and imaginary coordinates, rather than the squared
maximum norm of the product type. -/
@[expose] public noncomputable def radiusSq (z : E × E) : ℝ := ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2

omit [InnerProductSpace ℝ E] in
/-- The squared Euclidean length is nonnegative. -/
public lemma radiusSq_nonneg (z : E × E) : 0 ≤ radiusSq z := by unfold radiusSq; positivity

/-- Squared Euclidean length is smooth in the two real coordinates. -/
public lemma smooth_radiusSq : ContDiff ℝ ∞ (radiusSq (E := E)) :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)

private lemma orthogonal_pair_bound {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (z v w : F) (hv : ‖w‖ ^ 2 = ‖v‖ ^ 2) (ho : ⟪v, w⟫ = 0) :
    ⟪z, v⟫ ^ 2 + ⟪z, w⟫ ^ 2 ≤ ‖z‖ ^ 2 * ‖v‖ ^ 2 := by
  by_cases h : v = 0
  · have hw : w = 0 := by simpa [h] using hv
    simp [h, hw]
  let a := ⟪z, v⟫
  let b := ⟪z, w⟫
  have he := sq_nonneg ‖(‖v‖ ^ 2) • z - (a • v + b • w)‖
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    ho, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, hv] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (norm_pos_iff.mpr h))
  unfold a b at he
  linarith

private lemma pair_bound (z v : E × E) :
    (⟪z.1, v.1⟫ + ⟪z.2, v.2⟫) ^ 2 + (⟪z.1, (turn v).1⟫ + ⟪z.2, (turn v).2⟫) ^ 2 ≤
      radiusSq z * radiusSq v := by
  let L := fun t : E × E ↦ WithLp.toLp 2 t
  have hv : ‖L (turn v)‖ ^ 2 = ‖L v‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change ‖-v.2‖ ^ 2 + ‖v.1‖ ^ 2 = ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2
    rw [norm_neg, add_comm]
  have ho : ⟪L v, L (turn v)⟫ = 0 := by
    change ⟪v.1, -v.2⟫ + ⟪v.2, v.1⟫ = 0
    rw [inner_neg_right, real_inner_comm v.1 v.2, neg_add_cancel]
  have h := orthogonal_pair_bound (L z) (L v) (L (turn v)) hv ho
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2] at h
  exact h

private lemma radiusSq_deriv (z v : E × E) :
    fderiv ℝ radiusSq z v = 2 * (⟪z.1, v.1⟫ + ⟪z.2, v.2⟫) := by
  have h₁ := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt (x := z) |>.norm_sq
  have h₂ := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt (x := z) |>.norm_sq
  have h : fderiv ℝ radiusSq z = _ := (h₁.add h₂).fderiv
  rw [h]
  simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  change (⟪z.1, v.1⟫ + ⟪z.1, v.1⟫) + (⟪z.2, v.2⟫ + ⟪z.2, v.2⟫) = _
  ring

private lemma trace_radiusSq (z v : E × E) : tracePair radiusSq z v = 4 * radiusSq v := by
  let L := ContinuousLinearMap.fst ℝ E E
  let g := fun x : E ↦ ‖x‖ ^ 2
  have hg : ContDiffAt ℝ 2 g (L z) := contDiffAt_id.norm_sq ℝ
  have h : tracePair (g ∘ L) z v = 2 * radiusSq v := by
    rw [tracePair, second_linear L z v hg, second_linear L z (turn v) hg]
    change second g z.1 v.1 v.1 + second g z.1 (-v.2) (-v.2) = _
    simp only [second, g, fderiv_fderiv_norm_sq_apply, real_inner_self_eq_norm_sq, norm_neg,
      radiusSq]
    ring
  change tracePair (fun w ↦ (g ∘ L) w + ‖w.2‖ ^ 2) z v = _
  rw [tracePair_add (hg.comp z L.contDiff.contDiffAt) (contDiffAt_snd.norm_sq ℝ), h,
    tracePair_height_sq]
  unfold radiusSq
  ring

/-- For `b > 0`, the complex line trace of `log (b + radiusSq z)` is at least
`4 * b * radiusSq v / (b + radiusSq z)²` in direction `v`. -/
public lemma tracePair_log_radiusSq {b : ℝ} (hb : 0 < b) (z v : E × E) :
    4 * b * radiusSq v / (b + radiusSq z) ^ 2 ≤
      tracePair (fun w ↦ Real.log (b + radiusSq w)) z v := by
  let g := fun w : E × E ↦ b + radiusSq w
  have hg : ContDiffAt ℝ 2 g z := contDiffAt_const.add
    (smooth_radiusSq.contDiffAt.of_le (by simp))
  have hp : 0 < g z := add_pos_of_pos_of_nonneg hb (radiusSq_nonneg z)
  have hd : ∀ᶠ t in 𝓝 (g z), HasDerivAt Real.log (t⁻¹) t :=
    (eventually_ne_nhds hp.ne').mono fun _ ht ↦ Real.hasDerivAt_log ht
  have he (w : E × E) := second_comp hg (Real.contDiffAt_log.mpr hp.ne') hd
    ((hasDerivAt_id' (g z)).inv hp.ne') w
  have htr : tracePair g z v = 4 * radiusSq v := by
    unfold g
    rw [tracePair_add contDiffAt_const (smooth_radiusSq.contDiffAt.of_le (by simp)),
      tracePair_const, zero_add, trace_radiusSq]
  change 4 * b * radiusSq v / g z ^ 2 ≤ tracePair (Real.log ∘ g) z v
  rw [tracePair, he, he]
  have hder (w : E × E) : fderiv ℝ g z w = 2 * (⟪z.1, w.1⟫ + ⟪z.2, w.2⟫) := by
    rw [show fderiv ℝ g z = fderiv ℝ radiusSq z from fderiv_const_add b, radiusSq_deriv]
  rw [hder, hder]
  field_simp
  unfold tracePair at htr
  have hh := congrArg (fun c ↦ (g z) * c) htr
  dsimp only [g] at hh ⊢
  linarith [pair_bound z v]

/-- The logarithmically augmented potential, with both radial parameters exposed. -/
@[expose] public noncomputable def potential (Ψ : E × E → ℝ) (c b N : ℝ) (z : E × E) : ℝ :=
  2 * c * Ψ z + Real.log (1 + radiusSq z) + N * Real.log (b + radiusSq z)

/-- For smooth `Ψ` with nonnegative complex line traces, `c,N ≥ 0` and `b > 0`, the
augmented potential is smooth and its trace at `z` in direction `v` is at least
`4 * radiusSq v / (1 + radiusSq z)²`. -/
public theorem potential_strict {Ψ : E × E → ℝ} (h : ContDiff ℝ ∞ Ψ)
    (ht : ∀ z v, 0 ≤ tracePair Ψ z v) {c b N : ℝ} (hl : 0 ≤ c) (hb : 0 < b) (hn : 0 ≤ N) :
    ContDiff ℝ ∞ (potential Ψ c b N) ∧ ∀ z v,
      4 * radiusSq v / (1 + radiusSq z) ^ 2 ≤ tracePair (potential Ψ c b N) z v := by
  have hlog (c : ℝ) (hc : 0 < c) : ContDiff ℝ ∞ (fun z : E × E ↦ Real.log (c + radiusSq z)) :=
    (contDiff_const.add smooth_radiusSq).log fun z ↦ (add_pos_of_pos_of_nonneg hc
      (radiusSq_nonneg z)).ne'
  have he : ContDiff ℝ ∞ (fun z ↦ 2 * c * Ψ z) := contDiff_const.mul h
  have ht' : ContDiff ℝ ∞ (fun z : E × E ↦ N * Real.log (b + radiusSq z)) :=
    contDiff_const.mul (hlog b hb)
  refine ⟨(he.add (hlog 1 one_pos)).add ht', ?_⟩
  intro z v
  have h1 := (hlog 1 one_pos).contDiffAt (x := z) |>.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  have h2 := (hlog b hb).contDiffAt (x := z) |>.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)
  unfold potential
  rw [tracePair_add ((he.contDiffAt.of_le (by simp)).add h1) (ht'.contDiffAt.of_le (by simp)),
    tracePair_add (he.contDiffAt.of_le (by simp)) h1, tracePair_mul (h.contDiffAt.of_le (by simp)),
    tracePair_mul h2]
  have h3 := tracePair_log_radiusSq one_pos z v
  rw [mul_one] at h3
  have h4 := (show 0 ≤ 4 * b * radiusSq v / (b + radiusSq z) ^ 2 from
    div_nonneg (mul_nonneg (by positivity) (radiusSq_nonneg _)) (sq_nonneg _)).trans
    (tracePair_log_radiusSq hb z v)
  linarith [mul_nonneg hn h4, mul_nonneg (by positivity : 0 ≤ 2 * c) (ht z v)]

end FractalUncertainty
