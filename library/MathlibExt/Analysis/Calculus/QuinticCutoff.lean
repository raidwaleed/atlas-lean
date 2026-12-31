/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
import MathlibExt.Analysis.Calculus.PiecewiseContDiff
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A quintic cutoff at both endpoints
-/

open Set Polynomial
open MathlibExt.Analysis.Calculus.PiecewiseContDiffWanted

namespace MathlibExt

-- Freeze a function to the left of a point where its first two derivatives vanish.
private theorem contDiff_freeze_left {p : ℝ → ℝ} (hp : ContDiff ℝ 2 p) (c : ℝ)
    (h₁ : deriv p c = 0) (h₂ : deriv (deriv p) c = 0) :
    ContDiff ℝ 2 (fun t => if t ≤ c then p c else p t) := by
  classical
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  obtain ⟨l, hl⟩ := exists_lt (min x c)
  obtain ⟨r, hr⟩ := exists_gt (max x c)
  have hlx := (lt_min_iff.mp hl).1
  obtain ⟨hxr, hcr⟩ := max_lt_iff.mp hr
  have h : ContDiffOn ℝ 2 ((Icc l c).piecewise (fun _ => p c) p) (Icc l r) := by
    refine contDiffOn_piecewise_Icc (n := 2) contDiffOn_const hp.contDiffOn ?_
    intro k hk
    have hk' : k ≤ 2 := by exact_mod_cast hk
    rw [iteratedDerivWithin_const, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hcr)
      (hp.contDiffAt.of_le (by exact_mod_cast hk')) (left_mem_Icc.mpr hcr.le)]
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl
    · simp
    · simp [h₁]
    · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h₂]
      simp
  have h' : ContDiffOn ℝ 2 (fun t => if t ≤ c then p c else p t) (Icc l r) := by
    refine h.congr fun t ht => ?_
    simp [Set.piecewise, ht.1]
  exact h'.contDiffAt (Icc_mem_nhds hlx hxr)

private theorem quintic_transition :
    let p := fun t : ℝ => 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5
    let H := fun t : ℝ => if t ≤ 0 then 0 else if t < 1 then p t else 1
    ContDiff ℝ 2 H ∧ ∀ t, H t ∈ Icc (0 : ℝ) 1 := by
  intro p H
  let q := fun t : ℝ => 30 * t ^ 2 * (1 - t) ^ 2
  have hp : ContDiff ℝ 2 p := by unfold p; fun_prop
  have hp' (t : ℝ) : HasDerivAt p (q t) t := by
    convert (((hasDerivAt_pow 3 t).const_mul 10).sub ((hasDerivAt_pow 4 t).const_mul 15)).add
      ((hasDerivAt_pow 5 t).const_mul 6) using 1
    dsimp [q]
    ring
  have hq (t : ℝ) : HasDerivAt q (60 * t * (1 - t) * (1 - 2 * t)) t := by
    convert ((hasDerivAt_pow 2 t).const_mul 30).mul
      (((hasDerivAt_id' t).const_sub (1 : ℝ)).pow 2) using 1
    simp only [Pi.pow_apply]
    ring
  have hder : deriv p = q := funext fun t => (hp' t).deriv
  have hp₀ : p 0 = 0 := by norm_num [p]
  have hp₁ : p 1 = 1 := by norm_num [p]
  constructor
  · have h₀ := contDiff_freeze_left hp 0 (by rw [hder]; norm_num [q])
      (by rw [hder, (hq 0).deriv]; norm_num)
    have h₁ := contDiff_freeze_left hp 1 (by rw [hder]; norm_num [q])
      (by rw [hder, (hq 1).deriv]; norm_num)
    -- Subtract the copy frozen at one to cancel the quintic on the right.
    convert (h₀.sub h₁).add (contDiff_const (c := 1)) using 1
    funext t
    rcases le_or_gt t 0 with ht | ht
    · simp [H, ht, ht.trans zero_le_one, hp₀, hp₁]
    rcases lt_trichotomy t 1 with h | rfl | h
    · simp [H, ht.not_ge, h, h.le, hp₁]
    · simp [H, ht.not_ge, hp₁]
    · simp [H, ht.not_ge, h.not_ge, h.not_gt]
  · have hm := monotone_of_hasDerivAt_nonneg hp' (by intro t; dsimp [q]; positivity)
    intro t
    rcases le_or_gt t 0 with ht | ht
    · simp [H, ht]
    rcases lt_or_ge t 1 with h | h
    · rw [show H t = p t by simp [H, ht.not_ge, h]]
      exact ⟨hp₀.symm.trans_le (hm ht.le), (hm h.le).trans_eq hp₁⟩
    · simp [H, ht.not_ge, h.not_gt]

/-- For `a < b` and `0 < 4δ < b - a`, the two scaled quintic transitions give a cutoff
between zero and one on `[a, b]`. It vanishes within `δ` of either endpoint and equals one
on `[a + 2δ, b - 2δ]`. Its product with any complex polynomial is `C²` on `[a, b]`.
The width assumptions ensure a nonempty plateau; the pointwise conclusions and smoothness
only need `δ > 0`. -/
public theorem endpoint_quintic_cutoff (a b δ : ℝ) (_hab : a < b) (hδ : 0 < 4 * δ)
    (_hwidth : 4 * δ < b - a) :
    let H := fun t : ℝ => if t ≤ 0 then 0 else
      if t < 1 then 10 * t ^ 3 - 15 * t ^ 4 + 6 * t ^ 5 else 1
    let χ := fun x : ℝ => H ((x - a) / δ - 1) * H ((b - x) / δ - 1)
    (∀ x ∈ Icc a b, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc a (a + δ) ∪ Icc (b - δ) b, χ x = 0) ∧
      (∀ x ∈ Icc (a + 2 * δ) (b - 2 * δ), χ x = 1) ∧
      ∀ p : ℂ[X], ContDiffOn ℝ 2 (fun x : ℝ => (χ x : ℂ) * p.eval (x : ℂ)) (Icc a b) := by
  intro H χ
  have hpos : 0 < δ := by linarith
  obtain ⟨hs, hr⟩ : ContDiff ℝ 2 H ∧ ∀ t, H t ∈ Icc (0 : ℝ) 1 := quintic_transition
  have hzero {u : ℝ} (hu : u ≤ δ) : H (u / δ - 1) = 0 :=
    ite_eq_left (sub_nonpos.mpr ((div_le_iff₀ hpos).mpr (by simpa using hu)))
  have hone {u : ℝ} (hu : 2 * δ ≤ u) : H (u / δ - 1) = 1 := by
    have h : 1 ≤ u / δ - 1 := by linarith [(le_div_iff₀ hpos).mpr hu]
    simp [H, h.not_gt, not_le.mpr (zero_lt_one.trans_le h)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _
    have hl := hr ((x - a) / δ - 1)
    have hr' := hr ((b - x) / δ - 1)
    exact ⟨mul_nonneg hl.1 hr'.1, (mul_le_of_le_one_left hr'.1 hl.2).trans hr'.2⟩
  · rintro x (hx | hx)
    · exact mul_eq_zero_of_left (hzero (by linarith [hx.2] : x - a ≤ δ)) _
    · exact mul_eq_zero_of_right _ (hzero (by linarith [hx.1] : b - x ≤ δ))
  · intro x hx
    unfold χ
    rw [hone (by linarith [hx.1] : 2 * δ ≤ x - a), hone (by linarith [hx.2] : 2 * δ ≤ b - x),
      one_mul]
  · intro p
    have hχ : ContDiff ℝ 2 χ :=
      (hs.comp (f := fun x : ℝ => (x - a) / δ - 1) (by fun_prop)).mul
        (hs.comp (f := fun x : ℝ => (b - x) / δ - 1) (by fun_prop))
    have hp : ContDiff ℂ 2 (fun z : ℂ => p.eval z) := by
      simpa only [coe_aeval_eq_eval] using p.contDiff_aeval (𝕜 := ℂ) 2
    have hc : ContDiff ℝ 2 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    exact ((hc.comp hχ).mul ((hp.restrict_scalars ℝ).comp hc)).contDiffOn

end MathlibExt
