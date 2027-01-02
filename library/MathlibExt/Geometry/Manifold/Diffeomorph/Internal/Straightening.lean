/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import MathlibExt.Geometry.Manifold.Diffeomorph.Internal.FamilyFlow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Straightening smooth families of vector fields

Let `X : Q × (ℝ × F) → ℝ × F` be a bounded smooth family of vector fields on `ℝ × F` that all are
the constant field `(1, 0)` outside a fixed ball. Suppose that each of them has a Lyapunov function:
a differentiable function that it increases at a uniformly positive rate. Then there is a smooth
family of diffeomorphisms of `ℝ × F`, with smooth inverses, that carry the horizontal lines, run
through at unit speed, to the integral curves of the fields.
-/

noncomputable section

open scoped ContDiff
open Set

namespace Diffeomorph.Internal

/-- The vector field `X` increases some differentiable function at a uniformly positive rate. -/
def HasLyapunov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (X : E → E) : Prop :=
  ∃ w : E → ℝ, ∃ c > 0, Differentiable ℝ w ∧ ∀ p, c ≤ fderiv ℝ w p (X p)

variable {Q F : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- An integral curve of a smooth field that equals `(1, 0)` outside a ball is a horizontal line for
nonpositive times if it is to the left of the ball at the time `0`. -/
private lemma eq_line_of_nonpos {X : ℝ × F → ℝ × F} {R : ℝ} (hX : ContDiff ℝ ∞ X)
    (hX1 : ∀ p, R ≤ ‖p‖ → X p = (1, 0)) {f : ℝ → ℝ × F} (hf : ∀ t, HasDerivAt f (X (f t)) t)
    (h0 : (f 0).1 ≤ -R) {s : ℝ} (hs : s ≤ 0) : f s = ((f 0).1 + s, (f 0).2) := by
  refine integralCurve_eq_of_le hX (fun t _ ↦ hf t) (g := fun s ↦ ((f 0).1 + s, (f 0).2))
    (fun t ht ↦ ?_) (by simp) hs
  rw [hX1 _ ((le_abs.mpr (Or.inr ?_)).trans (norm_fst_le ((f 0).1 + t, (f 0).2)))]
  · exact ((hasDerivAt_id t).const_add _).prodMk (hasDerivAt_const t _)
  · linarith

/-- Every integral curve of a field that equals `(1, 0)` outside a ball and has a Lyapunov function
is to the left of the ball at some time. -/
private lemma exists_fst_lt {X : ℝ × F → ℝ × F} {R : ℝ}
    (hX1 : ∀ p, R ≤ ‖p‖ → X p = (1, 0)) (hL : HasLyapunov X) {f : ℝ → ℝ × F}
    (hf : ∀ t, HasDerivAt f (X (f t)) t) : ∃ s, (f s).1 < -R := by
  obtain ⟨w, c, hc, hw, hwX⟩ := hL
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × F) R).exists_bound_of_continuousOn
    hw.continuous.continuousOn
  -- the Lyapunov function goes to `-∞` in the past
  have hdec : ∀ t ≤ 0, w (f t) ≤ w (f 0) + c * t := by
    intro t ht
    have hd : ∀ u, HasDerivAt (fun t ↦ w (f t) - c * t) (fderiv ℝ w (f u) (X (f u)) - c) u :=
      fun u ↦ ((hw (f u)).hasFDerivAt.comp_hasDerivAt u (hf u)).sub (hasDerivAt_const_mul c)
    have hmono : Monotone fun t ↦ w (f t) - c * t := by
      refine monotone_of_deriv_nonneg (fun u ↦ (hd u).differentiableAt) fun u ↦ ?_
      rw [(hd u).deriv]
      exact sub_nonneg.mpr (hwX (f u))
    have := hmono ht
    simp only [mul_zero, sub_zero] at this
    linarith
  -- so the curve leaves the ball
  set t₁ : ℝ := min 0 (-(|w (f 0)| + C + 1) / c) with ht₁
  have hout : ∀ t ≤ t₁, R ≤ ‖f t‖ := by
    intro t ht
    by_contra hlt
    have h2 := hC (f t) (by simpa using (not_le.mp hlt).le)
    have h3 := hdec t (ht.trans (min_le_left _ _))
    have h4 := mul_le_mul_of_nonneg_left (ht.trans (min_le_right _ _)) hc.le
    rw [mul_div_cancel₀ _ hc.ne'] at h4
    rw [Real.norm_eq_abs] at h2
    linarith [neg_abs_le (w (f t)), le_abs_self (w (f 0))]
  -- and its first coordinate changes at unit speed there
  have hfst : ∀ t ≤ t₁, (f t).1 = (f t₁).1 + (t - t₁) := by
    intro t ht
    have hd : ∀ u ≤ t₁, HasDerivAt (fun u ↦ (f u).1 - u) 0 u := by
      intro u hu
      have h1 : HasDerivAt (fun u ↦ (f u).1) (X (f u)).1 u := (hf u).fst
      rw [hX1 _ (hout u hu)] at h1
      have h2 : HasDerivAt (fun u ↦ (f u).1 - u) (1 - 1) u := h1.sub (hasDerivAt_id u)
      rwa [sub_self] at h2
    have := constant_of_has_deriv_right_zero (f := fun u ↦ (f u).1 - u) (a := t) (b := t₁)
      (fun u hu ↦ (hd u hu.2).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u hu.2.le).hasDerivWithinAt) t₁ (right_mem_Icc.mpr ht)
    linarith
  refine ⟨min t₁ (t₁ - (f t₁).1 - R - 1), ?_⟩
  rw [hfst _ (min_le_left _ _)]
  linarith [min_le_right t₁ (t₁ - (f t₁).1 - R - 1)]

/-- A bounded smooth family of fields that equal `(1, 0)` outside one ball and have Lyapunov
functions is the image of the constant field `(1, 0)` under a smooth family of diffeomorphisms with
smooth inverses. -/
theorem exists_straightening {X : Q × (ℝ × F) → ℝ × F} (hX : ContDiff ℝ ∞ X) {B : ℝ}
    (hB : ∀ p, ‖X p‖ ≤ B) {R : ℝ} (hX1 : ∀ q p, R ≤ ‖p‖ → X (q, p) = (1, 0))
    (hL : ∀ q, HasLyapunov fun p ↦ X (q, p)) :
    ∃ g g' : Q × (ℝ × F) → ℝ × F, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g' ∧
      (∀ q p, g (q, g' (q, p)) = p) ∧ (∀ q p, g' (q, g (q, p)) = p) ∧
      (∀ q t y, HasDerivAt (fun s ↦ g (q, (s, y))) (X (q, g (q, (t, y)))) t) ∧
      (∀ q p, fderiv ℝ (fun p ↦ g' (q, p)) p (X (q, p)) = (1, 0)) ∧
      (∀ q t y, t ≤ -R → g (q, (t, y)) = (t, y)) ∧
      ∀ q t y, R ≤ ‖y‖ → g (q, (t, y)) = (t, y) := by
  obtain ⟨φ, hφ, hφ0, hφd, hφa⟩ := exists_smooth_family_flow hX hB
  have hXq : ∀ q, ContDiff ℝ ∞ fun p ↦ X (q, p) := fun q ↦
    hX.comp (contDiff_const.prodMk contDiff_id)
  let g : Q × (ℝ × F) → ℝ × F := fun p ↦ φ (p.2.1 + R, (p.1, (-R, p.2.2)))
  have hgd : ∀ q t y, HasDerivAt (fun s ↦ g (q, (s, y))) (X (q, g (q, (t, y)))) t := fun q t y ↦
    (hφd q (-R, y) (t + R)).comp_add_const t R
  have hgl : ∀ q t y, t ≤ -R → g (q, (t, y)) = (t, y) := by
    intro q t y ht
    have h := eq_line_of_nonpos (hXq q) (hX1 q) (f := fun s ↦ φ (s, (q, (-R, y))))
      (fun s ↦ hφd q (-R, y) s) (by rw [hφ0]) (s := t + R) (by linarith)
    simp only [g, h, hφ0]
    simp
  have hgy : ∀ q t y, R ≤ ‖y‖ → g (q, (t, y)) = (t, y) := by
    intro q t y hy
    have h1 : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ ((s, y) : ℝ × F)) (X (q, (s, y))) s := fun s ↦ by
      rw [hX1 q _ (hy.trans (norm_snd_le (s, y)))]
      exact (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    exact congrFun (integralCurve_unique (hXq q) (f := fun s ↦ g (q, (s, y))) (t₀ := -R)
      (fun s ↦ hgd q s y) h1 (hgl q (-R) y le_rfl)) t
  have hshift : ∀ q s t y, φ (s, (q, g (q, (t, y)))) = g (q, (t + s, y)) := by
    intro q s t y
    simp only [g]
    rw [← hφa, ← add_assoc, add_comm s t]
  -- points that are mapped to the left are fixed
  have hfix : ∀ q t y, (g (q, (t, y))).1 ≤ -R → g (q, (t, y)) = (t, y) := by
    intro q t y h
    have h1 := eq_line_of_nonpos (hXq q) (hX1 q) (f := fun s ↦ φ (s, (q, g (q, (t, y)))))
      (fun s ↦ hφd q _ s) (by rwa [hφ0]) (min_le_left 0 (-R - t))
    simp only [hφ0] at h1
    rw [hshift, hgl q _ _ (by linarith [min_le_right 0 (-R - t)]), Prod.mk.injEq] at h1
    exact Prod.ext (by linarith [h1.1]) h1.2.symm
  -- every orbit comes from the left; this gives the inverse maps
  choose σ hσ using fun q p ↦ exists_fst_lt (hX1 q) (hL q) (fun s ↦ hφd q p s)
  let g' : Q × (ℝ × F) → ℝ × F := fun p ↦
    ((φ (σ p.1 p.2, p)).1 - σ p.1 p.2, (φ (σ p.1 p.2, p)).2)
  have hgφ : ∀ s q p, (φ (s, (q, p))).1 < -R →
      g (q, ((φ (s, (q, p))).1 - s, (φ (s, (q, p))).2)) = p := by
    intro s q p h
    rw [sub_eq_add_neg, ← hshift, hgl q _ _ h.le]
    change φ (-s, (q, φ (s, (q, p)))) = p
    rw [← hφa, neg_add_cancel, hφ0]
  have hg'g : ∀ q p, g' (q, g (q, p)) = p := by
    rintro q ⟨t, y⟩
    have h := hσ q (g (q, (t, y)))
    simp only [g']
    rw [hshift] at h ⊢
    rw [hfix _ _ _ h.le, add_sub_cancel_right]
  have hg' : ContDiff ℝ ∞ g' := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨q, p⟩
    have h1 : ContDiff ℝ ∞ fun z ↦ φ (σ q p, z) := hφ.comp (contDiff_const.prodMk contDiff_id)
    refine ((h1.fst.sub contDiff_const).prodMk h1.snd).contDiffAt.congr_of_eventuallyEq
      (f := fun z ↦ ((φ (σ q p, z)).1 - σ q p, (φ (σ q p, z)).2)) ?_
    filter_upwards [(isOpen_lt h1.continuous.fst continuous_const).mem_nhds (hσ q p)] with z hz
    have h2 := hg'g z.1 ((φ (σ q p, z)).1 - σ q p, (φ (σ q p, z)).2)
    rwa [hgφ _ z.1 z.2 hz] at h2
  have hgg' : ∀ q p, g (q, g' (q, p)) = p := fun q p ↦ hgφ _ q p (hσ q p)
  refine ⟨g, g', hφ.comp (by fun_prop), hg', hgg', hg'g, hgd, fun q p ↦ ?_, hgl, hgy⟩
  obtain ⟨⟨t, y⟩, rfl⟩ : ∃ v, g (q, v) = p := ⟨g' (q, p), hgg' q p⟩
  have h1 : ContDiff ℝ ∞ fun p ↦ g' (q, p) := hg'.comp (contDiff_const.prodMk contDiff_id)
  have h2 := (h1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hgd q t y)
  rw [show (fun p ↦ g' (q, p)) ∘ (fun s ↦ g (q, (s, y))) = fun s ↦ (s, y) from
    funext fun s ↦ hg'g q (s, y)] at h2
  exact h2.unique ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

end Diffeomorph.Internal
