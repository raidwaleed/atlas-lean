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
import MathlibExt.Geometry.Manifold.Diffeomorph.Internal.InverseFamily
import MathlibExt.Geometry.Manifold.Diffeomorph.Internal.SlowTransition
import MathlibExt.Geometry.Manifold.Diffeomorph.Internal.Straightening
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Isotopies of families of diffeomorphisms of the plane

Let `P` be a finite-dimensional real normed space and let `f : P × (ℝ × ℝ) → ℝ × ℝ` be a smooth
family of diffeomorphisms of the plane whose inverses form a smooth family, too. If `f (p, v) = v`
for all `(p, v)` outside a ball of `P × (ℝ × ℝ)`, then `f` is smoothly isotopic to the constant
family of identity maps, through families of the same kind with one common ball.
-/

noncomputable section

open scoped ContDiff Topology
open Set Real

namespace Diffeomorph.Internal

/-!
### Logarithms of planar vector fields

A pair of real functions `(a, b)` is a logarithm of a planar vector field if the field is
`exp (a + i b)`, read as a point of the plane.
-/

section Log

/-- The complex number `exp (a + i b)`, read as a point of the plane. -/
private def expPair (a b : ℝ) : ℝ × ℝ := (exp a * cos b, exp a * sin b)

/-- The point `expPair 0 0` is `(1, 0)`. -/
private lemma expPair_zero : expPair 0 0 = (1, 0) := by simp [expPair]

/-- The function `expPair` of smooth functions is smooth. -/
private lemma contDiff_expPair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : E → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ fun p ↦ expPair (a p) (b p) :=
  ((contDiff_exp.comp ha).mul (contDiff_cos.comp hb)).prodMk
    ((contDiff_exp.comp ha).mul (contDiff_sin.comp hb))

/-- The norm of `expPair a b` is at most `exp a`. -/
private lemma norm_expPair_le (a b : ℝ) : ‖expPair a b‖ ≤ exp a := by
  simp only [expPair, Prod.norm_mk, norm_mul, norm_eq_abs, abs_exp, sup_le_iff]
  exact ⟨mul_le_of_le_one_right (exp_pos a).le (abs_cos_le_one b),
    mul_le_of_le_one_right (exp_pos a).le (abs_sin_le_one b)⟩

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A smooth family of planar vector fields without zeros that equals `(1, 0)` outside a ball has a
smooth logarithm that vanishes outside this ball. -/
private lemma exists_planar_log {ξ : P × (ℝ × ℝ) → ℝ × ℝ} (hξ : ContDiff ℝ ∞ ξ)
    (hξ0 : ∀ z, ξ z ≠ 0) {R : ℝ} (hξ1 : ∀ z, R ≤ ‖z‖ → ξ z = (1, 0)) :
    ∃ a b : P × (ℝ × ℝ) → ℝ, ContDiff ℝ ∞ a ∧ ContDiff ℝ ∞ b ∧
      (∀ z, R ≤ ‖z‖ → a z = 0) ∧ (∀ z, R ≤ ‖z‖ → b z = 0) ∧
      ∀ z, ξ z = expPair (a z) (b z) := by
  let ζ : P × (ℝ × ℝ) → ℂ := fun z ↦ Complex.equivRealProdCLM.symm (ξ z)
  have hζ : ContDiff ℝ ∞ ζ := Complex.equivRealProdCLM.symm.contDiff.comp hξ
  have hζ0 : ∀ z, ζ z ≠ 0 := fun z ↦ by simpa [ζ] using hξ0 z
  have hζ1 : ∀ z, R ≤ ‖z‖ → ζ z = 1 := fun z hz ↦ by
    simp only [ζ, hξ1 z hz]
    apply Complex.ext <;> simp
  have hnorm : ∀ (p : P) (t y : ℝ), ‖(p, (t, y))‖ = max ‖p‖ (max |t| |y|) := fun p t y ↦ rfl
  -- a continuous complex logarithm that vanishes at one point outside the ball
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨ζ, hζ.continuous⟩ (a₀ := (0, (R, 0))) (e₀ := 0)
    (by simp [hζ1 (0, (R, 0)) (by simp [hnorm, le_abs_self])]) hζ0
  have hLexp : ∀ z, Complex.exp (L z) = ζ z := fun z ↦ congrFun hL z
  have hLs : ContDiff ℝ ∞ L := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have h1 : ContDiffAt ℝ ∞ (fun y ↦ L z + Complex.log (ζ y / ζ z)) z := by
      refine contDiffAt_const.add (ContDiffAt.comp z (g := Complex.log) ?_
        (hζ.contDiffAt.div_const (ζ z)))
      exact (Complex.contDiffAt_log (by simp [hζ0 z])).restrict_scalars ℝ
    refine h1.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y in 𝓝 z, (L y - L z).im ∈ Ioo (-π) π := by
      have h3 : Continuous fun y ↦ (L y - L z).im := by fun_prop
      exact h3.continuousAt.eventually_mem (Ioo_mem_nhds (by simp [pi_pos]) (by simp [pi_pos]))
    filter_upwards [h2] with y hy
    rw [← hLexp, ← hLexp, ← Complex.exp_sub, Complex.log_exp hy.1 hy.2.le]
    ring
  -- it vanishes on every convex set outside the ball that contains one of its zeros
  have hconv : ∀ C : Set (P × (ℝ × ℝ)), Convex ℝ C → (∀ z ∈ C, R ≤ ‖z‖) → ∀ z₁ ∈ C, L z₁ = 0 →
      ∀ z ∈ C, L z = 0 := fun C hC hCR z₁ hz₁ h0 ↦
    Complex.isCoveringMap_exp.eqOn_of_comp_eqOn (g₁ := L) (g₂ := fun _ ↦ 0) hC.isPreconnected
      L.continuous.continuousOn continuousOn_const
      (fun z hz ↦ Subtype.ext (by simp [hLexp, hζ1 z (hCR z hz)])) hz₁ h0
  have hhalf : ∀ f : P × (ℝ × ℝ) →ₗ[ℝ] ℝ, (∀ z, f z ≤ ‖z‖) → ∀ z₁, R ≤ f z₁ → L z₁ = 0 →
      ∀ z, R ≤ f z → L z = 0 := fun f hf z₁ h1 h0 z hz ↦
    hconv (f ⁻¹' Ici R) ((convex_Ici R).linear_preimage f) (fun z hz ↦ le_trans hz (hf z))
      z₁ h1 h0 z hz
  -- the outside of the ball is covered by five kinds of convex sets
  let T : P × (ℝ × ℝ) →ₗ[ℝ] ℝ := .fst ℝ ℝ ℝ ∘ₗ .snd ℝ P (ℝ × ℝ)
  let Y : P × (ℝ × ℝ) →ₗ[ℝ] ℝ := .snd ℝ ℝ ℝ ∘ₗ .snd ℝ P (ℝ × ℝ)
  have h1 : ∀ z : P × (ℝ × ℝ), R ≤ z.2.1 → L z = 0 :=
    hhalf T (fun z ↦ by simp [T, hnorm z.1 z.2.1 z.2.2, le_abs_self]) (0, (R, 0)) le_rfl hL0
  have h2 : ∀ z : P × (ℝ × ℝ), R ≤ z.2.2 → L z = 0 :=
    hhalf Y (fun z ↦ by simp [Y, hnorm z.1 z.2.1 z.2.2, le_abs_self]) (0, (R, R)) le_rfl
      (h1 _ le_rfl)
  have h3 : ∀ z : P × (ℝ × ℝ), R ≤ -z.2.2 → L z = 0 :=
    hhalf (-Y) (fun z ↦ by simp [Y, hnorm z.1 z.2.1 z.2.2, neg_le_abs]) (0, (R, -R))
      (by simp [Y]) (h1 _ le_rfl)
  have h4 : ∀ z : P × (ℝ × ℝ), R ≤ -z.2.1 → L z = 0 :=
    hhalf (-T) (fun z ↦ by simp [T, hnorm z.1 z.2.1 z.2.2, neg_le_abs]) (0, (-R, R))
      (by simp [T]) (h2 _ le_rfl)
  have hfar : ∀ z, R ≤ ‖z‖ → L z = 0 := by
    rintro ⟨p, t, y⟩ hz
    rw [hnorm, le_max_iff, le_max_iff, le_abs, le_abs] at hz
    rcases hz with h | (h | h) | h | h
    · exact hconv ({p} ×ˢ univ) ((convex_singleton p).prod convex_univ)
        (fun z hz ↦ h.trans (by rw [← hz.1]; exact norm_fst_le z)) (p, (R, 0)) ⟨rfl, trivial⟩
        (h1 _ le_rfl) _ ⟨rfl, trivial⟩
    · exact h1 _ h
    · exact h4 _ h
    · exact h2 _ h
    · exact h3 _ h
  refine ⟨fun z ↦ (L z).re, fun z ↦ (L z).im, Complex.reCLM.contDiff.comp hLs,
    Complex.imCLM.contDiff.comp hLs, fun z hz ↦ by simp [hfar z hz],
    fun z hz ↦ by simp [hfar z hz], fun z ↦ ?_⟩
  rw [expPair, ← Complex.exp_re, ← Complex.exp_im, hLexp]
  exact (Complex.equivRealProdCLM.apply_symm_apply (ξ z)).symm

end Log

/-! ### Lyapunov functions of planar vector fields -/

section Lyapunov

private lemma expPair_ne_zero (a b : ℝ) : expPair a b ≠ 0 := by
  intro h
  simp only [expPair, Prod.mk_eq_zero, mul_eq_zero, (exp_pos _).ne', false_or] at h
  simpa [h.1, h.2] using sin_sq_add_cos_sq b

/-- The rotation of the plane by a right angle. -/
private def quarterTurn : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (-ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)

private lemma quarterTurn_apply (p : ℝ × ℝ) : quarterTurn p = (-p.2, p.1) := rfl

private lemma quarterTurn_quarterTurn (p : ℝ × ℝ) : quarterTurn (quarterTurn p) = -p := rfl

private lemma norm_quarterTurn (p : ℝ × ℝ) : ‖quarterTurn p‖ = ‖p‖ := by
  rw [quarterTurn_apply, Prod.norm_mk, norm_neg, max_comm, Prod.norm_def]

private lemma expPair_add (a b b' : ℝ) :
    expPair a (b + b') = cos b' • expPair a b + sin b' • quarterTurn (expPair a b) := by
  simp only [expPair, quarterTurn_apply, cos_add, sin_add]
  ext <;> simp <;> ring

/-- A continuous field that equals `(1, 0)` outside a ball and increases a smooth function
everywhere has a Lyapunov function. -/
private lemma hasLyapunov_of_pos {X : ℝ × ℝ → ℝ × ℝ} (hX : Continuous X) {R : ℝ}
    (hX1 : ∀ p, R ≤ ‖p‖ → X p = (1, 0)) {W : ℝ × ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    (hpos : ∀ p, 0 < fderiv ℝ W p (X p)) : HasLyapunov X := by
  have hK := isCompact_closedBall (0 : ℝ × ℝ) R
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hX.continuousOn
  obtain ⟨c, hc, hcW⟩ := hK.exists_forall_le' (a := 0) (f := fun p ↦ fderiv ℝ W p (X p))
    ((hW.continuous_fderiv (by simp)).clm_apply hX).continuousOn fun p _ ↦ hpos p
  have hd : ∀ p, HasFDerivAt (fun p ↦ (|C| + 1) / c * W p + p.1)
      (((|C| + 1) / c) • fderiv ℝ W p + ContinuousLinearMap.fst ℝ ℝ ℝ) p := fun p ↦
    ((hW.differentiable (by simp) p).hasFDerivAt.const_mul _).add hasFDerivAt_fst
  refine ⟨_, 1, one_pos, fun p ↦ (hd p).differentiableAt, fun p ↦ ?_⟩
  rw [(hd p).fderiv]
  change 1 ≤ (|C| + 1) / c * fderiv ℝ W p (X p) + (X p).1
  have hk : 0 < (|C| + 1) / c := by positivity
  rcases le_total R ‖p‖ with hp | hp
  · have h1 : (X p).1 = 1 := by rw [hX1 p hp]
    linarith [mul_pos hk (hpos p)]
  · have hp' : p ∈ Metric.closedBall (0 : ℝ × ℝ) R := by simpa using hp
    have h1 := mul_le_mul_of_nonneg_left (hcW p hp') hk.le
    rw [div_mul_cancel₀ _ hc.ne'] at h1
    have h2 : |(X p).1| ≤ C := (norm_fst_le (X p)).trans (hC p hp')
    linarith [neg_abs_le (X p).1, le_abs_self C]

/-- A smooth field without zeros that equals `(1, 0)` outside a ball and has a Lyapunov function has
a smooth first integral that increases along the field turned by a right angle. -/
private lemma exists_firstIntegral {X : ℝ × ℝ → ℝ × ℝ} (hX : ContDiff ℝ ∞ X) {R : ℝ}
    (hX1 : ∀ p, R ≤ ‖p‖ → X p = (1, 0)) (hX0 : ∀ p, X p ≠ 0) (hL : HasLyapunov X) :
    ∃ W : ℝ × ℝ → ℝ, ContDiff ℝ ∞ W ∧ (∀ p, fderiv ℝ W p (X p) = 0) ∧
      ∀ p, 0 < fderiv ℝ W p (quarterTurn (X p)) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
    hX.continuous.continuousOn
  have hB : ∀ p, ‖X p‖ ≤ max C 1 := by
    intro p
    rcases le_total R ‖p‖ with hp | hp
    · simp [hX1 p hp]
    · exact (hC p (by simpa using hp)).trans (le_max_left _ _)
  obtain ⟨g, g', hg, hg', hgg', hg'g, -, hg'X, hgl, -⟩ := exists_straightening (Q := ℝ)
    (X := fun q ↦ X q.2) (hX.comp contDiff_snd) (fun p ↦ hB p.2) (fun _ p hp ↦ hX1 p hp)
    fun _ ↦ hL
  let W : ℝ × ℝ → ℝ := fun p ↦ (g' (0, p)).2
  have hW : ContDiff ℝ ∞ W := (hg'.comp (contDiff_const.prodMk contDiff_id)).snd
  have hWd : ∀ p, HasFDerivAt W (fderiv ℝ W p) p := fun p ↦
    (hW.differentiable (by simp) p).hasFDerivAt
  have hWg : ∀ p, W (g (0, p)) = p.2 := fun p ↦ by simp only [W, hg'g]
  have hW0 : ∀ p, fderiv ℝ W p (X p) = 0 := by
    intro p
    have h3 : ContDiff ℝ ∞ fun p ↦ g' (0, p) := hg'.comp (contDiff_const.prodMk contDiff_id)
    rw [(h3.differentiable (by simp) p).hasFDerivAt.snd.fderiv, ContinuousLinearMap.comp_apply,
      hg'X, ContinuousLinearMap.coe_snd']
  -- the derivative of `W` does not vanish on the turned field
  have hne : ∀ p, fderiv ℝ W p (quarterTurn (X p)) ≠ 0 := by
    intro p hD
    have hzero : fderiv ℝ W p = 0 := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have h3 : ((X p).1 ^ 2 + (X p).2 ^ 2) • v = (v.1 * (X p).1 + v.2 * (X p).2) • X p +
          (-v.1 * (X p).2 + v.2 * (X p).1) • quarterTurn (X p) := by
        ext <;> simp [quarterTurn_apply] <;> ring
      have h4 := congrArg (fderiv ℝ W p) h3
      rw [map_add, map_smul, map_smul, map_smul, hW0, hD, smul_zero, smul_zero, add_zero,
        smul_eq_mul] at h4
      refine (mul_eq_zero.mp h4).resolve_left fun h5 ↦ hX0 p ?_
      rw [sq, sq, mul_self_add_mul_self_eq_zero] at h5
      exact Prod.ext h5.1 h5.2
    obtain ⟨q, rfl⟩ : ∃ q, g (0, q) = p := ⟨g' (0, p), hgg' 0 p⟩
    have hgq : ContDiff ℝ ∞ fun q ↦ g (0, q) := hg.comp (contDiff_const.prodMk contDiff_id)
    have h3 := (hWd _).comp q (hgq.differentiable (by simp) q).hasFDerivAt
    rw [hzero, show W ∘ (fun q ↦ g (0, q)) = Prod.snd from funext hWg] at h3
    simpa using congr($(h3.unique hasFDerivAt_snd) (0, 1))
  -- it is positive far to the left, hence everywhere
  have hone : fderiv ℝ W (-R - 1, 0) (quarterTurn (X (-R - 1, 0))) = 1 := by
    have h3 : W =ᶠ[𝓝 (-R - 1, 0)] Prod.snd := by
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds
        (show ((-R - 1, 0) : ℝ × ℝ).1 < -R by simp)] with p hp
      rw [← hWg p, hgl 0 p.1 p.2 (le_of_lt hp)]
    rw [h3.fderiv_eq, fderiv_snd, hX1 _ (le_trans (le_abs.mpr (Or.inr (by simp)))
      (norm_fst_le (-R - 1, 0)))]
    simp [quarterTurn_apply]
  refine ⟨W, hW, hW0, fun p ↦ ?_⟩
  by_contra hle
  obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge (c := 0)
    ((hW.continuous_fderiv (by simp)).clm_apply (quarterTurn.continuous.comp hX.continuous))
    ⟨p, not_lt.mp hle⟩ ⟨(-R - 1, 0), by rw [Function.comp_apply, hone]; exact zero_le_one⟩
  exact hne q hq

/-- The field with the logarithm `a + i b` has a Lyapunov function if `a` and `b` are smooth and
vanish outside a ball. -/
private lemma hasLyapunov_expPair {a b : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {R : ℝ} (ha0 : ∀ p, R ≤ ‖p‖ → a p = 0) (hb0 : ∀ p, R ≤ ‖p‖ → b p = 0) :
    HasLyapunov fun p ↦ expPair (a p) (b p) := by
  -- induction on the size of `b`
  suffices h : ∀ n : ℕ, ∀ a b : ℝ × ℝ → ℝ, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b →
      (∀ p, R ≤ ‖p‖ → a p = 0) → (∀ p, R ≤ ‖p‖ → b p = 0) → (∀ p, |b p| ≤ n) →
      HasLyapunov fun p ↦ expPair (a p) (b p) by
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ × ℝ) R).exists_bound_of_continuousOn
      hb.continuous.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_ge C
    refine h n a b ha hb ha0 hb0 fun p ↦ ?_
    rcases le_total R ‖p‖ with hp | hp
    · simp [hb0 p hp]
    · exact (hC p (by simpa using hp)).trans hn
  intro n
  induction n with
  | zero =>
    intro a b ha hb ha0 hb0 hbn
    refine hasLyapunov_of_pos (contDiff_expPair ha hb).continuous
      (fun p hp ↦ by rw [ha0 p hp, hb0 p hp, expPair_zero]) contDiff_fst fun p ↦ ?_
    have h1 : b p = 0 := by simpa using hbn p
    simp [fderiv_fst, expPair, h1, exp_pos]
  | succ n ih =>
    intro a b ha hb ha0 hb0 hbn
    have hn : (0 : ℝ) < n + 1 := by positivity
    -- write `b` as `b₁ + b₂` with `|b₁| ≤ n` and `|b₂| ≤ 1`
    let b₁ : ℝ × ℝ → ℝ := fun p ↦ n / (n + 1) * b p
    let b₂ : ℝ × ℝ → ℝ := fun p ↦ 1 / (n + 1) * b p
    have hb₁₂ : ∀ p, b p = b₁ p + b₂ p := fun p ↦ by simp only [b₁, b₂]; field_simp
    push_cast at hbn
    have hb₁n : ∀ p, |b₁ p| ≤ n := fun p ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ hn]
      exact mul_le_mul_of_nonneg_left (hbn p) (Nat.cast_nonneg n)
    have hb₂1 : ∀ p, |b₂ p| ≤ 1 := fun p ↦ by
      rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_le_iff₀ hn, one_mul, one_mul]
      exact hbn p
    -- turn the field with the logarithm `a + i b₁` by a right angle
    let a' : ℝ × ℝ → ℝ := fun p ↦ a (-quarterTurn p)
    let b' : ℝ × ℝ → ℝ := fun p ↦ b₁ (-quarterTurn p)
    have hnorm : ∀ p, ‖-quarterTurn p‖ = ‖p‖ := fun p ↦ by rw [norm_neg, norm_quarterTurn]
    have ha' : ContDiff ℝ ∞ a' := ha.comp quarterTurn.contDiff.neg
    have hb' : ContDiff ℝ ∞ b' := (contDiff_const.mul hb).comp quarterTurn.contDiff.neg
    have ha'0 : ∀ p, R ≤ ‖p‖ → a' p = 0 := fun p hp ↦ ha0 _ (by rwa [hnorm])
    have hb'0 : ∀ p, R ≤ ‖p‖ → b' p = 0 := fun p hp ↦ by
      simp only [b', b₁, hb0 _ (by rwa [hnorm] : R ≤ ‖-quarterTurn p‖), mul_zero]
    obtain ⟨W, hW, hW0, hWpos⟩ := exists_firstIntegral (contDiff_expPair ha' hb')
      (fun p hp ↦ by rw [ha'0 p hp, hb'0 p hp, expPair_zero]) (fun p ↦ expPair_ne_zero _ _)
      (ih a' b' ha' hb' ha'0 hb'0 fun p ↦ hb₁n _)
    -- its first integral, turned back, increases along the field with the logarithm `a + i b`
    refine hasLyapunov_of_pos (contDiff_expPair ha hb).continuous
      (fun p hp ↦ by rw [ha0 p hp, hb0 p hp, expPair_zero]) (hW.comp quarterTurn.contDiff)
      fun p ↦ ?_
    have hd := (hW.differentiable (by simp) (quarterTurn p)).hasFDerivAt.comp p
      quarterTurn.hasFDerivAt
    have h1 : a' (quarterTurn p) = a p := by simp only [a', quarterTurn_quarterTurn, neg_neg]
    have h2 : b' (quarterTurn p) = b₁ p := by simp only [b', quarterTurn_quarterTurn, neg_neg]
    have h3 := hW0 (quarterTurn p)
    have h4 := hWpos (quarterTurn p)
    rw [h1, h2] at h3 h4
    rw [hd.fderiv, hb₁₂, expPair_add, ContinuousLinearMap.comp_apply, map_add, map_smul, map_smul,
      quarterTurn_quarterTurn, map_add, map_smul, map_smul, map_neg, h3, neg_zero, smul_zero,
      add_zero, smul_eq_mul]
    exact mul_pos (cos_pos_of_le_one (hb₂1 p)) h4

end Lyapunov

/-! ### Isotopies -/

/-- A differentiable map with a differentiable inverse has invertible derivatives. -/
private lemma isInvertible_fderiv_of_inverse {f g : ℝ × ℝ → ℝ × ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (x : ℝ × ℝ) :
    (fderiv ℝ f x).IsInvertible := by
  have h1 := (hg (f x)).hasFDerivAt.comp x (hf x).hasFDerivAt
  have h2 := (hf (g (f x))).hasFDerivAt.comp (f x) (hg (f x)).hasFDerivAt
  rw [show g ∘ f = id from funext hgf] at h1
  rw [show f ∘ g = id from funext hfg, hgf] at h2
  exact .of_inverse (h2.unique (hasFDerivAt_id _)) (h1.unique (hasFDerivAt_id _))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Let `f` be a smooth family of diffeomorphisms of the plane, with smooth inverses, that is the
identity outside a ball. There is an isotopy `g` from the identity to `f`, with inverse maps `g'`,
that is the identity to the left of a larger ball, above and below it, and for large parameters. To
the right of this ball, the maps `g'` preserve the constant field `(1, 0)`. -/
private lemma exists_deformation {f f' : P × (ℝ × ℝ) → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f') (h1 : ∀ p v, f (p, f' (p, v)) = v) (h2 : ∀ p v, f' (p, f (p, v)) = v)
    {R T : ℝ} (hfR : ∀ z, R ≤ ‖z‖ → f z = z.2) (hRT : R < T) :
    ∃ g g' : (ℝ × P) × (ℝ × ℝ) → ℝ × ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g' ∧
      (∀ q v, g (q, g' (q, v)) = v) ∧ (∀ q v, g' (q, g (q, v)) = v) ∧
      (∀ q t y, t ≤ -T → g (q, (t, y)) = (t, y)) ∧ (∀ q t y, T ≤ |y| → g (q, (t, y)) = (t, y)) ∧
      (∀ s p, s ≤ 0 ∨ T ≤ ‖p‖ → ∀ v, g ((s, p), v) = v) ∧ (∀ p v, g ((1, p), v) = f (p, v)) ∧
      ∀ q t y, T ≤ t → HasDerivAt (fun s : ℝ ↦ g' (q, (s, y))) (1, 0) t := by
  have hs : ∀ p, ContDiff ℝ ∞ fun v ↦ f (p, v) := fun p ↦ hf.comp (by fun_prop)
  have hs' : ∀ p, ContDiff ℝ ∞ fun v ↦ f' (p, v) := fun p ↦ hf'.comp (by fun_prop)
  have hline : ∀ t y : ℝ, HasDerivAt (fun t : ℝ ↦ ((t, y) : ℝ × ℝ)) (1, 0) t := fun t y ↦
    (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
  -- the image of the constant field `(1, 0)` under the family, and its logarithm
  let ξ : P × (ℝ × ℝ) → ℝ × ℝ := fun z ↦ fderiv ℝ (fun v ↦ f (z.1, v)) (f' z) (1, 0)
  have hξ : ContDiff ℝ ∞ ξ :=
    (ContDiff.fderiv (f := fun (z : P × (ℝ × ℝ)) v ↦ f (z.1, v)) (n := ∞) (m := ∞)
      (hf.comp (by fun_prop)) hf' (by simp)).clm_apply contDiff_const
  have hfline : ∀ (p : P) (t y : ℝ),
      HasDerivAt (fun t ↦ f (p, (t, y))) (ξ (p, f (p, (t, y)))) t := by
    intro p t y
    have h3 := ((hs p).differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t (hline t y)
    simp only [ξ, h2]
    exact h3
  have hξ0 : ∀ z, ξ z ≠ 0 := by
    intro z hz
    have h3 := (isInvertible_fderiv_of_inverse ((hs z.1).differentiable (by simp))
      ((hs' z.1).differentiable (by simp)) (h1 z.1) (h2 z.1) (f' z)).injective
      (hz.trans (map_zero _).symm)
    simp at h3
  have hξ1 : ∀ z, T ≤ ‖z‖ → ξ z = (1, 0) := by
    rintro ⟨p, v⟩ hz
    have h3 := h2 p v
    rw [hfR _ (hRT.le.trans hz)] at h3
    have h4 : (fun v ↦ f (p, v)) =ᶠ[𝓝 v] id := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous fun v : ℝ × ℝ ↦ ‖(p, v)‖)).mem_nhds (hRT.trans_le hz)] with w hw
      exact hfR (p, w) (le_of_lt hw)
    simp only [ξ, h3]
    rw [h4.fderiv_eq, fderiv_id, ContinuousLinearMap.id_apply]
  obtain ⟨a, b, ha, hb, ha0, hb0, hab⟩ := exists_planar_log hξ hξ0 hξ1
  obtain ⟨A, hA⟩ : ∃ A, ∀ z, ‖a z‖ ≤ A :=
    (HasCompactSupport.intro (isCompact_closedBall (0 : P × (ℝ × ℝ)) T) fun z hz ↦
      ha0 z (by simpa using (not_le.mp (by simpa using hz)).le)).exists_bound_of_continuous
      ha.continuous
  -- the deformation of the field
  let χ : ℝ → ℝ := Real.smoothTransition
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  let X : (ℝ × P) × (ℝ × ℝ) → ℝ × ℝ := fun q ↦
    expPair (χ q.1.1 * a (q.1.2, q.2)) (χ q.1.1 * b (q.1.2, q.2))
  have hX : ContDiff ℝ ∞ X :=
    contDiff_expPair ((hχ.comp (by fun_prop)).mul (ha.comp (by fun_prop)))
      ((hχ.comp (by fun_prop)).mul (hb.comp (by fun_prop)))
  have hXB : ∀ q, ‖X q‖ ≤ Real.exp A := by
    intro q
    refine (norm_expPair_le _ _).trans (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_))
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hA _)
  have hX0 : ∀ s p v, χ s = 0 ∨ T ≤ ‖(p, v)‖ → X ((s, p), v) = (1, 0) := by
    rintro s p v (h | h)
    · simp only [X, h, zero_mul, expPair_zero]
    · simp only [X, ha0 _ h, hb0 _ h, mul_zero, expPair_zero]
  have hX1 : ∀ q v, T ≤ ‖v‖ → X (q, v) = (1, 0) := fun q v hv ↦
    hX0 q.1 q.2 v (Or.inr (hv.trans (norm_snd_le (q.2, v))))
  obtain ⟨g, g', hg, hg', hgg', hg'g, hgd, hg'X, hgl, hgy⟩ :=
    exists_straightening hX hXB hX1 fun q ↦ hasLyapunov_expPair (R := T)
      (a := fun v ↦ χ q.1 * a (q.2, v)) (b := fun v ↦ χ q.1 * b (q.2, v))
      (contDiff_const.mul (ha.comp (by fun_prop))) (contDiff_const.mul (hb.comp (by fun_prop)))
      (fun v hv ↦ by rw [ha0 _ (hv.trans (norm_snd_le (q.2, v))), mul_zero])
      fun v hv ↦ by rw [hb0 _ (hv.trans (norm_snd_le (q.2, v))), mul_zero]
  have hXq : ∀ q, ContDiff ℝ ∞ fun v ↦ X (q, v) := fun q ↦ hX.comp (by fun_prop)
  -- the maps are determined by the lines that they send to integral curves
  have huniq : ∀ q (h : ℝ × ℝ → ℝ × ℝ),
      (∀ t y, HasDerivAt (fun t ↦ h (t, y)) (X (q, h (t, y))) t) →
      (∀ y, h (-T, y) = (-T, y)) → ∀ v, g (q, v) = h v := by
    intro q h hh hl v
    exact congrFun (integralCurve_unique (hXq q) (f := fun t ↦ g (q, (t, v.2))) (t₀ := -T)
      (fun t ↦ hgd q t v.2) (fun t ↦ hh t v.2) (by rw [hgl q _ _ le_rfl, hl])) v.1
  refine ⟨g, g', hg, hg', hgg', hg'g, hgl, fun q t y hy ↦ hgy q t y hy, fun s p h ↦
    huniq _ id (fun t y ↦ ?_) fun y ↦ rfl, fun p ↦ huniq _ _ (fun t y ↦ ?_) fun y ↦ ?_,
    fun q t y ht ↦ ?_⟩
  · rw [hX0 s p _ (h.imp Real.smoothTransition.zero_of_nonpos fun h ↦ h.trans (norm_fst_le (p, _)))]
    exact hline t y
  · have h3 : ∀ w, X ((1, p), w) = ξ (p, w) := fun w ↦ by
      simp only [X, χ, Real.smoothTransition.one, one_mul, ← hab]
    rw [h3]
    exact hfline p t y
  · refine hfR _ (hRT.le.trans ?_)
    exact ((le_abs.mpr (Or.inr (neg_neg T).ge)).trans (norm_fst_le (-T, y))).trans
      (norm_snd_le (p, (-T, y)))
  · have h3 : ContDiff ℝ ∞ fun v ↦ g' (q, v) := hg'.comp (by fun_prop)
    have h4 := (h3.differentiable (by simp) (t, y)).hasFDerivAt.comp_hasDerivAt t (hline t y)
    rwa [← hX1 q (t, y) ((ht.trans (le_abs_self t)).trans (norm_fst_le (t, y))), hg'X] at h4

omit [FiniteDimensional ℝ P] in
/-- Let `g` be a smooth family of diffeomorphisms of the plane, with smooth inverses `g'`, that is
the identity at the parameter `0`, and suppose that the maps `g'` preserve the constant field
`(1, 0)` at the points with first coordinate at least `T`. To these points, they add a displacement
`e` that depends only on the second coordinate, and the second component of `y ↦ (T, y) + e (q, y)`
has a positive derivative `1 + (e' (q, y)).2`. -/
private lemma exists_displacement {T : ℝ} {g g' : (ℝ × P) × (ℝ × ℝ) → ℝ × ℝ}
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') (hgg' : ∀ q v, g (q, g' (q, v)) = v)
    (hg'g : ∀ q v, g' (q, g (q, v)) = v) (hg0 : ∀ v, g (0, v) = v)
    (hg'r : ∀ q t y, T ≤ t → HasDerivAt (fun s : ℝ ↦ g' (q, (s, y))) (1, 0) t) :
    ∃ e e' : (ℝ × P) × ℝ → ℝ × ℝ, ContDiff ℝ ∞ e ∧ Continuous e' ∧
      (∀ q y, HasDerivAt (fun y ↦ e (q, y)) (e' (q, y)) y) ∧ (∀ r, 0 < 1 + (e' r).2) ∧
      (∀ q y, g (q, (T, y)) = (T, y) → e (q, y) = 0) ∧
      ∀ q t y, T ≤ t → g (q, (t, y) + e (q, y)) = (t, y) := by
  let e : (ℝ × P) × ℝ → ℝ × ℝ := fun r ↦ g' (r.1, (T, r.2)) - (T, r.2)
  let e' : (ℝ × P) × ℝ → ℝ × ℝ := fun r ↦ fderiv ℝ e r (0, 1)
  have he : ContDiff ℝ ∞ e := (hg'.comp (by fun_prop)).sub (by fun_prop)
  have he' : Continuous e' := (he.continuous_fderiv (by simp)).clm_apply continuous_const
  have hed : ∀ q y, HasDerivAt (fun y ↦ e (q, y)) (e' (q, y)) y := fun q y ↦
    (he.differentiable (by simp) (q, y)).hasFDerivAt.comp_hasDerivAt y
      ((hasDerivAt_const y q).prodMk (hasDerivAt_id y))
  have he0 : ∀ q y, g (q, (T, y)) = (T, y) → e (q, y) = 0 := by
    intro q y h
    have h3 := hg'g q (T, y)
    rw [h] at h3
    simp [e, h3]
  -- the second component of `y ↦ (T, y) + e (q, y)` has no critical points
  have hne : ∀ r, 1 + (e' r).2 ≠ 0 := by
    rintro ⟨q, y⟩ h0
    have hs : ContDiff ℝ ∞ fun v ↦ g (q, v) := hg.comp (by fun_prop)
    have hs' : ContDiff ℝ ∞ fun v ↦ g' (q, v) := hg'.comp (by fun_prop)
    have hG := (hs'.differentiable (by simp) (T, y)).hasFDerivAt
    have hT : HasDerivAt (fun t : ℝ ↦ (t, y)) (1, 0) T :=
      (hasDerivAt_id T).prodMk (hasDerivAt_const T y)
    have hy : HasDerivAt (fun u : ℝ ↦ (T, u)) (0, 1) y :=
      (hasDerivAt_const y T).prodMk (hasDerivAt_id y)
    have h3 := hG.comp_hasDerivAt T hT
    have h4 := hG.comp_hasDerivAt y hy
    replace h3 := h3.unique (hg'r q T y le_rfl)
    replace h4 := h4.unique ((hy.add (hed q y)).congr_of_eventuallyEq
      (.of_forall fun u ↦ by simp [e]))
    have h5 := (isInvertible_fderiv_of_inverse (hs'.differentiable (by simp))
      (hs.differentiable (by simp)) (hg'g q) (hgg' q) (T, y)).injective
      (a₁ := (0, 1)) (a₂ := (e' (q, y)).1 • (1, 0)) (by
        rw [h4, map_smul, h3]
        ext <;> simp [h0])
    simp at h5
  refine ⟨e, e', he, he', hed, fun r ↦ ?_, he0, fun q t y ht ↦ ?_⟩
  · -- it increases for the parameter `0`, hence for all parameters
    by_contra hle
    have h3 : e' (0, 0) = 0 := (hed 0 0).unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq
      (.of_forall fun y ↦ he0 0 y (hg0 _)))
    obtain ⟨r, hr⟩ := mem_range_of_exists_le_of_exists_ge (c := 0)
      (continuous_const.add he'.snd) ⟨r, not_lt.mp hle⟩ ⟨(0, 0), by simp [h3]⟩
    exact hne r hr
  · have hd : ∀ s, T ≤ s → HasDerivAt (fun s : ℝ ↦ g' (q, (s, y)) - (s, y)) 0 s := by
      intro s hs
      have h3 : HasDerivAt (fun s : ℝ ↦ (s, y)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
      have h4 := (hg'r q s y hs).sub h3
      rwa [sub_self] at h4
    have h3 := constant_of_has_deriv_right_zero (f := fun s : ℝ ↦ g' (q, (s, y)) - (s, y))
      (fun s hs ↦ (hd s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s hs.1).hasDerivWithinAt) t (right_mem_Icc.mpr ht)
    rw [show e (q, y) = g' (q, (t, y)) - (t, y) from h3.symm, add_sub_cancel, hgg']

/-- The derivative of the map `v ↦ v + χ v.1 • e v.2` at `(t, y)` is invertible if `0 ≤ χ t ≤ 1`,
the second component of `y ↦ (t, y) + e y` has a positive derivative at `y`, and the derivative of
`χ` at `t` is small. -/
private lemma isInvertible_correction {e : ℝ → ℝ × ℝ} {e' : ℝ × ℝ} {χ : ℝ → ℝ}
    {χ' t y D m ε : ℝ} (he : HasDerivAt e e' y) (hχ : HasDerivAt χ χ' t)
    (hχ01 : 0 ≤ χ t ∧ χ t ≤ 1) (hχ' : |χ'| ≤ ε) (h1 : ‖e y‖ ≤ D) (h2 : ‖e'‖ ≤ D)
    (h3 : m ≤ 1 + e'.2) (hm : 0 < m) (hm1 : m ≤ 1) (hεD : ε * D * (D + 1) = m / 2) :
    (fderiv ℝ (fun v : ℝ × ℝ ↦ v + χ v.1 • e v.2) (t, y)).IsInvertible := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) (t, y)).add
    ((hχ.comp_hasFDerivAt (t, y) hasFDerivAt_fst).smul
      (he.hasFDerivAt.comp (t, y) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))))
  have hd' : HasFDerivAt (fun v : ℝ × ℝ ↦ v + χ v.1 • e v.2) _ (t, y) := hd
  rw [hd'.fderiv]
  -- the determinant is positive
  have hε : 0 ≤ ε := (abs_nonneg _).trans hχ'
  have hD : 0 ≤ D := (norm_nonneg _).trans h1
  have hdet : 0 < (1 + χ' * (e y).1) * (1 + χ t * e'.2) - χ t * e'.1 * (χ' * (e y).2) := by
    have i1 : |χ' * (e y).1| ≤ ε * D := by
      rw [abs_mul]
      gcongr
      exact (norm_fst_le _).trans h1
    have i2 : |χ t * e'.1 * (χ' * (e y).2)| ≤ 1 * D * (ε * D) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hχ01.1]
      gcongr
      · exact hχ01.2
      · exact (norm_fst_le _).trans h2
      · exact (norm_snd_le _).trans h1
    have i3 : m ≤ 1 + χ t * e'.2 := by nlinarith [hχ01.1, hχ01.2]
    have i4 : 0 ≤ 1 - ε * D := by nlinarith [mul_nonneg hε hD]
    have i5 : (1 - ε * D) * m ≤ (1 + χ' * (e y).1) * (1 + χ t * e'.2) :=
      mul_le_mul (by linarith [neg_abs_le (χ' * (e y).1)]) i3 hm.le
        (by linarith [neg_abs_le (χ' * (e y).1)])
    nlinarith [le_abs_self (χ t * e'.1 * (χ' * (e y).2)), mul_nonneg hε hD]
  refine isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr ?_)
  rintro ⟨h, k⟩ hhk
  have e1 : h + (χ t * (k * e'.1) + χ' * h * (e y).1) = 0 := by simpa using congrArg Prod.fst hhk
  have e2 : k + (χ t * (k * e'.2) + χ' * h * (e y).2) = 0 := by simpa using congrArg Prod.snd hhk
  refine Prod.mk_eq_zero.mpr ⟨mul_left_cancel₀ hdet.ne' ?_, mul_left_cancel₀ hdet.ne' ?_⟩
  · linear_combination (1 + χ t * e'.2) * e1 - χ t * e'.1 * e2
  · linear_combination (1 + χ' * (e y).1) * e2 - χ' * (e y).2 * e1

/-- A jointly smooth family of diffeomorphisms of the plane with jointly smooth inverses that is the
identity outside a ball is isotopic to the identity through such families, with one common ball. -/
theorem exists_planar_family_isotopy {f f' : P × (ℝ × ℝ) → ℝ × ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f') (h1 : ∀ p v, f (p, f' (p, v)) = v) (h2 : ∀ p v, f' (p, f (p, v)) = v)
    {R : ℝ} (hR : 0 ≤ R) (hfR : ∀ z, R ≤ ‖z‖ → f z = z.2) :
    ∃ H H' : ℝ × P × (ℝ × ℝ) → ℝ × ℝ, ContDiff ℝ ∞ H ∧ ContDiff ℝ ∞ H' ∧
      (∀ t p v, H (t, p, H' (t, p, v)) = v) ∧ (∀ t p v, H' (t, p, H (t, p, v)) = v) ∧
      (∀ p v, H (0, p, v) = v) ∧ (∀ p v, H (1, p, v) = f (p, v)) ∧
      ∃ R' : ℝ, ∀ t z, R' ≤ ‖z‖ → H (t, z) = z.2 := by
  obtain ⟨g, g', hg, hg', hgg', hg'g, hgl, hgy, hg0, hg1, hg'r⟩ :=
    exists_deformation hf hf' h1 h2 hfR (lt_add_one R)
  set T : ℝ := R + 1
  have hT : 0 < T := by positivity
  obtain ⟨e, e', he, he', hed, hpos, he0, hright⟩ :=
    exists_displacement hg hg' hgg' hg'g (hg0 0 0 (Or.inl le_rfl)) hg'r
  -- uniform bounds for the displacement
  obtain ⟨D, m, hD, hm, hm1, hbd⟩ : ∃ D m : ℝ, 0 < D ∧ 0 < m ∧ m ≤ 1 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ p y, ‖e ((s, p), y)‖ ≤ D ∧ ‖e' ((s, p), y)‖ ≤ D ∧ m ≤ 1 + (e' ((s, p), y)).2 := by
    let K : Set ((ℝ × P) × ℝ) := (Icc 0 1 ×ˢ Metric.closedBall 0 T) ×ˢ Icc (-T) T
    have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).prod isCompact_Icc
    obtain ⟨D₁, hD₁⟩ := hK.exists_bound_of_continuousOn he.continuous.continuousOn
    obtain ⟨D₂, hD₂⟩ := hK.exists_bound_of_continuousOn he'.continuousOn
    obtain ⟨m, hm, hm'⟩ := hK.exists_forall_le' (a := 0) (f := fun r ↦ 1 + (e' r).2)
      (continuous_const.add he'.snd).continuousOn fun r _ ↦ hpos r
    refine ⟨max 1 (max D₁ D₂), min 1 m, by positivity, by positivity, min_le_left _ _,
      fun s hs p y ↦ ?_⟩
    by_cases h : ((s, p), y) ∈ K
    · exact ⟨(hD₁ _ h).trans (by simp), (hD₂ _ h).trans (by simp),
        (min_le_right _ _).trans (hm' _ h)⟩
    · have hev : (fun u ↦ e ((s, p), u)) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        by_cases hp : T ≤ ‖p‖
        · exact .of_forall fun u ↦ he0 _ u (hg0 s p (Or.inr hp) _)
        · have hy : T < |y| := by
            by_contra hy
            exact h ⟨⟨hs, by simpa using (not_le.mp hp).le⟩, abs_le.mp (not_lt.mp hy)⟩
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hy] with u hu
          exact he0 _ u (hgy _ _ u (le_of_lt hu))
      rw [show e ((s, p), y) = 0 from hev.eq_of_nhds,
        (hed _ y).unique ((hasDerivAt_const y 0).congr_of_eventuallyEq hev)]
      simp
  -- the correction on the right hand side
  obtain ⟨ℓ, hℓ, χ, hχ, hχ01, hχ0, hχ1, hχ'⟩ :=
    exists_slow_transition (ε := m / (2 * D * (D + 1))) (by positivity)
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  let M : (ℝ × P) × (ℝ × ℝ) → ℝ × ℝ := fun r ↦ r.2 + χ (r.2.1 - T) • e (r.1, r.2.2)
  have hM : ContDiff ℝ ∞ M :=
    contDiff_snd.add ((hχ.comp (by fun_prop)).smul (he.comp (by fun_prop)))
  let K : (ℝ × P) × (ℝ × ℝ) → ℝ × ℝ := fun r ↦ g ((σ r.1.1, r.1.2), M ((σ r.1.1, r.1.2), r.2))
  have hι : ContDiff ℝ ∞ fun r : (ℝ × P) × (ℝ × ℝ) ↦ ((σ r.1.1, r.1.2), r.2) :=
    ((hσ.comp (by fun_prop)).prodMk (by fun_prop)).prodMk contDiff_snd
  have hK : ContDiff ℝ ∞ K := hg.comp (hι.fst.prodMk (hM.comp hι))
  -- where the maps are the identity
  have hK0 : ∀ s p, (∀ v, g ((σ s, p), v) = v) → ∀ v, K ((s, p), v) = v := by
    intro s p h v
    simp only [K, M]
    rw [he0 _ _ (h _), smul_zero, add_zero, h]
  have hKT : ∀ s p v, T + ℓ ≤ ‖(p, v)‖ → K ((s, p), v) = v := by
    rintro s p ⟨t, y⟩ hv
    rw [Prod.norm_mk, Prod.norm_mk, le_sup_iff, le_sup_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      le_abs] at hv
    rcases hv with h | (h | h) | h
    · exact hK0 s p (hg0 _ p (Or.inr (by linarith))) _
    · simp only [K, M]
      rw [hχ1 _ (by linarith), one_smul]
      exact hright _ t y (by linarith)
    · simp only [K, M]
      rw [hχ0 _ (by linarith), zero_smul, add_zero]
      exact hgl _ _ _ (by linarith)
    · simp only [K, M]
      rw [he0 _ _ (hgy _ _ _ (by linarith)), smul_zero, add_zero]
      exact hgy _ _ _ (by linarith)
  -- the derivatives are invertible
  have hKD : ∀ q v, (fderiv ℝ (fun v ↦ K (q, v)) v).IsInvertible := by
    rintro ⟨s, p⟩ ⟨t, y⟩
    have hgs : ContDiff ℝ ∞ fun v ↦ g ((σ s, p), v) := hg.comp (by fun_prop)
    have hgs' : ContDiff ℝ ∞ fun v ↦ g' ((σ s, p), v) := hg'.comp (by fun_prop)
    have hMs : ContDiff ℝ ∞ fun v ↦ M ((σ s, p), v) := hM.comp (by fun_prop)
    have h3 := (hgs.differentiable (by simp) _).hasFDerivAt.comp (t, y)
      (hMs.differentiable (by simp) (t, y)).hasFDerivAt
    have h4 : (fun v ↦ K ((s, p), v)) = (fun v ↦ g ((σ s, p), v)) ∘ fun v ↦ M ((σ s, p), v) := rfl
    obtain ⟨i1, i2, i3⟩ := hbd (σ s)
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩ p y
    rw [h4, h3.fderiv]
    refine (isInvertible_fderiv_of_inverse (hgs.differentiable (by simp))
      (hgs'.differentiable (by simp)) (hgg' _) (hg'g _) _).comp ?_
    exact isInvertible_correction (χ := fun t ↦ χ (t - T)) (hed _ y)
      ((hχ.differentiable (by simp) _).hasDerivAt.comp_sub_const t T) (hχ01 _) (hχ' _) i1 i2 i3 hm
      hm1 (by field_simp)
  obtain ⟨K', hK', hKK', hK'K⟩ := exists_contDiff_inverse_family hK
    (isCompact_closedBall (0 : ℝ × ℝ) (T + ℓ)) (fun q v hv ↦ hKT q.1 q.2 v
      (le_trans (by simpa using (not_le.mp (by simpa using hv)).le) (norm_snd_le (q.2, v)))) hKD
  refine ⟨fun r ↦ K ((r.1, r.2.1), r.2.2), fun r ↦ K' ((r.1, r.2.1), r.2.2),
    hK.comp (by fun_prop), hK'.comp (by fun_prop), fun t p v ↦ hKK' _ v, fun t p v ↦ hK'K _ v,
    fun p v ↦ hK0 0 p (hg0 _ p (Or.inl (by simp [σ]))) v, fun p v ↦ ?_, T + ℓ,
    fun t z hz ↦ hKT t z.1 z.2 hz⟩
  have h3 : g ((1, p), (T, v.2)) = (T, v.2) := by
    rw [hg1]
    refine hfR _ ((le_add_of_nonneg_right zero_le_one).trans ((le_abs_self T).trans ?_))
    exact (norm_fst_le (T, v.2)).trans (norm_snd_le (p, (T, v.2)))
  simp only [K, M, show σ 1 = 1 from Real.smoothTransition.one]
  rw [he0 _ _ h3, smul_zero, add_zero, hg1]

end Diffeomorph.Internal
