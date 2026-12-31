/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleMinMaxIndex
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic

/-!
# Transport in a bounded band

A weighted gradient field controls the motion of the real parameter while transporting a
sublevel from time one to time zero.
-/

@[expose] public section

open Metric Set Filter Module
open scoped Topology ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

open InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

-- Split the derivative of a time-reversed family into the two partial derivatives. Subtract
-- a linear function of the reversed time so a weak slope bound becomes a strict one.
omit [FiniteDimensional ℝ U] [FiniteDimensional ℂ W] in
private lemma reverse_data {F : ℝ × (U × W) → ℝ} (hF : Differentiable ℝ F) :
    let T := fun y : ℝ × (U × W) => (1 - y.1, y.2)
    let D := fun y => (fderiv ℝ F (T y)).comp (ContinuousLinearMap.inr ℝ ℝ (U × W))
    let b := fun y => fderiv ℝ F (T y) (1, 0)
    (∀ t x, D (t, x) = fderiv ℝ (fun y => F (1 - t, y)) x) ∧
    (∀ t x, b (t, x) = deriv (fun s => F (s, x)) (1 - t)) ∧
    ∀ (κ : ℝ) y v, fderiv ℝ (fun p => F (T p) - κ * p.1) y (1, v) = -b y + D y v - κ := by
  intro T D b
  refine ⟨?_, ?_, ?_⟩
  · intro t x
    have h : HasFDerivAt (fun y : U × W => (1 - t, y))
        (ContinuousLinearMap.inr ℝ ℝ (U × W)) x :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    exact ((hF _).hasFDerivAt.comp x h).fderiv.symm
  · intro t x
    have h : HasDerivAt (fun s : ℝ => (s, x)) (1, 0) (1 - t) :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    exact ((hF _).hasFDerivAt.comp_hasDerivAt _ h).deriv.symm
  · intro κ y v
    let fst := ContinuousLinearMap.fst ℝ ℝ (U × W)
    let snd := ContinuousLinearMap.snd ℝ ℝ (U × W)
    have ht : HasFDerivAt T ((-fst).prod snd) y :=
      (fst.hasFDerivAt.const_sub 1).prodMk snd.hasFDerivAt
    have hg := ((hF _).hasFDerivAt.comp y ht).sub (fst.hasFDerivAt.const_mul κ)
    change fderiv ℝ (F ∘ T - fun p => κ * fst p) y (1, v) = _
    rw [hg.fderiv]
    change fderiv ℝ F (T y) (-1, v) - κ * 1 = _
    rw [show ((-1 : ℝ), v) = -((1 : ℝ), (0 : U × W)) + (0, v) by simp, map_add, map_neg,
      mul_one]
    rfl


private lemma band_speed {r p Q d C γ : ℝ} (hγ : 0 < γ) (hC : 0 ≤ C)
    (hp : 0 ≤ p) (hQ : 0 < Q) (hd : |d| ≤ C * r ^ 2)
    (hrQ : (γ * r ^ 2) ^ 2 ≤ Q) (hpQ : p ^ 2 ≤ Q) :
    |d / Q| * p ≤ C / γ := by
  have hprod : γ * r ^ 2 * p ≤ Q := by nlinarith [sq_nonneg (γ * r ^ 2 - p)]
  rw [abs_div, abs_of_pos hQ, div_mul_eq_mul_div, div_le_div_iff₀ hQ hγ]
  calc
    _ ≤ C * r ^ 2 * p * γ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd hp) hγ.le
    _ = C * (γ * r ^ 2 * p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod hC

private lemma pair_partial_norms {f : U × W → ℝ} (hf : Differentiable ℝ f) (u : U) (w : W) :
    ‖(rieszPair (fderiv ℝ f (u, w))).1‖ = ‖fderiv ℝ (fun x => f (x, w)) u‖ ∧
    ‖(rieszPair (fderiv ℝ f (u, w))).2‖ = ‖fderiv ℝ (fun y => f (u, y)) w‖ := by
  have hu : HasFDerivAt (fun x => (x, w)) (ContinuousLinearMap.inl ℝ U W) u :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have hw : HasFDerivAt (fun y => (u, y)) (ContinuousLinearMap.inr ℝ U W) w :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have h₁ := ((hf (u, w)).hasFDerivAt.comp u hu).fderiv
  have h₂ := ((hf (u, w)).hasFDerivAt.comp w hw).fderiv
  simp only [Function.comp_def] at h₁ h₂
  rw [h₁, h₂]
  exact ⟨(toDual ℝ U).symm.norm_map _, (toDual ℝ W).symm.norm_map _⟩

/- For a continuously differentiable invariant family fixed on the real axis, assume the
weighted gradient lower bound and quadratic time-derivative bound beyond radius `ρ` in a band
of width `L > 2C/γ`, and a time-derivative bound `C₁` inside. An equivariant map fixing the axis
transports points of norm at most `R` in the time-one sublevel into the time-zero sublevel
with loss at most `C₁ + ε` if they end at real coordinate zero or start `2C/γ` inside the band. -/
theorem band_transport {F : ℝ × (U × W) → ℝ}
    (hF : Differentiable ℝ F) (hF' : Continuous (fderiv ℝ F))
    (hinv : ∀ t u w, ∀ z : ℂ, ‖z‖ = 1 → F (t, (u, z • w)) = F (t, (u, w)))
    (hfix : ∀ t u, F (t, (u, 0)) = F (0, (u, 0))) {ρ γ C C₁ L : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (hC : 0 ≤ C) (hL : 2 * C / γ < L)
    (hgrad : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : U) (w : W), ‖u‖ ≤ L → ρ ≤ ‖w‖ →
      γ * ‖w‖ ≤ ‖fderiv ℝ (fun y ↦ F (t, (u, y))) w‖ ∨
        γ * ‖w‖ ^ 2 ≤ ‖fderiv ℝ (fun y ↦ F (t, (y, w))) u‖)
    (htime : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : U) (w : W), ‖u‖ ≤ L → ρ ≤ ‖w‖ →
      |deriv (fun s ↦ F (s, (u, w))) t| ≤ C * ‖w‖ ^ 2)
    (htime' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ (u : U) (w : W), ‖u‖ ≤ L → ‖w‖ ≤ ρ →
      |deriv (fun s ↦ F (s, (u, w))) t| ≤ C₁)
    (a R : ℝ) (hR : 0 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : U × W → U × W, Continuous Φ ∧
      (∀ (x : U × W) (z : ℂ), ‖z‖ = 1 → Φ (x.1, z • x.2) = ((Φ x).1, z • (Φ x).2)) ∧
      (∀ u, Φ (u, 0) = (u, 0)) ∧
      ∀ x, ‖x‖ ≤ R → F (1, x) ≤ a → ((Φ x).1 = 0 ∨ ‖x.1‖ + 2 * C / γ ≤ L) →
        F (0, Φ x) ≤ a + C₁ + ε := by
  have hL0 : 0 ≤ L := (by positivity : 0 ≤ 2 * C / γ).trans hL.le
  have hs : C / γ ≤ L := by rw [mul_div_assoc] at hL; linarith [div_nonneg hC hγ.le]
  have hC₁ : 0 ≤ C₁ := (abs_nonneg _).trans
    (htime' 0 ⟨le_rfl, zero_le_one⟩ 0 0 (by simpa using hL0) (by simpa using hρ.le))
  let T (y : ℝ × (U × W)) := (1 - y.1, y.2)
  let G y := F (T y) - (C₁ + ε) * y.1
  let D y := (fderiv ℝ F (T y)).comp (ContinuousLinearMap.inr ℝ ℝ (U × W))
  let b y := fderiv ℝ F (T y) (1, 0)
  let g y := rieszPair (D y)
  let r := fun y : ℝ × (U × W) => ‖y.2.2‖
  let A y := ‖(g y).1‖ ^ 2 + (r y * ‖(g y).2‖) ^ 2
  let Q y := max (A y) ((γ * (max ρ (r y)) ^ 2) ^ 2)
  let d y := max (-(C * r y ^ 2)) (min 0 (b y + C₁))
  let Y y := ((g y).1, r y ^ 2 • (g y).2)
  let V y := (d y / Q y) • Y y
  have hT : Continuous T := by unfold T; fun_prop
  have hG : ContDiff ℝ 1 G := ((contDiff_one_iff_fderiv.mpr ⟨hF, hF'⟩).comp
    (show ContDiff ℝ 1 T by unfold T; fun_prop)).sub (contDiff_const.mul contDiff_fst)
  have hD : Continuous D := (hF'.comp hT).clm_comp continuous_const
  have hb : Continuous b := (hF'.comp hT).clm_apply continuous_const
  have hg : Continuous g := (rieszPair_lipschitz (U := U) (W := W)).continuous.comp hD
  have hr (y) : 0 ≤ r y := norm_nonneg _
  have hDx (t x) : D (t, x) = fderiv ℝ (fun y => F (1 - t, y)) x := (reverse_data hF).1 t x
  have hbt (t x) : b (t, x) = deriv (fun s => F (s, x)) (1 - t) := (reverse_data hF).2.1 t x
  have hQ (y) : 0 < Q y := by
    have hmax : 0 < max ρ (r y) := lt_max_of_lt_left hρ
    exact lt_of_lt_of_le (by positivity : 0 < (γ * (max ρ (r y)) ^ 2) ^ 2) (le_max_right _ _)
  have hV : Continuous V := by
    have hr' : Continuous r := by unfold r; fun_prop
    have hQ' : Continuous Q := by unfold Q A; fun_prop
    have hd : Continuous d := by unfold d; fun_prop
    have hY : Continuous Y := by unfold Y; fun_prop
    exact (hd.div hQ' fun y => (hQ y).ne').smul hY
  have he (t x z) (hz : ‖z‖ = 1) : V (t, phaseMul z x) = phaseMul z (V (t, x)) := by
    have hbe : b (t, phaseMul z x) = b (t, x) := by
      rw [hbt, hbt]
      exact congrArg (fun f => deriv f (1 - t)) (funext fun s => hinv s x.1 x.2 z hz)
    have hge : g (t, phaseMul z x) = phaseMul z (g (t, x)) := by
      simp only [g, hDx]
      exact rieszPair_rotate (f := fun y => F (1 - t, y)) (by fun_prop) (hinv _) x hz
    have hre : r (t, phaseMul z x) = r (t, x) := by simp [r, phaseMul, norm_smul, hz]
    have hqe : Q (t, phaseMul z x) = Q (t, x) := by
      simp only [Q, A, hre, hge]
      simp [phaseMul, norm_smul, hz]
    have hye : Y (t, phaseMul z x) = phaseMul z (Y (t, x)) := by
      simp only [Y, hre, hge]
      exact Prod.ext rfl (smul_comm _ z _)
    simp only [V, d, hbe, hre, hqe, hye]
    exact Prod.ext rfl (smul_comm _ z _)
  have hzero (t) (x : U × W) (hx : x.2 = 0) : V (t, x) = 0 := by
    have hconst : (fun s => F (s, x)) = fun _ => F (0, (x.1, 0)) :=
      funext fun s => (congrArg (fun w => F (s, w)) (show x = (x.1, 0) from Prod.ext rfl hx)).trans
        (hfix _ _)
    have hb0 : b (t, x) = 0 := by rw [hbt, hconst]; simp
    simp [V, d, r, hx, hb0, min_eq_left hC₁]
  have hvel (y) : ‖(V y).1‖ ≤ C / γ ∧ ‖(V y).2‖ ≤ C / γ * r y := by
    have hd : |d y| ≤ C * r y ^ 2 := by
      rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [mul_nonneg hC (sq_nonneg (r y))])
        ((min_le_left _ _).trans (mul_nonneg hC (sq_nonneg _)))⟩
    have hrq : (γ * r y ^ 2) ^ 2 ≤ Q y := by
      refine le_trans ?_ (le_max_right _ _)
      have := hr y
      gcongr
      exact le_max_right _ _
    have hA : A y ≤ Q y := le_max_left _ _
    constructor
    · change ‖(d y / Q y) • (g y).1‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs]
      exact band_speed hγ hC (norm_nonneg _) (hQ y) hd hrq
        ((le_add_of_nonneg_right (sq_nonneg _)).trans hA)
    · change ‖(d y / Q y) • (r y ^ 2 • (g y).2)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (r y))]
      have hh := band_speed hγ hC (mul_nonneg (hr y) (norm_nonneg (g y).2)) (hQ y)
        hd hrq ((le_add_of_nonneg_left (sq_nonneg _)).trans hA)
      convert mul_le_mul_of_nonneg_right hh (hr y) using 1
      ring
  let P := {y : ℝ × (U × W) | ‖y.2.1‖ ≤ L - y.1 * (C / γ)}
  have hP : IsClosed P := isClosed_le (by fun_prop) (by fun_prop)
  have hback (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) (x : U × W) (s : ℝ) (hs' : 0 ≤ s)
      (h : (t + s, x + s • V (t, x)) ∈ P) : (t, x) ∈ P := by
    change ‖x.1 + s • (V (t, x)).1‖ ≤ L - (t + s) * (C / γ) at h
    change ‖x.1‖ ≤ L - t * (C / γ)
    have he := norm_sub_le (x.1 + s • (V (t, x)).1) (s • (V (t, x)).1)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs'] at he
    linarith [mul_le_mul_of_nonneg_left (hvel (t, x)).1 hs']
  have hbound (t) (_ht : t ∈ Icc (0 : ℝ) 1) (x : U × W) (_ : G (t, x) ≤ a) :
      ‖V (t, x)‖ ≤ C / γ * (1 + ‖x‖) := by
    rw [Prod.norm_def]
    exact max_le ((hvel _).1.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (norm_nonneg _)))) ((hvel _).2.trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le x).trans (le_add_of_nonneg_left one_pos.le))
        (by positivity)))
  have hdrop (t) (ht : t ∈ Icc (0 : ℝ) 1) (x : U × W) (hx : (t, x) ∈ P)
      (_ : G (t, x) = a) : fderiv ℝ G (t, x) (1, V (t, x)) < 0 := by
    have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    have hu : ‖x.1‖ ≤ L := le_trans hx (sub_le_self _ (mul_nonneg ht.1 (div_nonneg hC hγ.le)))
    have hDG : fderiv ℝ G (t, x) (1, V (t, x)) =
        -b (t, x) + D (t, x) (V (t, x)) - (C₁ + ε) := (reverse_data hF).2.2 _ _ _
    rw [hDG]
    rcases le_total ‖x.2‖ ρ with hw | hw
    · have ht0 : |b (t, x)| ≤ C₁ := by rw [hbt]; exact htime' _ ht' _ _ hu hw
      have hd : d (t, x) = 0 := by
        unfold d
        rw [min_eq_left (by linarith [(abs_le.mp ht0).1] : 0 ≤ b (t, x) + C₁),
          max_eq_right (neg_nonpos.mpr (mul_nonneg hC (sq_nonneg _)))]
      simp only [V, hd, zero_div, zero_smul, map_zero]
      linarith [(abs_le.mp ht0).1]
    · have ht0 : |b (t, x)| ≤ C * r (t, x) ^ 2 := by rw [hbt]; exact htime _ ht' _ _ hu hw
      have hdd : d (t, x) ≤ b (t, x) + C₁ :=
        max_le (by linarith [(abs_le.mp ht0).1]) (min_le_right _ _)
      have hgrad' := hgrad _ ht' _ _ hu hw
      obtain ⟨h₁, h₂⟩ := pair_partial_norms (f := fun x => F (1 - t, x))
        (by fun_prop) x.1 x.2
      rw [← h₁, ← h₂] at hgrad'
      have hqa : Q (t, x) = A (t, x) := by
        unfold Q
        rw [max_eq_right (show ρ ≤ r (t, x) from hw)]
        apply max_eq_left
        simp only [A, g, hDx, r]
        rcases hgrad' with h | h
        · apply le_add_of_nonneg_of_le (sq_nonneg _)
          apply pow_le_pow_left₀ (by positivity) _ 2
          nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg x.2)]
        · exact (pow_le_pow_left₀ (by positivity) h 2).trans
            (le_add_of_nonneg_right (sq_nonneg _))
      have hA : D (t, x) (Y (t, x)) = A (t, x) := by
        rw [apply_pair]
        simp only [Y, A, g, real_inner_self_eq_norm_sq, real_inner_smul_right, mul_pow]
      have hh : D (t, x) (V (t, x)) = d (t, x) := by
        unfold V
        rw [map_smul, smul_eq_mul, hA, ← hqa, div_mul_cancel₀ _ (hQ _).ne']
      linarith
  obtain ⟨Φ, hc, heq, hz, hmove, hh⟩ := transport (contDiff_one_iff_fderiv.mp hG).1
    (contDiff_one_iff_fderiv.mp hG).2 hV he hzero (by positivity) hbound hP hback hdrop R hR
  refine ⟨Φ, hc, heq, fun u => hz _ rfl, ?_⟩
  intro x hx hx' hΦ
  have hend : (1, Φ x) ∈ P := by
    change ‖(Φ x).1‖ ≤ L - 1 * (C / γ)
    rcases hΦ with h | h
    · rw [h, norm_zero, one_mul]
      exact sub_nonneg.mpr hs
    · rw [mul_div_assoc] at h
      linarith [hmove (C / γ) (fun y => (hvel y).1) x]
  have h := hh x hx (by simpa [G, T] using hx') hend
  simp only [G, T, sub_self, mul_one] at h
  linarith

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
