/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import MathlibExt.NumberTheory.DiophantineApproximation.SecondDerivativeTest
import MathlibExt.NumberTheory.GcdSumMoments.High.Shift
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Order.IntermediateValue

/-!
# The fourth derivative test for a general phase

For `R ≥ 1`, natural `M ≥ 1` and `B ≤ 2M`, and a phase `f` of class `C⁴` on `ℝ` with
`l ≤ |f''''| ≤ R l` on `[M, 2M]` and `M^(-3) ≤ l ≤ 1`, the sum of `e(f(n))` over `M ≤ n < B` is
`O(M l^(1/14) + M^(3/4) l^(-1/14))`, the constant depending on `R`
(E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, Theorem 5.13 with `k = 4`).
Two Weyl differencings (`norm_sum_Ico_sq_mul_le_correlations`) with shifts `h < H ≍ l^(-1/7)`
and `j < J ≍ (h l)^(-1/3)`, the zero shifts bounded trivially, reduce the sum to sums of
`e(φ(n))`, `h, j ≥ 1`, whose phase `φ(x) = f(x) - f(x+h) - f(x+j) + f(x+h+j)` has
`φ'' = h j f''''(ξ)`; the second derivative test `norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two`
bounds these.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex
open scoped Real ComplexConjugate

/- The additive character `e(x) = exp(2πix)`. -/
private def ex (x : ℝ) : ℂ := cexp (2 * π * I * (x : ℂ))

private lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := by
  rw [ex, show (2 * π * I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma ex_mul_conj (a b : ℝ) : ex a * conj (ex b) = ex (a - b) := by
  rw [ex, ex, ex, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/- For natural `M < B`, sums over `Ico M B` as sums over the integers of `Icc M (B - 1)`. -/
private lemma sum_Ico_eq_Icc {M B : ℕ} (hMB : M < B) (g : ℝ → ℂ) :
    ∑ n ∈ Ico M B, g n = ∑ n ∈ Icc (M : ℤ) ((B : ℤ) - 1), g n := by
  refine sum_bij' (fun i _ => (i : ℤ)) (fun i _ => i.toNat) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [mem_Ico] at hi; simp only [mem_Icc]; omega
  · intro i hi; simp only [mem_Icc] at hi; simp only [mem_Ico]; omega
  · intro i _; simp
  · intro i hi; simp only [mem_Icc] at hi; simp; omega
  · intro i _; simp

/- The norm of a sum of `e(φ(n))` over `Ico M B` is at most the length of the interval. -/
private lemma norm_sum_ex_le_card (M B : ℕ) (φ : ℝ → ℝ) :
    ‖∑ n ∈ Ico M B, ex (φ n)‖ ≤ ((B - M : ℕ) : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ex]

/- The second derivative test on `Ico M B`. -/
private lemma second_deriv_Ico {M B : ℕ} (hMB : M < B) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    {ρ V : ℝ} (hρ : 0 < ρ)
    (hsign : (∀ x ∈ Set.Icc (M : ℝ) ((B : ℝ) - 1), ρ ≤ deriv (deriv φ) x) ∨
      (∀ x ∈ Set.Icc (M : ℝ) ((B : ℝ) - 1), deriv (deriv φ) x ≤ -ρ))
    (hV : |deriv φ ((B : ℝ) - 1) - deriv φ M| ≤ V) :
    ‖∑ n ∈ Ico M B, ex (φ n)‖ ≤ (V + 2) * (4 / Real.sqrt ρ + 3) := by
  by_cases h1 : M + 1 = B
  · subst h1
    simp only [Nat.Ico_succ_singleton, sum_singleton, norm_ex]
    have : 0 ≤ V := (abs_nonneg _).trans hV
    have : 0 ≤ 4 / Real.sqrt ρ := by positivity
    nlinarith
  have hab : (M : ℤ) < (B : ℤ) - 1 := by omega
  rw [sum_Ico_eq_Icc hMB (fun x => ex (φ x))]
  have h := norm_sum_exp_two_pi_I_le_of_iteratedDeriv_two hab hφ hρ (by
    push_cast; exact hsign)
  push_cast at h
  refine h.trans ?_
  gcongr

/- A continuous function bounded away from zero in modulus on an interval keeps its sign. -/
private lemma sign_const {g : ℝ → ℝ} {a b l : ℝ} (hg : ContinuousOn g (Set.Icc a b)) (hl : 0 < l)
    (h : ∀ x ∈ Set.Icc a b, l ≤ |g x|) :
    (∀ x ∈ Set.Icc a b, l ≤ g x) ∨ (∀ x ∈ Set.Icc a b, g x ≤ -l) := by
  by_contra hc
  rw [not_or] at hc
  obtain ⟨⟨x₁, h₁⟩, ⟨x₂, h₂⟩⟩ := And.intro (not_forall.mp hc.1) (not_forall.mp hc.2)
  rw [not_imp] at h₁ h₂
  obtain ⟨hx₁', h₁⟩ := h₁
  obtain ⟨hx₂', h₂⟩ := h₂
  push Not at h₁ h₂
  have hg₁ : g x₁ ≤ -l := by
    have := h x₁ hx₁'; rcases abs_cases (g x₁) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
  have hg₂ : l ≤ g x₂ := by
    have := h x₂ hx₂'; rcases abs_cases (g x₂) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith
  have hsub : Set.uIcc x₁ x₂ ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₁' hx₂'
  have hivt := intermediate_value_uIcc (hg.mono hsub)
  have h0 : (0 : ℝ) ∈ Set.uIcc (g x₁) (g x₂) := by
    rw [Set.mem_uIcc]; left; constructor <;> linarith
  obtain ⟨z, hz, hz0⟩ := hivt h0
  have := h z (hsub hz)
  rw [hz0, abs_zero] at this
  linarith

/- For `f` of class `C⁴` on `ℝ` and `h, j > 0`, the second derivative of the doubly differenced
phase at `x` is `h j f''''(ξ)` for some `ξ ∈ [x, x + h + j]`. -/
private lemma deriv2_diff {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {h j : ℝ} (hh : 0 < h) (hj : 0 < j)
    (x : ℝ) : ∃ ξ ∈ Set.Icc x (x + h + j),
      deriv (deriv (fun y => f y - f (y + h) - f (y + j) + f (y + h + j))) x =
        h * j * iteratedDeriv 4 f ξ := by
  have hf1 : ContDiff ℝ 3 (deriv f) := hf.iterate_deriv' 3 1
  have hf2 : ContDiff ℝ 2 (deriv (deriv f)) := hf.iterate_deriv' 2 2
  have hf3 : ContDiff ℝ 1 (deriv (deriv (deriv f))) := hf.iterate_deriv' 1 3
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := hf1.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv (deriv f)) := hf2.differentiable (by norm_num)
  have hd3 : Differentiable ℝ (deriv (deriv (deriv f))) := hf3.differentiable (by norm_num)
  have hD1 : deriv (fun y => f y - f (y + h) - f (y + j) + f (y + h + j)) =
      fun y => deriv f y - deriv f (y + h) - deriv f (y + j) + deriv f (y + h + j) := by
    funext y
    have e : ∀ c : ℝ, HasDerivAt (fun y => f (y + c)) (deriv f (y + c)) y :=
      fun c => (hd0 (y + c)).hasDerivAt.comp_add_const y c
    have e3 : HasDerivAt (fun y => f (y + h + j)) (deriv f (y + h + j)) y := by
      have := e (h + j)
      simp only [← add_assoc] at this
      exact this
    exact ((((hd0 y).hasDerivAt.sub (e h)).sub (e j)).add e3).deriv
  have hD2 : deriv (fun y => deriv f y - deriv f (y + h) - deriv f (y + j) +
      deriv f (y + h + j)) = fun y => deriv (deriv f) y - deriv (deriv f) (y + h) -
        deriv (deriv f) (y + j) + deriv (deriv f) (y + h + j) := by
    funext y
    have e : ∀ c : ℝ, HasDerivAt (fun y => deriv f (y + c)) (deriv (deriv f) (y + c)) y :=
      fun c => (hd1 (y + c)).hasDerivAt.comp_add_const y c
    have e3 : HasDerivAt (fun y => deriv f (y + h + j)) (deriv (deriv f) (y + h + j)) y := by
      have := e (h + j)
      simp only [← add_assoc] at this
      exact this
    exact ((((hd1 y).hasDerivAt.sub (e h)).sub (e j)).add e3).deriv
  rw [hD1, hD2]
  set F2 := deriv (deriv f) with hF2
  set F3 := deriv F2 with hF3
  set D : ℝ → ℝ := fun y => F2 (y + j) - F2 y with hD
  have hDd : ∀ y, HasDerivAt D (F3 (y + j) - F3 y) y := fun y =>
    ((hd2 (y + j)).hasDerivAt.comp_add_const y j).sub (hd2 y).hasDerivAt
  obtain ⟨η, hη, hη'⟩ := exists_hasDerivAt_eq_slope D (fun y => F3 (y + j) - F3 y)
    (by linarith : x < x + h) (fun y _ => (hDd y).continuousAt.continuousWithinAt)
    (fun y _ => hDd y)
  obtain ⟨ξ, hξ, hξ'⟩ := exists_deriv_eq_slope F3 (by linarith : η < η + j)
    hd3.continuous.continuousOn (hd3.differentiableOn)
  refine ⟨ξ, ⟨by linarith [hη.1, hξ.1], by linarith [hη.2, hξ.2]⟩, ?_⟩
  have h4 : iteratedDeriv 4 f = deriv F3 := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hF3, hF2]
  rw [h4, hξ']
  simp only
  have e1 : F2 x - F2 (x + h) - F2 (x + j) + F2 (x + h + j) = D (x + h) - D x := by
    simp only [hD]; ring_nf
  rw [e1]
  have hη2 : D (x + h) - D x = (F3 (η + j) - F3 η) * h := by
    rw [eq_div_iff (by linarith)] at hη'
    rw [← hη']; ring
  rw [hη2]
  have hj' : η + j - η = j := by ring
  rw [hj']
  field_simp

/- For `0 < a < 1` and real `x ≥ 0`: `(x + 1)^(1-a) - x^(1-a) ≥ (1-a) (x + 1)^(-a)`. -/
private lemma rpow_increment {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {x : ℝ} (hx : 0 ≤ x) :
    (1 - a) * (x + 1) ^ (-a) ≤ (x + 1) ^ (1 - a) - x ^ (1 - a) := by
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - a) (w₂ := a) (p₁ := x)
    (p₂ := x + 1) (by linarith) ha.le hx (by linarith) (by ring)
  have e1 : (x + 1) ^ (1 - a) = (x + 1) * (x + 1) ^ (-a) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_neg (by positivity)]
    ring
  have e2 : x ^ (1 - a) = x ^ (1 - a) * (x + 1) ^ a * (x + 1) ^ (-a) := by
    rw [mul_assoc, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one]
  rw [e1, e2]
  have hm : 0 < (x + 1) ^ (-a) := by positivity
  nlinarith

private lemma sum_rpow_neg_le' {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (m : ℕ) :
    ∑ i ∈ Ico 1 (m + 1), (i : ℝ) ^ (-a) ≤ (m : ℝ) ^ (1 - a) / (1 - a) := by
  induction m with
  | zero => simp [Real.zero_rpow (by linarith : (1 : ℝ) - a ≠ 0)]
  | succ m ih =>
    rw [sum_Ico_succ_top (by omega), Nat.cast_succ]
    have key := rpow_increment ha ha1 (Nat.cast_nonneg (α := ℝ) m)
    have : ((m : ℝ) + 1) ^ (-a) ≤ (((m : ℝ) + 1) ^ (1 - a) - (m : ℝ) ^ (1 - a)) / (1 - a) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    calc ∑ i ∈ Ico 1 (m + 1), (i : ℝ) ^ (-a) + ((m : ℝ) + 1) ^ (-a)
        ≤ (m : ℝ) ^ (1 - a) / (1 - a) +
          (((m : ℝ) + 1) ^ (1 - a) - (m : ℝ) ^ (1 - a)) / (1 - a) := by
          linarith
      _ = ((m : ℝ) + 1) ^ (1 - a) / (1 - a) := by ring

/- `∑_{1 ≤ i < n} i^(-a) ≤ n^(1-a) / (1-a)` for `0 < a < 1`. -/
private lemma sum_rpow_neg_le {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (n : ℕ) :
    ∑ i ∈ Ico 1 n, (i : ℝ) ^ (-a) ≤ (n : ℝ) ^ (1 - a) / (1 - a) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp only [Ico_eq_empty_of_le (zero_le_one), sum_empty]
    simp only [Nat.cast_zero]
    rw [Real.zero_rpow (by linarith), zero_div]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine (sum_rpow_neg_le' ha ha1 m).trans ?_
  gcongr
  · linarith

/- The doubly differenced sums, by the second derivative test. -/
private lemma norm_sum_phi_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {M : ℕ} {l R : ℝ}
    (hM : 1 ≤ M) (hl : 0 < l) (hR : 1 ≤ R)
    (hsign : (∀ x ∈ Set.Icc (M : ℝ) (2 * M), l ≤ iteratedDeriv 4 f x) ∨
      (∀ x ∈ Set.Icc (M : ℝ) (2 * M), iteratedDeriv 4 f x ≤ -l))
    (hup : ∀ x ∈ Set.Icc (M : ℝ) (2 * M), |iteratedDeriv 4 f x| ≤ R * l)
    {h j B : ℕ} (hh : 1 ≤ h) (hj : 1 ≤ j) (hB : B + h + j ≤ 2 * M + 1)
    (hhjl : (h : ℝ) * j * l ≤ 1) :
    ‖∑ n ∈ Ico M B, ex (f n - f (n + h) - f (n + j) + f (n + h + j))‖ ≤
      7 * M * R * Real.sqrt (h * j * l) + 14 / Real.sqrt (h * j * l) := by
  have hρ : (0 : ℝ) < h * j * l := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hs : 0 < Real.sqrt (h * j * l) := Real.sqrt_pos.mpr hρ
  have hs1 : Real.sqrt (h * j * l) ≤ 1 := Real.sqrt_le_one.mpr hhjl
  have hRHS : 0 ≤ 7 * M * R * Real.sqrt (h * j * l) + 14 / Real.sqrt (h * j * l) := by positivity
  by_cases hMB : M < B
  swap
  · rw [Ico_eq_empty_of_le (by omega), sum_empty, norm_zero]; exact hRHS
  set φ : ℝ → ℝ := fun y => f y - f (y + h) - f (y + j) + f (y + h + j) with hφ
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by norm_num)
  have hφc : ContDiff ℝ 2 φ := by
    have t : ∀ c : ℝ, ContDiff ℝ 2 (fun y => f (y + c)) :=
      fun c => hf2.comp (contDiff_id.add contDiff_const)
    have t3 : ContDiff ℝ 2 (fun y => f (y + h + j)) :=
      hf2.comp ((contDiff_id.add contDiff_const).add contDiff_const)
    exact ((hf2.sub (t h)).sub (t j)).add t3
  have hrange : ∀ x ∈ Set.Icc (M : ℝ) ((B : ℝ) - 1), ∀ ξ ∈ Set.Icc x (x + h + j),
      ξ ∈ Set.Icc (M : ℝ) (2 * M) := by
    intro x hx ξ hξ
    have hB' : (B : ℝ) + h + j ≤ 2 * M + 1 := by exact_mod_cast hB
    exact ⟨hx.1.trans hξ.1, by linarith [hξ.2, hx.2]⟩
  have hd2 : ∀ x ∈ Set.Icc (M : ℝ) ((B : ℝ) - 1), ∃ ξ ∈ Set.Icc (M : ℝ) (2 * M),
      deriv (deriv φ) x = h * j * iteratedDeriv 4 f ξ := by
    intro x hx
    obtain ⟨ξ, hξ, hξ'⟩ := deriv2_diff hf (h := h) (j := j) (by positivity) (by positivity) x
    exact ⟨ξ, hrange x hx ξ hξ, hξ'⟩
  have hhj : (0 : ℝ) < h * j := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    positivity
  have hsign' : (∀ x ∈ Set.Icc (M : ℝ) ((B : ℝ) - 1), h * j * l ≤ deriv (deriv φ) x) ∨
      (∀ x ∈ Set.Icc (M : ℝ) ((B : ℝ) - 1), deriv (deriv φ) x ≤ -(h * j * l)) := by
    rcases hsign with hs' | hs'
    · left; intro x hx
      obtain ⟨ξ, hξ, e⟩ := hd2 x hx
      rw [e]; have := hs' ξ hξ; nlinarith
    · right; intro x hx
      obtain ⟨ξ, hξ, e⟩ := hd2 x hx
      rw [e]; have := hs' ξ hξ; nlinarith
  have hV : |deriv φ ((B : ℝ) - 1) - deriv φ M| ≤ M * (h * j * R * l) := by
    have hMB' : (M : ℝ) ≤ (B : ℝ) - 1 := by
      have : M + 1 ≤ B := hMB
      have : (M : ℝ) + 1 ≤ B := by exact_mod_cast this
      linarith
    have hdiff : Differentiable ℝ (deriv φ) := (hφc.iterate_deriv' 1 1).differentiable (by norm_num)
    rcases hMB'.eq_or_lt with heq | hlt
    · rw [← heq, sub_self, abs_zero]; positivity
    obtain ⟨ζ, hζ, hζ'⟩ := exists_deriv_eq_slope (deriv φ) hlt hdiff.continuous.continuousOn
      hdiff.differentiableOn
    rw [eq_div_iff (by linarith)] at hζ'
    rw [← hζ', abs_mul]
    obtain ⟨ξ, hξ, e⟩ := hd2 ζ ⟨hζ.1.le, hζ.2.le⟩
    rw [e, abs_mul, abs_of_pos hhj]
    have h1 : |iteratedDeriv 4 f ξ| ≤ R * l := hup ξ hξ
    have h2 : |(B : ℝ) - 1 - M| ≤ M := by
      have : (B : ℝ) + h + j ≤ 2 * M + 1 := by exact_mod_cast hB
      have : (1 : ℝ) ≤ h := by exact_mod_cast hh
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      rw [abs_of_nonneg (by linarith)]; linarith
    calc h * j * |iteratedDeriv 4 f ξ| * |(B : ℝ) - 1 - M|
        ≤ h * j * (R * l) * M := by gcongr
      _ = M * (h * j * R * l) := by ring
  have hmain := second_deriv_Ico hMB hφc hρ hsign' hV
  have hφe : ∀ n : ℕ, ex (φ n) = ex (f n - f (n + h) - f (n + j) + f (n + h + j)) := fun n => rfl
  simp only [hφe] at hmain
  refine hmain.trans ?_
  set s := Real.sqrt (h * j * l) with hsdef
  have hs2 : s ^ 2 = h * j * l := Real.sq_sqrt hρ.le
  have e : M * (h * j * R * l) = M * R * s ^ 2 := by rw [hs2]; ring
  rw [e]
  have h1 : 3 ≤ 3 / s := by rw [le_div_iff₀ hs]; nlinarith
  calc (M * R * s ^ 2 + 2) * (4 / s + 3) ≤ (M * R * s ^ 2 + 2) * (4 / s + 3 / s) := by
        gcongr
    _ = 7 * M * R * s + 14 / s := by field_simp; ring

/- The singly differenced sums, by Weyl differencing and `norm_sum_phi_le`. -/
private lemma norm_sum_diff_le {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {M : ℕ} {l R : ℝ}
    (hM : 1 ≤ M) (hl : 0 < l) (hR : 1 ≤ R)
    (hsign : (∀ x ∈ Set.Icc (M : ℝ) (2 * M), l ≤ iteratedDeriv 4 f x) ∨
      (∀ x ∈ Set.Icc (M : ℝ) (2 * M), iteratedDeriv 4 f x ≤ -l))
    (hup : ∀ x ∈ Set.Icc (M : ℝ) (2 * M), |iteratedDeriv 4 f x| ≤ R * l)
    {h B : ℕ} (hh : 1 ≤ h) (hB : B + h ≤ 2 * M) (hhl1 : (h : ℝ) * l ≤ 1)
    (hhl3 : (M : ℝ) ^ (-3 : ℝ) ≤ h * l) :
    ‖∑ n ∈ Ico M B, ex (f n - f (n + h))‖ ≤
      Real.sqrt (8 + 28 * R) * M * (h * l) ^ (1 / 6 : ℝ) +
        15 * Real.sqrt M * (h * l) ^ (-(1 / 6) : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hhlpos : (0 : ℝ) < h * l := by
    have : (1 : ℝ) ≤ h := by exact_mod_cast hh
    positivity
  set w : ℝ := (h * l) ^ (1 / 6 : ℝ) with hw
  have hwpos : 0 < w := by positivity
  have hw6 : w ^ 6 = h * l := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hhlpos.le]; norm_num
  have hw1 : w ≤ 1 := Real.rpow_le_one hhlpos.le hhl1 (by norm_num)
  have hwinv : (h * l) ^ (-(1 / 6) : ℝ) = w⁻¹ := by rw [hw, Real.rpow_neg hhlpos.le]
  rw [hwinv]
  set y : ℝ := w⁻¹ ^ 2 with hy
  have hy1 : 1 ≤ y := one_le_pow₀ (one_le_inv_iff₀.mpr ⟨hwpos, hw1⟩)
  have hyM : y ≤ M := by
    -- `w^(-2) = (h l)^(-1/3) ≤ (M^(-3))^(-1/3) = M`
    have h1 : y = (h * l) ^ (-(1 / 3) : ℝ) := by
      rw [hy, hw, ← Real.rpow_neg hhlpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hhlpos.le]
      norm_num
    rw [h1]
    calc (h * l : ℝ) ^ (-(1 / 3) : ℝ) ≤ ((M : ℝ) ^ (-3 : ℝ)) ^ (-(1 / 3) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hhl3 (by norm_num)
      _ = M := by rw [← Real.rpow_mul hMpos.le]; norm_num
  set J : ℕ := ⌊y⌋₊ with hJdef
  have hJ1 : 1 ≤ J := Nat.le_floor (by exact_mod_cast hy1)
  have hJpos : (0 : ℝ) < J := by exact_mod_cast hJ1
  have hJy : (J : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hJy2 : y ≤ 2 * J := by
    have := Nat.lt_floor_add_one y
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    linarith
  have hJM : J ≤ M := Nat.floor_le_of_le hyM
  set u : ℕ → ℂ := fun n => ex (f n - f (n + h)) with hu
  have hW := norm_sum_Ico_sq_mul_le_correlations (by omega : B ≤ 2 * M) (by omega : 0 < J) hJM u
  have hcorr : ∀ j ∈ range J, ‖∑ n ∈ Ico M (B - j), u n * conj (u (n + j))‖ ≤
      (if j = 0 then (M : ℝ) else 0) +
        (7 * M * R * w ^ 2 + 14 * w⁻¹ ^ 3 * (j : ℝ) ^ (-(1 / 2) : ℝ)) := by
    intro j hj
    have hjJ : j < J := mem_range.mp hj
    have he : ∀ n : ℕ, u n * conj (u (n + j)) =
        ex (f n - f (n + h) - f (n + j) + f (n + h + j)) := by
      intro n
      simp only [hu]
      rw [ex_mul_conj]
      congr 1; push_cast; ring_nf
    simp only [he]
    have hpos2 : 0 ≤ 7 * M * R * w ^ 2 + 14 * w⁻¹ ^ 3 * (j : ℝ) ^ (-(1 / 2) : ℝ) := by
      positivity
    split_ifs with hj0
    · subst hj0
      refine ((norm_sum_le _ _).trans ?_).trans (le_add_of_nonneg_right hpos2)
      simp only [norm_ex, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have : B - 0 - M ≤ M := by omega
      exact_mod_cast this
    · rw [zero_add]
      by_cases hjB : j ≤ B
      swap
      · rw [Ico_eq_empty_of_le (by omega), sum_empty, norm_zero]; exact hpos2
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hj1r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hjy : (j : ℝ) ≤ y := le_trans (by exact_mod_cast hjJ.le) hJy
      have hhjl : (h : ℝ) * j * l ≤ w ^ 4 := by
        have : (h : ℝ) * j * l = (h * l) * j := by ring
        rw [this, ← hw6]
        calc w ^ 6 * (j : ℝ) ≤ w ^ 6 * y := by gcongr
          _ = w ^ 4 := by rw [hy]; field_simp
      have hw4 : w ^ 4 ≤ 1 := pow_le_one₀ hwpos.le hw1
      have hphi := norm_sum_phi_le hf hM hl hR hsign hup hh hj1 (B := B - j) (by omega)
        (hhjl.trans hw4)
      refine hphi.trans ?_
      have hs1 : Real.sqrt (h * j * l) ≤ w ^ 2 := by
        rw [Real.sqrt_le_left (by positivity)]
        calc (h : ℝ) * j * l ≤ w ^ 4 := hhjl
          _ = (w ^ 2) ^ 2 := by ring
      have hs2 : 1 / Real.sqrt (h * j * l) = w⁻¹ ^ 3 * (j : ℝ) ^ (-(1 / 2) : ℝ) := by
        have e : (h : ℝ) * j * l = w ^ 6 * j := by rw [hw6]; ring
        rw [e, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (j : ℝ),
          show Real.sqrt (w ^ 6) = w ^ 3 by
            rw [show w ^ 6 = (w ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)],
          Real.rpow_neg (by positivity)]
        field_simp
      have hRM : 0 ≤ 7 * M * R := by positivity
      calc 7 * M * R * Real.sqrt (h * j * l) + 14 / Real.sqrt (h * j * l)
          = 7 * M * R * Real.sqrt (h * j * l) + 14 * (1 / Real.sqrt (h * j * l)) := by ring
        _ ≤ 7 * M * R * w ^ 2 + 14 * (w⁻¹ ^ 3 * (j : ℝ) ^ (-(1 / 2) : ℝ)) := by
            rw [hs2]; gcongr
        _ = _ := by ring
  have hsum := sum_le_sum hcorr
  rw [sum_add_distrib, sum_ite_eq' (range J) 0 (fun _ => (M : ℝ)), if_pos (by simp; omega),
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  -- the sum over `j` of `j^(-1/2)`
  have hj12 : ∑ j ∈ range J, (j : ℝ) ^ (-(1 / 2) : ℝ) ≤ 2 * w⁻¹ := by
    have h0 : ∑ j ∈ range J, (j : ℝ) ^ (-(1 / 2) : ℝ) =
        ∑ j ∈ Ico 1 J, (j : ℝ) ^ (-(1 / 2) : ℝ) := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 1) hJ1]
      simp [Real.zero_rpow (by norm_num : (-(1 / 2) : ℝ) ≠ 0)]
    rw [h0]
    refine (sum_rpow_neg_le (by norm_num) (by norm_num) J).trans ?_
    have hJs : (J : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ w⁻¹ := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
        Real.sqrt_le_left (by positivity)]
      exact hJy
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hJs ⊢
    linarith
  set S := ‖∑ n ∈ Ico M B, u n‖ with hS
  have hS2 : S ^ 2 ≤ (8 + 28 * R) * M ^ 2 * w ^ 2 + 224 * M * w⁻¹ ^ 2 := by
    have h1 : S ^ 2 * J ≤ 4 * M * (M + (J * (7 * M * R * w ^ 2) +
        14 * w⁻¹ ^ 3 * (2 * w⁻¹))) := by
      refine hW.trans (mul_le_mul_of_nonneg_left (hsum.trans ?_) (by positivity))
      gcongr
    have hJinv : 1 / (J : ℝ) ≤ 2 * w ^ 2 := by
      rw [div_le_iff₀ hJpos]
      have : y * w ^ 2 = 1 := by rw [hy]; field_simp
      nlinarith
    have h2 : S ^ 2 ≤ 4 * M ^ 2 * (1 / J) + 28 * M ^ 2 * R * w ^ 2 +
        112 * M * w⁻¹ ^ 4 * (1 / J) := by
      rw [← le_div_iff₀ hJpos] at h1
      refine h1.trans (le_of_eq ?_)
      field_simp; ring
    have hw2 : w⁻¹ ^ 4 * w ^ 2 = w⁻¹ ^ 2 := by field_simp
    calc S ^ 2 ≤ 4 * M ^ 2 * (1 / J) + 28 * M ^ 2 * R * w ^ 2 +
          112 * M * w⁻¹ ^ 4 * (1 / J) := h2
      _ ≤ 4 * M ^ 2 * (2 * w ^ 2) + 28 * M ^ 2 * R * w ^ 2 +
          112 * M * w⁻¹ ^ 4 * (2 * w ^ 2) := by gcongr
      _ = (8 + 28 * R) * M ^ 2 * w ^ 2 + 224 * M * (w⁻¹ ^ 4 * w ^ 2) := by ring
      _ = _ := by rw [hw2]
  have hS0 : 0 ≤ S := norm_nonneg _
  have hT0 : 0 ≤ Real.sqrt (8 + 28 * R) * M * w + 15 * Real.sqrt M * w⁻¹ := by positivity
  rw [← abs_of_nonneg hS0, ← abs_of_nonneg hT0]
  apply sq_le_sq.mp
  refine hS2.trans ?_
  have hsq1 : Real.sqrt (8 + 28 * R) ^ 2 = 8 + 28 * R := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt (M : ℝ) ^ 2 = M := Real.sq_sqrt hMpos.le
  have hcross : 0 ≤ 2 * (Real.sqrt (8 + 28 * R) * M * w) * (15 * Real.sqrt M * w⁻¹) := by
    positivity
  have e1 : (Real.sqrt (8 + 28 * R) * M * w) ^ 2 = (8 + 28 * R) * M ^ 2 * w ^ 2 := by
    rw [mul_pow, mul_pow, hsq1]
  have e2 : (15 * Real.sqrt M * w⁻¹) ^ 2 = 225 * M * w⁻¹ ^ 2 := by
    rw [mul_pow, mul_pow, hsq2]; ring
  have hMw : 0 ≤ (M : ℝ) * w⁻¹ ^ 2 := by positivity
  rw [add_sq, e1, e2]
  linarith

/- The final arithmetic of the fourth derivative test. -/
private lemma fourth_final {M : ℕ} {a v S H : ℝ} (hM : 1 ≤ M) (ha : 0 ≤ a) (hv : 0 < v)
    (hH : 1 ≤ H) (hHv : v⁻¹ ^ 6 ≤ 2 * H) (hS0 : 0 ≤ S)
    (hS : S ^ 2 * H ≤ 4 * M * (M + H * (a * M * v ^ 6) +
      15 * Real.sqrt M * v⁻¹ ^ 7 * (H ^ (1 - 1 / 6 : ℝ) / (1 - 1 / 6)))) :
    S ≤ Real.sqrt (8 + 4 * a) * M * v ^ 3 + 13 * (Real.sqrt (M * Real.sqrt M) * v⁻¹ ^ 3) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hHpos : 0 < H := by linarith
  have hH56 : H ^ (1 - 1 / 6 : ℝ) / (1 - 1 / 6) = 6 / 5 * (H * H ^ (-(1 / 6) : ℝ)) := by
    rw [show (1 : ℝ) - 1 / 6 = 1 + (-(1 / 6)) by norm_num, Real.rpow_add hHpos, Real.rpow_one]
    norm_num; ring
  rw [hH56] at hS
  have hHi : H ^ (-(1 / 6) : ℝ) ≤ 2 * v := by
    have h1 : (v⁻¹ ^ 6 / 2) ^ (1 / 6 : ℝ) ≤ H ^ (1 / 6 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h2 : (v⁻¹ ^ 6 / 2) ^ (1 / 6 : ℝ) = v⁻¹ / 2 ^ (1 / 6 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have h3 : (2 : ℝ) ^ (1 / 6 : ℝ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one 2]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h4 : v⁻¹ / 2 ≤ H ^ (1 / 6 : ℝ) := by
      rw [h2] at h1
      refine le_trans ?_ h1
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h3
    rw [Real.rpow_neg hHpos.le]
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    calc (2 * v)⁻¹ = v⁻¹ / 2 := by field_simp
      _ ≤ _ := h4
  have hHinv : 1 / H ≤ 2 * v ^ 6 := by
    rw [div_le_iff₀ hHpos]
    have : v⁻¹ ^ 6 * v ^ 6 = 1 := by field_simp
    nlinarith [pow_pos hv 6]
  have hS2 : S ^ 2 ≤ (8 + 4 * a) * M ^ 2 * v ^ 6 + 144 * (M * Real.sqrt M) * v⁻¹ ^ 6 := by
    have h1 : S ^ 2 ≤ 4 * M ^ 2 * (1 / H) + 4 * a * M ^ 2 * v ^ 6 +
        72 * (M * Real.sqrt M) * v⁻¹ ^ 7 * H ^ (-(1 / 6) : ℝ) := by
      rw [← le_div_iff₀ hHpos] at hS
      refine hS.trans (le_of_eq ?_)
      field_simp; ring
    have hv7 : v⁻¹ ^ 7 * (2 * v) = 2 * v⁻¹ ^ 6 := by field_simp
    calc S ^ 2 ≤ 4 * M ^ 2 * (1 / H) + 4 * a * M ^ 2 * v ^ 6 +
          72 * (M * Real.sqrt M) * v⁻¹ ^ 7 * H ^ (-(1 / 6) : ℝ) := h1
      _ ≤ 4 * M ^ 2 * (2 * v ^ 6) + 4 * a * M ^ 2 * v ^ 6 +
          72 * (M * Real.sqrt M) * v⁻¹ ^ 7 * (2 * v) := by gcongr
      _ = (8 + 4 * a) * M ^ 2 * v ^ 6 + 72 * (M * Real.sqrt M) * (v⁻¹ ^ 7 * (2 * v)) := by ring
      _ = _ := by rw [hv7]; ring
  have hT0 : 0 ≤ Real.sqrt (8 + 4 * a) * M * v ^ 3 +
      13 * (Real.sqrt (M * Real.sqrt M) * v⁻¹ ^ 3) := by positivity
  rw [← abs_of_nonneg hS0, ← abs_of_nonneg hT0]
  apply sq_le_sq.mp
  refine hS2.trans ?_
  have hsq1 : Real.sqrt (8 + 4 * a) ^ 2 = 8 + 4 * a := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt (M * Real.sqrt M) ^ 2 = M * Real.sqrt M := Real.sq_sqrt (by positivity)
  have e1 : (Real.sqrt (8 + 4 * a) * M * v ^ 3) ^ 2 = (8 + 4 * a) * M ^ 2 * v ^ 6 := by
    rw [mul_pow, mul_pow, hsq1]; ring
  have e2 : (13 * (Real.sqrt (M * Real.sqrt M) * v⁻¹ ^ 3)) ^ 2 =
      169 * (M * Real.sqrt M) * v⁻¹ ^ 6 := by
    rw [mul_pow, mul_pow, hsq2]; ring
  have hcross : 0 ≤ 2 * (Real.sqrt (8 + 4 * a) * M * v ^ 3) *
      (13 * (Real.sqrt (M * Real.sqrt M) * v⁻¹ ^ 3)) := by positivity
  have hX : 0 ≤ (M * Real.sqrt M) * v⁻¹ ^ 6 := by positivity
  rw [add_sq, e1, e2]
  linarith

/- The fourth derivative test. -/
public theorem norm_sum_exp_fourth_deriv : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ,
    ∀ {f : ℝ → ℝ} {M B : ℕ} {l : ℝ}, 1 ≤ M → B ≤ 2 * M → (M : ℝ) ^ (-3 : ℝ) ≤ l → l ≤ 1 →
    ContDiff ℝ 4 f →
    (∀ x ∈ Set.Icc (M : ℝ) (2 * M), l ≤ |iteratedDeriv 4 f x| ∧ |iteratedDeriv 4 f x| ≤ R * l) →
    ‖∑ n ∈ Finset.Ico M B, cexp (2 * π * I * (f n : ℂ))‖ ≤
      C * (M * l ^ (1 / 14 : ℝ) + (M : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ))) := by
  intro R hR
  set a := Real.sqrt (8 + 28 * R) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  refine ⟨Real.sqrt (8 + 4 * a) + 13, fun {f M B l} hM hB hl3 hl1 hf hd => ?_⟩
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hlpos : 0 < l := lt_of_lt_of_le (by positivity) hl3
  have hcont : ContinuousOn (iteratedDeriv 4 f) (Set.Icc (M : ℝ) (2 * M)) :=
    (hf.continuous_iteratedDeriv 4 le_rfl).continuousOn
  have hsign := sign_const hcont hlpos (fun x hx => (hd x hx).1)
  have hup : ∀ x ∈ Set.Icc (M : ℝ) (2 * M), |iteratedDeriv 4 f x| ≤ R * l :=
    fun x hx => (hd x hx).2
  set v : ℝ := l ^ (1 / 42 : ℝ) with hv
  have hvpos : 0 < v := by positivity
  have hv42 : v ^ 42 = l := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hlpos.le]; norm_num
  have hv1 : v ≤ 1 := Real.rpow_le_one hlpos.le hl1 (by norm_num)
  set y : ℝ := v⁻¹ ^ 6 with hy
  have hy1 : 1 ≤ y := one_le_pow₀ (one_le_inv_iff₀.mpr ⟨hvpos, hv1⟩)
  have hyM : y ≤ M := by
    have e : y = l ^ (-(1 / 7) : ℝ) := by
      rw [hy, hv, ← Real.rpow_neg hlpos.le, ← Real.rpow_natCast, ← Real.rpow_mul hlpos.le]
      norm_num
    rw [e]
    have hl7 : (M : ℝ) ^ (-(7 : ℝ)) ≤ l := by
      refine le_trans ?_ hl3
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by norm_num)
    calc l ^ (-(1 / 7) : ℝ) ≤ ((M : ℝ) ^ (-(7 : ℝ))) ^ (-(1 / 7) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hl7 (by norm_num)
      _ = M := by rw [← Real.rpow_mul hMpos.le]; norm_num
  set H : ℕ := ⌊y⌋₊ with hHdef
  have hH1 : 1 ≤ H := Nat.le_floor (by exact_mod_cast hy1)
  have hHy : (H : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hHy2 : y ≤ 2 * H := by
    have := Nat.lt_floor_add_one y
    have : (1 : ℝ) ≤ H := by exact_mod_cast hH1
    linarith
  have hHM : H ≤ M := Nat.floor_le_of_le hyM
  set u : ℕ → ℂ := fun n => ex (f n) with hu
  have hW := norm_sum_Ico_sq_mul_le_correlations hB (by omega : 0 < H) hHM u
  have hcorr : ∀ h ∈ range H, ‖∑ n ∈ Ico M (B - h), u n * conj (u (n + h))‖ ≤
      (if h = 0 then (M : ℝ) else 0) +
        (a * M * v ^ 6 + 15 * Real.sqrt M * v⁻¹ ^ 7 * (h : ℝ) ^ (-(1 / 6) : ℝ)) := by
    intro h hh
    have hhH : h < H := mem_range.mp hh
    have he : ∀ n : ℕ, u n * conj (u (n + h)) = ex (f n - f (n + h)) := by
      intro n; simp only [hu]; rw [ex_mul_conj]; push_cast; ring_nf
    simp only [he]
    have hpos2 : 0 ≤ a * M * v ^ 6 + 15 * Real.sqrt M * v⁻¹ ^ 7 * (h : ℝ) ^ (-(1 / 6) : ℝ) := by
      positivity
    split_ifs with h0
    · subst h0
      refine ((norm_sum_le _ _).trans ?_).trans (le_add_of_nonneg_right hpos2)
      simp only [norm_ex, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      have : B - 0 - M ≤ M := by omega
      exact_mod_cast this
    · rw [zero_add]
      by_cases hhB : h ≤ B
      swap
      · rw [Ico_eq_empty_of_le (by omega), sum_empty, norm_zero]; exact hpos2
      have hh1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr h0
      have hh1r : (1 : ℝ) ≤ h := by exact_mod_cast hh1
      have hhy : (h : ℝ) ≤ y := le_trans (by exact_mod_cast hhH.le) hHy
      have hhl : (h : ℝ) * l ≤ v ^ 36 := by
        rw [← hv42]
        calc (h : ℝ) * v ^ 42 ≤ y * v ^ 42 := by gcongr
          _ = v ^ 36 := by rw [hy]; field_simp
      have hv36 : v ^ 36 ≤ 1 := pow_le_one₀ hvpos.le hv1
      have hhl3 : (M : ℝ) ^ (-3 : ℝ) ≤ h * l := by nlinarith
      have hdiff := norm_sum_diff_le hf hM hlpos hR hsign hup hh1 (B := B - h) (by omega)
        (hhl.trans hv36) hhl3
      refine hdiff.trans ?_
      have hhlpos : (0 : ℝ) < h * l := by positivity
      have h1 : (h * l : ℝ) ^ (1 / 6 : ℝ) ≤ v ^ 6 := by
        calc (h * l : ℝ) ^ (1 / 6 : ℝ) ≤ (v ^ 36) ^ (1 / 6 : ℝ) :=
              Real.rpow_le_rpow hhlpos.le hhl (by norm_num)
          _ = v ^ 6 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hvpos.le]; norm_num
      have h2 : (h * l : ℝ) ^ (-(1 / 6) : ℝ) = v⁻¹ ^ 7 * (h : ℝ) ^ (-(1 / 6) : ℝ) := by
        rw [Real.mul_rpow (by positivity) hlpos.le, ← hv42, ← Real.rpow_natCast,
          ← Real.rpow_mul hvpos.le, mul_comm]
        congr 1
        rw [show ((42 : ℕ) : ℝ) * (-(1 / 6)) = -((7 : ℕ) : ℝ) by norm_num, Real.rpow_neg hvpos.le,
          Real.rpow_natCast, inv_pow]
      rw [h2]
      have : 0 ≤ Real.sqrt (8 + 28 * R) * M := by positivity
      calc Real.sqrt (8 + 28 * R) * M * (h * l) ^ (1 / 6 : ℝ) +
            15 * Real.sqrt M * (v⁻¹ ^ 7 * (h : ℝ) ^ (-(1 / 6) : ℝ))
          ≤ Real.sqrt (8 + 28 * R) * M * v ^ 6 +
            15 * Real.sqrt M * (v⁻¹ ^ 7 * (h : ℝ) ^ (-(1 / 6) : ℝ)) := by gcongr
        _ = _ := by rw [ha]; ring
  have hsum := sum_le_sum hcorr
  rw [sum_add_distrib, sum_ite_eq' (range H) 0 (fun _ => (M : ℝ)), if_pos (by simp; omega),
    sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hsum
  have hh16 : ∑ h ∈ range H, (h : ℝ) ^ (-(1 / 6) : ℝ) ≤
      (H : ℝ) ^ (1 - 1 / 6 : ℝ) / (1 - 1 / 6) := by
    have h0 : ∑ h ∈ range H, (h : ℝ) ^ (-(1 / 6) : ℝ) =
        ∑ h ∈ Ico 1 H, (h : ℝ) ^ (-(1 / 6) : ℝ) := by
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le 1) hH1]
      simp [Real.zero_rpow (by norm_num : (-(1 / 6) : ℝ) ≠ 0)]
    rw [h0]
    exact sum_rpow_neg_le (by norm_num) (by norm_num) H
  set S := ‖∑ n ∈ Ico M B, u n‖ with hS
  have hS' : S ^ 2 * H ≤ 4 * M * (M + H * (a * M * v ^ 6) +
      15 * Real.sqrt M * v⁻¹ ^ 7 * ((H : ℝ) ^ (1 - 1 / 6 : ℝ) / (1 - 1 / 6))) := by
    have h15 : 15 * Real.sqrt M * v⁻¹ ^ 7 * ∑ h ∈ range H, (h : ℝ) ^ (-(1 / 6) : ℝ) ≤
        15 * Real.sqrt M * v⁻¹ ^ 7 * ((H : ℝ) ^ (1 - 1 / 6 : ℝ) / (1 - 1 / 6)) :=
      mul_le_mul_of_nonneg_left hh16 (by positivity)
    refine hW.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hfin := fourth_final hM ha0 hvpos (by exact_mod_cast hH1) hHy2 (norm_nonneg _) hS'
  have hSe : ‖∑ n ∈ Finset.Ico M B, cexp (2 * π * I * (f n : ℂ))‖ = S := rfl
  rw [hSe]
  refine hfin.trans ?_
  have hv3 : v ^ 3 = l ^ (1 / 14 : ℝ) := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hlpos.le]; norm_num
  have hv3' : v⁻¹ ^ 3 = l ^ (-(1 / 14) : ℝ) := by
    rw [inv_pow, hv3, Real.rpow_neg hlpos.le]
  have hM34 : Real.sqrt (M * Real.sqrt M) = (M : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hMpos.le (by norm_num),
      ← Real.rpow_mul hMpos.le]
    norm_num
  rw [hv3, hv3', hM34]
  have h1 : 0 ≤ Real.sqrt (8 + 4 * a) * ((M : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14) : ℝ)) := by
    positivity
  have h2 : 0 ≤ 13 * (M * l ^ (1 / 14 : ℝ)) := by positivity
  have e : (Real.sqrt (8 + 4 * a) + 13) * (M * l ^ (1 / 14 : ℝ) +
      (M : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14) : ℝ)) =
      (Real.sqrt (8 + 4 * a) * M * l ^ (1 / 14 : ℝ) +
        13 * ((M : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14) : ℝ))) +
      (Real.sqrt (8 + 4 * a) * ((M : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14) : ℝ)) +
        13 * (M * l ^ (1 / 14 : ℝ))) := by ring
  rw [e]
  linarith

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
