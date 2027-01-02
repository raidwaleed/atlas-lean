/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.TruncatedPoisson
public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.StationaryPhase
import MathlibExt.Analysis.HarmonicAnalysis.OscillatoryIntegral
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Process B

For `R ≥ 1`, `a < b` and a real phase `f` of class `C³` on `ℝ` with `l₂ ≤ f'' ≤ R l₂` and
`|f'''| ≤ l₃` on `[a, b]`, where `l₂, l₃ > 0`, the exponential sum over the integers of `(a, b]`
equals the dual sum over the integers `ν ∈ (f'(a), f'(b)]` of
`e(f(x_ν) - ν x_ν + 1/8) / √(f''(x_ν))`, where `x_ν ∈ [a, b]` and `f'(x_ν) = ν`, up to
`O(l₂^(-1/2) + l₂^(-4/5) l₃^(1/5) + log (2 + (b - a) l₂) + (b - a) l₂^(1/5) l₃^(1/5))`, the
constant depending on `R` (E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*,
Theorem 4.9). It follows from truncated Poisson summation and stationary phase for each `ν`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Complex Finset
open scoped Real

/- For `s > 0` and `K : ℕ`: `∑_{k < K} 1/(s + k) ≤ 1/s + 1 + log (max K 1)`. -/
private lemma sum_inv_add_le {s : ℝ} (hs : 0 < s) (K : ℕ) :
    ∑ k ∈ range K, 1 / (s + k) ≤ 1 / s + 1 + Real.log (max (K : ℝ) 1) := by
  have hlog0 : 0 ≤ Real.log (max (K : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK; simp only [range_zero, sum_empty]; positivity
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  rw [sum_range_succ']
  have h1 : ∑ k ∈ range m, 1 / (s + ((k + 1 : ℕ) : ℝ)) ≤ (harmonic m : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, Rat.cast_inv, Rat.cast_natCast]
    refine sum_le_sum fun k _ => ?_
    rw [one_div]
    apply inv_anti₀ (by positivity)
    push_cast; linarith
  have h2 := harmonic_le_one_add_log m
  have h3 : Real.log m ≤ Real.log (max ((m + 1 : ℕ) : ℝ) 1) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · apply Real.log_le_log (by exact_mod_cast hm)
      exact le_trans (by push_cast; linarith) (le_max_left _ _)
  simp only [Nat.cast_zero, add_zero]
  linarith

/- Reindexing sums over integer intervals. -/
private lemma sum_Ioc_int_left (m n : ℤ) (g : ℤ → ℝ) :
    ∑ ν ∈ Ioc m n, g ν = ∑ k ∈ range (n - m).toNat, g (m + 1 + k) := by
  refine (sum_bij' (fun ν _ => (ν - m - 1).toNat) (fun k _ => m + 1 + k) ?_ ?_ ?_ ?_ ?_)
  · intro ν hν; simp only [mem_Ioc] at hν; simp only [mem_range]; omega
  · intro k hk; simp only [mem_range] at hk; simp only [mem_Ioc]; omega
  · intro ν hν; simp only [mem_Ioc] at hν; omega
  · intro k _; omega
  · intro ν hν; simp only [mem_Ioc] at hν; congr 1; omega

private lemma sum_Ioc_int_right (m n : ℤ) (g : ℤ → ℝ) :
    ∑ ν ∈ Ioc m n, g ν = ∑ k ∈ range (n - m).toNat, g (n - k) := by
  refine (sum_bij' (fun ν _ => (n - ν).toNat) (fun k _ => n - k) ?_ ?_ ?_ ?_ ?_)
  · intro ν hν; simp only [mem_Ioc] at hν; simp only [mem_range]; omega
  · intro k hk; simp only [mem_range] at hk; simp only [mem_Ioc]; omega
  · intro ν hν; simp only [mem_Ioc] at hν; omega
  · intro k _; omega
  · intro ν hν; simp only [mem_Ioc] at hν; congr 1; omega

/- The endpoint terms of stationary phase, summed over the dual frequencies. -/
private lemma sum_dist_left {s θ : ℝ} (hs : 0 < s) {m n : ℤ} (hθ : θ < m + 1) :
    ∑ ν ∈ Ioc m n, 1 / (s + |θ - ν|) ≤ 1 / s + 1 + Real.log (max ((n - m).toNat : ℝ) 1) := by
  rw [sum_Ioc_int_left]
  refine le_trans (sum_le_sum fun k _ => ?_) (sum_inv_add_le hs _)
  apply one_div_le_one_div_of_le (by positivity)
  have : (k : ℝ) ≤ |θ - ((m + 1 + k : ℤ) : ℝ)| := by
    rw [abs_sub_comm, abs_of_nonneg (by push_cast; linarith)]
    push_cast; linarith
  linarith

private lemma sum_dist_right {s θ : ℝ} (hs : 0 < s) {m n : ℤ} (hθ : (n : ℝ) ≤ θ) :
    ∑ ν ∈ Ioc m n, 1 / (s + |θ - ν|) ≤ 1 / s + 1 + Real.log (max ((n - m).toNat : ℝ) 1) := by
  rw [sum_Ioc_int_right]
  refine le_trans (sum_le_sum fun k _ => ?_) (sum_inv_add_le hs _)
  apply one_div_le_one_div_of_le (by positivity)
  have : (k : ℝ) ≤ |θ - ((n - k : ℤ) : ℝ)| := by
    rw [abs_of_nonneg (by push_cast; linarith)]
    push_cast; linarith
  linarith

/- Subtracting a linear phase. -/
private lemma lin_facts {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (ν : ℝ) :
    ContDiff ℝ 3 (fun x => f x - ν * x) ∧
    deriv (fun x => f x - ν * x) = (fun x => deriv f x - ν) ∧
    deriv^[2] (fun x => f x - ν * x) = deriv^[2] f ∧
    deriv^[3] (fun x => f x - ν * x) = deriv^[3] f := by
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hc : ContDiff ℝ 3 (fun x => f x - ν * x) := hf.sub (contDiff_const.mul contDiff_id)
  have h1 : deriv (fun x => f x - ν * x) = (fun x => deriv f x - ν) := by
    funext x
    have h := ((hd0 x).hasDerivAt.sub ((hasDerivAt_id x).const_mul ν))
    have h' : HasDerivAt (fun x => f x - ν * x) (deriv f x - ν) x := h.congr_deriv (by simp)
    exact h'.deriv
  have h2 : deriv^[2] (fun x => f x - ν * x) = deriv^[2] f := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [h1]
    funext x
    exact deriv_sub_const ν
  have h3 : deriv^[3] (fun x => f x - ν * x) = deriv^[3] f := by
    have e : ∀ g : ℝ → ℝ, deriv^[3] g = deriv (deriv^[2] g) := fun g => by
      rw [Function.iterate_succ_apply']
    rw [e, e, h2]
  exact ⟨hc, h1, h2, h3⟩

/- For `a ≤ b` and `f` of class `C³` on `ℝ` with `f'' ≥ l₂ > 0` on `[a, b]`, a second derivative
bound for the integral of `e(f(x) - ν x)` over `[a, b]`, valid for every real `ν`. -/
private lemma J_le {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) {a b l₂ : ℝ} (hab : a ≤ b) (hl₂ : 0 < l₂)
    (hb2 : ∀ x ∈ Set.Icc a b, l₂ ≤ deriv^[2] f x) (ν : ℝ) :
    ‖∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)‖ ≤ 10 * l₂ ^ (-(1 / 2 : ℝ)) := by
  have hd0 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 2 1).differentiable (by norm_num)
  have hc2 : Continuous (deriv (deriv f)) := (hf.iterate_deriv' 1 2).continuous
  have h2π : 0 < 2 * π := by positivity
  have h := MathlibExt.Analysis.OscillatoryIntegral.norm_integral_cexp_le_of_le_second_deriv
    (φ := fun x => 2 * π * (f x - ν * x)) (g := fun x => 2 * π * (deriv f x - ν))
    (g' := fun x => 2 * π * deriv (deriv f) x) (μ := 2 * π * l₂) hab (by positivity)
    (fun x => (((hd0 x).hasDerivAt.sub ((hasDerivAt_id x).const_mul ν)).const_mul (2 *
        π)).congr_deriv
      (by simp))
    (fun x => (((hd1 x).hasDerivAt.sub_const ν).const_mul (2 * π)))
    (continuous_const.mul hc2)
    (fun x hx => mul_le_mul_of_nonneg_left (hb2 x hx) h2π.le)
  have e : (∫ x in a..b, cexp (2 * π * (f x - ν * x) * I)) =
      ∫ x in a..b, cexp (((fun x => 2 * π * (f x - ν * x)) x : ℝ) * I) := by
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only; push_cast; ring_nf
  rw [e]
  refine h.trans ?_
  rw [Real.rpow_neg hl₂.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  gcongr
  nlinarith [Real.two_le_pi]

/- The final arithmetic of process B. -/
private lemma processB_arith {C₁' C₂' R P E L W : ℝ} (hC₁0 : 0 ≤ C₁') (hC₂0 : 0 ≤ C₂')
    (hR : 1 ≤ R) (hP0 : 0 ≤ P) (hE0 : 0 ≤ E) (hL2 : 1 / 2 ≤ L) (hW0 : 0 ≤ W) :
    C₁' * (1 + (Real.log R + L)) + 30 * P + C₂' * (R * W + E + 2 * (P + 1 + (Real.log R + L))) ≤
      (30 + (3 + R) * C₂' + (3 + 2 * Real.log R) * (C₁' + 2 * C₂')) * (P + E + L + W) := by
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  have hL0 : 0 ≤ L := by linarith
  have h1 : 1 + (Real.log R + L) ≤ (3 + 2 * Real.log R) * L := by nlinarith
  have hA : C₁' * (1 + (Real.log R + L)) ≤ C₁' * ((3 + 2 * Real.log R) * L) :=
    mul_le_mul_of_nonneg_left h1 hC₁0
  have hB : C₂' * (2 * (1 + (Real.log R + L))) ≤ C₂' * (2 * ((3 + 2 * Real.log R) * L)) :=
    mul_le_mul_of_nonneg_left (by linarith) hC₂0
  have hRW : C₂' * (R * W) ≤ (3 + R) * C₂' * W := by
    have : C₂' * (R * W) = R * C₂' * W := by ring
    rw [this]; gcongr; linarith
  have e : (30 + (3 + R) * C₂' + (3 + 2 * Real.log R) * (C₁' + 2 * C₂')) * (P + E + L + W) =
      30 * P + 30 * E + 30 * L + 30 * W + (3 + R) * C₂' * P + (3 + R) * C₂' * E +
      (3 + R) * C₂' * L + (3 + R) * C₂' * W + C₁' * ((3 + 2 * Real.log R) * L) +
      C₂' * (2 * ((3 + 2 * Real.log R) * L)) +
      (3 + 2 * Real.log R) * (C₁' + 2 * C₂') * (P + E + W) := by ring
  rw [e]
  have t1 : 0 ≤ 30 * E + 30 * L + 30 * W := by positivity
  have hCP := mul_nonneg hC₂0 hP0
  have hCE := mul_nonneg hC₂0 hE0
  have t2 : C₂' * (2 * P) ≤ (3 + R) * C₂' * P := by
    calc C₂' * (2 * P) = 2 * (C₂' * P) := by ring
      _ ≤ (3 + R) * (C₂' * P) := mul_le_mul_of_nonneg_right (by linarith) hCP
      _ = (3 + R) * C₂' * P := by ring
  have t3 : C₂' * E ≤ (3 + R) * C₂' * E := by
    calc C₂' * E = 1 * (C₂' * E) := by ring
      _ ≤ (3 + R) * (C₂' * E) := mul_le_mul_of_nonneg_right (by linarith) hCE
      _ = (3 + R) * C₂' * E := by ring
  have t4 : 0 ≤ (3 + R) * C₂' * L := by
    have : 0 ≤ 3 + R := by linarith
    positivity
  have t5 : 0 ≤ (3 + 2 * Real.log R) * (C₁' + 2 * C₂') * (P + E + W) := by
    have : 0 ≤ 3 + 2 * Real.log R := by linarith
    have : 0 ≤ C₁' + 2 * C₂' := by linarith
    positivity
  have e2 : C₂' * (R * W + E + 2 * (P + 1 + (Real.log R + L))) =
      C₂' * (R * W) + C₂' * E + C₂' * (2 * P) + C₂' * (2 * (1 + (Real.log R + L))) := by ring
  rw [e2]
  linarith

/- Process B with uniform error terms. -/
public theorem sum_exp_processB : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ,
    ∀ {f : ℝ → ℝ} {a b l₂ l₃ : ℝ}, a < b → 0 < l₂ → 0 < l₃ → ContDiff ℝ 3 f →
    (∀ x ∈ Set.Icc a b, l₂ ≤ deriv^[2] f x ∧ deriv^[2] f x ≤ R * l₂) →
    (∀ x ∈ Set.Icc a b, |deriv^[3] f x| ≤ l₃) →
    ∀ x : ℤ → ℝ, (∀ ν : ℤ, ν ∈ Finset.Ioc ⌊deriv f a⌋ ⌊deriv f b⌋ →
      x ν ∈ Set.Icc a b ∧ deriv f (x ν) = ν) →
    ‖∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) -
      ∑ ν ∈ Finset.Ioc ⌊deriv f a⌋ ⌊deriv f b⌋,
        cexp (2 * π * (f (x ν) - ν * x ν + 1 / 8) * I) / (Real.sqrt (deriv^[2] f (x ν)) : ℂ)‖ ≤
      C * (l₂ ^ (-(1 / 2 : ℝ)) + l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) +
        Real.log (2 + (b - a) * l₂) + (b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ)) := by
  intro R hR
  obtain ⟨C₁, hTP⟩ := sum_exp_eq_sum_integral
  obtain ⟨C₂, hSP⟩ := integral_exp_stationary R hR
  set C₁' : ℝ := max C₁ 0 with hC₁'
  set C₂' : ℝ := max C₂ 0 with hC₂'
  have hC₁0 : 0 ≤ C₁' := le_max_right _ _
  have hC₂0 : 0 ≤ C₂' := le_max_right _ _
  have hlogR : 0 ≤ Real.log R := Real.log_nonneg hR
  refine ⟨30 + (3 + R) * C₂' + (3 + 2 * Real.log R) * (C₁' + 2 * C₂'),
    fun {f a b l₂ l₃} hab hl₂ hl₃ hf hb2 hb3 x hx => ?_⟩
  set α := deriv f a with hα
  set β := deriv f b with hβ
  have hd1 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 2 1).differentiable (by norm_num)
  have hd2c : Continuous (deriv (deriv f)) := (hf.iterate_deriv' 1 2).continuous
  have hmono : MonotoneOn (deriv f) (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hd1.continuous.continuousOn
      hd1.differentiableOn fun y hy => ?_
    have := (hb2 y (interior_subset hy)).1
    exact hl₂.le.trans this
  have hαβ : α ≤ β := hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab.le
  have hβα : β - α ≤ R * l₂ * (b - a) := by
    obtain ⟨ζ, hζ, e⟩ := exists_deriv_eq_slope (deriv f) hab hd1.continuous.continuousOn
      hd1.differentiableOn
    rw [eq_div_iff (by linarith)] at e
    have := (hb2 ζ ⟨hζ.1.le, hζ.2.le⟩).2
    rw [hα, hβ, ← e]
    exact mul_le_mul_of_nonneg_right this (by linarith)
  -- truncated Poisson
  have htp := hTP hab (hf.of_le (by norm_num)) fun x hx => hl₂.le.trans (hb2 x hx).1
  set J : ℤ → ℂ := fun ν => ∫ x in a..b, cexp (2 * π * (f x - ν * x) * I) with hJ
  -- split the frequencies
  have hfl : ⌊α⌋ ≤ ⌊β⌋ := Int.floor_mono hαβ
  have hcf : ⌈α⌉ ≤ ⌊α⌋ + 1 := Int.ceil_le_floor_add_one α
  have hfc : ⌊α⌋ ≤ ⌈α⌉ := Int.floor_le_ceil α
  have hsplit : ∑ ν ∈ Icc (⌈α⌉ - 1) (⌊β⌋ + 1), J ν =
      ∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, J ν + (∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν + J (⌊β⌋ + 1)) := by
    have e : Icc (⌈α⌉ - 1) (⌊β⌋ + 1) = Ioc ⌊α⌋ ⌊β⌋ ∪ (Icc (⌈α⌉ - 1) ⌊α⌋ ∪ {⌊β⌋ + 1}) := by
      ext ν; simp only [mem_Icc, mem_Ioc, mem_union, mem_singleton]; omega
    rw [e, sum_union, sum_union, sum_singleton]
    · rw [disjoint_singleton_right]; simp only [mem_Icc]; omega
    · rw [disjoint_union_right, disjoint_singleton_right]
      constructor
      · rw [disjoint_left]; intro ν h1 h2; simp only [mem_Ioc, mem_Icc] at h1 h2; omega
      · simp only [mem_Ioc]; omega
  set main : ℤ → ℂ := fun ν => cexp (2 * π * (f (x ν) - ν * x ν + 1 / 8) * I) /
    (Real.sqrt (deriv^[2] f (x ν)) : ℂ) with hmain
  -- the remaining frequencies, which have no stationary point in the interior of `[a, b]`
  have hrest : ‖∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν + J (⌊β⌋ + 1)‖ ≤ 30 * l₂ ^ (-(1 / 2 : ℝ)) := by
    have hJ1 : ∀ ν : ℤ, ‖J ν‖ ≤ 10 * l₂ ^ (-(1 / 2 : ℝ)) := fun ν =>
      J_le hf hab.le hl₂ (fun y hy => (hb2 y hy).1) ν
    have hcard : (Icc (⌈α⌉ - 1) ⌊α⌋).card ≤ 2 := by
      rw [Int.card_Icc]; omega
    have h1 : ‖∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν‖ ≤ 20 * l₂ ^ (-(1 / 2 : ℝ)) := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun ν _ => hJ1 ν).trans ?_)
      rw [sum_const, nsmul_eq_mul]
      have : ((Icc (⌈α⌉ - 1) ⌊α⌋).card : ℝ) ≤ 2 := by exact_mod_cast hcard
      have : 0 ≤ 10 * l₂ ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith
    have := hJ1 (⌊β⌋ + 1)
    have := norm_add_le (∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν) (J (⌊β⌋ + 1))
    linarith
  -- stationary phase for each dual frequency
  set E : ℝ := l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) with hE
  have hsp : ∀ ν ∈ Ioc ⌊α⌋ ⌊β⌋, ‖J ν - main ν‖ ≤
      C₂' * (E + 1 / (Real.sqrt l₂ + |α - ν|) + 1 / (Real.sqrt l₂ + |β - ν|)) := by
    intro ν hν
    obtain ⟨hxν, hdxν⟩ := hx ν hν
    obtain ⟨hc, hd1', hd2', hd3'⟩ := lin_facts hf (ν : ℝ)
    have hzero : deriv (fun y => f y - ν * y) (x ν) = 0 := by rw [hd1']; simp [hdxν]
    have h := hSP hxν.1 hxν.2 hl₂ hl₃ hc hzero (by rw [hd2']; exact hb2) (by rw [hd3']; exact hb3)
    rw [hd1', hd2'] at h
    simp only at h
    have hJe : J ν = ∫ y in a..b, cexp (2 * π * (((fun y => f y - ν * y) y : ℝ) : ℂ) * I) := by
      show (∫ y in a..b, cexp (2 * π * (f y - ν * y) * I)) = _
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only; push_cast; ring_nf
    have hme : main ν = cexp (2 * π * ((((fun y => f y - ν * y) (x ν) : ℝ) : ℂ) + 1 / 8) * I) /
        (Real.sqrt (deriv^[2] f (x ν)) : ℂ) := by
      simp only [hmain]; push_cast; ring_nf
    rw [hJe, hme]
    refine h.trans ?_
    have hpos : 0 ≤ E + 1 / (Real.sqrt l₂ + |α - ν|) + 1 / (Real.sqrt l₂ + |β - ν|) := by positivity
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hpos
  -- summing the stationary phase errors
  set K : ℕ := (⌊β⌋ - ⌊α⌋).toNat with hK
  have hKcard : (Ioc ⌊α⌋ ⌊β⌋).card = K := Int.card_Ioc _ _
  have hKle : (K : ℝ) ≤ β - α + 1 := by
    have h1 : ((⌊β⌋ - ⌊α⌋ : ℤ) : ℝ) ≤ β - α + 1 := by
      push_cast; linarith [Int.floor_le β, Int.lt_floor_add_one α]
    have h2 : (K : ℤ) = ⌊β⌋ - ⌊α⌋ := Int.toNat_of_nonneg (by omega)
    have h3 : ((K : ℤ) : ℝ) = (K : ℝ) := by norm_cast
    rw [← h3, h2]; exact h1
  have hsumL := sum_dist_left (Real.sqrt_pos.mpr hl₂) (m := ⌊α⌋) (n := ⌊β⌋) (θ := α)
    (Int.lt_floor_add_one α)
  have hsumR := sum_dist_right (Real.sqrt_pos.mpr hl₂) (m := ⌊α⌋) (n := ⌊β⌋) (θ := β)
    (Int.floor_le β)
  set L : ℝ := Real.log (2 + (b - a) * l₂) with hL
  have hL2 : 1 / 2 ≤ L := by
    have h2 : 1 / 2 ≤ Real.log 2 := by
      convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
      norm_num
    have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
    linarith
  have hlogK : Real.log (max (K : ℝ) 1) ≤ Real.log R + L := by
    have h1 : max (K : ℝ) 1 ≤ R * (2 + (b - a) * l₂) := by
      refine max_le ?_ ?_
      · nlinarith
      · nlinarith
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) h1
  have hlogTP : Real.log (β - α + 2) ≤ Real.log R + L := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  have hsqrt : 1 / Real.sqrt l₂ = l₂ ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg hl₂.le, ← Real.sqrt_eq_rpow, one_div]
  have hKE : (K : ℝ) * E ≤ R * ((b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ)) + E := by
    have hlE : l₂ * E = l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ) := by
      rw [hE, ← mul_assoc]
      congr 1
      rw [← Real.rpow_one_add' hl₂.le (by norm_num)]
      norm_num
    have hE0 : 0 ≤ E := by positivity
    calc (K : ℝ) * E ≤ (β - α + 1) * E := mul_le_mul_of_nonneg_right hKle hE0
      _ ≤ (R * l₂ * (b - a) + 1) * E := by gcongr
      _ = R * ((b - a) * (l₂ * E)) + E := by ring
      _ = _ := by rw [hlE]; ring
  have hSPsum : ‖∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, J ν - ∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, main ν‖ ≤
      C₂' * (R * ((b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ)) + E +
        2 * (l₂ ^ (-(1 / 2 : ℝ)) + 1 + (Real.log R + L))) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum hsp).trans ?_)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, hKcard, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ hC₂0
    have e1 : ((⌊β⌋ - ⌊α⌋).toNat : ℝ) = K := rfl
    rw [e1] at hsumL hsumR
    rw [hsqrt] at hsumL hsumR
    linarith
  -- assemble
  have htp' : ‖∑ n ∈ Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) -
      ∑ ν ∈ Icc (⌈α⌉ - 1) (⌊β⌋ + 1), J ν‖ ≤ C₁' * (1 + (Real.log R + L)) := by
    refine htp.trans ?_
    have : 0 ≤ 1 + Real.log (β - α + 2) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ β - α + 2 by linarith); linarith
    calc C₁ * (1 + Real.log (β - α + 2)) ≤ C₁' * (1 + Real.log (β - α + 2)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) this
      _ ≤ C₁' * (1 + (Real.log R + L)) := by gcongr
  rw [hsplit] at htp'
  have hdecomp : ∑ n ∈ Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) - ∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, main ν =
      (∑ n ∈ Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) -
        (∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, J ν + (∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν + J (⌊β⌋ + 1)))) +
      (∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν + J (⌊β⌋ + 1)) +
      (∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, J ν - ∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, main ν) := by ring
  have hmain_eq : ∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, main ν = ∑ ν ∈ Ioc ⌊deriv f a⌋ ⌊deriv f b⌋,
      cexp (2 * π * (f (x ν) - ν * x ν + 1 / 8) * I) / (Real.sqrt (deriv^[2] f (x ν)) : ℂ) := rfl
  rw [← hmain_eq, hdecomp]
  have n1 := norm_add_le ((∑ n ∈ Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) -
        (∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, J ν + (∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν + J (⌊β⌋ + 1)))) +
      (∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν + J (⌊β⌋ + 1)))
      (∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, J ν - ∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, main ν)
  have n2 := norm_add_le (∑ n ∈ Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) -
        (∑ ν ∈ Ioc ⌊α⌋ ⌊β⌋, J ν + (∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν + J (⌊β⌋ + 1))))
      (∑ ν ∈ Icc (⌈α⌉ - 1) ⌊α⌋, J ν + J (⌊β⌋ + 1))
  -- final arithmetic
  have hW0 : 0 ≤ (b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ) := by
    have : 0 ≤ b - a := by linarith
    positivity
  have hfin := processB_arith hC₁0 hC₂0 hR (by positivity : 0 ≤ l₂ ^ (-(1 / 2 : ℝ)))
    (by positivity : 0 ≤ E) hL2 hW0
  linarith

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
