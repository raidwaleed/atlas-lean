/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Shared notions for the Erdős discrepancy problem

Phase functions (completely multiplicative, of modulus `1` at the positive integers), their partial
sums, logarithmic window sums, the zeta-weighted statistic of their block sums, and distance from
the twists `n ↦ χ(n) n ^ (-i t)` of Dirichlet characters at one scale.
-/

module

public import MathlibExt.NumberTheory.ArithmeticFunction.CompletelyMultiplicative
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset

/- A phase function: completely multiplicative, of modulus one at every positive integer. -/
def IsPhase (g : ArithmeticFunction ℂ) : Prop :=
  g.IsCompletelyMultiplicative ∧ ∀ n, 0 < n → ‖g n‖ = 1

/- A phase function takes the value `1` at `1`. -/
lemma IsPhase.map_one {g : ArithmeticFunction ℂ} (hg : IsPhase g) : g 1 = 1 := by
  have h := hg.1 1 1
  have hn : g 1 ≠ 0 := by
    intro h0
    have h1 := hg.2 1 one_pos
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  rw [mul_one] at h
  exact mul_left_cancel₀ hn (by rw [mul_one]; exact h.symm)

/- A phase function is multiplicative. -/
lemma IsPhase.isMultiplicative {g : ArithmeticFunction ℂ} (hg : IsPhase g) :
    g.IsMultiplicative :=
  ArithmeticFunction.IsCompletelyMultiplicative.isMultiplicative hg.1 hg.map_one

/- A phase function is `1`-bounded. -/
lemma IsPhase.norm_le {g : ArithmeticFunction ℂ} (hg : IsPhase g) (n : ℕ) : ‖g n‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · simp [h]
  · exact (hg.2 n h).le

/- The partial sum `∑_{1 ≤ j ≤ n} g j`. -/
noncomputable def psum (g : ℕ → ℂ) (n : ℕ) : ℂ := ∑ j ∈ Icc 1 n, g j

/- A block sum is a difference of partial sums. -/
lemma psum_add_sub (g : ℕ → ℂ) (n H : ℕ) :
    psum g (n + H) - psum g n = ∑ h ∈ range H, g (n + (h + 1)) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [← add_assoc, psum, sum_Icc_succ_top (by omega), ← psum, sum_range_succ, ← ih, add_assoc]
    ring

/- The logarithmic window sum `∑_{x / ω < n ≤ x} F n / n` (natural-number division `x / ω`). -/
noncomputable def logWindow (ω x : ℕ) (F : ℕ → ℝ) : ℝ := ∑ n ∈ Ioc (x / ω) x, F n / n

/- At scale `x`, `g` is far from every twist `χ(p) p^{-it}` of modulus `q ≤ Q` and height
`|t| ≤ A x`: for each such twist some primes `p ≤ x` carry total cost
`∑ (1 - Re (g p χ̄(p) p^{it})) / p` above `B`. -/
def FarFromTwists (g : ArithmeticFunction ℂ) (Q : ℕ) (B A : ℝ) (x : ℕ) : Prop :=
  ∀ q ∈ Icc 1 Q, ∀ χ : DirichletCharacter ℂ q, ∀ t : ℝ, |t| ≤ A * x →
    ∃ s : Finset Nat.Primes, (∀ p ∈ s, (p : ℕ) ≤ x) ∧
      B < ∑ p ∈ s, (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) *
        ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)).re) / (p : ℝ)

/- At scale `x`, `g` is close to the twist `χ(p) p^{-it}` of some character `χ` of modulus
`q ≤ Q`: every set of primes `p ≤ x` carries total cost `∑ (1 - Re (g p χ̄(p) p^{it})) / p` at most
`B`. -/
def CloseToTwist (g : ArithmeticFunction ℂ) (Q : ℕ) (B : ℝ) (x : ℕ) (t : ℝ) : Prop :=
  ∃ q ∈ Icc 1 Q, ∃ χ : DirichletCharacter ℂ q, ∀ s : Finset Nat.Primes,
    (∀ p ∈ s, (p : ℕ) ≤ x) →
      ∑ p ∈ s, (1 - (g p * starRingEnd ℂ (χ (p : ZMod q)) *
        ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)).re) / (p : ℝ) ≤ B

/- Not far from all twists means close to one of bounded height. -/
lemma not_farFromTwists {g : ArithmeticFunction ℂ} {Q : ℕ} {B A : ℝ} {x : ℕ} :
    ¬ FarFromTwists g Q B A x ↔ ∃ t : ℝ, |t| ≤ A * x ∧ CloseToTwist g Q B x t := by
  simp only [FarFromTwists, CloseToTwist, not_forall, not_exists, not_and, not_lt]
  constructor
  · rintro ⟨q, hq, χ, t, ht, h⟩
    exact ⟨t, ht, q, hq, χ, h⟩
  · rintro ⟨t, ht, q, hq, χ, h⟩
    exact ⟨q, hq, χ, t, ht, h⟩

/- Closeness to a twist passes to smaller scales. -/
lemma CloseToTwist.mono_scale {g : ArithmeticFunction ℂ} {Q : ℕ} {B : ℝ} {x y : ℕ} {t : ℝ}
    (h : CloseToTwist g Q B x t) (hy : y ≤ x) : CloseToTwist g Q B y t := by
  obtain ⟨q, hq, χ, hχ⟩ := h
  exact ⟨q, hq, χ, fun s hs => hχ s fun p hp => (hs p hp).trans hy⟩

/- Stronger parameters give a stronger distance condition. -/
lemma FarFromTwists.mono {g : ArithmeticFunction ℂ} {Q Q' : ℕ} {B B' A A' : ℝ} {x : ℕ}
    (h : FarFromTwists g Q' B' A' x) (hQ : Q ≤ Q') (hB : B ≤ B') (hA : A ≤ A') :
    FarFromTwists g Q B A x := by
  intro q hq χ t ht
  have hq' : q ∈ Icc 1 Q' := by
    rw [mem_Icc] at hq ⊢
    exact ⟨hq.1, hq.2.trans hQ⟩
  have ht' : |t| ≤ A' * x := ht.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg x))
  obtain ⟨s, hs, hlt⟩ := h q hq' χ t ht'
  exact ⟨s, hs, lt_of_le_of_lt hB hlt⟩

/- The harmonic sum over a logarithmic window is at most `log ω + 1`. -/
lemma logWindow_one_le {ω : ℕ} (hω : 1 ≤ ω) (x : ℕ) :
    logWindow ω x (fun _ => 1) ≤ Real.log ω + 1 := by
  unfold logWindow
  beta_reduce
  have hlogω : 0 ≤ Real.log ω := Real.log_nonneg (by exact_mod_cast hω)
  have hax : x / ω ≤ x := Nat.div_le_self x ω
  have hH (m : ℕ) : (∑ n ∈ Ioc 0 m, (1 : ℝ) / n) = (harmonic m : ℝ) := by
    rw [harmonic_eq_sum_Icc, ← Icc_add_one_left_eq_Ioc, zero_add]
    push_cast
    exact sum_congr rfl fun n _ => one_div _
  have hsplit := sum_Ioc_consecutive (fun n : ℕ => (1 : ℝ) / n) (Nat.zero_le (x / ω)) hax
  rw [hH, hH] at hsplit
  rcases Nat.eq_zero_or_pos x with hx | hx
  · subst hx
    simp only [Nat.zero_div, Ioc_self, sum_empty]
    linarith
  have hup := harmonic_le_one_add_log x
  have hlow := log_add_one_le_harmonic (x / ω)
  have hlt : x < ω * (x / ω + 1) := Nat.lt_mul_div_succ x (by omega)
  have hle : Real.log x ≤ Real.log ω + Real.log ((x / ω + 1 : ℕ) : ℝ) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast hlt.le)
  push_cast at hle hlow
  linarith

/- The zeta-weighted, length-averaged block statistic
`(1 / H) ∑_{H < H' ≤ 2 H} ∑_{1 ≤ n ≤ N} |psum g (n + H') - psum g n| ^ 2 / n ^ (1 + 1 / log X)`. -/
noncomputable def zetaStat (H X N : ℕ) (g : ℕ → ℂ) : ℝ :=
  (1 / (H : ℝ)) * ∑ H' ∈ Ioc H (2 * H), ∑ n ∈ Icc 1 N,
    ‖psum g (n + H') - psum g n‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)

/- The zeta weights `n ^ (-(1 + σ))` sum to at most `1 + 1 / σ`. -/
lemma sum_zeta_weight_le {σ : ℝ} (hσ : 0 < σ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ^ (1 + σ) ≤ 1 + 1 / σ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Icc_eq_empty_of_lt one_pos, sum_empty]
    positivity
  let f : ℝ → ℝ := fun u => u ^ (-(1 + σ))
  have hf (n : ℕ) : 1 / (n : ℝ) ^ (1 + σ) = f n := by
    simp only [f, Real.rpow_neg (Nat.cast_nonneg n), one_div]
  have hanti : AntitoneOn f (Set.Icc 1 (1 + ((N - 1 : ℕ) : ℝ))) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hxy (by linarith)
  have hint := hanti.sum_le_integral
  have hval : ∫ x in (1 : ℝ)..1 + ((N - 1 : ℕ) : ℝ), f x ≤ 1 / σ := by
    simp only [f]
    rw [integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.mem_uIcc]; push Not
      constructor <;> intro h <;> linarith [Nat.cast_nonneg (α := ℝ) (N - 1)]⟩)]
    rw [show -(1 + σ) + 1 = -σ by ring, Real.one_rpow]
    have hpos : 0 ≤ (1 + ((N - 1 : ℕ) : ℝ)) ^ (-σ) := by positivity
    rw [div_neg, ← neg_div, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith) hσ.le
  have hsplit : ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ^ (1 + σ) =
      1 + ∑ i ∈ range (N - 1), f (1 + ((i + 1 : ℕ) : ℝ)) := by
    rw [show Icc 1 N = Ico 1 (N + 1) by ext; simp, sum_Ico_eq_sum_range,
      show N + 1 - 1 = (N - 1) + 1 by omega, sum_range_succ']
    simp only [add_zero, Nat.cast_one, Real.one_rpow, div_one]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hf]
    congr 1
    push_cast
    ring
  rw [hsplit]
  linarith

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
