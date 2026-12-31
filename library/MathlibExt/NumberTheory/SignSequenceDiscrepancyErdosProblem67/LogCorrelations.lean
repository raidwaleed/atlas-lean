/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Logarithmic two-point correlations of phase functions far from twists

`log_correlations_small`: for `ε > 0` and finitely many pairs of distinct shifts there are `Q`, `B`,
`A` and `ω₀` such that, for every `ω ≥ ω₀` and all `x` large depending on `ω`, every phase function
`g` with `FarFromTwists g Q B A x` satisfies `|∑_{x / ω < n ≤ x} g(n + b₁) ḡ(n + b₂) / n| ≤ ε log ω`
for each of the pairs `(b₁, b₂)`. This is a case of Theorem 1.3 of Tao, The logarithmically averaged
Chowla and Elliott conjectures for two-point correlations, but with `x` large depending on `ω`.

Let `k = |b₁ - b₂|`. Multiplying `n` by a prime `p` turns the correlation at distance `k` into the
one at distance `k p` along the multiples of `p`, with weight `p`, up to an error at the ends of the
window (`dilation_window`). For some `p` below a bound that depends only on `ε` and `k`, the weight
makes little difference (`log_drift_small`) and the correlation at distance `k p` is small
(`prime_shifts_small`).

Helpers of `AIMAnalyticNumberTheoryProblem41Question1.lean` are private there, so this module
imports that file with `import all`.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.PrimeShifts
public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.EntropyDecrement
import all MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset
open MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1Wanted

-- Along the multiples of `p`, a phase function repeats its correlation at distance `k`.
private lemma pair_mul {g : ArithmeticFunction ℂ} (hg : IsPhase g) {p : ℕ} (hp : 0 < p)
    (k m : ℕ) : pair g (k * p) (p * m) = pair g k m := by
  have h1 : (g p) * starRingEnd ℂ (g p) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hg.2 p hp]
    simp
  have h2 : p * m + k * p = p * (m + k) := by ring
  rw [pair, pair, h2, hg.1 p m, hg.1 p (m + k), map_mul, mul_mul_mul_comm, h1, one_mul]

-- The multiples of `p` in a window are the `p m`, `m` in the window divided by `p`.
private lemma sum_window_dvd (f : ℕ → ℂ) {p : ℕ} (hp : 0 < p) (a x : ℕ) :
    (∑ n ∈ Ioc a x, if p ∣ n then f n else 0) = ∑ m ∈ Ioc (a / p) (x / p), f (p * m) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun m _ => p * m) (fun m hm => ?_)
    (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h) (fun n hn => ?_) fun _ _ => rfl
  · obtain ⟨h1, h2⟩ := mem_Ioc.mp hm
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right _ _⟩
    · rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul hp).mp h1
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp h2
  · obtain ⟨h1, ⟨m, rfl⟩⟩ := mem_filter.mp hn
    obtain ⟨h2, h3⟩ := mem_Ioc.mp h1
    rw [mul_comm] at h2 h3
    exact ⟨m, mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr h2, (Nat.le_div_iff_mul_le hp).mpr h3⟩,
      rfl⟩

-- Dividing the window by `p` changes a logarithmic sum of bounded terms by `2 (log p + 1)`.
private lemma window_div {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) {p : ℕ} (hp : 0 < p) {a x : ℕ}
    (h : a ≤ x) : ‖(∑ n ∈ Ioc a x, f n / (n : ℂ)) - ∑ n ∈ Ioc (a / p) (x / p), f n / (n : ℂ)‖ ≤
      2 * (Real.log p + 1) := by
  have hend (y : ℕ) : ‖∑ n ∈ Ioc (y / p) y, f n / (n : ℂ)‖ ≤ Real.log p + 1 := by
    have h1 : ∑ n ∈ Ioc (y / p) y, 1 / (n : ℝ) ≤ Real.log p + 1 := by
      simpa only [logWindow] using logWindow_one_le hp y
    refine (norm_sum_le_of_le _ fun n _ => ?_).trans h1
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hf n) (Nat.cast_nonneg n)
  let Φ (y : ℕ) := ∑ n ∈ Ioc 0 y, f n / (n : ℂ)
  have hΦ {u v : ℕ} (huv : u ≤ v) : (∑ n ∈ Ioc u v, f n / (n : ℂ)) = Φ v - Φ u := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact sum_Ioc_consecutive _ (Nat.zero_le u) huv
  have h1 := hend x
  have h2 := hend a
  rw [hΦ (Nat.div_le_self _ _)] at h1 h2
  rw [hΦ h, hΦ (Nat.div_le_div_right h),
    show Φ x - Φ a - (Φ (x / p) - Φ (a / p)) = (Φ x - Φ (x / p)) - (Φ a - Φ (a / p)) by ring]
  exact (norm_sub_le _ _).trans (by linarith)

-- Dilation by `p`: the correlation at distance `k` is the one at distance `k p` with weight
-- `p 1_{p ∣ n}`, up to the ends of the window.
private lemma dilation_window {g : ArithmeticFunction ℂ} (hg : IsPhase g) {p : ℕ} (hp : 0 < p)
    (k : ℕ) {a x : ℕ} (h : a ≤ x) : ‖(∑ n ∈ Ioc a x, pair g k n / (n : ℂ)) -
      ∑ n ∈ Ioc a x, (if p ∣ n then (p : ℂ) * pair g (k * p) n else 0) / (n : ℂ)‖ ≤
        2 * (Real.log p + 1) := by
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have he : (∑ n ∈ Ioc a x, (if p ∣ n then (p : ℂ) * pair g (k * p) n else 0) / (n : ℂ)) =
      ∑ m ∈ Ioc (a / p) (x / p), pair g k m / (m : ℂ) := by
    simp only [ite_div, zero_div]
    rw [sum_window_dvd (fun n => (p : ℂ) * pair g (k * p) n / (n : ℂ)) hp]
    refine sum_congr rfl fun m _ => ?_
    rw [pair_mul hg hp, Nat.cast_mul, mul_div_mul_left _ _ hp']
  rw [he]
  exact window_div (pair_bound hg.norm_le k) hp h

-- The correlation at a positive distance.
private lemma log_correlation_distance {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : 0 < k) (M : ℝ) :
    ∃ (Q : ℕ) (B A : ℝ) (ω₀ : ℕ), 0 < ω₀ ∧ ∀ ω ≥ ω₀, ∃ X₀ : ℕ, ∀ x ≥ X₀,
      ∀ g : ArithmeticFunction ℂ, IsPhase g → FarFromTwists g Q B A x →
        ‖∑ n ∈ Ioc (x / ω) x, pair g k n / (n : ℂ)‖ + M ≤ ε * Real.log ω := by
  let δ := ε / 4
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C, hC⟩ := log_drift_small hδ
  obtain ⟨Q, B, A, P, hP⟩ := prime_shifts_small hδ C hk
  let N := 2 * (Real.log P + 1) + 4 * δ + |M|
  let ω₀ := ⌈Real.exp (N / (ε / 2))⌉₊
  have hω₀ : 0 < ω₀ := Nat.ceil_pos.mpr (Real.exp_pos _)
  refine ⟨Q, B, A, ω₀, hω₀, fun ω hω => ?_⟩
  have hωpos : 0 < ω := hω₀.trans_le hω
  have hlog : N ≤ ε / 2 * Real.log ω := by
    have h1 : Real.exp (N / (ε / 2)) ≤ ω :=
      (Nat.le_ceil _).trans (by exact_mod_cast hω)
    have h2 := (Real.le_log_iff_exp_le (by exact_mod_cast hωpos)).mpr h1
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  obtain ⟨X₁, hX₁⟩ := hC k P ω hωpos
  obtain ⟨X₂, hX₂⟩ := hP ω hωpos
  refine ⟨max X₁ X₂, fun x hx g hg hfar => ?_⟩
  obtain ⟨s, hmass, hs⟩ := hX₂ x (le_of_max_le_right hx) g hg.isMultiplicative hg.norm_le hfar
  obtain ⟨p, hp, hdrift⟩ := hX₁ x (le_of_max_le_left hx) g hg.norm_le s (fun p hp => (hs p hp).1)
    hmass
  obtain ⟨⟨hpP, -⟩, hshift⟩ := hs p hp
  have hp0 := p.property.pos
  have hdil := dilation_window hg hp0 k (Nat.div_le_self x ω)
  have hlogp : Real.log ((p : ℕ) : ℝ) ≤ Real.log P :=
    Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hpP)
  have he : (∑ n ∈ Ioc (x / ω) x, (if (p : ℕ) ∣ n then ((p : ℕ) : ℂ) * pair g (k * p) n else 0) /
      (n : ℂ)) = (∑ n ∈ Ioc (x / ω) x,
        ((if (p : ℕ) ∣ n then ((p : ℕ) : ℂ) else 0) - 1) * pair g (k * p) n / (n : ℂ)) +
        ∑ n ∈ Ioc (x / ω) x, pair g (k * p) n / (n : ℂ) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    split <;> ring
  have h1 := norm_le_norm_sub_add (∑ n ∈ Ioc (x / ω) x, pair g k n / (n : ℂ))
    (∑ n ∈ Ioc (x / ω) x, (if (p : ℕ) ∣ n then ((p : ℕ) : ℂ) * pair g (k * p) n else 0) / (n : ℂ))
  have h2 : ‖∑ n ∈ Ioc (x / ω) x, (if (p : ℕ) ∣ n then ((p : ℕ) : ℂ) * pair g (k * p) n else 0) /
      (n : ℂ)‖ ≤ δ * (Real.log ω + 1) + δ * (Real.log ω + 3) := by
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hdrift hshift)
  have h3 : ε = 4 * δ := by unfold δ; ring
  have h4 := le_abs_self M
  have h5 : 2 * (Real.log P + 1) + 4 * δ + |M| ≤ ε / 2 * Real.log ω := hlog
  rw [h3] at h5 ⊢
  linarith

-- One pair of distinct shifts.
private theorem log_correlation_small {ε : ℝ} (hε : 0 < ε) {b₁ b₂ : ℕ} (hb : b₁ ≠ b₂) :
    ∃ (Q : ℕ) (B A : ℝ) (ω₀ : ℕ), ∀ ω ≥ ω₀, ∃ X₀ : ℕ, ∀ x ≥ X₀,
      ∀ g : ArithmeticFunction ℂ, IsPhase g → FarFromTwists g Q B A x →
        ‖∑ n ∈ Ioc (x / ω) x, g (n + b₁) * starRingEnd ℂ (g (n + b₂)) / (n : ℂ)‖ ≤
          ε * Real.log ω := by
  -- by conjugation the first shift may be taken to be the smaller one
  wlog hlt : b₁ < b₂ generalizing b₁ b₂ with H
  · obtain ⟨Q, B, A, ω₀, h⟩ := H hb.symm (lt_of_le_of_ne (not_lt.mp hlt) hb.symm)
    refine ⟨Q, B, A, ω₀, fun ω hω => ?_⟩
    obtain ⟨X₀, hX₀⟩ := h ω hω
    refine ⟨X₀, fun x hx g hg hfar => ?_⟩
    rw [← Complex.norm_conj, map_sum]
    refine le_trans (le_of_eq ?_) (hX₀ x hx g hg hfar)
    congr 1
    refine sum_congr rfl fun n _ => ?_
    rw [map_div₀, map_mul, starRingEnd_self_apply, Complex.conj_natCast, mul_comm]
  obtain ⟨Q, B, A, ω₀, -, h⟩ := log_correlation_distance hε (Nat.sub_pos_of_lt hlt) (b₁ * 2)
  refine ⟨Q, B, A, ω₀, fun ω hω => ?_⟩
  obtain ⟨X₀, hX₀⟩ := h ω hω
  refine ⟨X₀, fun x hx g hg hfar => ?_⟩
  have h1 := hX₀ x hx g hg hfar
  have h2 := window_shift (pair_bound hg.norm_le (b₂ - b₁)) (Nat.div_le_self x ω) b₁
  have h3 : (b₁ : ℝ) * (2 * 1 / (((x / ω : ℕ) : ℝ) + 1)) ≤ b₁ * 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [mul_one]
    exact div_le_self (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) (x / ω)])
  have he (n : ℕ) : g (n + b₁) * starRingEnd ℂ (g (n + b₂)) = pair g (b₂ - b₁) (n + b₁) := by
    rw [pair, show n + b₁ + (b₂ - b₁) = n + b₂ by omega]
  simp only [he]
  have h4 := norm_le_norm_sub_add (∑ n ∈ Ioc (x / ω) x, pair g (b₂ - b₁) (n + b₁) / (n : ℂ))
    (∑ n ∈ Ioc (x / ω) x, pair g (b₂ - b₁) n / (n : ℂ))
  linarith

/- Away from twists, the logarithmic two-point correlations at finitely many pairs of distinct
shifts are small, with bounds that do not depend on the function. -/
theorem log_correlations_small {ε : ℝ} (hε : 0 < ε) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, p.1 ≠ p.2) :
    ∃ (Q : ℕ) (B A : ℝ) (ω₀ : ℕ), ∀ ω ≥ ω₀, ∃ X₀ : ℕ, ∀ x ≥ X₀,
      ∀ g : ArithmeticFunction ℂ, IsPhase g → FarFromTwists g Q B A x → ∀ p ∈ S,
        ‖∑ n ∈ Ioc (x / ω) x, g (n + p.1) * starRingEnd ℂ (g (n + p.2)) / (n : ℂ)‖ ≤
          ε * Real.log ω := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, 0, fun ω _ => ⟨0, fun x _ g _ _ p hp => absurd hp (notMem_empty p)⟩⟩
  | @insert p S hpS ih =>
    obtain ⟨Q₁, B₁, A₁, ω₁, h₁⟩ := ih fun q hq => hS q (mem_insert_of_mem hq)
    obtain ⟨Q₂, B₂, A₂, ω₂, h₂⟩ := log_correlation_small hε (hS p (mem_insert_self p S))
    refine ⟨max Q₁ Q₂, max B₁ B₂, max A₁ A₂, max ω₁ ω₂, fun ω hω => ?_⟩
    obtain ⟨X₁, hX₁⟩ := h₁ ω (le_of_max_le_left hω)
    obtain ⟨X₂, hX₂⟩ := h₂ ω (le_of_max_le_right hω)
    refine ⟨max X₁ X₂, fun x hx g hg hfar q hq => ?_⟩
    rcases mem_insert.mp hq with rfl | hq
    · exact hX₂ x (le_of_max_le_right hx) g hg
        (hfar.mono (le_max_right _ _) (le_max_right _ _) (le_max_right _ _))
    · exact hX₁ x (le_of_max_le_left hx) g hg
        (hfar.mono (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)) q hq

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
