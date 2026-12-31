/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`src/latest/ErdosProblems/Erdos1125.lean` (plby/lean-proofs, commit 8822f7ddef):
Copyright (c) 2026 Harmonic. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Stefano Rocca, Aristotle (Harmonic)
Adapted portions: the definitions and the statements of `lemma1`, `lemma2`, `monotoneOn_I` and
`erdos_1125`, with their docstrings, and the outline of the proof. The Lean proofs are rewritten.

The source file is itself a modified copy of the Lean file linked below. Changes to the adapted
portions: the `module` header, `public import`s, `@[expose] public section` and the namespace
`MathlibExt.Analysis.ErdosProblem1125`; the version comment line and the trailing `#print axioms`
lines are dropped. For the Lean 4.36 / Mathlib version of this library: the import
`Mathlib.Tactic.LinearCombinationPrime` became `Mathlib.Tactic.LinearCombination`; `HSetPow` is
declared with result type `ℝ → Prop` (its set form is the new `HSetPowSet`, used where the source
wrote `x ∈ HSetPow N H`). The docstrings of `HasControlledIntegerApproximants` and `lemma2` and the
module overview ("Kemperman inequality") are rewritten. Hypotheses that the results hold without
are removed: `lemma1` drops `0 < n` and `0 < K`, `lemma2` drops `2 ≤ N`, `monotoneOn_I` drops
`Irrational α`. The source's statements are the special cases with the original hypotheses. The
number with controlled approximants is the golden ratio, replacing the `√2` of this file's
previous version.
-/

/-
This is a Lean formalization of a solution to Erdős Problem 1125.
https://www.erdosproblems.com/forum/thread/1125

Informal authors:
- Miklós Laczkovich

Formal authors of the source file:
- Aristotle
- Stefano Rocca

URLs:
- https://www.erdosproblems.com/forum/thread/1125#post-5332
- https://gist.githubusercontent.com/ster-oc/18384e6202ffe054cbc76ff2d0b1afde/raw/4d89f4dce1b6ae4aedde501bfbcbc4f9f81a8549/Erdos1125.lean
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Cases
public import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Real.GoldenRatio

@[expose] public section

namespace MathlibExt.Analysis.ErdosProblem1125

/-!
# Erdős Problem 1125

We prove that any function `f : ℝ → ℝ` satisfying the Kemperman inequality
`2 f(x) ≤ f(x+h) + f(x+2h)` for all `x` and all `h > 0` is monotone non-decreasing.
The proof uses dyadic induction, a covering lemma on `I(α)`, interpolation estimates,
and Fibonacci approximants for the golden ratio.
-/

open Filter Topology Set Real

/-! ## Definitions -/

/-- The set `I(α) = {nα + k : n, k ∈ ℤ}`. -/
def I (α : ℝ) : Set ℝ := {x : ℝ | ∃ n : ℤ, ∃ k : ℤ, x = ↑n * α + ↑k}

/-- `α` has controlled integer approximants: there are `A > 0`, `C > 1`, integers `pⱼ` and positive
natural denominators `qⱼ → ∞` with `qⱼ₊₁ ≤ C * qⱼ`, whose errors `eⱼ = qⱼ * α - pⱼ` alternate
strictly in sign (`eⱼ * eⱼ₊₁ < 0`) and satisfy `0 < |eⱼ| ≤ A / qⱼ`. -/
def HasControlledIntegerApproximants (α : ℝ) : Prop :=
  ∃ (A C : ℝ) (p : ℕ → ℤ) (q : ℕ → ℕ),
    A > 0 ∧ C > 1 ∧
    (∀ j, 0 < q j) ∧
    Tendsto (fun j ↦ (q j : ℝ)) atTop atTop ∧
    (∀ j, (q (j + 1) : ℝ) ≤ C * ↑(q j)) ∧
    (∀ j, 0 < |↑(q j) * α - ↑(p j)| ∧ |↑(q j) * α - ↑(p j)| ≤ A / ↑(q j)) ∧
    (∀ j, (↑(q j) * α - ↑(p j)) * (↑(q (j + 1)) * α - ↑(p (j + 1))) < 0)

/-- `IsF`: the class of functions on `{0,...,n}` satisfying `2f(i) ≤ f(i+h) + f(i+2h)`. -/
def IsF (n : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i h : ℕ, 0 < h → i + 2 * h ≤ n → 2 * f i ≤ f (i + h) + f (i + 2 * h)

/-- `H^(N)`: smallest set containing `H` and closed under `N`-step backward extension. -/
inductive HSetPow (N : ℕ) (H : Set ℝ) : ℝ → Prop where
  | base {x : ℝ} (hx : x ∈ H) : HSetPow N H x
  | step {x : ℝ} (h : ℝ) (hh : h > 0)
      (hmem : ∀ i : ℕ, 1 ≤ i → i ≤ N → HSetPow N H (x + ↑i * h)) : HSetPow N H x

/-- `H^(N)` as a set. -/
abbrev HSetPowSet (N : ℕ) (H : Set ℝ) : Set ℝ := {x | HSetPow N H x}

/-! ## Section 1: Auxiliary facts for Lemma 1 -/

/-- Dyadic estimates, which Lemma 1 uses for the reflected function `g(j) = f(n - j)`. Suppose that
`2g(j + 2h) ≤ g(j + h) + g(j)` whenever `h > 0` and `j + 2h ≤ n`, and that `|g(j)| ≤ K` for all
`j ≤ n`. Then, for every `k` and every `j ≤ n`, the difference `g(j) - g(0)` is at most `2K/2^k` if
`j = 2^k`, at most `6K/2^k` if `j = 2^k + 1`, and at most `5K/2^k` if `j ≥ 2^k + 2`. -/
private lemma dyadic_bounds {n : ℕ} {g : ℕ → ℝ} {K : ℝ}
    (hg : ∀ j h, 0 < h → j + 2 * h ≤ n → 2 * g (j + 2 * h) ≤ g (j + h) + g j)
    (hK : ∀ j ≤ n, |g j| ≤ K) (k : ℕ) :
    (2 ^ k ≤ n → g (2 ^ k) ≤ g 0 + 2 * (K / 2 ^ k)) ∧
    (2 ^ k + 1 ≤ n → g (2 ^ k + 1) ≤ g 0 + 6 * (K / 2 ^ k)) ∧
    ∀ j ≤ n, 2 ^ k + 2 ≤ j → g j ≤ g 0 + 5 * (K / 2 ^ k) := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 n.zero_le)
  have hd (j : ℕ) (hj : j ≤ n) : g j ≤ g 0 + 2 * K := by
    linarith [abs_le.1 (hK 0 n.zero_le), abs_le.1 (hK j hj)]
  have hs (j : ℕ) (hj : j + 2 ≤ n) : 2 * g (j + 2) ≤ g (j + 1) + g j := hg j 1 one_pos hj
  induction k with
  | zero =>
    simp only [pow_zero, div_one]
    exact ⟨hd 1, fun h ↦ (hd _ h).trans (by linarith), fun j h _ ↦ (hd j h).trans (by linarith)⟩
  | succ k ih =>
    obtain ⟨h2, -, h5⟩ := ih
    have hT : K / 2 ^ k = 2 * (K / 2 ^ (k + 1)) := by rw [pow_succ]; field_simp
    have hT0 : 0 ≤ K / 2 ^ (k + 1) := by positivity
    have hm : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    have hp : 0 < 2 ^ k := by positivity
    rw [hT] at h2 h5
    -- `2 ^ (k + 1)` is twice `2 ^ k`
    have a0 (h : 2 ^ (k + 1) ≤ n) : g (2 ^ (k + 1)) ≤ g 0 + 2 * (K / 2 ^ (k + 1)) := by
      have h1 := hg 0 (2 ^ k) hp (by omega)
      rw [zero_add, zero_add, ← hm] at h1
      linarith [h2 (by omega)]
    -- `2 ^ (k + 1) - 1` is in the range of the third estimate for `k`, unless `2 ^ k ≤ 2`
    have a1 (h : 2 ^ (k + 1) + 1 ≤ n) : g (2 ^ (k + 1) + 1) ≤ g 0 + 6 * (K / 2 ^ (k + 1)) := by
      obtain ⟨r, hr⟩ : ∃ r, 2 ^ (k + 1) = r + 1 := ⟨2 ^ (k + 1) - 1, by omega⟩
      have h1 := hs r (by omega)
      have h3 : g r ≤ g 0 + 10 * (K / 2 ^ (k + 1)) := by
        rcases le_or_gt 3 (2 ^ k) with hk | hk
        · linarith [h5 r (by omega) (by omega)]
        · have h4 : (2 : ℝ) ^ (k + 1) ≤ 4 := by exact_mod_cast (by omega : 2 ^ (k + 1) ≤ 4)
          have : K / 4 ≤ K / 2 ^ (k + 1) := by gcongr
          linarith [hd r (by omega)]
      have := a0 (by omega)
      rw [hr] at this ⊢
      linarith
    -- from there on, twice each value is at most the sum of the two before it
    refine ⟨a0, a1, fun j hj hmj ↦ ?_⟩
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
    have h1 := hs r hj
    obtain rfl | rfl | h : r = 2 ^ (k + 1) ∨ r = 2 ^ (k + 1) + 1 ∨ 2 ^ (k + 1) + 2 ≤ r := by omega
    · linarith [a0 (by omega), a1 (by omega)]
    · linarith [a0 (by omega), a1 (by omega),
        show 2 * g (2 ^ (k + 1) + 1 + 1) ≤ _ from hs _ (by omega)]
    · linarith [ih r (by omega) (by omega) h, ih (r + 1) (by omega) (by omega) (by omega)]

/-- Lemma 1: `f(0) ≤ f(n) + 10K/n` for `IsF n` functions bounded by `K`. No positivity of `n` or
`K` is assumed: for `n = 0` the bound reads `f(0) ≤ f(0)` (as `10K/0 = 0`), and the bound forces
`K ≥ 0`. Lemma 1 of the source, for `n ≥ 1` and `K > 0`, is the special case. -/
lemma lemma1 {n : ℕ} {f : ℕ → ℝ} {K : ℝ} (hf : IsF n f)
    (hbound : ∀ i, i ≤ n → |f i| ≤ K) :
    f 0 ≤ f n + 10 * K / ↑n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hK : 0 ≤ K := (abs_nonneg _).trans (hbound 0 hn.le)
  have hle := Nat.pow_log_le_self 2 hn.ne'
  have hlt := Nat.lt_pow_succ_log_self one_lt_two n
  obtain ⟨h2, h6, h5⟩ := dyadic_bounds (n := n) (g := fun j ↦ f (n - j)) (fun j h hh hj ↦ by
    convert hf (n - (j + 2 * h)) h hh (by omega) using 3 <;> omega)
    (fun j _ ↦ hbound _ (n.sub_le j)) (Nat.log 2 n)
  generalize Nat.log 2 n = k at *
  have key (c : ℕ) (hc : c * n ≤ 10 * 2 ^ k) (h : f (n - n) ≤ f (n - 0) + c * (K / 2 ^ k)) :
      f 0 ≤ f n + 10 * K / n := by
    rw [Nat.sub_self] at h
    refine h.trans (add_le_add_right ?_ _)
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have : (c : ℝ) * n ≤ 10 * 2 ^ k := by exact_mod_cast hc
    nlinarith
  obtain h | h | h : n = 2 ^ k ∨ n = 2 ^ k + 1 ∨ 2 ^ k + 2 ≤ n := by omega
  · exact key 2 (by omega) (by simpa [← h] using h2 hle)
  · exact key 6 (by omega) (by simpa [← h] using h6 h.ge)
  · exact key 5 (by omega) (by simpa using h5 n le_rfl h)

/-! ## Section 2: Covering lemma on `I(α)` -/

/-- Choice of an approximant. Let `p j` be integers and `q j` natural numbers such that `q j → ∞`,
`q (j + 1) ≤ C * q j` for a constant `C > 1`, and the errors `q j * α - p j` alternate strictly in
sign. Then for all real `e ≠ 0` and `T > C * q 0` there is a `j` with `q j < T ≤ C ^ 2 * q j` whose
error has the sign opposite to `e`. -/
private lemma exists_opposite_sign_index {α C e T : ℝ} {p : ℕ → ℤ} {q : ℕ → ℕ} (hC : 1 < C)
    (hq_tendsto : Tendsto (fun j ↦ (q j : ℝ)) atTop atTop)
    (hq_growth : ∀ j, (q (j + 1) : ℝ) ≤ C * q j)
    (h_alt : ∀ j, (q j * α - p j) * (q (j + 1) * α - p (j + 1)) < 0)
    (he : e ≠ 0) (hT : C * q 0 < T) :
    ∃ j, q j < T ∧ T ≤ C ^ 2 * q j ∧ (q j * α - p j) * e < 0 := by
  have h0 (j : ℕ) : (0 : ℝ) ≤ q j := Nat.cast_nonneg _
  -- two consecutive denominators below `T`, followed by one that is at least `T`
  obtain ⟨J, hJ, hJ'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun j ↦ T ≤ q j ∨ T ≤ q (j + 1))
    (not_or.2 ⟨by nlinarith [h0 0], ((hq_growth 0).trans_lt hT).not_ge⟩)
    ((hq_tendsto.eventually_ge_atTop T).exists.imp fun _ ↦ Or.inl)
  rw [not_or, not_le, not_le] at hJ
  have h1 := hq_growth J
  have h2 := (hJ'.resolve_left hJ.2.not_ge).trans (hq_growth (J + 1))
  have hs : (q J * α - p J) * e < 0 ∨ (q (J + 1) * α - p (J + 1)) * e < 0 := by
    by_contra! h
    linarith [mul_nonneg h.1 h.2, mul_neg_of_neg_of_pos (h_alt J) (mul_self_pos.2 he)]
  rcases hs with hs | hs
  · exact ⟨J, hJ.1, by nlinarith, hs⟩
  · exact ⟨J + 1, hJ.2, by nlinarith [h0 (J + 1)], hs⟩

/-- If `H` contains every point of `y + ℤ` in `[B - N, B]`, then `H^(N)` contains every point of
`y + ℤ` in `(-∞, B]`. -/
private lemma line_induction {N : ℕ} {H : Set ℝ} {y B : ℝ}
    (hH : ∀ t : ℤ, B - N ≤ y + t → y + t ≤ B → y + t ∈ H) (t : ℤ) (ht : y + t ≤ B) :
    HSetPow N H (y + t) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (B - (y + t))
  induction m generalizing t with
  | zero => exact .base (hH t (by push_cast at hm; linarith [N.cast_nonneg (α := ℝ)]) ht)
  | succ m ih =>
    rcases le_or_gt (B - N) (y + t) with h | h
    · exact .base (hH t h ht)
    · refine .step 1 one_pos fun i hi hiN ↦ ?_
      have h1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
      have h2 : (i : ℝ) ≤ N := by exact_mod_cast hiN
      have := ih (t + i) (by push_cast; linarith) (by push_cast at hm ⊢; linarith)
      push_cast at this
      rwa [mul_one, add_assoc]

/-- Covering lemma. If `α` has controlled integer approximants, then for every natural `N` and
every real `b` there is a finite set `H ⊆ I(α)` such that `I(α) ∩ (-∞, b] ⊆ H^(N)`, where `H^(N)`
(`HSetPowSet N H`) is the smallest set containing `H` and closed under `N`-step backward
extension. The source's setting `N ≥ 2` is a special case; for `N = 0` every real lies in
`H^(0)`, so `H = ∅` works. -/
lemma lemma2 (α : ℝ) (hα : HasControlledIntegerApproximants α)
    (N : ℕ) (b : ℝ) :
    ∃ H : Set ℝ, H.Finite ∧ H ⊆ I α ∧ I α ∩ Iic b ⊆ HSetPowSet N H := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨∅, finite_empty, empty_subset _, fun x _ ↦
      HSetPow.step (N := 0) 1 one_pos fun i h1 h2 ↦ by omega⟩
  obtain ⟨A, C, p, q, hA, hC, hq_pos, hq_tendsto, hq_growth, h_approx, h_alt⟩ := hα
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨D, hD, hD1, hD2⟩ : ∃ D, 0 < D ∧ A * C ^ 4 ≤ D ∧ C * q 0 ≤ D :=
    ⟨A * C ^ 4 + C * q 0, by positivity, le_add_of_nonneg_right (by positivity),
      le_add_of_nonneg_left (by positivity)⟩
  -- the seeds: the points `n * α + k` in `[B - N, B]` with `|n| ≤ D * N`
  set B := b + D * N ^ 2
  refine ⟨⋃ n ∈ Icc (-⌊D * N⌋) ⌊D * N⌋, (fun k : ℤ ↦ (n : ℝ) * α + k) ''
      Icc ⌈B - N - n * α⌉ ⌊B - n * α⌋,
    (finite_Icc _ _).biUnion fun _ _ ↦ (finite_Icc _ _).image _,
    iUnion₂_subset fun n _ ↦ image_subset_iff.2 fun k _ ↦ ⟨n, k, rfl⟩, ?_⟩
  rintro x ⟨⟨n, k, rfl⟩, hx⟩
  obtain ⟨e, m, he, rfl⟩ : ∃ (e : ℤ) (m : ℕ), |e| = 1 ∧ n = e * m := by
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    exacts [⟨1, m, by simp⟩, ⟨-1, m, by simp⟩]
  have he' : |(e : ℝ)| = 1 := by exact_mod_cast he
  -- strong induction on `m = |n|`, for all points up to `b + D * N ^ 2 / m`
  replace hx : (e * m : ℤ) * α + k ≤ b + D * N ^ 2 / m := le_add_of_le_of_nonneg hx (by positivity)
  change HSetPow N _ _
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
  rcases le_or_gt (m : ℝ) (D * N) with hs | hs
  · refine line_induction (B := B) (fun t h1 h2 ↦ ?_) k (hx.trans (add_le_add le_rfl ?_))
    · refine mem_biUnion (x := e * m) (abs_le.1 (Int.le_floor.2 ?_))
        ⟨t, ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩, rfl⟩
      rwa [abs_mul, he, one_mul, Nat.abs_cast]
    · rcases m.eq_zero_or_pos with rfl | hm
      · rw [Nat.cast_zero, div_zero]
        positivity
      · exact div_le_self (by positivity) (by exact_mod_cast hm)
  have hm : (0 : ℝ) < m := lt_trans (by positivity) hs
  obtain ⟨j, hj1, hj2, hj3⟩ := exists_opposite_sign_index (e := e) (T := m / N) hC hq_tendsto
    hq_growth h_alt (abs_pos.1 (by rw [he']; exact one_pos))
    ((lt_div_iff₀ hN').2 (lt_of_le_of_lt (by gcongr) hs))
  rw [lt_div_iff₀ hN'] at hj1
  rw [div_le_iff₀ hN'] at hj2
  have hq : (0 : ℝ) < q j := by exact_mod_cast hq_pos j
  have hh : |q j * α - p j| = -((q j * α - p j) * e) := by
    rw [← abs_of_neg hj3, abs_mul, he', mul_one]
  refine .step |q j * α - p j| (h_approx j).1 fun i hi hiN ↦ ?_
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hiq : (i : ℝ) * q j < m := lt_of_le_of_lt (by rw [mul_comm]; gcongr) hj1
  have hiq' : i * q j < m := by exact_mod_cast hiq
  have hlin : ((e * m : ℤ) * α + k + i * |q j * α - p j| : ℝ) =
      (e * (m - i * q j : ℕ) : ℤ) * α + (k + e * i * p j : ℤ) := by
    rw [hh]; push_cast [Nat.cast_sub hiq'.le]; ring
  rw [hlin]
  refine ih _ (Nat.sub_lt_self (Nat.mul_pos hi (hq_pos j)) hiq'.le) _ (hlin ▸ ?_)
  push_cast [Nat.cast_sub hiq'.le] at hx ⊢
  -- from `m` to `m - i * q j`, the bound `b + D * N ^ 2 / m` grows by at least `i * (A / q j)`
  have hm0 : 0 < (m : ℝ) - i * q j := sub_pos.2 hiq
  have hmm : A * (m - i * q j) * m ≤ D * N ^ 2 * q j ^ 2 := by
    calc _ ≤ A * (C ^ 2 * q j * N) * (C ^ 2 * q j * N) := by
          gcongr
          exact (sub_le_self _ (by positivity)).trans hj2
      _ = A * C ^ 4 * (N ^ 2 * q j ^ 2) := by ring
      _ ≤ D * (N ^ 2 * q j ^ 2) := by gcongr
      _ = _ := by ring
  have hinc : D * N ^ 2 / m + i * (A / q j) ≤ D * N ^ 2 / (m - i * q j) := by
    rw [mul_div_assoc', div_add_div _ _ hm.ne' hq.ne', div_le_div_iff₀ (by positivity) hm0]
    linarith [mul_le_mul_of_nonneg_left hmm (zero_le_one.trans hi1)]
  linarith [mul_le_mul_of_nonneg_left (h_approx j).2 (zero_le_one.trans hi1)]

/-! ## Section 3: Monotonicity on `I(α)` -/

/-- `I(α)` is an additive subgroup of `ℝ`. -/
private lemma exists_addSubgroup (α : ℝ) : ∃ G : AddSubgroup ℝ, I α = G := by
  refine ⟨AddSubgroup.closure {α, 1}, Set.ext fun x ↦ ?_⟩
  rw [SetLike.mem_coe, AddSubgroup.mem_closure_pair]
  change (∃ n k : ℤ, x = n * α + k) ↔ _
  simp [eq_comm]

/-- `I(α)` is dense in `ℝ` when `α` has controlled integer approximants: it contains the positive
numbers `|qⱼ * α - pⱼ|`, which tend to `0`. -/
private lemma I_dense {α : ℝ} (hα : HasControlledIntegerApproximants α) : Dense (I α) := by
  obtain ⟨A, C, p, q, -, -, hq_pos, hq_tendsto, -, h_approx, -⟩ := hα
  obtain ⟨G, hG⟩ := exists_addSubgroup α
  rw [hG]
  refine G.dense_of_not_isolated_zero fun ε hε ↦ ?_
  obtain ⟨j, hj⟩ := (hq_tendsto.eventually_gt_atTop (A / ε)).exists
  have hmem : (q j * α - p j : ℝ) ∈ (G : Set ℝ) := hG ▸ ⟨q j, -p j, by push_cast; ring⟩
  exact ⟨_, abs_mem_iff.2 hmem, (h_approx j).1, (h_approx j).2.trans_lt
    ((div_lt_comm₀ hε (by exact_mod_cast hq_pos j)).1 hj)⟩

/-- If `α` has controlled integer approximants and `f` satisfies the Kemperman inequality
`2f(x) ≤ f(x + h) + f(x + 2h)` whenever `h > 0` and `x, x + h, x + 2h ∈ I(α)`, then `f` is bounded
above on `I(α) ∩ (-∞, b]` for every real `b`. -/
private lemma exists_bound {α : ℝ} (hα : HasControlledIntegerApproximants α) {f : ℝ → ℝ}
    (hf : ∀ x ∈ I α, ∀ h : ℝ, h > 0 → (x + h) ∈ I α → (x + 2 * h) ∈ I α →
      2 * f x ≤ f (x + h) + f (x + 2 * h)) (b : ℝ) : ∃ M, ∀ x ∈ I α, x ≤ b → f x ≤ M := by
  obtain ⟨H, hH, hHI, hcov⟩ := lemma2 α hα 2 b
  obtain ⟨M, hM⟩ := (hH.image f).bddAbove
  suffices h : ∀ x, HSetPow 2 H x → x ∈ I α ∧ f x ≤ M from
    ⟨M, fun x hx hb ↦ (h x (hcov ⟨hx, hb⟩)).2⟩
  intro x hx
  induction hx with
  | base hx => exact ⟨hHI hx, hM (mem_image_of_mem f hx)⟩
  | @step x h hh _ ih =>
    obtain ⟨h1, h1'⟩ := ih 1 le_rfl one_le_two
    obtain ⟨h2, h2'⟩ := ih 2 one_le_two le_rfl
    rw [Nat.cast_one, one_mul] at h1 h1'
    rw [Nat.cast_two] at h2 h2'
    have hx : x ∈ I α := by
      obtain ⟨n, k, h1⟩ := h1
      obtain ⟨n', k', h2⟩ := h2
      exact ⟨2 * n - n', 2 * k - k', by push_cast; linarith⟩
    exact ⟨hx, by linarith [hf x hx h hh h1 h2]⟩

/-- Lemma 1 along an arithmetic progression. Let `G` be an additive subgroup of `ℝ`, let
`2g(x) ≤ g(x + h) + g(x + 2h)` for all `x, h ∈ G` with `h > 0`, and let `|g(x)| ≤ K` for all `x ∈ G`
with `x ≤ b`. If `u, c ∈ G`, `c > 0` and `u + nc ≤ b` for a natural number `n`, then
`g(u) ≤ g(u + nc) + 10K/n`. -/
private lemma progression_bound {G : AddSubgroup ℝ} {g : ℝ → ℝ} {b K : ℝ}
    (hg : ∀ x ∈ G, ∀ h ∈ G, 0 < h → 2 * g x ≤ g (x + h) + g (x + 2 * h))
    (hK : ∀ x ∈ G, x ≤ b → |g x| ≤ K) {u c : ℝ} (hu : u ∈ G) (hc : c ∈ G) (hc0 : 0 < c) (n : ℕ)
    (hub : u + n * c ≤ b) : g u ≤ g (u + n * c) + 10 * K / n := by
  have hm (i : ℕ) : i * c ∈ G := by simpa using G.nsmul_mem hc i
  have h := lemma1 (n := n) (f := fun i ↦ g (u + i * c)) (K := K) (fun i h hh _ ↦ by
    convert hg _ (G.add_mem hu (hm i)) _ (hm h) (by positivity) using 3 <;> push_cast <;> ring)
    fun i hi ↦ hK _ (G.add_mem hu (hm i)) (le_trans (by gcongr) hub)
  simpa using h

/-- The interpolation estimate. Let `G` be a dense additive subgroup of `ℝ`, let
`2g(x) ≤ g(x + h) + g(x + 2h)` for all `x, h ∈ G` with `h > 0`, and let `|g(x)| ≤ K` for all `x ∈ G`
with `x ≤ b`. If `a < b` are in `G` and `N > 0`, then `g(a) ≤ g(b) + 20K/N`. -/
private lemma interpolation_estimate {G : AddSubgroup ℝ} (hG : Dense (G : Set ℝ)) {g : ℝ → ℝ}
    {a b K : ℝ} (hg : ∀ x ∈ G, ∀ h ∈ G, 0 < h → 2 * g x ≤ g (x + h) + g (x + 2 * h))
    (hK : ∀ x ∈ G, x ≤ b → |g x| ≤ K) (ha : a ∈ G) (hb : b ∈ G) (hab : a < b) {N : ℕ}
    (hN : 0 < N) : g a ≤ g b + 20 * K / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨t, ht, h1, h2⟩ := hG.exists_between (show (b - a) / (N + 1 : ℕ) < (b - a) / N by
    have := sub_pos.2 hab
    gcongr
    exact lt_add_one N)
  rw [div_lt_iff₀ (by positivity)] at h1
  rw [lt_div_iff₀ hN'] at h2
  -- go from `a` to `b` in `N` steps `c` and `N + 1` steps `d`
  have hm (n : ℕ) {c : ℝ} (hc : c ∈ G) : n * c ∈ G := by simpa using G.nsmul_mem hc n
  obtain ⟨c, hc, d, hd, hc0, hd0, hend⟩ :
      ∃ c ∈ G, ∃ d ∈ G, 0 < c ∧ 0 < d ∧ a + N * c + (N + 1 : ℕ) * d = b :=
    ⟨(N + 1 : ℕ) * t - (b - a), G.sub_mem (hm _ ht) (G.sub_mem hb ha), b - a - N * t,
      G.sub_mem (G.sub_mem hb ha) (hm N ht), by linarith, by linarith, by push_cast; ring⟩
  have k1 := progression_bound hg hK ha hc hc0 N
    ((le_add_of_nonneg_right (by positivity)).trans hend.le)
  have k2 := progression_bound hg hK (G.add_mem ha (hm N hc)) hd hd0 (N + 1) hend.le
  have k3 : 10 * K / (N + 1 : ℕ) ≤ 10 * K / N := by
    have := (abs_nonneg _).trans (hK a ha hab.le)
    gcongr
    exact N.le_succ
  rw [hend] at k2
  linarith [show 20 * K / N = 10 * K / N + 10 * K / N by ring]

/-- `f` is monotone on `I(α)` under controlled approximants and the Kemperman inequality.
No separate irrationality hypothesis is needed. The source's statement, which also assumes
`Irrational α`, is the special case. -/
theorem monotoneOn_I {α : ℝ}
    (hα : HasControlledIntegerApproximants α)
    {f : ℝ → ℝ}
    (hf : ∀ x ∈ I α, ∀ h : ℝ, h > 0 → (x + h) ∈ I α → (x + 2 * h) ∈ I α →
      2 * f x ≤ f (x + h) + f (x + 2 * h)) :
    ∀ a ∈ I α, ∀ b ∈ I α, a ≤ b → f a ≤ f b := by
  intro a ha b hb hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  obtain ⟨M, hM⟩ := exists_bound hα hf b
  have hd := I_dense hα
  obtain ⟨G, hG⟩ := exists_addSubgroup α
  rw [hG] at hd
  simp only [hG, SetLike.mem_coe] at ha hb hf hM
  -- `g = max f (f b)` satisfies the inequality on `G` and is bounded on both sides on `G ∩ (-∞, b]`
  have hg : ∀ x ∈ G, ∀ h ∈ G, 0 < h →
      2 * max (f x) (f b) ≤ max (f (x + h)) (f b) + max (f (x + 2 * h)) (f b) := by
    intro x hx h hh h0
    have := hf x hx h h0 (G.add_mem hx hh) (G.add_mem hx (by simpa using G.nsmul_mem hh 2))
    rcases max_choice (f x) (f b) with e | e <;> rw [e] <;>
      linarith [le_max_left (f (x + h)) (f b), le_max_right (f (x + h)) (f b),
        le_max_left (f (x + 2 * h)) (f b), le_max_right (f (x + 2 * h)) (f b)]
  have hK : ∀ x ∈ G, x ≤ b → |max (f x) (f b)| ≤ max M |f b| := fun x hx hxb ↦
    abs_le.2 ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le _).trans (le_max_right _ _)),
      max_le_max (hM x hx hxb) (le_abs_self _)⟩
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (20 * max M |f b|)).const_add
    (max (f b) (f b))
  simpa using ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun N hN ↦
    interpolation_estimate (g := fun x ↦ max (f x) (f b)) hd hg hK ha hb hab hN)

/-! ## Section 4: Existence of controlled approximants -/

/-- The golden ratio `φ` has controlled integer approximants, by the Fibonacci numbers:
`F(j+2) * φ - F(j+3) = -ψ ^ (j+2)`, where the conjugate `ψ = -φ⁻¹` is negative. -/
private lemma goldenRatio_controlled : HasControlledIntegerApproximants goldenRatio := by
  have hpos (j : ℕ) : 0 < Nat.fib (j + 2) := Nat.fib_pos.2 (by omega)
  have hs (j : ℕ) : (Nat.fib (j + 2) : ℝ) * goldenRatio - (Nat.fib (j + 3) : ℤ) =
      -goldenConj ^ (j + 2) := by
    rw [← fib_succ_sub_goldenRatio_mul_fib]
    push_cast
    ring
  refine ⟨1, 2, fun j ↦ Nat.fib (j + 3), fun j ↦ Nat.fib (j + 2), one_pos, one_lt_two, hpos,
    tendsto_natCast_atTop_atTop.comp Nat.fib_add_two_strictMono.tendsto_atTop, fun j ↦ ?_,
    fun j ↦ ?_, fun j ↦ ?_⟩
  · have h1 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := Nat.fib_add_two
    have h2 : Nat.fib (j + 1) ≤ Nat.fib (j + 2) := Nat.fib_le_fib_succ
    exact_mod_cast (by omega : Nat.fib (j + 3) ≤ 2 * Nat.fib (j + 2))
  · have h1 : (Nat.fib (j + 2) : ℝ) ≤ goldenRatio ^ (j + 2) := by
      rw [← goldenRatio_mul_fib_succ_add_fib]
      nlinarith [one_lt_goldenRatio, (Nat.fib (j + 1)).cast_nonneg (α := ℝ),
        (Nat.fib (j + 2)).cast_nonneg (α := ℝ)]
    rw [hs, abs_neg, abs_pow, abs_of_neg goldenConj_neg, ← inv_goldenRatio, inv_pow, one_div]
    exact ⟨inv_pos.2 (pow_pos goldenRatio_pos _), inv_anti₀ (by exact_mod_cast hpos j) h1⟩
  · rw [hs, hs, neg_mul_neg, ← pow_add]
    exact Odd.pow_neg ⟨j + 2, by ring⟩ goldenConj_neg

/-! ## Section 5: Final theorem -/

/-- If `f : ℝ → ℝ` satisfies `2f(x) ≤ f(x+h) + f(x+2h)` for all `x` and `h > 0`,
then `f` is monotone. -/
theorem erdos_1125 {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, ∀ h : ℝ, h > 0 → 2 * f x ≤ f (x + h) + f (x + 2 * h)) :
    Monotone f := by
  intro a b hab
  rcases hab.eq_or_lt with rfl | hab
  · exact le_rfl
  have h := monotoneOn_I goldenRatio_controlled (f := fun x ↦ f (a + (b - a) * x))
    (fun x _ h hh _ _ ↦ ?_) 0 ⟨0, 0, by norm_num⟩ 1 ⟨0, 1, by norm_num⟩ zero_le_one
  · simpa using h
  · convert hf (a + (b - a) * x) ((b - a) * h) (mul_pos (sub_pos.2 hab) hh) using 3 <;> ring

end MathlibExt.Analysis.ErdosProblem1125
