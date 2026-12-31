/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.PatternOccurrenceMoments
public import Mathlib.Algebra.Polynomial.Basic
import all MathlibExt.Combinatorics.Words.PatternOccurrenceMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Weighted autocorrelation of a pattern in a Markov text

`markovAutocorrelation` is the weighted autocorrelation polynomial of a word, and
`markovAutocorrelation_coeff_joint_match` identifies its coefficients with the conditional
probabilities of overlapping occurrences in a stationary Markov text.

## Implementation notes

Copies of `H` at `t` and at `t + j`, for `j ≤ m`, agree on their overlap exactly when `m + 1 - j`
lies in `autocorrSet H`. They then form one occurrence of `H` followed by its last `j` letters,
whose chain weight is that of `H` times the completion product in the coefficient of `z^j`. A
fixed word occurs in a window of a stationary text with probability equal to its chain weight;
this is the private lemma `sum_markovProb_matchesAt` of `PatternOccurrenceMoments`, used here
through `import all`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Words.PatternOccurrenceMoments

/-- The weighted autocorrelation polynomial of a word `H` of length $m + 1$. Each $k$ with
$1 \le k \le m + 1$ such that the prefix and the suffix of `H` of length $k$ coincide
contributes a monomial of degree $m + 1 - k$. Its coefficient
is the product of the transition weights `P` from the last letter of the matched prefix through
the remaining letters of `H`. The full overlap contributes the empty product, and no initial
distribution enters the formula. The weights may be arbitrary reals.

Source: M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian
Sequence*, Algorithmica 22 (1998), Definition 2 and equation (4), where the weights are the
transition probabilities of a stationary Markov chain of order 1 over a finite alphabet; the
source does not state it for arbitrary real weights or for infinite alphabets. -/
noncomputable def markovAutocorrelation {V : Type*} [DecidableEq V] {m : ℕ}
    (P : V → V → ℝ) (H : Fin (m + 1) → V) : Polynomial ℝ :=
  ∑ k ∈ autocorrSet H,
    Polynomial.monomial (m + 1 - k)
      (∏ i : Fin m, if k ≤ i.val + 1 then P (H i.castSucc) (H i.succ) else 1)

private lemma coeff_markovAutocorrelation {V : Type*} [DecidableEq V] (P : V → V → ℝ) {m : ℕ}
    (H : Fin (m + 1) → V) {j : ℕ} (hj : j ≤ m) :
    (markovAutocorrelation P H).coeff j =
      if m + 1 - j ∈ autocorrSet H then
        ∏ i : Fin m, (if m + 1 - j ≤ i.val + 1 then P (H i.castSucc) (H i.succ) else 1)
      else 0 := by
  unfold markovAutocorrelation
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  have hS : ∀ k ∈ autocorrSet H, (m + 1 - k = j ↔ k = m + 1 - j) := by
    intro k hk
    have hk' := (Finset.mem_filter.mp hk).1
    rw [Finset.mem_Icc] at hk'
    omega
  rw [Finset.sum_congr rfl fun k hk => if_congr (hS k hk) rfl rfl]
  rw [Finset.sum_ite_eq']

/-- `H` followed by the last `j` letters of `H`: the two overlapping copies at shift `j`. -/
private def extendWord {V : Type*} {m : ℕ} (H : Fin (m + 1) → V) (j : ℕ) : Fin (m + j + 1) → V :=
  fun i => if h : i.val < m + 1 then H ⟨i.val, h⟩ else H ⟨i.val - j, by omega⟩

/-- If `m + 1 - j ∈ autocorrSet H`, the letter of `extendWord H j` at `l = j + i` is `H i`. -/
private lemma extendWord_shift {V : Type*} [DecidableEq V] {m j : ℕ} {H : Fin (m + 1) → V}
    (hk : m + 1 - j ∈ autocorrSet H) (i : Fin (m + 1)) {l : Fin (m + j + 1)} (hl : l.val = j + i) :
    extendWord H j l = H i := by
  unfold extendWord
  split_ifs with h
  · rw [(Finset.mem_filter.mp hk).2 i (by omega) (by omega)]
    congr 2
    omega
  · congr 1
    ext
    simp [hl]

private lemma joint_iff {V : Type*} [DecidableEq V] {m n t j : ℕ} (H : Fin (m + 1) → V)
    (hj : j ≤ m) (hn : t + j + (m + 1) ≤ n) (w : Fin n → V) :
    (matchesAt H w t ∧ matchesAt H w (t + j)) ↔
      (m + 1 - j ∈ autocorrSet H ∧ matchesAt (extendWord H j) w t) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨Finset.mem_filter.mpr ⟨by simp; omega, fun l hl hlj => ?_⟩, fun i hi => ?_⟩
    · rw [← h2 l (by omega), ← h1 ⟨_, hlj⟩ (by simp only; omega)]
      congr 2
      simp only
      omega
    · unfold extendWord
      split_ifs with h
      · exact h1 ⟨i, h⟩ hi
      · rw [← h2 ⟨i - j, by omega⟩ (by simp only; omega)]
        congr 2
        simp only
        omega
  · rintro ⟨hk, h⟩
    refine ⟨fun i hi => (h ⟨i, by omega⟩ hi).trans (dite_eq_left i.isLt), fun i hi => ?_⟩
    rw [← extendWord_shift hk i (l := ⟨j + i, by omega⟩) rfl, ← h _ (by simp only; omega)]
    congr 2
    exact add_assoc ..

private lemma markovProb_extendWord {V : Type*} [DecidableEq V] (π : V → ℝ) (P : V → V → ℝ)
    {m j : ℕ} (H : Fin (m + 1) → V) (hj : j ≤ m) (hk : m + 1 - j ∈ autocorrSet H) :
    markovProb π P (extendWord H j) =
      markovProb π P H *
        ∏ i : Fin m, (if m + 1 - j ≤ i.val + 1 then P (H i.castSucc) (H i.succ) else 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp only [markovProb]
  rw [Fin.prod_univ_add, ← mul_assoc]
  congr 1
  · congr 2 with i
    exact congrArg₂ P (dite_eq_left _) (dite_eq_left i.succ.isLt)
  · -- the last `j` transitions of `extendWord H j` are those of `H`
    rw [Fin.prod_univ_add, Fintype.prod_eq_one _ fun i => ite_eq_right (by simp), one_mul]
    refine Fintype.prod_congr _ _ fun i => ?_
    rw [ite_eq_left (by simp), extendWord_shift hk (Fin.natAdd q i).castSucc (by simp; omega),
      extendWord_shift hk (Fin.natAdd q i).succ (by simp; omega)]

/-- **Coefficients of the weighted autocorrelation polynomial as conditional match probabilities.**
Let `(π, P)` be a stationary Markov chain on a finite alphabet `V` (`IsStationaryChain`), let
$H = h_1 \cdots h_{m+1}$ be a word of length $m + 1$ whose chain weight
$p = \pi(h_1) \prod_{i=1}^{m} P(h_i, h_{i+1})$ (`markovProb`) is positive, and let $0 \le j \le m$.
In a text of length $n$ drawn from the chain, with positions counted from $0$, take a position $t$
with $t + j + m + 1 \le n$, so that the windows of `H` starting at $t$ and at $t + j$ both lie in
the text. Then `H` occurs at $t$ with probability $p$, it occurs both at $t$ and at $t + j$ with
probability $p\,a_j$, and so, given an occurrence at $t$, a second occurrence starts $j$ positions
later with conditional probability $a_j$. Here $a_j$, the coefficient of $z^j$ in
`markovAutocorrelation P H`, is $\prod_{i=m-j+1}^{m} P(h_i, h_{i+1})$ when the prefix and the
suffix of `H` of length $m + 1 - j$ coincide, and $0$ otherwise. An occurrence is a match at a
starting offset, as `occurrences` counts them; the two copies overlap in $m + 1 - j$ letters, and
$j = 0$ gives $a_0 = 1$, the empty product.

Source: M. Régnier and W. Szpankowski, *On Pattern Frequency Occurrences in a Markovian
Sequence*, Algorithmica 22 (1998), 631–649, read in the authors' copy,
https://www.cs.purdue.edu/homes/spa/papers/frequency.ps, §2, pp. 5–6: the stationary first-order
Markov model (M), Definition 1 with its $H$-conditional generating function (Eq. (2)), and
Definition 2 with Eq. (4), $A_H(z) = \sum_{k \in HH} P(H_{k+1}^m \mid H_k^k) z^{m-k}$. The identity
for two windows of a finite stationary text is derived here. -/
theorem markovAutocorrelation_coeff_joint_match {V : Type*} [Fintype V] [DecidableEq V]
    (π : V → ℝ) (P : V → V → ℝ) (hc : IsStationaryChain π P) {m : ℕ} (H : Fin (m + 1) → V)
    (hH : 0 < markovProb π P H) {n t j : ℕ} (hj : j ≤ m) (hn : t + j + (m + 1) ≤ n) :
    (∑ w : Fin n → V,
        if (∀ i : Fin (m + 1), ∀ h : t + i < n, w ⟨t + i, h⟩ = H i) then markovProb π P w
        else 0) = markovProb π P H ∧
      (∑ w : Fin n → V,
        if (∀ i : Fin (m + 1), ∀ h : t + i < n, w ⟨t + i, h⟩ = H i) ∧
            (∀ i : Fin (m + 1), ∀ h : t + j + i < n, w ⟨t + j + i, h⟩ = H i) then
          markovProb π P w
        else 0) = markovProb π P H * (markovAutocorrelation P H).coeff j ∧
      (∑ w : Fin n → V,
        if (∀ i : Fin (m + 1), ∀ h : t + i < n, w ⟨t + i, h⟩ = H i) ∧
            (∀ i : Fin (m + 1), ∀ h : t + j + i < n, w ⟨t + j + i, h⟩ = H i) then
          markovProb π P w
        else 0) /
        (∑ w : Fin n → V,
          if (∀ i : Fin (m + 1), ∀ h : t + i < n, w ⟨t + i, h⟩ = H i) then markovProb π P w
          else 0) = (markovAutocorrelation P H).coeff j := by
  have hfirst : (∑ w : Fin n → V,
      if (∀ i : Fin (m + 1), ∀ h : t + i < n, w ⟨t + i, h⟩ = H i) then markovProb π P w
      else 0) = markovProb π P H := by
    have := sum_markovProb_matchesAt π P hc (m := m + 1) (by omega) H (n := n) (i := t) (by omega)
    rw [← this]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [matchesAt]
  have hjoint : (∑ w : Fin n → V,
      if (∀ i : Fin (m + 1), ∀ h : t + i < n, w ⟨t + i, h⟩ = H i) ∧
          (∀ i : Fin (m + 1), ∀ h : t + j + i < n, w ⟨t + j + i, h⟩ = H i) then
        markovProb π P w
      else 0) = markovProb π P H * (markovAutocorrelation P H).coeff j := by
    have hsum : (∑ w : Fin n → V,
        if (∀ i : Fin (m + 1), ∀ h : t + i < n, w ⟨t + i, h⟩ = H i) ∧
            (∀ i : Fin (m + 1), ∀ h : t + j + i < n, w ⟨t + j + i, h⟩ = H i) then
          markovProb π P w
        else 0) = ∑ w : Fin n → V,
          if m + 1 - j ∈ autocorrSet H ∧ matchesAt (extendWord H j) w t then markovProb π P w
          else 0 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      have := joint_iff H hj hn w
      simp only [matchesAt] at this ⊢
      exact if_congr this rfl rfl
    rw [hsum, coeff_markovAutocorrelation P H hj]
    by_cases hk : m + 1 - j ∈ autocorrSet H
    · simp only [hk, true_and, ite_true]
      rw [sum_markovProb_matchesAt π P hc (m := m + j + 1) (by omega) (extendWord H j) (by omega),
        markovProb_extendWord π P H hj hk]
    · simp [hk]
  refine ⟨hfirst, hjoint, ?_⟩
  rw [hjoint, hfirst, mul_div_cancel_left₀ _ hH.ne']

end MathlibExt.Combinatorics.Words.PatternOccurrenceMoments
