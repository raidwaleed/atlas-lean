/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Count
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed

import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-!
# Greedy interleaving of nonincreasing sequences

Take $k$ nonincreasing sequences of reals. A sequence of arms $a_0, a_1, \dots$ reads them in an
interleaved order: in round $t$ it takes the first entry of the sequence of $a_t$ that it has not
taken yet. Which order maximizes the discounted sum of the entries taken? The greedy one, which in
each round takes the largest entry available.

* `interleave`: the entry $I_t(c, a) = c_{a_t,\, n_{a_t}(a, t)}$ taken in round $t$, where the
  number $n_i(a, t)$ of rounds $s < t$ with $a_s = i$ is Mathlib's `Nat.count`.
* `IsGreedy`: in every round, the arm taken has the largest available entry.
* `sum_range_interleave_le`: for nonincreasing sequences and $a$ greedy before round $n$, the sum
  of the first $n$ entries taken by any $b$ is at most that of $a$.
* `sum_range_pow_mul_interleave_le`: the same with weights $\alpha^t$, $0 \le \alpha \le 1$.
* `tsum_pow_mul_interleave_le`, `tsum_pow_mul_interleave_eq_iSup`: for bounded nonincreasing
  sequences, $0 \le \alpha < 1$ and a greedy $a$, the discounted sum of $a$ is the largest one.

**Reading.** In the first $T$ rounds, a greedy sequence takes the $T$ largest entries: the entry of
its last round is at most every entry it has taken and at least every entry it has left. Any other
sequence takes, from each arm, a first block of entries, and exchanging blocks against this
threshold shows that its sum is not larger. The weights $\alpha^t$ decrease, so the bound on all
partial sums gives the discounted bound.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Section 35.4.2, Lemma 35.10.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.GreedyInterleaving

open Finset

variable {k : ℕ}

/-- **The interleaved value $I_t(c, a) = c_{a_t,\, n_{a_t}(a, t)}$ of the sequences
$(c_{i,u})_{u \ge 0}$ along a sequence of arms $a$, where $n_i(a, t)$ is the number of rounds
$s < t$ with $a_s = i$, is the first entry of the sequence of $a_t$ not taken by
$a_0, \dots, a_{t-1}$.**

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2, Lemma 35.10. Introduced here as notation. -/
def interleave (c : Fin k → ℕ → ℝ) (a : ℕ → Fin k) (t : ℕ) : ℝ :=
  c (a t) (Nat.count (a · = a t) t)

/-- **A sequence of arms $a$ is greedy for the sequences $(c_{i,u})_{u \ge 0}$ when, in every round
$t$, the arm $a_t$ maximizes $c_{i,\, n_i(a, t)}$ over the arms $i$, where $n_i(a, t)$ is the
number of rounds $s < t$ with $a_s = i$.**

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2, Lemma 35.10. Introduced here as notation. -/
def IsGreedy (c : Fin k → ℕ → ℝ) (a : ℕ → Fin k) : Prop :=
  ∀ t i, c i (Nat.count (a · = i) t) ≤ interleave c a t

-- The counts of all arms add up to the number of rounds.
private theorem sum_count (a : ℕ → Fin k) (t : ℕ) : ∑ i, (Nat.count (a · = i) t : ℝ) = t := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Nat.count_succ, Nat.cast_add, sum_add_distrib, ih, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, sum_ite_eq, mem_univ, ite_true]

-- The values taken in the first `T` rounds are the first entries of each sequence.
private theorem sum_interleave (c : Fin k → ℕ → ℝ) (a : ℕ → Fin k) (T : ℕ) :
    ∑ t ∈ range T, interleave c a t = ∑ i, ∑ u ∈ range (Nat.count (a · = i) T), c i u := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, ih]
    have h : ∀ i, ∑ u ∈ range (Nat.count (a · = i) (T + 1)), c i u =
        ∑ u ∈ range (Nat.count (a · = i) T), c i u +
          if a T = i then c i (Nat.count (a · = i) T) else 0 := by
      intro i
      rw [Nat.count_succ]
      split_ifs with h
      · rw [sum_range_succ]
      · simp
    simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, interleave]

variable {c : Fin k → ℕ → ℝ} {a : ℕ → Fin k}

-- A greedy choice at round `t` and the monotonicity of the sequences make the values of the rounds
-- nonincreasing.
private theorem interleave_succ_le (hc : ∀ i, Antitone (c i)) {t : ℕ}
    (ht : ∀ i, c i (Nat.count (a · = i) t) ≤ interleave c a t) :
    interleave c a (t + 1) ≤ interleave c a t := by
  change c (a (t + 1)) (Nat.count (a · = a (t + 1)) (t + 1)) ≤ _
  rw [Nat.count_succ]
  split_ifs with h
  · rw [← h]
    exact (hc _ (Nat.le_succ _)).trans (le_of_eq rfl)
  · simpa using ht (a (t + 1))

-- After `T + 1` greedy rounds, the value of the last round is a threshold: the entries taken are at
-- least it, and the entries not taken are at most it.
private theorem le_of_lt_count (hc : ∀ i, Antitone (c i)) :
    ∀ T, (∀ t < T, ∀ i, c i (Nat.count (a · = i) t) ≤ interleave c a t) →
      ∀ i u, u < Nat.count (a · = i) (T + 1) → interleave c a T ≤ c i u
  | 0, _, i, u, hu => by
    rw [Nat.count_succ] at hu
    simp only [Nat.count_zero, zero_add] at hu
    split_ifs at hu with h
    · have hu0 : u = 0 := by omega
      subst hu0 h
      simp [interleave]
    · omega
  | T + 1, hg, i, u, hu => by
    have hdec := interleave_succ_le hc (hg T (Nat.lt_succ_self T))
    rw [Nat.count_succ] at hu
    by_cases hlt : u < Nat.count (a · = i) (T + 1)
    · exact hdec.trans (le_of_lt_count hc T (fun t ht => hg t (by omega)) i u hlt)
    · split_ifs at hu with h
      · have hu' : u = Nat.count (a · = i) (T + 1) := by omega
        subst hu' h
        exact le_rfl
      · omega

private theorem le_of_count_le (hc : ∀ i, Antitone (c i)) {T : ℕ}
    (hT : ∀ i, c i (Nat.count (a · = i) T) ≤ interleave c a T) (i : Fin k) {u : ℕ}
    (hu : Nat.count (a · = i) (T + 1) ≤ u) : c i u ≤ interleave c a T := by
  refine (hc i hu).trans ?_
  rw [Nat.count_succ]
  split_ifs with h
  · subst h
    exact hc _ (Nat.le_succ _)
  · simpa using hT i

-- Against a threshold `θ`, replacing the first `m'` entries of a sequence by its first `m` entries
-- changes the sum by at most `θ (m - m')`.
private theorem sum_range_sub_sum_range_le {f : ℕ → ℝ} {θ : ℝ} {m' : ℕ}
    (h₁ : ∀ u < m', θ ≤ f u) (h₂ : ∀ u, m' ≤ u → f u ≤ θ) (m : ℕ) :
    ∑ u ∈ range m, f u - ∑ u ∈ range m', f u ≤ θ * ((m : ℝ) - m') := by
  rcases le_total m' m with h | h
  · rw [← sum_range_add_sum_Ico f h, add_sub_cancel_left]
    have := sum_le_card_nsmul (Ico m' m) f θ fun u hu => h₂ u (mem_Ico.1 hu).1
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h] at this
    linarith
  · rw [← sum_range_add_sum_Ico f h, sub_add_cancel_left]
    have := card_nsmul_le_sum (Ico m m') f θ fun u hu => h₁ u (mem_Ico.1 hu).2
    rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h] at this
    linarith

/-- **For nonincreasing real sequences $(c_{i,u})_{u \ge 0}$, $i < k$, and a sequence of arms $a$
that is greedy in the rounds $t < n$, every sequence of arms $b$ satisfies
$\sum_{t < n} I_t(c, b) \le \sum_{t < n} I_t(c, a)$.**

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2, Lemma 35.10. -/
theorem sum_range_interleave_le (hc : ∀ i, Antitone (c i)) {n : ℕ}
    (ha : ∀ t < n, ∀ i, c i (Nat.count (a · = i) t) ≤ interleave c a t) (b : ℕ → Fin k) :
    ∑ t ∈ range n, interleave c b t ≤ ∑ t ∈ range n, interleave c a t := by
  rcases n with _ | T
  · simp
  rw [sum_interleave, sum_interleave, ← sub_nonpos, ← sum_sub_distrib]
  calc ∑ i, (∑ u ∈ range (Nat.count (b · = i) (T + 1)), c i u -
          ∑ u ∈ range (Nat.count (a · = i) (T + 1)), c i u)
      ≤ ∑ i, interleave c a T *
          ((Nat.count (b · = i) (T + 1) : ℝ) - Nat.count (a · = i) (T + 1)) :=
        sum_le_sum fun i _ => sum_range_sub_sum_range_le
          (le_of_lt_count hc T (fun t ht => ha t (by omega)) i)
          (fun u hu => le_of_count_le hc (ha T (by omega)) i hu) _
    _ = 0 := by rw [← mul_sum, sum_sub_distrib, sum_count, sum_count, sub_self, mul_zero]

/-- **For nonincreasing real sequences $(c_{i,u})_{u \ge 0}$, $i < k$, a discount
$0 \le \alpha \le 1$ and a sequence of arms $a$ that is greedy in the rounds $t < n$, every sequence
of arms $b$ satisfies $\sum_{t < n} \alpha^t I_t(c, b) \le \sum_{t < n} \alpha^t I_t(c, a)$.**

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2, Lemma 35.10. -/
theorem sum_range_pow_mul_interleave_le (hc : ∀ i, Antitone (c i)) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) {n : ℕ} (ha : ∀ t < n, ∀ i, c i (Nat.count (a · = i) t) ≤ interleave c a t)
    (b : ℕ → Fin k) :
    ∑ t ∈ range n, α ^ t * interleave c b t ≤ ∑ t ∈ range n, α ^ t * interleave c a t := by
  -- Abel summation against the nonincreasing weights `α ^ t`
  set d : ℕ → ℝ := fun t => interleave c a t - interleave c b t
  have hD : ∀ s ≤ n, 0 ≤ ∑ t ∈ range s, d t := fun s hs => by
    simp only [d, sum_sub_distrib, sub_nonneg]
    exact sum_range_interleave_le hc (fun t ht => ha t (by omega)) b
  have hparts := sum_range_by_parts (fun t => α ^ t) d n
  simp only [smul_eq_mul] at hparts
  rw [← sub_nonneg, ← sum_sub_distrib]
  have heq : ∑ t ∈ range n, (α ^ t * interleave c a t - α ^ t * interleave c b t) =
      ∑ t ∈ range n, α ^ t * d t := sum_congr rfl fun t _ => by simp only [d]; ring
  rw [heq, hparts, sub_nonneg]
  refine (sum_nonpos fun t ht => mul_nonpos_of_nonpos_of_nonneg ?_ (hD _ ?_)).trans
    (mul_nonneg (pow_nonneg hα0 _) (hD n le_rfl))
  · rw [pow_succ]
    nlinarith [pow_nonneg hα0 t]
  · have := mem_range.1 ht
    omega

-- A bound on the entries bounds the discounted values.
private theorem summable_pow_mul_interleave {C : ℝ} (hb : ∀ i u, |c i u| ≤ C) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (b : ℕ → Fin k) :
    Summable fun t => α ^ t * interleave c b t :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one hα0 hα1).mul_right C) fun t => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hα0 t)]
    exact mul_le_mul_of_nonneg_left (hb _ _) (pow_nonneg hα0 t)

/-- **For nonincreasing real sequences $(c_{i,u})_{u \ge 0}$, $i < k$, bounded in absolute value by
$C$, a discount $0 \le \alpha < 1$ and a greedy sequence of arms $a$, every sequence of arms $b$
satisfies $\sum_{t \ge 0} \alpha^t I_t(c, b) \le \sum_{t \ge 0} \alpha^t I_t(c, a)$.**

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2, Lemma 35.10. -/
theorem tsum_pow_mul_interleave_le (hc : ∀ i, Antitone (c i)) {C : ℝ}
    (hb : ∀ i u, |c i u| ≤ C) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : IsGreedy c a)
    (b : ℕ → Fin k) :
    ∑' t, α ^ t * interleave c b t ≤ ∑' t, α ^ t * interleave c a t :=
  le_of_tendsto_of_tendsto' (summable_pow_mul_interleave hb hα0 hα1 b).hasSum.tendsto_sum_nat
    (summable_pow_mul_interleave hb hα0 hα1 a).hasSum.tendsto_sum_nat fun _ =>
      sum_range_pow_mul_interleave_le hc hα0 hα1.le (fun t _ => ha t) b

/-- **For nonincreasing real sequences $(c_{i,u})_{u \ge 0}$, $i < k$, bounded in absolute value by
$C$, a discount $0 \le \alpha < 1$ and a greedy sequence of arms $a$, the discounted interleaved sum
of $a$ is the supremum over all sequences of arms:
$\sum_{t \ge 0} \alpha^t I_t(c, a) = \sup_b \sum_{t \ge 0} \alpha^t I_t(c, b)$.**

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2, Lemma 35.10. -/
theorem tsum_pow_mul_interleave_eq_iSup (hc : ∀ i, Antitone (c i)) {C : ℝ}
    (hb : ∀ i u, |c i u| ≤ C) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (ha : IsGreedy c a) :
    ∑' t, α ^ t * interleave c a t = ⨆ b : ℕ → Fin k, ∑' t, α ^ t * interleave c b t := by
  have hle := tsum_pow_mul_interleave_le hc hb hα0 hα1 ha
  have : Nonempty (ℕ → Fin k) := ⟨a⟩
  exact le_antisymm (le_ciSup ⟨_, by rintro _ ⟨b, rfl⟩; exact hle b⟩ a) (ciSup_le hle)

end Cslib.Algorithms.Lean.MarkovDecision.GreedyInterleaving
