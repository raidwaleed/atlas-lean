/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SumIntegralComparisons

/-!
# The number of epochs for square-root exploitation lengths

An epoch of epoch-greedy has one exploration round and $s_\ell$ exploitation rounds. When the
exploitation lengths grow like $c \sqrt{\ell / Q}$, how many epochs cover $T$ rounds?

* `epochCount`: for exploitation lengths $(s_\ell)_{\ell \ge 1}$ and a horizon $T$, the least
  positive $L$ with $\sum_{\ell = 1}^{L} (1 + s_\ell) \ge T$, which exists because every epoch has
  at least one round.
* `le_sum_epochCount`, `epochCount_le`: $T$ rounds are covered by $L_T$ epochs, and $L_T$ is at
  most every positive $L$ whose epochs cover $T$ rounds.
* `sqrtCount`: the lengths $s_\ell = \lfloor c \sqrt{\ell / Q} \rfloor$.
* `epochCount_sqrtCount_le`: for $c, Q > 0$ and $T \ge 1$,
  $L_T \le \lceil (3 / (2c))^{2/3} T^{2/3} Q^{1/3} \rceil \le
  1 + (3 / (2c))^{2/3} T^{2/3} Q^{1/3}$.

**Reading.** Each epoch has $1 + \lfloor c \sqrt{\ell / Q} \rfloor \ge c \sqrt{\ell / Q}$
rounds, and $\sum_{\ell = 1}^{L} \sqrt \ell \ge \int_0^L \sqrt x \, dx = \frac 23 L^{3/2}$
because the square root increases. At $L = \lceil (3 / (2c))^{2/3} T^{2/3} Q^{1/3} \rceil$ the
lower bound $\frac{2c}{3 \sqrt Q} L^{3/2}$ is at least $T$.

## References

* J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits with Side
  Information, Advances in Neural Information Processing Systems 20 (2007).
-/

@[expose] public section

namespace Cslib.MachineLearning.Bandit.ContextualBandit

open Finset Real

/-- **For lengths $(s_\ell)_{\ell \ge 1}$ of natural numbers and a horizon $T$, some positive $L$
satisfies $\sum_{\ell = 1}^{L} (1 + s_\ell) \ge T$: every epoch has at least one round.**

Source: derived here. -/
theorem exists_le_sum_epochs (s : ℕ → ℕ) (T : ℕ) :
    ∃ L, 0 < L ∧ T ≤ ∑ i ∈ range L, (1 + s (i + 1)) := by
  refine ⟨T + 1, Nat.succ_pos _, ?_⟩
  calc T ≤ ∑ _i ∈ range (T + 1), 1 := by simp
    _ ≤ ∑ i ∈ range (T + 1), (1 + s (i + 1)) := sum_le_sum fun i _ => Nat.le_add_right _ _

/-- **For lengths $(s_\ell)_{\ell \ge 1}$ of natural numbers and a horizon $T$, the epoch count
$L_T$ is the least positive $L$ with $\sum_{\ell = 1}^{L} (1 + s_\ell) \ge T$.**

Source: in substance, J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits
with Side Information, Advances in Neural Information Processing Systems 20 (2007),
Corollary 3.1. Introduced here as notation. -/
noncomputable def epochCount (s : ℕ → ℕ) (T : ℕ) : ℕ :=
  Nat.find (exists_le_sum_epochs s T)

/-- **For lengths $(s_\ell)_{\ell \ge 1}$ of natural numbers and a horizon $T$, the epoch count is
positive and its epochs cover $T$ rounds: $\sum_{\ell = 1}^{L_T} (1 + s_\ell) \ge T$.**

Source: derived here. -/
theorem le_sum_epochCount (s : ℕ → ℕ) (T : ℕ) :
    0 < epochCount s T ∧ T ≤ ∑ i ∈ range (epochCount s T), (1 + s (i + 1)) :=
  Nat.find_spec (exists_le_sum_epochs s T)

/-- **For lengths $(s_\ell)_{\ell \ge 1}$ of natural numbers, a horizon $T$ and a positive $L$ with
$\sum_{\ell = 1}^{L} (1 + s_\ell) \ge T$, the epoch count satisfies $L_T \le L$.**

Source: derived here. -/
theorem epochCount_le {s : ℕ → ℕ} {T L : ℕ} (hL : 0 < L)
    (hT : T ≤ ∑ i ∈ range L, (1 + s (i + 1))) : epochCount s T ≤ L :=
  Nat.find_min' (exists_le_sum_epochs s T) ⟨hL, hT⟩

/-- **For real numbers $c$ and $Q$, the square-root exploitation length of epoch $\ell$ is
$s_\ell = \lfloor c \sqrt{\ell / Q} \rfloor$.**

Source: in substance, J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits
with Side Information, Advances in Neural Information Processing Systems 20 (2007), Section 4.1.
Introduced here as notation. -/
noncomputable def sqrtCount (c Q : ℝ) (ℓ : ℕ) : ℕ :=
  ⌊c * √(ℓ / Q)⌋₊

-- For every `L`, `∑_{ℓ = 1}^{L} √ℓ ≥ (2 / 3) L^{3/2}`.
private theorem two_thirds_rpow_le_sum_sqrt (L : ℕ) :
    2 / 3 * (L : ℝ) ^ ((3 : ℝ) / 2) ≤ ∑ i ∈ range L, √((i + 1 : ℕ) : ℝ) := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ ((1 : ℝ) / 2)) (Set.Icc 0 (0 + (L : ℝ))) :=
    fun x hx y _ hxy => rpow_le_rpow hx.1 hxy (by norm_num)
  have h := hmono.integral_le_sum
  rw [zero_add, integral_rpow (Or.inl (by norm_num))] at h
  simp only [zero_add] at h
  rw [show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, zero_rpow (by norm_num), sub_zero] at h
  calc 2 / 3 * (L : ℝ) ^ ((3 : ℝ) / 2) = (L : ℝ) ^ ((3 : ℝ) / 2) / (3 / 2) := by ring
    _ ≤ ∑ i ∈ range L, ((i + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) := h
    _ = ∑ i ∈ range L, √((i + 1 : ℕ) : ℝ) :=
        sum_congr rfl fun i _ => (sqrt_eq_rpow _).symm

/-- **For real numbers $c, Q > 0$, an integer $T \ge 1$ and the square-root exploitation lengths
$s_\ell = \lfloor c \sqrt{\ell / Q} \rfloor$, the least positive $L_T$ with
$\sum_{\ell = 1}^{L_T} (1 + s_\ell) \ge T$ satisfies
$$L_T \le \Bigl\lceil \Bigl(\frac{3}{2c}\Bigr)^{2/3} T^{2/3} Q^{1/3} \Bigr\rceil
  \le 1 + \Bigl(\frac{3}{2c}\Bigr)^{2/3} T^{2/3} Q^{1/3}.$$**

Source: in substance, J. Langford and T. Zhang, The Epoch-Greedy Algorithm for Multi-armed Bandits
with Side Information, Advances in Neural Information Processing Systems 20 (2007), Corollary 3.1
and Section 4.1. The proof is derived here. -/
theorem epochCount_sqrtCount_le {c Q : ℝ} (hc : 0 < c) (hQ : 0 < Q) {T : ℕ} (hT : 1 ≤ T) :
    (epochCount (sqrtCount c Q) T : ℝ) ≤
        ⌈(3 / (2 * c)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) * Q ^ ((1 : ℝ) / 3)⌉₊ ∧
      (⌈(3 / (2 * c)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) * Q ^ ((1 : ℝ) / 3)⌉₊ : ℝ) ≤
        1 + (3 / (2 * c)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) * Q ^ ((1 : ℝ) / 3) := by
  set B := (3 / (2 * c)) ^ ((2 : ℝ) / 3) * (T : ℝ) ^ ((2 : ℝ) / 3) * Q ^ ((1 : ℝ) / 3) with hB
  have hT0 : (0 : ℝ) < T := by exact_mod_cast hT
  have ha : 0 < 3 / (2 * c) := by positivity
  have hBpos : 0 < B := by positivity
  refine ⟨?_, (Nat.ceil_lt_add_one hBpos.le).le.trans (by rw [add_comm])⟩
  set L := ⌈B⌉₊ with hL
  have hLpos : 0 < L := Nat.ceil_pos.2 hBpos
  refine Nat.cast_le.2 (epochCount_le hLpos ?_)
  -- `B^{3/2} = (3 / (2c)) T √Q`.
  have hB32 : B ^ ((3 : ℝ) / 2) = 3 / (2 * c) * T * √Q := by
    rw [hB, mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
      ← rpow_mul ha.le, ← rpow_mul hT0.le, ← rpow_mul hQ.le, sqrt_eq_rpow]
    norm_num
  have hLB : B ^ ((3 : ℝ) / 2) ≤ (L : ℝ) ^ ((3 : ℝ) / 2) :=
    rpow_le_rpow hBpos.le (Nat.le_ceil B) (by norm_num)
  -- Each epoch has at least `c √(ℓ / Q)` rounds.
  have hepoch : ∀ i : ℕ, c / √Q * √((i + 1 : ℕ) : ℝ) ≤ ((1 + sqrtCount c Q (i + 1) : ℕ) : ℝ) := by
    intro i
    have hfl := Nat.lt_floor_add_one (c * √(((i + 1 : ℕ) : ℝ) / Q))
    rw [sqrt_div' _ hQ.le] at hfl
    push_cast [sqrtCount] at hfl ⊢
    rw [sqrt_div' _ hQ.le]
    calc c / √Q * √((i : ℝ) + 1) = c * (√((i : ℝ) + 1) / √Q) := by ring
      _ ≤ 1 + ⌊c * (√((i : ℝ) + 1) / √Q)⌋₊ := by linarith
  have hsum : c / √Q * (2 / 3 * (L : ℝ) ^ ((3 : ℝ) / 2)) ≤
      ((∑ i ∈ range L, (1 + sqrtCount c Q (i + 1)) : ℕ) : ℝ) := by
    push_cast
    calc c / √Q * (2 / 3 * (L : ℝ) ^ ((3 : ℝ) / 2))
        ≤ c / √Q * ∑ i ∈ range L, √((i + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (two_thirds_rpow_le_sum_sqrt L) (by positivity)
      _ = ∑ i ∈ range L, c / √Q * √((i + 1 : ℕ) : ℝ) := mul_sum _ _ _
      _ ≤ ∑ i ∈ range L, ((1 + sqrtCount c Q (i + 1) : ℕ) : ℝ) :=
          sum_le_sum fun i _ => hepoch i
      _ = ∑ i ∈ range L, (1 + (sqrtCount c Q (i + 1) : ℝ)) := by push_cast; rfl
  have hQs : 0 < √Q := sqrt_pos.2 hQ
  have hT' : (T : ℝ) ≤ c / √Q * (2 / 3 * (L : ℝ) ^ ((3 : ℝ) / 2)) := by
    calc (T : ℝ) = c / √Q * (2 / 3 * (3 / (2 * c) * T * √Q)) := by
          field_simp
      _ ≤ c / √Q * (2 / 3 * (L : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [← hB32]
          gcongr
  exact_mod_cast hT'.trans hsum

end Cslib.MachineLearning.Bandit.ContextualBandit
