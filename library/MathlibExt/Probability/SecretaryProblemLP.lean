/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.SecretaryWithAdvice
public import MathlibExt.Probability.SecretaryLP
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-programming characterization of the classical secretary problem

For `n` candidates arriving in uniformly random order with no advice, the optimal win
probability equals the value of the Buchbinder--Jain--Singh linear program, is attained by a
threshold rule, and tends to `1/e` as `n → ∞`.
-/

namespace MathlibExt.Probability.SecretaryLP

open MathlibExt.Probability.SecretaryWithAdvice
open MeasureTheory Filter Topology
open scoped ENNReal

section LP

/-- Tail harmonic sum `∑_{m = t}^{n - 1} 1 / m` (for 1-based `t ≥ 1`). -/
private noncomputable def tailHarmonic (n t : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico t n, (1 / (m : ℝ))

private lemma tailHarmonic_self (n : ℕ) : tailHarmonic n n = 0 := by
  simp [tailHarmonic]

private lemma tailHarmonic_succ {n t : ℕ} (ht : t < n) :
    tailHarmonic n t = 1 / (t : ℝ) + tailHarmonic n (t + 1) := by
  unfold tailHarmonic
  rw [Finset.sum_eq_sum_Ico_succ_bot ht]

private lemma tailHarmonic_antitone {n a b : ℕ} (hab : a ≤ b) :
    tailHarmonic n b ≤ tailHarmonic n a := by
  unfold tailHarmonic
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hab) ?_
  intro m _ _
  positivity

/-- Optimal 1-based threshold `t*(n) ∈ {1, ..., n}`: the smallest `t ≥ 1` with
`tailHarmonic n t ≤ 1`. -/
private noncomputable def optThreshold (n : ℕ) (hn : 0 < n) : ℕ :=
  Nat.find (⟨n, hn, by simp [tailHarmonic_self]⟩ : ∃ t, 1 ≤ t ∧ tailHarmonic n t ≤ 1)

private lemma optThreshold_ge_one {n : ℕ} (hn : 0 < n) : 1 ≤ optThreshold n hn :=
  (Nat.find_spec (⟨n, hn, by simp [tailHarmonic_self]⟩ :
    ∃ t, 1 ≤ t ∧ tailHarmonic n t ≤ 1)).1

private lemma optThreshold_le {n : ℕ} (hn : 0 < n) : optThreshold n hn ≤ n :=
  Nat.find_min' _ ⟨hn, by simp [tailHarmonic_self]⟩

private lemma tailHarmonic_optThreshold_le {n : ℕ} (hn : 0 < n) :
    tailHarmonic n (optThreshold n hn) ≤ 1 :=
  (Nat.find_spec (⟨n, hn, by simp [tailHarmonic_self]⟩ :
    ∃ t, 1 ≤ t ∧ tailHarmonic n t ≤ 1)).2

private lemma one_lt_tailHarmonic_optThreshold_pred {n : ℕ} (hn : 0 < n)
    (ht : 1 < optThreshold n hn) :
    1 < tailHarmonic n (optThreshold n hn - 1) := by
  by_contra hle
  push Not at hle
  set t := optThreshold n hn
  have hmin := Nat.find_min
    (⟨n, hn, by simp [tailHarmonic_self]⟩ : ∃ t, 1 ≤ t ∧ tailHarmonic n t ≤ 1)
    (show t - 1 < optThreshold n hn by omega)
  exact hmin ⟨by omega, hle⟩

/-- Objective value of the threshold LP vector at 1-based threshold `t ∈ {1, ..., n}`. -/
private noncomputable def thresholdVal (n t : ℕ) : ℝ :=
  if t ≤ 1 then 1 / (n : ℝ)
  else ((t - 1 : ℕ) : ℝ) / (n : ℝ) * tailHarmonic n (t - 1)

/-- Explicit threshold-structured LP vector for 1-based threshold `t ∈ {1, ..., n + 1}`. -/
private noncomputable def thresholdVec (n t : ℕ) (i : Fin n) : ℝ :=
  if i.val + 1 < t then 0
  else if t ≤ 1 then (if i.val = 0 then 1 else 0)
  else ((t - 1 : ℕ) : ℝ) / (((i.val + 1 : ℕ) : ℝ) * (i.val : ℝ))

private lemma thresholdVec_nonneg (n t : ℕ) (i : Fin n) : 0 ≤ thresholdVec n t i := by
  unfold thresholdVec
  split_ifs <;> positivity

/-- Prefix sum `∑_{j < k} thresholdVec n t j` for `k ≤ n`. -/
private lemma sum_thresholdVec_prefix {n t : ℕ} (ht1 : 1 ≤ t) (k : ℕ) (hk : k ≤ n) :
    (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k), thresholdVec n t j) =
      if k < t then 0
      else if t ≤ 1 then 1
      else 1 - ((t - 1 : ℕ) : ℝ) / (k : ℝ) := by
  induction k with
  | zero =>
    have h0 : 0 < t := ht1
    simp [h0]
  | succ k ih =>
    have hk_lt : k < n := hk
    have hfilt : Finset.univ.filter (fun j : Fin n => j.val < k + 1) =
        insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun j : Fin n => j.val < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : (⟨k, hk_lt⟩ : Fin n) ∉ Finset.univ.filter (fun j : Fin n => j.val < k) := by
      simp
    rw [hfilt, Finset.sum_insert hnotmem, ih (Nat.le_of_lt hk_lt)]
    unfold thresholdVec
    dsimp only
    by_cases hkt : k + 1 < t
    · have hk' : k < t := by omega
      simp [hkt, hk']
    · by_cases ht_eq : t ≤ 1
      · rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · have h0t : 0 < t := ht1
          simp [hkt, ht_eq, h0t]
        · have hnotk : ¬ k < t := by omega
          simp [hkt, ht_eq, hnotk, hkpos.ne']
      · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        by_cases hk_lt_t : k < t
        · have hk_eq : k = t - 1 := by omega
          simp only [hkt, ↓reduceIte, ht_eq, hk_lt_t, add_zero]
          subst hk_eq
          push_cast
          field_simp [hk_pos.ne', hk1_pos.ne']
          ring
        · simp only [hkt, ↓reduceIte, ht_eq, hk_lt_t]
          push_cast
          field_simp [hk_pos.ne', hk1_pos.ne']
          ring

private lemma thresholdVec_tight {n t : ℕ} (ht1 : 1 ≤ t) (i : Fin n) (hi : t ≤ i.val + 1) :
    thresholdVec n t i = secretaryLPBound n (thresholdVec n t) i := by
  unfold secretaryLPBound
  rw [sum_thresholdVec_prefix ht1 i.val (Nat.le_of_lt i.isLt)]
  unfold thresholdVec
  have hnot : ¬ i.val + 1 < t := not_lt.mpr hi
  simp only [hnot, ↓reduceIte]
  by_cases ht_eq : t ≤ 1
  · have ht_one : t = 1 := by omega
    subst ht_one
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · simp [hi0]
    · simp [hipos.ne', show ¬ i.val < 1 by omega]
  · have hi_pos : (0 : ℝ) < (i.val : ℝ) := by exact_mod_cast (by omega : 0 < i.val)
    have hi1_pos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    by_cases hilt : i.val < t
    · have hi_eq : i.val = t - 1 := by omega
      simp only [ht_eq, ↓reduceIte, hilt, sub_zero, mul_one]
      have ht1_ne : ((t - 1 : ℕ) : ℝ) ≠ 0 := by rw [← hi_eq]; exact hi_pos.ne'
      rw [hi_eq]
      field_simp [hi1_pos.ne', ht1_ne]
    · simp only [ht_eq, ↓reduceIte, hilt, sub_sub_cancel]
      field_simp [hi_pos.ne', hi1_pos.ne']

private lemma thresholdVec_feasible {n t : ℕ} (ht1 : 1 ≤ t) :
    secretaryLPFeasible n (thresholdVec n t) := by
  refine ⟨thresholdVec_nonneg n t, fun i => ?_⟩
  by_cases hi : i.val + 1 < t
  · unfold secretaryLPBound
    rw [sum_thresholdVec_prefix ht1 i.val (Nat.le_of_lt i.isLt)]
    unfold thresholdVec
    have hilt : i.val < t := by omega
    simp only [hi, hilt, ↓reduceIte, sub_zero, mul_one]
    positivity
  · exact le_of_eq (thresholdVec_tight ht1 i (not_lt.mp hi))

private lemma thresholdVec_objective {n t : ℕ} (hn : 0 < n) (ht1 : 1 ≤ t) (htn : t ≤ n) :
    secretaryLPObjective n (thresholdVec n t) = thresholdVal n t := by
  unfold secretaryLPObjective thresholdVal
  by_cases ht_eq : t ≤ 1
  · have ht_is_one : t = 1 := by omega
    subst ht_is_one
    simp only [le_refl, ↓reduceIte]
    rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
    · simp [thresholdVec]
    · intro b _ hb
      have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
      simp [thresholdVec, hb0]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [ht_eq, ↓reduceIte]
    have hsum :
        (∑ i : Fin n, ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) * thresholdVec n t i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => t - 1 ≤ i.val),
            ((t - 1 : ℕ) : ℝ) / (n : ℝ) * (1 / (i.val : ℝ)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => t - 1 ≤ i.val)]
      have hzero :
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ t - 1 ≤ i.val),
            ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) * thresholdVec n t i) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hilt : i.val + 1 < t := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          omega
        simp [thresholdVec, hilt]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hnot : ¬ i.val + 1 < t := by omega
      have hi_pos : ((i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hn_pos : (n : ℝ) ≠ 0 := by positivity
      have hival : (i.val : ℝ) ≠ 0 := by exact_mod_cast (by omega : i.val ≠ 0)
      unfold thresholdVec
      simp only [hnot, ↓reduceIte, ht_eq]
      field_simp [hi_pos, hn_pos, hival]
    rw [hsum, ← Finset.mul_sum]
    congr 1
    unfold tailHarmonic
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_Ico.mpr ⟨hi, i.isLt⟩
    · intro a _ b _ hab
      exact Fin.ext hab
    · intro m hm
      rcases Finset.mem_Ico.mp hm with ⟨hm1, hm2⟩
      exact ⟨⟨m, hm2⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hm1, rfl⟩
    · intro i _; rfl

/-- Backward-induction identity for the Buchbinder--Jain--Singh dual multipliers
`s_k = 1 - tailHarmonic n k`: `k * s_k + ∑_{i = k + 1}^n s_i = k`. -/
private lemma dual_coeff_identity {n : ℕ} (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (k : ℝ) * (1 - tailHarmonic n k) +
      ∑ i ∈ Finset.Ico (k + 1) (n + 1), (1 - tailHarmonic n i) = (k : ℝ) := by
  have hstep : ∀ d : ℕ, d ≤ n - 1 →
      ((n - d : ℕ) : ℝ) * (1 - tailHarmonic n (n - d)) +
        ∑ i ∈ Finset.Ico (n - d + 1) (n + 1), (1 - tailHarmonic n i) = ((n - d : ℕ) : ℝ) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp [tailHarmonic_self]
    | succ d ih =>
      intro hd
      have h1 : n - (d + 1) + 1 = n - d := by omega
      have hlt : n - (d + 1) < n := by omega
      have hlt1 : n - d < n + 1 := by omega
      have hpos : ((n - (d + 1) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - (d + 1) ≠ 0)
      rw [h1, Finset.sum_eq_sum_Ico_succ_bot hlt1]
      have hih := ih (by omega)
      have hth := tailHarmonic_succ hlt
      rw [h1] at hth
      have hcast : ((n - d : ℕ) : ℝ) = ((n - (d + 1) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : n - d = n - (d + 1) + 1)
      rw [hth]
      have hmul : ((n - (d + 1) : ℕ) : ℝ) * (1 / ((n - (d + 1) : ℕ) : ℝ)) = 1 := by
        field_simp [hpos]
      rw [hcast] at hih
      linarith
  have hd : n - k ≤ n - 1 := by omega
  have hnk : n - (n - k) = k := by omega
  simpa [hnk] using hstep (n - k) hd

/-- Dual certificate: every feasible LP vector has objective at most `thresholdVal n (t*(n))`. -/
private lemma secretaryLPObjective_le_opt {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : secretaryLPFeasible n x) :
    secretaryLPObjective n x ≤ thresholdVal n (optThreshold n hn) := by
  set t := optThreshold n hn
  have ht1 : 1 ≤ t := optThreshold_ge_one hn
  have htn : t ≤ n := optThreshold_le hn
  have hth_le : tailHarmonic n t ≤ 1 := tailHarmonic_optThreshold_le hn
  let s : ℕ → ℝ := fun k => 1 - tailHarmonic n k
  have hs_nonneg : ∀ k, t ≤ k → 0 ≤ s k := fun k hk => by
    dsimp only [s]
    linarith [tailHarmonic_antitone (n := n) hk]
  let α : Fin n → ℝ := fun i => if t ≤ i.val + 1 then s (i.val + 1) / (n : ℝ) else 0
  have hα_nonneg : ∀ i : Fin n, 0 ≤ α i := fun i => by
    dsimp only [α]
    split_ifs with h
    · exact div_nonneg (hs_nonneg _ h) (Nat.cast_nonneg n)
    · exact le_rfl
  have hconstr : ∀ i : Fin n,
      ((i.val + 1 : ℕ) : ℝ) * x i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), x j ≤ 1 := by
    intro i
    have hi := hx.2 i
    unfold secretaryLPBound at hi
    have hipos : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hi hipos.le
    rw [← mul_assoc, mul_one_div_cancel hipos.ne', one_mul] at hmul
    linarith
  have hweighted :
      ∑ i : Fin n, α i * (((i.val + 1 : ℕ) : ℝ) * x i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), x j) ≤
      ∑ i : Fin n, α i :=
    Finset.sum_le_sum fun i _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hconstr i) (hα_nonneg i)
  have hlhs_eq :
      (∑ i : Fin n, α i * (((i.val + 1 : ℕ) : ℝ) * x i +
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), x j)) =
      ∑ j : Fin n,
        (((j.val + 1 : ℕ) : ℝ) * α j +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => j.val < i.val), α i) * x j := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    have hswap :
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), α i * x j) =
        ∑ j : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin n => j.val < i.val), α i * x j := by
      simp_rw [Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]
    ring
  have hsum_α : (∑ i : Fin n, α i) = thresholdVal n t := by
    have h1 : (∑ i : Fin n, α i) = (∑ k ∈ Finset.Ico t (n + 1), s k) / (n : ℝ) := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
      trans (∑ i ∈ Finset.univ.filter (fun i : Fin n => t ≤ i.val + 1), s (i.val + 1) * (n : ℝ)⁻¹)
      · rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => t ≤ i.val + 1)]
        have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ t ≤ i.val + 1), α i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [α, hi]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp [α, hi, div_eq_mul_inv]
      · refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_Ico.mpr ⟨hi, Nat.succ_le_succ i.isLt⟩
        · intro a _ b _ hab
          exact Fin.ext (Nat.succ.inj hab)
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro i _; rfl
    rw [h1]
    have hid := dual_coeff_identity t ht1 htn
    have hsplit : ∑ k ∈ Finset.Ico t (n + 1), s k =
        s t + ∑ k ∈ Finset.Ico (t + 1) (n + 1), s k :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega : t < n + 1) s
    have hsum_s : ∑ k ∈ Finset.Ico t (n + 1), s k =
        1 + ((t - 1 : ℕ) : ℝ) * tailHarmonic n t := by
      have htcast : (t : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : t = (t - 1) + 1)
      dsimp only [s] at hsplit ⊢
      rw [htcast] at hid
      linarith
    rw [hsum_s]
    unfold thresholdVal
    by_cases ht_eq : t ≤ 1
    · have ht_one : t = 1 := by omega
      simp [ht_one]
    · simp only [ht_eq, ↓reduceIte]
      have hth_pred := tailHarmonic_succ (by omega : t - 1 < n)
      rw [show t - 1 + 1 = t by omega] at hth_pred
      have ht1_ne : ((t - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : t - 1 ≠ 0)
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      rw [hth_pred]
      field_simp [ht1_ne, hn_ne]
  have hobj_le :
      secretaryLPObjective n x ≤
      ∑ j : Fin n,
        (((j.val + 1 : ℕ) : ℝ) * α j +
          ∑ i ∈ Finset.univ.filter (fun i : Fin n => j.val < i.val), α i) * x j := by
    unfold secretaryLPObjective
    refine Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hx.1 j)
    by_cases hj : t ≤ j.val + 1
    · have htail :
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => j.val < i.val), α i) =
            (∑ k ∈ Finset.Ico (j.val + 2) (n + 1), s k) / (n : ℝ) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_bij (fun i _ => i.val + 1) ?_ ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_Ico.mpr ⟨by omega, Nat.succ_le_succ i.isLt⟩
        · intro a _ b _ hab
          exact Fin.ext (Nat.succ.inj hab)
        · intro k hk
          rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
          refine ⟨⟨k - 1, by omega⟩, ?_, by dsimp; omega⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp [α, show t ≤ i.val + 1 by omega, div_eq_mul_inv]
      have hid := dual_coeff_identity (j.val + 1) (Nat.succ_pos _) (Nat.succ_le_of_lt j.isLt)
      rw [htail]
      simp only [α, hj, ↓reduceIte]
      dsimp only [s] at hid ⊢
      have heq : ((j.val + 1 : ℕ) : ℝ) * ((1 - tailHarmonic n (j.val + 1)) / (n : ℝ)) +
          (∑ k ∈ Finset.Ico (j.val + 1 + 1) (n + 1), (1 - tailHarmonic n k)) / (n : ℝ) =
          ((j.val + 1 : ℕ) : ℝ) / (n : ℝ) := by
        rw [← mul_div_assoc, ← add_div, hid]
      exact ge_of_eq heq
    · have htail : (∑ i ∈ Finset.univ.filter (fun i : Fin n => j.val < i.val), α i) =
          ∑ i : Fin n, α i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => j.val < i.val)]
        have hz : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ j.val < i.val), α i) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp [α, show ¬ t ≤ i.val + 1 by omega]
        rw [hz, add_zero]
      simp only [α, hj, ↓reduceIte, mul_zero, zero_add]
      rw [htail, hsum_α]
      have ht_gt : 1 < t := by omega
      have hth_gt := one_lt_tailHarmonic_optThreshold_pred hn ht_gt
      unfold thresholdVal
      simp only [show ¬ t ≤ 1 by omega, ↓reduceIte]
      have hj_le : ((j.val + 1 : ℕ) : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j.val + 1 ≤ t - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : ((j.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ ((t - 1 : ℕ) : ℝ) / (n : ℝ) :=
        div_le_div_of_nonneg_right hj_le hn_pos.le
      have h2 : ((t - 1 : ℕ) : ℝ) / (n : ℝ) ≤
          ((t - 1 : ℕ) : ℝ) / (n : ℝ) * tailHarmonic n (t - 1) := by
        have hpos : 0 ≤ ((t - 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
        nlinarith
      exact h1.trans h2
  linarith

private lemma secretaryLPValue_eq_opt {n : ℕ} (hn : 0 < n) :
    secretaryLPValue n = thresholdVal n (optThreshold n hn) := by
  unfold secretaryLPValue
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨thresholdVal n (optThreshold n hn), thresholdVec n (optThreshold n hn),
        thresholdVec_feasible (optThreshold_ge_one hn),
        thresholdVec_objective hn (optThreshold_ge_one hn) (optThreshold_le hn)⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact secretaryLPObjective_le_opt hn hx
  · refine le_csSup ?_ ?_
    · exact ⟨thresholdVal n (optThreshold n hn), by
        rintro _ ⟨x, hx, rfl⟩; exact secretaryLPObjective_le_opt hn hx⟩
    · exact ⟨thresholdVec n (optThreshold n hn),
        thresholdVec_feasible (optThreshold_ge_one hn),
        thresholdVec_objective hn (optThreshold_ge_one hn) (optThreshold_le hn)⟩

end LP

section Asymptotics

private lemma log_le_tailHarmonic {a n : ℕ} (ha : 1 ≤ a) (han : a ≤ n) :
    Real.log ((n : ℝ) / (a : ℝ)) ≤ tailHarmonic n a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le han with h | hlt
    · rw [← h, tailHarmonic_self]
      have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
      rw [div_self ha_ne, Real.log_one]
    · have han' : a ≤ n := Nat.le_of_lt_succ hlt
      have hih := ih han'
      have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hsum : tailHarmonic (n + 1) a = tailHarmonic n a + 1 / (n : ℝ) := by
        unfold tailHarmonic
        rw [Finset.sum_Ico_succ_top han']
      have hlog_step : Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ≤ 1 / (n : ℝ) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        have heq : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) - 1 = 1 / (n : ℝ) := by
          push_cast
          field_simp [hn_pos.ne']
          ring
        linarith
      have hlog_add :
          Real.log (((n + 1 : ℕ) : ℝ) / (a : ℝ)) =
            Real.log ((n : ℝ) / (a : ℝ)) + Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← Real.log_mul (div_pos hn_pos ha_pos).ne' (div_pos hn1_pos hn_pos).ne']
        congr 1
        field_simp [ha_pos.ne', hn_pos.ne']
      linarith

private lemma tailHarmonic_le_log {a n : ℕ} (ha : 2 ≤ a) (han : a ≤ n) :
    tailHarmonic n a ≤ Real.log (((n - 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le han with h | hlt
    · rw [← h, tailHarmonic_self]
      have ha1_ne : ((a - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : a - 1 ≠ 0)
      rw [div_self ha1_ne, Real.log_one]
    · have han' : a ≤ n := Nat.le_of_lt_succ hlt
      have hih := ih han'
      have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hsum : tailHarmonic (n + 1) a = tailHarmonic n a + 1 / (n : ℝ) := by
        unfold tailHarmonic
        rw [Finset.sum_Ico_succ_top han']
      have hlog_step : 1 / (n : ℝ) ≤ Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
        have hcast' : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast (by omega : n - 1 + 1 = n)
        have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by linarith
        have hinv : Real.log (((n - 1 : ℕ) : ℝ) / (n : ℝ)) =
            -Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        have heq : ((n - 1 : ℕ) : ℝ) / (n : ℝ) - 1 = -(1 / (n : ℝ)) := by
          rw [hcast]
          field_simp [hn_pos.ne']
          ring
        linarith
      have hlog_add :
          Real.log ((n : ℝ) / ((a - 1 : ℕ) : ℝ)) =
            Real.log (((n - 1 : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ)) +
              Real.log ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
        rw [← Real.log_mul (div_pos hn1_pos ha1_pos).ne' (div_pos hn_pos hn1_pos).ne']
        congr 1
        field_simp [ha1_pos.ne', hn1_pos.ne']
      rw [hsum, Nat.add_sub_cancel]
      linarith

private lemma tendsto_secretaryLPValue :
    Tendsto (fun k : ℕ => secretaryLPValue (k + 1)) atTop (nhds (1 / Real.exp 1)) := by
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hlow_lim : Tendsto (fun k : ℕ => 1 / Real.exp 1 - 1 / ((k + 1 : ℕ) : ℝ))
      atTop (nhds (1 / Real.exp 1)) := by
    have hinv : Tendsto (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have hnat : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hnat
    simpa using tendsto_const_nhds.sub hinv
  let r : ℕ → ℝ := fun k => 1 / (((k + 1 : ℕ) : ℝ) / Real.exp 1 - 1)
  have hr_lim : Tendsto r atTop (nhds 0) := by
    have hnat : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / Real.exp 1 - 1) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ) / Real.exp 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_div_const he_pos
      simpa only [sub_eq_add_neg] using h1.atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
    simpa only [r, Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hnat
  have hup_lim : Tendsto (fun k : ℕ => (1 / Real.exp 1) * Real.exp (r k) * (1 + r k))
      atTop (nhds (1 / Real.exp 1)) := by
    have h1 : Tendsto (fun k => Real.exp (r k)) atTop (nhds 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using
        (Real.continuous_exp.tendsto 0).comp hr_lim
    have h2 : Tendsto (fun k => 1 + r k) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add hr_lim
    simpa using (tendsto_const_nhds.mul h1).mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with k hk
    set n := k + 1
    have hn : 0 < n := Nat.succ_pos k
    rw [secretaryLPValue_eq_opt hn]
    set t := optThreshold n hn
    have ht1 : 1 ≤ t := optThreshold_ge_one hn
    have htn : t ≤ n := optThreshold_le hn
    have hth_le : tailHarmonic n t ≤ 1 := tailHarmonic_optThreshold_le hn
    have ht_ge_div : (n : ℝ) / Real.exp 1 ≤ (t : ℝ) := by
      have hlog := (log_le_tailHarmonic ht1 htn).trans hth_le
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hexp : (n : ℝ) / (t : ℝ) ≤ Real.exp 1 := by
        rw [← Real.exp_log (div_pos hn_pos ht_pos)]
        exact Real.exp_le_exp.mpr hlog
      rw [div_le_iff₀ he_pos]
      rw [div_le_iff₀ ht_pos] at hexp
      linarith
    have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht_eq : t = 1 := by omega
      have h5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 5 ≤ n)
      have : (5 : ℝ) / Real.exp 1 ≤ 1 := by
        calc (5 : ℝ) / Real.exp 1 ≤ (n : ℝ) / Real.exp 1 := div_le_div_of_nonneg_right h5 he_pos.le
          _ ≤ (t : ℝ) := ht_ge_div
          _ = 1 := by simp [ht_eq]
      rw [div_le_one he_pos] at this
      linarith
    have hth_gt := one_lt_tailHarmonic_optThreshold_pred hn (by omega)
    unfold thresholdVal
    simp only [show ¬ t ≤ 1 by omega, ↓reduceIte]
    have hcast' : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
      exact_mod_cast (by omega : t - 1 + 1 = t)
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfrac : 1 / Real.exp 1 - 1 / (n : ℝ) ≤ ((t - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [hcast, sub_div, sub_le_sub_iff_right, div_le_div_iff₀ he_pos hn_pos, one_mul]
      rw [div_le_iff₀ he_pos] at ht_ge_div
      linarith
    have hpos : 0 ≤ ((t - 1 : ℕ) : ℝ) / (n : ℝ) := by positivity
    nlinarith
  · filter_upwards [eventually_ge_atTop 9] with k hk
    set n := k + 1
    have hn : 0 < n := Nat.succ_pos k
    rw [secretaryLPValue_eq_opt hn]
    set t := optThreshold n hn
    have ht1 : 1 ≤ t := optThreshold_ge_one hn
    have htn : t ≤ n := optThreshold_le hn
    have hth_le : tailHarmonic n t ≤ 1 := tailHarmonic_optThreshold_le hn
    have ht_ge_div : (n : ℝ) / Real.exp 1 ≤ (t : ℝ) := by
      have hlog := (log_le_tailHarmonic ht1 htn).trans hth_le
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hexp : (n : ℝ) / (t : ℝ) ≤ Real.exp 1 := by
        rw [← Real.exp_log (div_pos hn_pos ht_pos)]
        exact Real.exp_le_exp.mpr hlog
      rw [div_le_iff₀ he_pos]
      rw [div_le_iff₀ ht_pos] at hexp
      linarith
    have he_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 10 ≤ n)
    have ht2 : 2 ≤ t := by
      by_contra hlt
      have ht_eq : t = 1 := by omega
      have : (10 : ℝ) / Real.exp 1 ≤ 1 := by
        calc (10 : ℝ) / Real.exp 1 ≤ (n : ℝ) / Real.exp 1 :=
              div_le_div_of_nonneg_right h10 he_pos.le
          _ ≤ (t : ℝ) := ht_ge_div
          _ = 1 := by simp [ht_eq]
      rw [div_le_one he_pos] at this
      linarith
    have hcast' : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
      exact_mod_cast (by omega : t - 1 + 1 = t)
    have hcast : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by linarith
    have hdenom_pos : 0 < (n : ℝ) / Real.exp 1 - 1 := by
      have : (3 : ℝ) < (n : ℝ) / Real.exp 1 := by
        rw [lt_div_iff₀ he_pos]
        linarith
      linarith
    have ht1_ge : (n : ℝ) / Real.exp 1 - 1 ≤ ((t - 1 : ℕ) : ℝ) := by linarith
    have ht1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := lt_of_lt_of_le hdenom_pos ht1_ge
    have hinv_le : 1 / ((t - 1 : ℕ) : ℝ) ≤ r k := by
      dsimp only [r]
      exact one_div_le_one_div_of_le hdenom_pos ht1_ge
    -- `tailHarmonic n (t - 1) = 1 / (t - 1) + tailHarmonic n t ≤ 1 + 1 / (t - 1)`
    have hth_pred_eq : tailHarmonic n (t - 1) = 1 / ((t - 1 : ℕ) : ℝ) + tailHarmonic n t := by
      have h := tailHarmonic_succ (by omega : t - 1 < n)
      rwa [show t - 1 + 1 = t by omega] at h
    have hth_pred_le : tailHarmonic n (t - 1) ≤ 1 + r k := by linarith
    -- Also `1 < tailHarmonic n (t - 1) ≤ 1 / (t - 1) + log (n / (t - 1))`
    have hth_gt := one_lt_tailHarmonic_optThreshold_pred hn (by omega)
    have hth_log : tailHarmonic n t ≤ Real.log ((n : ℝ) / ((t - 1 : ℕ) : ℝ)) := by
      have h1 := tailHarmonic_le_log ht2 htn
      have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      refine h1.trans (Real.log_le_log (div_pos hpos ht1_pos) ?_)
      exact div_le_div_of_nonneg_right (by exact_mod_cast (Nat.sub_le n 1)) ht1_pos.le
    have hlog_gt : 1 - r k < Real.log ((n : ℝ) / ((t - 1 : ℕ) : ℝ)) := by linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfrac_le : ((t - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (1 / Real.exp 1) * Real.exp (r k) := by
      have hexp : Real.exp (1 - r k) < (n : ℝ) / ((t - 1 : ℕ) : ℝ) := by
        rw [← Real.exp_log (div_pos hn_pos ht1_pos)]
        exact Real.exp_lt_exp.mpr hlog_gt
      have hinv : ((t - 1 : ℕ) : ℝ) / (n : ℝ) ≤ (Real.exp (1 - r k))⁻¹ := by
        rw [← inv_div]
        exact inv_anti₀ (Real.exp_pos _) hexp.le
      have hexp_eq : (Real.exp (1 - r k))⁻¹ = (1 / Real.exp 1) * Real.exp (r k) := by
        rw [← Real.exp_neg, neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_neg, one_div, mul_comm]
      linarith
    unfold thresholdVal
    simp only [show ¬ t ≤ 1 by omega, ↓reduceIte]
    have hth_nonneg : 0 ≤ tailHarmonic n (t - 1) := by linarith
    have hr_nonneg : 0 ≤ 1 + r k := by linarith
    exact mul_le_mul hfrac_le hth_pred_le hth_nonneg (by positivity)

end Asymptotics

section Combinatorics

/-- Permutation of `Fin n` mapping `A` order-preservingly onto `B` and `Aᶜ` order-preservingly
onto `Bᶜ`, for subsets `A, B ⊆ Fin n` of equal cardinality `k`. -/
private def subsetOrderPerm {n k : ℕ} (A B : Finset (Fin n)) (hA : A.card = k) (hB : B.card = k) :
    Equiv.Perm (Fin n) :=
  let hAc : Aᶜ.card = n - k := by
    have := A.card_compl
    simp only [Fintype.card_fin] at this
    omega
  let hBc : Bᶜ.card = n - k := by
    have := B.card_compl
    simp only [Fintype.card_fin] at this
    omega
  let eA := A.orderIsoOfFin hA
  let eB := B.orderIsoOfFin hB
  let eAc := Aᶜ.orderIsoOfFin hAc
  let eBc := Bᶜ.orderIsoOfFin hBc
  { toFun := fun x =>
      if hx : x ∈ A then (eB (eA.symm ⟨x, hx⟩)).1
      else (eBc (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).1
    invFun := fun y =>
      if hy : y ∈ B then (eA (eB.symm ⟨y, hy⟩)).1
      else (eAc (eBc.symm ⟨y, Finset.mem_compl.mpr hy⟩)).1
    left_inv := fun x => by
      by_cases hx : x ∈ A
      · have hmem : (eB (eA.symm ⟨x, hx⟩)).1 ∈ B := (eB _).2
        simp [hx, hmem]
      · have hmem : (eBc (eAc.symm ⟨x, Finset.mem_compl.mpr hx⟩)).1 ∉ B :=
          Finset.mem_compl.mp (eBc _).2
        simp [hx, hmem]
    right_inv := fun y => by
      by_cases hy : y ∈ B
      · have hmem : (eA (eB.symm ⟨y, hy⟩)).1 ∈ A := (eA _).2
        simp [hy, hmem]
      · have hmem : (eAc (eBc.symm ⟨y, Finset.mem_compl.mpr hy⟩)).1 ∉ A :=
          Finset.mem_compl.mp (eAc _).2
        simp [hy, hmem] }

private lemma subsetOrderPerm_mem {n k : ℕ} (A B : Finset (Fin n)) (hA : A.card = k)
    (hB : B.card = k) {x : Fin n} :
    subsetOrderPerm A B hA hB x ∈ B ↔ x ∈ A := by
  unfold subsetOrderPerm
  dsimp only [Equiv.coe_fn_mk]
  by_cases hx : x ∈ A
  · simp [hx]
  · simp only [hx, ↓reduceDIte, iff_false]
    exact Finset.mem_compl.mp (Bᶜ.orderIsoOfFin _ _).2

private lemma subsetOrderPerm_lt_iff {n k : ℕ} (A B : Finset (Fin n)) (hA : A.card = k)
    (hB : B.card = k) {x y : Fin n} (hx : x ∈ A) (hy : y ∈ A) :
    subsetOrderPerm A B hA hB x < subsetOrderPerm A B hA hB y ↔ x < y := by
  unfold subsetOrderPerm
  dsimp only [Equiv.coe_fn_mk]
  simp only [hx, hy, ↓reduceDIte]
  change (B.orderIsoOfFin hB ((A.orderIsoOfFin hA).symm ⟨x, hx⟩)) <
    (B.orderIsoOfFin hB ((A.orderIsoOfFin hA).symm ⟨y, hy⟩)) ↔ x < y
  rw [(B.orderIsoOfFin hB).lt_iff_lt, (A.orderIsoOfFin hA).symm.lt_iff_lt]
  rfl

/-- The `(i + 1)`-element set of ranks appearing in positions `0, ..., i`. -/
private def prefixRankSet {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.image fun j : Fin (i.val + 1) => σ (j.castLE (Nat.succ_le_of_lt i.isLt))

private lemma card_prefixRankSet {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n)) :
    (prefixRankSet i σ).card = i.val + 1 := by
  unfold prefixRankSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (congrArg Fin.val (Fin.castLE_injective _ (σ.injective hab)))

private lemma mem_prefixRankSet {n : ℕ} (i : Fin n) (σ : Equiv.Perm (Fin n))
    (j : Fin (i.val + 1)) :
    σ (j.castLE (Nat.succ_le_of_lt i.isLt)) ∈ prefixRankSet i σ :=
  Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- Combinatorial Lemma A: if `P` depends only on the relative order of `σ 0, ..., σ i` and
implies `i` is a prefix maximum, then the fraction of `P`-permutations where `i` is the global
maximum is `(i + 1) / n`. -/
private lemma card_globalMax_mul_eq {n : ℕ} (hn : 0 < n) (i : Fin n)
    (P : Equiv.Perm (Fin n) → Prop) [DecidablePred P]
    (hP_inv : ∀ σ τ : Equiv.Perm (Fin n),
      (∀ j k : Fin (i.val + 1),
        σ (j.castLE (Nat.succ_le_of_lt i.isLt)) < σ (k.castLE (Nat.succ_le_of_lt i.isLt)) ↔
        τ (j.castLE (Nat.succ_le_of_lt i.isLt)) < τ (k.castLE (Nat.succ_le_of_lt i.isLt))) →
      (P σ ↔ P τ))
    (hP_rec : ∀ σ, P σ → ∀ j : Fin n, j.val ≤ i.val → σ j ≤ σ i) :
    n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        P σ ∧ ∀ j : Fin n, σ j ≤ σ i).card =
      (i.val + 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P σ).card := by
  let top : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
  have htop_max : ∀ x : Fin n, x ≤ top := fun x => by
    change x.val ≤ n - 1
    omega
  -- Every `B ∈ powersetCard (i + 1) univ` has the same number of `P`-permutations with
  -- `prefixRankSet i σ = B`.
  let fiber (B : Finset (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => P σ ∧ prefixRankSet i σ = B
  have hfiber_eq : ∀ A B : Finset (Fin n), (hA : A.card = i.val + 1) →
      (hB : B.card = i.val + 1) → (fiber A).card = (fiber B).card := by
    intro A B hA hB
    let π := subsetOrderPerm A B hA hB
    refine Finset.card_bij (fun σ _ => π * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rcases hσ with ⟨hPσ, hset⟩
      refine ⟨?_, ?_⟩
      · refine (hP_inv σ (π * σ) fun j k => ?_).mp hPσ
        have hj : σ (j.castLE (Nat.succ_le_of_lt i.isLt)) ∈ A := hset ▸ mem_prefixRankSet i σ j
        have hk : σ (k.castLE (Nat.succ_le_of_lt i.isLt)) ∈ A := hset ▸ mem_prefixRankSet i σ k
        exact (subsetOrderPerm_lt_iff A B hA hB hj hk).symm
      · ext y
        simp only [prefixRankSet, Finset.mem_image, Finset.mem_univ, true_and,
          Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨j, rfl⟩
          exact (subsetOrderPerm_mem A B hA hB).mpr (hset ▸ mem_prefixRankSet i σ j)
        · intro hy
          have hmemA : π.symm y ∈ A := by
            have h := (subsetOrderPerm_mem A B hA hB (x := π.symm y)).mp
            exact h (by simpa [π] using hy)
          rw [← hset] at hmemA
          rcases Finset.mem_image.mp hmemA with ⟨j, _, hj⟩
          exact ⟨j, by rw [hj, Equiv.apply_symm_apply]⟩
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      rcases hτ with ⟨hPτ, hset⟩
      refine ⟨π⁻¹ * τ, ?_, by simp⟩
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      have hπinv : π⁻¹ = subsetOrderPerm B A hB hA := by
        ext x; rfl
      refine ⟨?_, ?_⟩
      · refine (hP_inv τ (π⁻¹ * τ) fun j k => ?_).mp hPτ
        rw [hπinv]
        have hj : τ (j.castLE (Nat.succ_le_of_lt i.isLt)) ∈ B := hset ▸ mem_prefixRankSet i τ j
        have hk : τ (k.castLE (Nat.succ_le_of_lt i.isLt)) ∈ B := hset ▸ mem_prefixRankSet i τ k
        exact (subsetOrderPerm_lt_iff B A hB hA hj hk).symm
      · ext x
        simp only [prefixRankSet, Finset.mem_image, Finset.mem_univ, true_and,
          Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨j, rfl⟩
          rw [hπinv]
          exact (subsetOrderPerm_mem B A hB hA).mpr (hset ▸ mem_prefixRankSet i τ j)
        · intro hx
          have hmemB : π x ∈ B := (subsetOrderPerm_mem A B hA hB).mpr hx
          rw [← hset] at hmemB
          rcases Finset.mem_image.mp hmemB with ⟨j, _, hj⟩
          exact ⟨j, by rw [hj]; simp⟩
  let A₀ : Finset (Fin n) := Finset.univ.image fun j : Fin (i.val + 1) =>
    j.castLE (Nat.succ_le_of_lt i.isLt)
  have hA₀ : A₀.card = i.val + 1 := by
    rw [Finset.card_image_of_injective _ (Fin.castLE_injective _)]
    simp
  set c := (fiber A₀).card
  let pow := Finset.powersetCard (i.val + 1) (Finset.univ : Finset (Fin n))
  -- Total `P`-count = `c * n.choose (i + 1)`
  have htotal : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P σ).card =
      c * n.choose (i.val + 1) := by
    have hbi : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => P σ) =
        pow.biUnion fiber := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, pow,
        Finset.mem_powersetCard, Finset.subset_univ, fiber]
      constructor
      · intro hPσ
        exact ⟨prefixRankSet i σ, card_prefixRankSet i σ, hPσ, rfl⟩
      · rintro ⟨_, _, hPσ, _⟩
        exact hPσ
    rw [hbi, Finset.card_biUnion]
    · have hconst : ∑ B ∈ pow, (fiber B).card = ∑ _B ∈ pow, c :=
        Finset.sum_congr rfl fun B hB =>
          (hfiber_eq A₀ B hA₀ (Finset.mem_powersetCard.mp hB).2).symm
      rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_comm]
    · intro B₁ _ B₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  -- Global-max `P`-count = `c * (n - 1).choose i`
  have hmax : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      P σ ∧ ∀ j : Fin n, σ j ≤ σ i).card = c * (n - 1).choose i.val := by
    let powTop := pow.filter fun B => top ∈ B
    have hbi : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        P σ ∧ ∀ j : Fin n, σ j ≤ σ i) = powTop.biUnion fiber := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, powTop, pow,
        Finset.mem_powersetCard, Finset.subset_univ, fiber]
      constructor
      · rintro ⟨hPσ, hglob⟩
        have hge : top ≤ σ i := by simpa using hglob (σ.symm top)
        have htop_eq : σ i = top := le_antisymm (htop_max _) hge
        refine ⟨prefixRankSet i σ, ⟨card_prefixRankSet i σ, ?_⟩, hPσ, rfl⟩
        rw [← htop_eq]
        exact mem_prefixRankSet i σ ⟨i.val, Nat.lt_succ_self _⟩
      · rintro ⟨B, ⟨_, htopB⟩, hPσ, rfl⟩
        refine ⟨hPσ, fun j => ?_⟩
        rcases Finset.mem_image.mp htopB with ⟨k, _, hk⟩
        have hle : top ≤ σ i := by
          rw [← hk]
          exact hP_rec σ hPσ _ (Nat.le_of_lt_succ k.isLt)
        exact (htop_max (σ j)).trans hle
    rw [hbi, Finset.card_biUnion]
    · have hconst : ∑ B ∈ powTop, (fiber B).card = ∑ _B ∈ powTop, c :=
        Finset.sum_congr rfl fun B hB =>
          (hfiber_eq A₀ B hA₀ (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2).symm
      have hcardTop : powTop.card = (n - 1).choose i.val := by
        have hbij : powTop.card =
            (Finset.powersetCard i.val ((Finset.univ : Finset (Fin n)).erase top)).card := by
          refine Finset.card_bij (fun B _ => B.erase top) ?_ ?_ ?_
          · intro B hB
            simp only [powTop, pow, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.subset_univ, true_and] at hB ⊢
            exact ⟨fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ _⟩,
              by rw [Finset.card_erase_of_mem hB.2, hB.1]; omega⟩
          · intro B₁ hB₁ B₂ hB₂ heq
            have h1 := (Finset.mem_filter.mp hB₁).2
            have h2 := (Finset.mem_filter.mp hB₂).2
            rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
          · intro S hS
            simp only [Finset.mem_powersetCard] at hS
            have hnot : top ∉ S := fun h => (Finset.mem_erase.mp (hS.1 h)).1 rfl
            refine ⟨insert top S, ?_, Finset.erase_insert hnot⟩
            simp only [powTop, pow, Finset.mem_filter, Finset.mem_powersetCard,
              Finset.subset_univ, true_and, Finset.mem_insert, true_or, and_true]
            rw [Finset.card_insert_of_notMem hnot, hS.2]
        rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      rw [hconst, Finset.sum_const, hcardTop, smul_eq_mul, mul_comm]
    · intro B₁ _ B₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  rw [hmax, htotal]
  have hch := Nat.add_one_mul_choose_eq (n - 1) i.val
  have hnsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hnsub] at hch
  calc n * (c * (n - 1).choose i.val) = c * (n * (n - 1).choose i.val) := by ring
    _ = c * (n.choose (i.val + 1) * (i.val + 1)) := by rw [hch]
    _ = (i.val + 1) * (c * n.choose (i.val + 1)) := by ring

/-- Permutation of `Fin (m + 1)` sending `Fin.last m` to `k` and preserving order on `0..m-1`. -/
private def lastToK {m : ℕ} (k : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) where
  toFun x :=
    if hx : x.val < k.val then x
    else if hx' : x.val < m then ⟨x.val + 1, by omega⟩
    else k
  invFun y :=
    if hy : y.val < k.val then y
    else if hy' : y.val = k.val then Fin.last m
    else ⟨y.val - 1, by omega⟩
  left_inv x := by
    have hx := x.isLt
    have hk := k.isLt
    ext
    dsimp only
    by_cases h1 : x.val < k.val
    · simp [h1]
    · by_cases h2 : x.val < m
      · have h3 : ¬ x.val + 1 < k.val := by omega
        have h4 : x.val + 1 ≠ k.val := by omega
        simp [h1, h2, h3, h4]
      · simp [h1, h2]
        omega
  right_inv y := by
    have hy := y.isLt
    have hk := k.isLt
    ext
    dsimp only
    by_cases h1 : y.val < k.val
    · simp [h1]
    · by_cases h2 : y.val = k.val
      · have h3 : ¬ m < k.val := by omega
        simp [h2, h3]
      · have h3 : ¬ y.val - 1 < k.val := by omega
        have h4 : y.val - 1 < m := by omega
        simp [h1, h2, h3, h4]
        omega

private lemma lastToK_last {m : ℕ} (k : Fin (m + 1)) : lastToK k (Fin.last m) = k := by
  have hk := k.isLt
  have h1 : ¬ m < k.val := by omega
  ext
  change (if hx : (Fin.last m).val < k.val then Fin.last m
    else if hx' : (Fin.last m).val < m then ⟨(Fin.last m).val + 1, by omega⟩
    else k).val = k.val
  simp [h1]

private lemma lastToK_lt_iff {m : ℕ} (k x y : Fin (m + 1)) (hx : x.val < m) (hy : y.val < m) :
    lastToK k x < lastToK k y ↔ x < y := by
  rw [Fin.lt_def, Fin.lt_def]
  unfold lastToK
  dsimp only [Equiv.coe_fn_mk]
  split_ifs <;> (try dsimp only) <;> omega

/-- Conjugate `lastToK k` onto a subset `A ⊆ Fin n` of size `m + 1`, fixing `Aᶜ`. -/
private def rankShiftPerm {n m : ℕ} (A : Finset (Fin n)) (hA : A.card = m + 1)
    (k : Fin (m + 1)) : Equiv.Perm (Fin n) :=
  let e := A.orderIsoOfFin hA
  { toFun := fun x =>
      if hx : x ∈ A then (e (lastToK k (e.symm ⟨x, hx⟩))).1 else x
    invFun := fun y =>
      if hy : y ∈ A then (e ((lastToK k).symm (e.symm ⟨y, hy⟩))).1 else y
    left_inv := fun x => by
      by_cases hx : x ∈ A
      · have hmem : (e (lastToK k (e.symm ⟨x, hx⟩))).1 ∈ A := (e _).2
        simp [hx, hmem]
      · simp [hx]
    right_inv := fun y => by
      by_cases hy : y ∈ A
      · have hmem : (e ((lastToK k).symm (e.symm ⟨y, hy⟩))).1 ∈ A := (e _).2
        simp [hy, hmem]
      · simp [hy] }

private lemma rankShiftPerm_mem {n m : ℕ} (A : Finset (Fin n)) (hA : A.card = m + 1)
    (k : Fin (m + 1)) {x : Fin n} :
    rankShiftPerm A hA k x ∈ A ↔ x ∈ A := by
  unfold rankShiftPerm
  dsimp only [Equiv.coe_fn_mk]
  by_cases hx : x ∈ A
  · simp [hx]
  · simp [hx]

private lemma rankShiftPerm_apply_of_mem {n m : ℕ} (A : Finset (Fin n)) (hA : A.card = m + 1)
    (k : Fin (m + 1)) {x : Fin n} (hx : x ∈ A) :
    rankShiftPerm A hA k x =
      (A.orderIsoOfFin hA (lastToK k ((A.orderIsoOfFin hA).symm ⟨x, hx⟩))).1 := by
  unfold rankShiftPerm
  dsimp only [Equiv.coe_fn_mk]
  simp [hx]

/-- Combinatorial Lemma B: if `Q` depends only on the relative order of `σ 0, ..., σ (i - 1)`,
then the fraction of `Q`-permutations where `i` is a prefix maximum is `1 / (i + 1)`. -/
private lemma card_prefixMax_mul_eq {n : ℕ} (i : Fin n)
    (Q : Equiv.Perm (Fin n) → Prop) [DecidablePred Q]
    (hQ_inv : ∀ σ τ : Equiv.Perm (Fin n),
      (∀ j k : Fin i.val,
        σ (j.castLE (Nat.le_of_lt i.isLt)) < σ (k.castLE (Nat.le_of_lt i.isLt)) ↔
        τ (j.castLE (Nat.le_of_lt i.isLt)) < τ (k.castLE (Nat.le_of_lt i.isLt))) →
      (Q σ ↔ Q τ)) :
    (i.val + 1) * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        Q σ ∧ ∀ j : Fin n, j.val ≤ i.val → σ j ≤ σ i).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Q σ).card := by
  let Srec := Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
    Q σ ∧ ∀ j : Fin n, j.val ≤ i.val → σ j ≤ σ i
  let SQ := Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Q σ
  have hprod : (Srec ×ˢ (Finset.univ : Finset (Fin (i.val + 1)))).card = SQ.card := by
    refine Finset.card_bij
      (fun p _ => rankShiftPerm (prefixRankSet i p.1) (card_prefixRankSet i p.1) p.2 * p.1)
      ?_ ?_ ?_
    · rintro ⟨σ, k⟩ hp
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Srec, Finset.mem_filter,
        true_and] at hp
      rcases hp with ⟨hQσ, hrec⟩
      simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and]
      set A := prefixRankSet i σ
      have hA : A.card = i.val + 1 := card_prefixRankSet i σ
      let e := A.orderIsoOfFin hA
      have hlast : e.symm ⟨σ i, mem_prefixRankSet i σ ⟨i.val, Nat.lt_succ_self _⟩⟩ =
          Fin.last i.val := by
        apply le_antisymm (Fin.le_last _)
        have hmem := (e (Fin.last i.val)).2
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        have hle : (e (Fin.last i.val)).1 ≤ σ i := by
          rw [← hj]
          exact hrec _ (Nat.le_of_lt_succ j.isLt)
        exact e.le_symm_apply.mpr hle
      refine (hQ_inv σ _ fun j₁ j₂ => ?_).mp hQσ
      have hm1 : σ (j₁.castLE (Nat.le_of_lt i.isLt)) ∈ A :=
        mem_prefixRankSet i σ ⟨j₁.val, by omega⟩
      have hm2 : σ (j₂.castLE (Nat.le_of_lt i.isLt)) ∈ A :=
        mem_prefixRankSet i σ ⟨j₂.val, by omega⟩
      have hlt1 : (e.symm ⟨σ (j₁.castLE (Nat.le_of_lt i.isLt)), hm1⟩).val < i.val := by
        have hne : e.symm ⟨σ (j₁.castLE (Nat.le_of_lt i.isLt)), hm1⟩ ≠ Fin.last i.val := by
          rw [← hlast]
          intro heq
          have := σ.injective (congrArg Subtype.val (e.symm.injective heq))
          have hval := congrArg Fin.val this
          dsimp at hval; omega
        have := (e.symm ⟨σ (j₁.castLE (Nat.le_of_lt i.isLt)), hm1⟩).isLt
        have : (e.symm ⟨σ (j₁.castLE (Nat.le_of_lt i.isLt)), hm1⟩).val ≠ i.val := fun h =>
          hne (Fin.ext h)
        omega
      have hlt2 : (e.symm ⟨σ (j₂.castLE (Nat.le_of_lt i.isLt)), hm2⟩).val < i.val := by
        have hne : e.symm ⟨σ (j₂.castLE (Nat.le_of_lt i.isLt)), hm2⟩ ≠ Fin.last i.val := by
          rw [← hlast]
          intro heq
          have := σ.injective (congrArg Subtype.val (e.symm.injective heq))
          have hval := congrArg Fin.val this
          dsimp at hval; omega
        have := (e.symm ⟨σ (j₂.castLE (Nat.le_of_lt i.isLt)), hm2⟩).isLt
        have : (e.symm ⟨σ (j₂.castLE (Nat.le_of_lt i.isLt)), hm2⟩).val ≠ i.val := fun h =>
          hne (Fin.ext h)
        omega
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        rankShiftPerm_apply_of_mem A hA k hm1, rankShiftPerm_apply_of_mem A hA k hm2]
      change σ (j₁.castLE _) < σ (j₂.castLE _) ↔
        e (lastToK k (e.symm ⟨σ (j₁.castLE _), hm1⟩)) <
        e (lastToK k (e.symm ⟨σ (j₂.castLE _), hm2⟩))
      rw [e.lt_iff_lt, lastToK_lt_iff k _ _ hlt1 hlt2, e.symm.lt_iff_lt]
      rfl
    · rintro ⟨σ₁, k₁⟩ hp₁ ⟨σ₂, k₂⟩ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, and_true, Srec, Finset.mem_filter,
        true_and] at hp₁ hp₂
      have hset_eq : ∀ σ k,
          prefixRankSet i (rankShiftPerm (prefixRankSet i σ) (card_prefixRankSet i σ) k * σ) =
            prefixRankSet i σ := by
        intro σ k
        set A := prefixRankSet i σ
        have hA := card_prefixRankSet i σ
        set π := rankShiftPerm A hA k
        ext y
        constructor
        · intro hy
          rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
          rw [Equiv.Perm.mul_apply]
          exact (rankShiftPerm_mem A hA k).mpr (mem_prefixRankSet i σ j)
        · intro hy
          have hmemA : π.symm y ∈ A := by
            have h := (rankShiftPerm_mem A hA k (x := π.symm y)).mp
            exact h (by simpa [π] using hy)
          rcases Finset.mem_image.mp hmemA with ⟨j, _, hj⟩
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by rw [Equiv.Perm.mul_apply, hj,
            Equiv.apply_symm_apply]⟩
      have hA_eq : prefixRankSet i σ₁ = prefixRankSet i σ₂ := by
        rw [← hset_eq σ₁ k₁, heq, hset_eq σ₂ k₂]
      have hk_eq : k₁ = k₂ := by
        have hval_eval : ∀ (σ : Equiv.Perm (Fin n)) (k : Fin (i.val + 1))
            (hrec : ∀ j : Fin n, j.val ≤ i.val → σ j ≤ σ i),
            (rankShiftPerm (prefixRankSet i σ) (card_prefixRankSet i σ) k * σ) i =
              ((prefixRankSet i σ).orderIsoOfFin (card_prefixRankSet i σ) k).1 := by
          intro σ k hrec
          set A := prefixRankSet i σ
          have hA := card_prefixRankSet i σ
          let e := A.orderIsoOfFin hA
          have hmem : σ i ∈ A := mem_prefixRankSet i σ ⟨i.val, Nat.lt_succ_self _⟩
          have hlast : e.symm ⟨σ i, hmem⟩ = Fin.last i.val := by
            apply le_antisymm (Fin.le_last _)
            rcases Finset.mem_image.mp (e (Fin.last i.val)).2 with ⟨j, _, hj⟩
            have hle : (e (Fin.last i.val)).1 ≤ σ i := by
              rw [← hj]; exact hrec _ (Nat.le_of_lt_succ j.isLt)
            exact e.le_symm_apply.mpr hle
          rw [Equiv.Perm.mul_apply, rankShiftPerm_apply_of_mem A hA k hmem]
          change (e (lastToK k (e.symm ⟨σ i, hmem⟩))).1 = (e k).1
          rw [hlast, lastToK_last]
        have h12 : ((prefixRankSet i σ₁).orderIsoOfFin (card_prefixRankSet i σ₁) k₁).1 =
            ((prefixRankSet i σ₂).orderIsoOfFin (card_prefixRankSet i σ₂) k₂).1 := by
          rw [← hval_eval σ₁ k₁ hp₁.2, heq, hval_eval σ₂ k₂ hp₂.2]
        have hcongr : ∀ {A₁ A₂ : Finset (Fin n)} (h₁ : A₁.card = i.val + 1)
            (h₂ : A₂.card = i.val + 1) (_ : A₁ = A₂),
            (A₁.orderIsoOfFin h₁ k₂).1 = (A₂.orderIsoOfFin h₂ k₂).1 := by
          rintro A _ h₁ h₂ rfl; rfl
        have h12' : ((prefixRankSet i σ₁).orderIsoOfFin (card_prefixRankSet i σ₁) k₁).1 =
            ((prefixRankSet i σ₁).orderIsoOfFin (card_prefixRankSet i σ₁) k₂).1 :=
          h12.trans (hcongr (card_prefixRankSet i σ₂) (card_prefixRankSet i σ₁) hA_eq.symm)
        exact ((prefixRankSet i σ₁).orderIsoOfFin (card_prefixRankSet i σ₁)).injective
          (Subtype.ext h12')
      subst hk_eq
      have hperm_eq : rankShiftPerm (prefixRankSet i σ₁) (card_prefixRankSet i σ₁) k₁ =
          rankShiftPerm (prefixRankSet i σ₂) (card_prefixRankSet i σ₂) k₁ := by
        congr 1
      rw [hperm_eq] at heq
      exact Prod.ext (mul_left_cancel heq) rfl
    · intro τ hτ
      simp only [SQ, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      set A := prefixRankSet i τ
      have hA : A.card = i.val + 1 := card_prefixRankSet i τ
      let e := A.orderIsoOfFin hA
      have hmem_i : τ i ∈ A := mem_prefixRankSet i τ ⟨i.val, Nat.lt_succ_self _⟩
      let k : Fin (i.val + 1) := e.symm ⟨τ i, hmem_i⟩
      let π := rankShiftPerm A hA k
      let σ := π⁻¹ * τ
      have hset_σ : prefixRankSet i σ = A := by
        ext y
        simp only [prefixRankSet, Finset.mem_image, Finset.mem_univ, true_and, σ,
          Equiv.Perm.coe_mul, Function.comp_apply]
        constructor
        · rintro ⟨j, rfl⟩
          have hmem : τ (j.castLE (Nat.succ_le_of_lt i.isLt)) ∈ A := mem_prefixRankSet i τ j
          have h := (rankShiftPerm_mem A hA k
            (x := π⁻¹ (τ (j.castLE (Nat.succ_le_of_lt i.isLt))))).mp
          exact h (by simpa [π] using hmem)
        · intro hy
          have hmem : π y ∈ A := (rankShiftPerm_mem A hA k).mpr hy
          rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
          exact ⟨j, by rw [hj]; simp⟩
      have hσ_i : σ i = (e (Fin.last i.val)).1 := by
        dsimp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, π, rankShiftPerm,
          Equiv.Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk]
        simp only [hmem_i, ↓reduceDIte]
        have hsymm : (lastToK k).symm k = Fin.last i.val :=
          (lastToK k).symm_apply_eq.mpr (lastToK_last k).symm
        change (e ((lastToK k).symm k)).1 = (e (Fin.last i.val)).1
        rw [hsymm]
      have hrec_σ : ∀ j : Fin n, j.val ≤ i.val → σ j ≤ σ i := by
        intro j hj
        have hmem : σ j ∈ A := by
          rw [← hset_σ]
          exact mem_prefixRankSet i σ ⟨j.val, by omega⟩
        rw [hσ_i]
        have hle : e (e.symm ⟨σ j, hmem⟩) ≤ e (Fin.last i.val) :=
          e.le_iff_le.mpr (Fin.le_last _)
        have hle' : (e (e.symm ⟨σ j, hmem⟩)).1 ≤ (e (Fin.last i.val)).1 := hle
        simpa using hle'
      have hQ_σ : Q σ := by
        refine (hQ_inv τ σ fun j₁ j₂ => ?_).mp hτ
        have hm1 : τ (j₁.castLE (Nat.le_of_lt i.isLt)) ∈ A :=
          mem_prefixRankSet i τ ⟨j₁.val, by omega⟩
        have hm2 : τ (j₂.castLE (Nat.le_of_lt i.isLt)) ∈ A :=
          mem_prefixRankSet i τ ⟨j₂.val, by omega⟩
        have hne1 : e.symm ⟨τ (j₁.castLE (Nat.le_of_lt i.isLt)), hm1⟩ ≠ k := by
          intro h
          have := τ.injective (congrArg Subtype.val (e.symm.injective h))
          have hval := congrArg Fin.val this
          dsimp at hval; omega
        have hne2 : e.symm ⟨τ (j₂.castLE (Nat.le_of_lt i.isLt)), hm2⟩ ≠ k := by
          intro h
          have := τ.injective (congrArg Subtype.val (e.symm.injective h))
          have hval := congrArg Fin.val this
          dsimp at hval; omega
        have hlt1 : ((lastToK k).symm (e.symm ⟨τ (j₁.castLE _), hm1⟩)).val < i.val := by
          have hne : (lastToK k).symm (e.symm ⟨τ (j₁.castLE _), hm1⟩) ≠ Fin.last i.val := by
            intro h
            have := congrArg (lastToK k) h
            simp only [Equiv.apply_symm_apply, lastToK_last] at this
            exact hne1 this
          have := ((lastToK k).symm (e.symm ⟨τ (j₁.castLE _), hm1⟩)).isLt
          have : ((lastToK k).symm (e.symm ⟨τ (j₁.castLE _), hm1⟩)).val ≠ i.val := fun h =>
            hne (Fin.ext h)
          omega
        have hlt2 : ((lastToK k).symm (e.symm ⟨τ (j₂.castLE _), hm2⟩)).val < i.val := by
          have hne : (lastToK k).symm (e.symm ⟨τ (j₂.castLE _), hm2⟩) ≠ Fin.last i.val := by
            intro h
            have := congrArg (lastToK k) h
            simp only [Equiv.apply_symm_apply, lastToK_last] at this
            exact hne2 this
          have := ((lastToK k).symm (e.symm ⟨τ (j₂.castLE _), hm2⟩)).isLt
          have : ((lastToK k).symm (e.symm ⟨τ (j₂.castLE _), hm2⟩)).val ≠ i.val := fun h =>
            hne (Fin.ext h)
          omega
        dsimp only [σ, Equiv.Perm.coe_mul, Function.comp_apply, π, rankShiftPerm,
          Equiv.Perm.inv_def, Equiv.symm_mk, Equiv.coe_fn_mk]
        simp only [hm1, hm2, ↓reduceDIte]
        change τ (j₁.castLE _) < τ (j₂.castLE _) ↔
          e ((lastToK k).symm (e.symm ⟨τ (j₁.castLE _), hm1⟩)) <
          e ((lastToK k).symm (e.symm ⟨τ (j₂.castLE _), hm2⟩))
        rw [e.lt_iff_lt, ← lastToK_lt_iff k _ _ hlt1 hlt2, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply, e.symm.lt_iff_lt]
        rfl
      refine ⟨(σ, k), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_univ, and_true, Srec, Finset.mem_filter, true_and]
        exact ⟨hQ_σ, hrec_σ⟩
      · have hperm_eq : rankShiftPerm (prefixRankSet i σ) (card_prefixRankSet i σ) k = π := by
          dsimp only [π]
          congr 1
        rw [hperm_eq]
        simp [σ]
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm] at hprod
  exact hprod

end Combinatorics

section Probability

private lemma measurableSet_perm_singleton {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurableSet ({σ} : Set (Equiv.Perm (Fin n))) := by
  have h1 : ({σ} : Set (Equiv.Perm (Fin n))) =
      (fun τ : Equiv.Perm (Fin n) => fun i => τ i) ⁻¹' {fun i => σ i} := by
    ext τ
    simp [Equiv.ext_iff, funext_iff]
  rw [h1]
  refine ⟨{fun i => σ i}, ?_, rfl⟩
  have h2 : ({fun i => σ i} : Set (Fin n → Fin n)) =
      ⋂ i : Fin n, (fun g : Fin n → Fin n => g i) ⁻¹' {σ i} := by
    ext g
    simp [funext_iff]
  rw [h2]
  exact MeasurableSet.iInter fun i => measurable_pi_apply i (MeasurableSet.singleton (σ i))

private lemma measurableSet_arrival_unit_singleton {n : ℕ} (x : Arrival n Unit) :
    MeasurableSet ({x} : Set (Arrival n Unit)) := by
  have heq : ({x} : Set (Arrival n Unit)) = {x.1} ×ˢ Set.univ := by
    ext y
    simp only [Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, and_true, Prod.ext_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  rw [heq]
  exact (measurableSet_perm_singleton x.1).prod MeasurableSet.univ

private lemma measurableSet_arrival_unit {n : ℕ} (s : Set (Arrival n Unit)) :
    MeasurableSet s := by
  classical
  have h : s = ⋃ x ∈ s.toFinset, {x} := by
    ext y
    simp
  rw [h]
  exact Finset.measurableSet_biUnion _ fun x _ => measurableSet_arrival_unit_singleton x

private lemma measurable_history_unit {n : ℕ} (i : Fin n) :
    Measurable (history (n := n) (S := Unit) i) := fun _ _ =>
  measurableSet_arrival_unit _

private lemma admissible_measurableSet {n : ℕ} {R : Type*} [MeasurableSpace R]
    {τ : Arrival n Unit × R → Option (Fin n)} (hτ : Admissible τ) (i : Fin n) :
    MeasurableSet {z | τ z = some i} := by
  rcases hτ i with ⟨s, hs, hpre⟩
  rw [← hpre]
  exact hs.preimage (((measurable_history_unit i).comp measurable_fst).prodMk measurable_snd)

private lemma admissible_history_congr {n : ℕ} {R : Type*} [MeasurableSpace R]
    {τ : Arrival n Unit × R → Option (Fin n)} (hτ : Admissible τ) (i : Fin n)
    {σ₁ σ₂ : Equiv.Perm (Fin n)} (r : R)
    (hrel : ∀ j k : Fin (i.val + 1),
      σ₁ (j.castLE (Nat.succ_le_of_lt i.isLt)) < σ₁ (k.castLE (Nat.succ_le_of_lt i.isLt)) ↔
      σ₂ (j.castLE (Nat.succ_le_of_lt i.isLt)) < σ₂ (k.castLE (Nat.succ_le_of_lt i.isLt))) :
    τ ((σ₁, fun _ => ()), r) = some i ↔ τ ((σ₂, fun _ => ()), r) = some i := by
  rcases hτ i with ⟨s, _, hpre⟩
  have hhist : history i (σ₁, fun _ => ()) = history i (σ₂, fun _ => ()) := by
    unfold history
    congr 1
    ext j k
    simp [hrel j k]
  have h1 : τ ((σ₁, fun _ => ()), r) = some i ↔ (history i (σ₁, fun _ => ()), r) ∈ s := by
    change ((σ₁, fun _ => ()), r) ∈ {z | τ z = some i} ↔ _
    rw [← hpre]; rfl
  have h2 : τ ((σ₂, fun _ => ()), r) = some i ↔ (history i (σ₂, fun _ => ()), r) ∈ s := by
    change ((σ₂, fun _ => ()), r) ∈ {z | τ z = some i} ↔ _
    rw [← hpre]; rfl
  rw [h1, h2, hhist]

/-- Bridge from product measure `(μ.prod ν) E` to the `ν`-integral of finite permutation counts. -/
private lemma prod_measure_eq_lintegral_card {n : ℕ} {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))
    {E : Set (Arrival n Unit × R)} (hE : MeasurableSet E)
    [∀ r, DecidablePred (fun σ : Equiv.Perm (Fin n) => ((σ, fun _ => ()), r) ∈ E)] :
    (μ.prod ν) E =
      (∫⁻ r, ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        ((σ, fun _ => ()), r) ∈ E).card : ℝ≥0∞) ∂ν) /
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
  rw [Measure.prod_apply hE]
  have hμ_sum : ∀ f : Arrival n Unit → ℝ≥0∞,
      ∫⁻ x, f x ∂μ =
        (∑ σ : Equiv.Perm (Fin n), f (σ, fun _ => ())) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
    intro f
    have : MeasurableSingletonClass (Arrival n Unit) := ⟨measurableSet_arrival_unit_singleton⟩
    rw [lintegral_fintype]
    let e : Equiv.Perm (Fin n) ≃ Arrival n Unit :=
      { toFun := fun σ => (σ, fun _ => ())
        invFun := fun x => x.1
        left_inv := fun _ => rfl
        right_inv := fun x => Prod.ext rfl (Subsingleton.elim _ _) }
    rw [← Equiv.sum_comp e]
    have hsing : ∀ σ : Equiv.Perm (Fin n),
        μ {(σ, fun _ => ())} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞) := by
      intro σ
      have heq : ({(σ, fun _ => ())} : Set (Arrival n Unit)) = {x | x.1 = σ} := by
        ext x
        simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, Prod.ext_iff, and_true]
      rw [heq, hμ σ]
    simp_rw [e, Equiv.coe_fn_mk, hsing, one_div, ← Finset.sum_mul, div_eq_mul_inv]
  rw [hμ_sum]
  congr 1
  have hind : ∀ σ : Equiv.Perm (Fin n),
      ν (Prod.mk (σ, fun _ => ()) ⁻¹' E) =
        ∫⁻ r, (Prod.mk (σ, fun _ => ()) ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) r ∂ν := by
    intro σ
    rw [lintegral_indicator (hE.preimage measurable_prodMk_left), setLIntegral_const, one_mul]
  simp_rw [hind]
  rw [← lintegral_finsetSum]
  · congr 1
    ext r
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : ((σ, fun _ => ()), r) ∈ E <;> simp [h]
  · intro σ _
    exact measurable_const.indicator (hE.preimage measurable_prodMk_left)

/-- The vector `policyVec μ ν τ i = P(τ hires at i ∧ i is a prefix maximum)`. -/
private noncomputable def policyVec {n : ℕ} {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) (ν : Measure R)
    (τ : Arrival n Unit × R → Option (Fin n)) (i : Fin n) : ℝ :=
  ((μ.prod ν) {z | τ z = some i ∧ ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i}).toReal

private lemma measurableSet_rank_cond {n : ℕ} {R : Type*} [MeasurableSpace R]
    (P : Equiv.Perm (Fin n) → Prop) :
    MeasurableSet {z : Arrival n Unit × R | P z.1.1} := by
  change MeasurableSet (Prod.fst ⁻¹' {x : Arrival n Unit | P x.1})
  exact (measurableSet_arrival_unit _).preimage measurable_fst

private lemma admissible_winProbability_eq_objective {n : ℕ} (hn : 0 < n)
    {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))
    {τ : Arrival n Unit × R → Option (Fin n)} (hτ : Admissible τ) :
    winProbability μ ν τ = ENNReal.ofReal (secretaryLPObjective n (policyVec μ ν τ)) := by
  classical
  unfold winProbability
  have hunion :
      {z : Arrival n Unit × R | ∃ i : Fin n, τ z = some i ∧ ∀ j : Fin n, z.1.1 j ≤ z.1.1 i} =
      ⋃ i ∈ (Finset.univ : Finset (Fin n)),
        {z | τ z = some i ∧ ∀ j : Fin n, z.1.1 j ≤ z.1.1 i} := by
    ext z; simp
  rw [hunion, measure_biUnion_finset]
  · have hterm : ∀ i : Fin n,
        (μ.prod ν) {z | τ z = some i ∧ ∀ j : Fin n, z.1.1 j ≤ z.1.1 i} =
          ENNReal.ofReal (((i.val + 1 : ℕ) : ℝ) / (n : ℝ) * policyVec μ ν τ i) := by
      intro i
      let W : Set (Arrival n Unit × R) := {z | τ z = some i ∧ ∀ j : Fin n, z.1.1 j ≤ z.1.1 i}
      let Rec : Set (Arrival n Unit × R) :=
        {z | τ z = some i ∧ ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i}
      have hW_meas : MeasurableSet W := by
        change MeasurableSet ({z | τ z = some i} ∩ {z | ∀ j : Fin n, z.1.1 j ≤ z.1.1 i})
        exact (admissible_measurableSet hτ i).inter
          (measurableSet_rank_cond fun σ => ∀ j : Fin n, σ j ≤ σ i)
      have hRec_meas : MeasurableSet Rec := by
        change MeasurableSet ({z | τ z = some i} ∩
          {z | ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i})
        exact (admissible_measurableSet hτ i).inter
          (measurableSet_rank_cond fun σ => ∀ j : Fin n, j.val ≤ i.val → σ j ≤ σ i)
      have hW_eq := prod_measure_eq_lintegral_card μ ν hμ hW_meas
      have hRec_eq := prod_measure_eq_lintegral_card μ ν hμ hRec_meas
      have hmul : (n : ℝ≥0∞) * (μ.prod ν) W = ((i.val + 1 : ℕ) : ℝ≥0∞) * (μ.prod ν) Rec := by
        rw [hW_eq, hRec_eq, ← mul_div_assoc, ← mul_div_assoc]
        congr 1
        rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n),
          ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (i.val + 1))]
        congr 1
        ext r
        have hcnt := card_globalMax_mul_eq hn i
          (fun σ => τ ((σ, fun _ => ()), r) = some i ∧ ∀ j : Fin n, j.val ≤ i.val → σ j ≤ σ i)
          (fun σ₁ σ₂ hrel => by
            have h1 := admissible_history_congr hτ i r hrel
            have h2 : (∀ j : Fin n, j.val ≤ i.val → σ₁ j ≤ σ₁ i) ↔
                (∀ j : Fin n, j.val ≤ i.val → σ₂ j ≤ σ₂ i) := by
              constructor <;> intro h j hj
              · by_contra hlt
                push Not at hlt
                have := (hrel ⟨i.val, Nat.lt_succ_self _⟩ ⟨j.val, by omega⟩).mpr hlt
                exact not_lt_of_ge (h j hj) this
              · by_contra hlt
                push Not at hlt
                have := (hrel ⟨i.val, Nat.lt_succ_self _⟩ ⟨j.val, by omega⟩).mp hlt
                exact not_lt_of_ge (h j hj) this
            exact and_congr h1 h2)
          (fun _ h => h.2)
        have hfilt_eq :
            (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
              (τ ((σ, fun _ => ()), r) = some i ∧ ∀ j : Fin n, j.val ≤ i.val → σ j ≤ σ i) ∧
                ∀ j : Fin n, σ j ≤ σ i) =
            Finset.univ.filter fun σ : Equiv.Perm (Fin n) => ((σ, fun _ => ()), r) ∈ W := by
          ext σ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, W, Set.mem_ofPred_eq]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun j _ => h.2 j⟩, h.2⟩⟩
        rw [hfilt_eq] at hcnt
        exact_mod_cast hcnt
      have hRec_ne_top : (μ.prod ν) Rec ≠ ⊤ := measure_ne_top _ _
      have hW_ne_top : (μ.prod ν) W ≠ ⊤ := measure_ne_top _ _
      have htoReal : (n : ℝ) * ((μ.prod ν) W).toReal =
          ((i.val + 1 : ℕ) : ℝ) * ((μ.prod ν) Rec).toReal := by
        have := congrArg ENNReal.toReal hmul
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
          ENNReal.toReal_natCast] at this
        exact this
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hW_real : ((μ.prod ν) W).toReal =
          ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) * policyVec μ ν τ i := by
        unfold policyVec
        change ((μ.prod ν) W).toReal = ((i.val + 1 : ℕ) : ℝ) / (n : ℝ) * ((μ.prod ν) Rec).toReal
        field_simp [hn_ne]
        linarith
      rw [← hW_real, ENNReal.ofReal_toReal hW_ne_top]
    simp_rw [hterm]
    unfold secretaryLPObjective
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro i _
    exact mul_nonneg (by positivity) ENNReal.toReal_nonneg
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro z h1 h2
    exact hij (Option.some.inj (h1.1.symm.trans h2.1))
  · intro i _
    change MeasurableSet ({z | τ z = some i} ∩ {z | ∀ j : Fin n, z.1.1 j ≤ z.1.1 i})
    exact (admissible_measurableSet hτ i).inter
      (measurableSet_rank_cond fun σ => ∀ j : Fin n, σ j ≤ σ i)

private lemma admissible_policyVec_bound {n : ℕ} {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))
    {τ : Arrival n Unit × R → Option (Fin n)} (hτ : Admissible τ) (i : Fin n) :
    ((μ.prod ν) {z | (∀ j : Fin n, j.val < i.val → τ z ≠ some j) ∧
        ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i}).toReal =
      (1 / ((i.val + 1 : ℕ) : ℝ)) *
        (1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
          ((μ.prod ν) {z | τ z = some j}).toReal) := by
  classical
  let B : Set (Arrival n Unit × R) := {z | ∀ j : Fin n, j.val < i.val → τ z ≠ some j}
  let BRec : Set (Arrival n Unit × R) :=
    {z | (∀ j : Fin n, j.val < i.val → τ z ≠ some j) ∧
      ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i}
  have hB_meas : MeasurableSet B := by
    have heq : B = (⋃ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        {z | τ z = some j})ᶜ := by
      ext z; simp [B]
    rw [heq]
    exact (Finset.measurableSet_biUnion _ fun j _ => admissible_measurableSet hτ j).compl
  have hBRec_meas : MeasurableSet BRec := by
    change MeasurableSet (B ∩ {z | ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i})
    exact hB_meas.inter
      (measurableSet_rank_cond fun σ => ∀ j : Fin n, j.val ≤ i.val → σ j ≤ σ i)
  have hB_eq := prod_measure_eq_lintegral_card μ ν hμ hB_meas
  have hBRec_eq := prod_measure_eq_lintegral_card μ ν hμ hBRec_meas
  have hmul : ((i.val + 1 : ℕ) : ℝ≥0∞) * (μ.prod ν) BRec = (μ.prod ν) B := by
    rw [hBRec_eq, hB_eq, ← mul_div_assoc]
    congr 1
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top (i.val + 1))]
    congr 1
    ext r
    have hcnt := card_prefixMax_mul_eq i
      (fun σ => ∀ j : Fin n, j.val < i.val → τ ((σ, fun _ => ()), r) ≠ some j)
      (fun σ₁ σ₂ hrel => by
        refine forall₂_congr fun j hj => not_congr ?_
        exact admissible_history_congr hτ j r fun a b =>
          hrel ⟨a.val, by omega⟩ ⟨b.val, by omega⟩)
    exact_mod_cast hcnt
  have hB_compl : (μ.prod ν) B =
      1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        (μ.prod ν) {z | τ z = some j} := by
    let U : Set (Arrival n Unit × R) :=
      ⋃ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val), {z | τ z = some j}
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun j _ => admissible_measurableSet hτ j
    have hBU : B = Uᶜ := by ext z; simp [B, U]
    rw [hBU, measure_compl hU_meas (measure_ne_top _ _), measure_univ, measure_biUnion_finset]
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro z h1 h2
      exact hne (Option.some.inj (h1.symm.trans h2))
    · intro j _
      exact admissible_measurableSet hτ j
  have hsum_le : (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
      (μ.prod ν) {z | τ z = some j}) ≤ 1 := by
    rw [← measure_biUnion_finset]
    · exact (measure_mono (Set.subset_univ _)).trans (by simp)
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro z h1 h2
      exact hne (Option.some.inj (h1.symm.trans h2))
    · intro j _
      exact admissible_measurableSet hτ j
  have hB_toReal : ((μ.prod ν) B).toReal =
      1 - ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        ((μ.prod ν) {z | τ z = some j}).toReal := by
    rw [hB_compl, ENNReal.toReal_sub_of_le hsum_le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_sum (fun j _ => measure_ne_top _ _)]
  have htoReal : ((i.val + 1 : ℕ) : ℝ) * ((μ.prod ν) BRec).toReal = ((μ.prod ν) B).toReal := by
    have := congrArg ENNReal.toReal hmul
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at this
    exact this
  have hi_ne : ((i.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  change ((μ.prod ν) BRec).toReal = _
  rw [← hB_toReal, ← htoReal]
  field_simp [hi_ne]

private lemma admissible_policyVec_feasible {n : ℕ} {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))
    {τ : Arrival n Unit × R → Option (Fin n)} (hτ : Admissible τ) :
    secretaryLPFeasible n (policyVec μ ν τ) := by
  refine ⟨fun i => ENNReal.toReal_nonneg, fun i => ?_⟩
  unfold secretaryLPBound policyVec
  have hsub1 :
      {z : Arrival n Unit × R | τ z = some i ∧ ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i} ⊆
      {z : Arrival n Unit × R | (∀ j : Fin n, j.val < i.val → τ z ≠ some j) ∧
        ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i} := by
    rintro z ⟨h1, h2⟩
    refine ⟨fun j hj hEq => ?_, h2⟩
    have := Option.some.inj (h1.symm.trans hEq)
    omega
  have hle1 := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (μ := μ.prod ν) hsub1)
  rw [admissible_policyVec_bound μ ν hμ hτ i] at hle1
  refine hle1.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsum_le :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        ((μ.prod ν) {z | τ z = some j ∧ ∀ k : Fin n, k.val ≤ j.val → z.1.1 k ≤ z.1.1 j}).toReal ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < i.val),
        ((μ.prod ν) {z | τ z = some j}).toReal :=
    Finset.sum_le_sum fun j _ =>
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ h => h.1)
  linarith

private lemma thresholdPolicy_eq_some_iff {n : ℕ} {R : Type*} (t : ℕ)
    (z : Arrival n Unit × R) (i : Fin n) :
    thresholdPolicy (n := n) (R := R) t z = some i ↔
      (t ≤ i.val + 1 ∧ ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i) ∧
      ∀ k : Fin n, k.val < i.val →
        ¬ (t ≤ k.val + 1 ∧ ∀ j : Fin n, j.val ≤ k.val → z.1.1 j ≤ z.1.1 k) := by
  classical
  unfold thresholdPolicy
  set S := Finset.univ.filter (fun k : Fin n =>
    t ≤ k.val + 1 ∧ ∀ j : Fin n, j.val ≤ k.val → z.1.1 j ≤ z.1.1 k)
  by_cases hS : S.Nonempty
  · simp only [hS, ↓reduceDIte, Option.some.injEq]
    constructor
    · intro hmin
      have hmem : i ∈ S := hmin ▸ S.min'_mem hS
      refine ⟨(Finset.mem_filter.mp hmem).2, fun k hki hk => ?_⟩
      have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hle : i ≤ k := hmin ▸ S.min'_le k hkS
      exact not_lt_of_ge hle hki
    · rintro ⟨hi, hprev⟩
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      apply le_antisymm (S.min'_le i hiS)
      by_contra hlt
      push Not at hlt
      exact hprev (S.min' hS) hlt (Finset.mem_filter.mp (S.min'_mem hS)).2
  · simp only [hS, ↓reduceDIte, reduceCtorEq, false_iff]
    rintro ⟨hi, _⟩
    exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩

private lemma thresholdPolicy_admissible {n : ℕ} {R : Type*} [MeasurableSpace R] (t : ℕ) :
    Admissible (thresholdPolicy (n := n) (R := R) t) := by
  intro i
  let P : (Fin (i.val + 1) → Unit) × (Fin (i.val + 1) → Fin (i.val + 1) → Bool) → Prop :=
    fun h =>
      (t ≤ i.val + 1 ∧ ∀ j : Fin (i.val + 1), h.2 ⟨i.val, Nat.lt_succ_self _⟩ j = false) ∧
      ∀ k : Fin (i.val + 1), k.val < i.val →
        ¬ (t ≤ k.val + 1 ∧ ∀ j : Fin (i.val + 1), j.val ≤ k.val → h.2 k j = false)
  refine ⟨{p | P p.1}, ?_, ?_⟩
  · have hfin : MeasurableSet {h | P h} := by
      have heq : {h | P h} = ⋃ h ∈ ({h | P h}).toFinset, {h} := by
        ext h; simp
      rw [heq]
      refine Finset.measurableSet_biUnion _ fun h _ => ?_
      -- Singletons in `(Fin (i+1) → Unit) × (Fin (i+1) → Fin (i+1) → Bool)` are measurable.
      have hprod : ({h} : Set _) = {h.1} ×ˢ {h.2} := by
        ext x; simp [Prod.ext_iff]
      rw [hprod]
      refine MeasurableSet.prod ?_ ?_
      · have : ({h.1} : Set (Fin (i.val + 1) → Unit)) = Set.univ := by
          ext f; simp [Subsingleton.elim f h.1]
        rw [this]; exact MeasurableSet.univ
      · have hpi : ({h.2} : Set (Fin (i.val + 1) → Fin (i.val + 1) → Bool)) =
            ⋂ a : Fin (i.val + 1), (fun g => g a) ⁻¹' {h.2 a} := by
          ext g; simp [funext_iff]
        rw [hpi]
        refine MeasurableSet.iInter fun a => measurable_pi_apply a ?_
        have hpi2 : ({h.2 a} : Set (Fin (i.val + 1) → Bool)) =
            ⋂ b : Fin (i.val + 1), (fun f => f b) ⁻¹' {h.2 a b} := by
          ext f; simp [funext_iff]
        rw [hpi2]
        exact MeasurableSet.iInter fun b =>
          measurable_pi_apply b (MeasurableSet.singleton (h.2 a b))
    exact hfin.preimage measurable_fst
  · ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, thresholdPolicy_eq_some_iff, P, history]
    have hrec_iff : ∀ (k : Fin n) (hk : k.val ≤ i.val),
        (∀ j : Fin (i.val + 1), j.val ≤ k.val →
          decide (z.1.1 ((⟨k.val, by omega⟩ : Fin (i.val + 1)).castLE (Nat.succ_le_of_lt i.isLt)) <
            z.1.1 (j.castLE (Nat.succ_le_of_lt i.isLt))) = false) ↔
        (∀ j : Fin n, j.val ≤ k.val → z.1.1 j ≤ z.1.1 k) := by
      intro k hk
      constructor
      · intro h j hj
        have := h ⟨j.val, by omega⟩ hj
        simp only [decide_eq_false_iff_not, not_lt] at this
        exact this
      · intro h j hj
        simp only [decide_eq_false_iff_not, not_lt]
        exact h (j.castLE (Nat.succ_le_of_lt i.isLt)) hj
    have h1 : (∀ j : Fin (i.val + 1),
        decide (z.1.1 ((⟨i.val, Nat.lt_succ_self _⟩ : Fin (i.val + 1)).castLE
            (Nat.succ_le_of_lt i.isLt)) <
          z.1.1 (j.castLE (Nat.succ_le_of_lt i.isLt))) = false) ↔
        (∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i) := by
      rw [← hrec_iff i le_rfl]
      exact forall_congr' fun j => (imp_iff_right (Nat.le_of_lt_succ j.isLt)).symm
    constructor
    · rintro ⟨⟨ht, hmax⟩, hprev⟩
      refine ⟨⟨ht, h1.mp hmax⟩, fun k hki ⟨htk, hkmax⟩ => ?_⟩
      exact hprev ⟨k.val, by omega⟩ hki ⟨htk, (hrec_iff k (le_of_lt hki)).mpr hkmax⟩
    · rintro ⟨⟨ht, hmax⟩, hprev⟩
      refine ⟨⟨ht, h1.mpr hmax⟩, fun k hki ⟨htk, hkmax⟩ => ?_⟩
      exact hprev (k.castLE (Nat.succ_le_of_lt i.isLt)) hki
        ⟨htk, (hrec_iff (k.castLE (Nat.succ_le_of_lt i.isLt)) (le_of_lt hki)).mp hkmax⟩

private lemma thresholdPolicy_policyVec_eq {n : ℕ} {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞))
    {t : ℕ} (ht1 : 1 ≤ t) :
    policyVec μ ν (thresholdPolicy (n := n) (R := R) t) = thresholdVec n t := by
  let τ := thresholdPolicy (n := n) (R := R) t
  have hτ : Admissible τ := thresholdPolicy_admissible t
  -- Every hire of `τ` is a prefix maximum.
  have hrec_eq : ∀ j : Fin n,
      {z : Arrival n Unit × R | τ z = some j ∧ ∀ k : Fin n, k.val ≤ j.val → z.1.1 k ≤ z.1.1 j} =
      {z : Arrival n Unit × R | τ z = some j} := fun j => by
    ext z
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro h
    exact ((thresholdPolicy_eq_some_iff t z j).mp h).1.2
  -- Prove `policyVec μ ν τ i = thresholdVec n t i` by strong induction on `i.val`.
  have hind : ∀ m : ℕ, ∀ i : Fin n, i.val = m → policyVec μ ν τ i = thresholdVec n t i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hi
      by_cases hilt : i.val + 1 < t
      · have hempty : {z : Arrival n Unit × R |
            τ z = some i ∧ ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i} = ∅ := by
          ext z
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro h
          have := ((thresholdPolicy_eq_some_iff t z i).mp h).1.1
          omega
        unfold policyVec
        rw [hempty]
        simp [thresholdVec, hilt]
      · have hge : t ≤ i.val + 1 := not_lt.mp hilt
        have hset_eq :
            {z : Arrival n Unit × R |
              τ z = some i ∧ ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i} =
            {z : Arrival n Unit × R | (∀ j : Fin n, j.val < i.val → τ z ≠ some j) ∧
              ∀ j : Fin n, j.val ≤ i.val → z.1.1 j ≤ z.1.1 i} := by
          ext z
          simp only [Set.mem_ofPred_eq]
          dsimp only [τ]
          rw [thresholdPolicy_eq_some_iff]
          constructor
          · rintro ⟨⟨_, hprev⟩, hmax⟩
            refine ⟨fun j hj hEq => ?_, hmax⟩
            exact hprev j hj ((thresholdPolicy_eq_some_iff t z j).mp hEq).1
          · rintro ⟨hnot, hmax⟩
            refine ⟨⟨⟨hge, hmax⟩, fun k hki hk => ?_⟩, hmax⟩
            -- Pick the smallest `k < i` satisfying `hk`; then `τ z = some k`, contradicting `hnot`.
            classical
            let S := Finset.univ.filter fun j : Fin n =>
              j.val < i.val ∧ t ≤ j.val + 1 ∧ ∀ l : Fin n, l.val ≤ j.val → z.1.1 l ≤ z.1.1 j
            have hS : S.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki, hk⟩⟩
            let k₀ := S.min' hS
            have hk₀ := Finset.mem_filter.mp (S.min'_mem hS)
            have hτk₀ : thresholdPolicy (n := n) (R := R) t z = some k₀ := by
              rw [thresholdPolicy_eq_some_iff]
              refine ⟨hk₀.2.2, fun l hlk hl => ?_⟩
              have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, by omega, hl⟩
              exact not_lt_of_ge (S.min'_le l hlS) hlk
            exact hnot k₀ hk₀.2.1 hτk₀
        have hbound := admissible_policyVec_bound μ ν hμ hτ i
        have hvec_eq : policyVec μ ν τ i = secretaryLPBound n (policyVec μ ν τ) i := by
          unfold policyVec secretaryLPBound
          rw [hset_eq, hbound]
          congr 2
          refine Finset.sum_congr rfl fun j hj => ?_
          dsimp only
          rw [hrec_eq j]
        rw [hvec_eq, thresholdVec_tight ht1 i hge]
        unfold secretaryLPBound
        congr 2
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ih j.val (by omega) j rfl
  ext i
  exact hind i.val i rfl

end Probability

/-- **A threshold hiring rule attains the classical secretary LP value, which tends to $1/e$.** For
`n ≥ 1` candidates arriving in uniformly random order with no advice (unit signals), the optimal win
probability `secretaryWithAdvice` equals the value `secretaryLPValue n` of the linear program
`max ∑_{i=1}^n (i/n) xᵢ` subject to `xᵢ ≤ (1/i)(1 - ∑_{j<i} xⱼ)` and `xᵢ ≥ 0`. The LP optimum is
attained at a threshold-structured solution (zero before some threshold `t`, tight afterwards), and
a threshold hiring rule is admissible and attains the optimal win probability. The optimal value
tends to `1/e` as `n → ∞`.

Positions are 1-based on the page and `i.val + 1` here. Uniformly random arrival order is the
source's standing hypothesis for the classical problem, supplied here since the page leaves
the arrival law implicit; no advice is encoded by unit signals, and the random seed space is
arbitrary since a deterministic threshold rule attains the optimum.

Source: Niv Buchbinder, Kamal Jain and Mohit Singh, *Secretary Problems via Linear Programming*,
Mathematics of Operations Research 39(1) (2014); IPCO (2010).

Source: Paul Dütting, Silvio Lattanzi, Renato Paes Leme and Sergei Vassilvitskii, *Secretaries with
Advice*, EC (2021); Mathematics of Operations Research 49(2) (2024), arXiv:2011.06726v1, Example 1,
Figure 1, Propositions 9–10 and §4. -/
public theorem classical_secretary_lp_characterization
    (n : ℕ) (hn : 0 < n)
    {R : Type*} [MeasurableSpace R]
    (μ : Measure (Arrival n Unit)) [IsProbabilityMeasure μ]
    (ν : Measure R) [IsProbabilityMeasure ν]
    (hμ : ∀ σ : Equiv.Perm (Fin n),
      μ {x | x.1 = σ} = 1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ≥0∞)) :
    (secretaryWithAdvice hn μ ν).val = ENNReal.ofReal (secretaryLPValue n) ∧
    (∃ x : Fin n → ℝ, secretaryLPFeasible n x ∧
      secretaryLPObjective n x = secretaryLPValue n ∧
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ n + 1 ∧
        (∀ i : Fin n, i.val + 1 < t → x i = 0) ∧
        ∀ i : Fin n, t ≤ i.val + 1 →
          x i = secretaryLPBound n x i) ∧
    (∃ t : ℕ, 1 ≤ t ∧ t ≤ n + 1 ∧
      Admissible (thresholdPolicy (n := n) (R := R) t) ∧
      winProbability μ ν (thresholdPolicy (n := n) (R := R) t) =
        (secretaryWithAdvice hn μ ν).val) ∧
    Tendsto (fun k : ℕ => secretaryLPValue (k + 1)) atTop (nhds (1 / Real.exp 1)) := by
  set t := optThreshold n hn
  have ht1 : 1 ≤ t := optThreshold_ge_one hn
  have htn : t ≤ n := optThreshold_le hn
  have hval_eq : secretaryLPValue n = thresholdVal n t := secretaryLPValue_eq_opt hn
  have hthresh_adm : Admissible (thresholdPolicy (n := n) (R := R) t) :=
    thresholdPolicy_admissible t
  have hthresh_win : winProbability μ ν (thresholdPolicy (n := n) (R := R) t) =
      ENNReal.ofReal (secretaryLPValue n) := by
    rw [admissible_winProbability_eq_objective hn μ ν hμ hthresh_adm,
      thresholdPolicy_policyVec_eq μ ν hμ ht1, thresholdVec_objective hn ht1 htn, hval_eq]
  have hsw_eq : (secretaryWithAdvice hn μ ν).val = ENNReal.ofReal (secretaryLPValue n) := by
    have hlub := (secretaryWithAdvice hn μ ν).property
    apply le_antisymm
    · refine hlub.2 ?_
      rintro _ ⟨⟨τ, hτ⟩, rfl⟩
      dsimp only
      rw [admissible_winProbability_eq_objective hn μ ν hμ hτ]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hval_eq]
      exact secretaryLPObjective_le_opt hn (admissible_policyVec_feasible μ ν hμ hτ)
    · rw [← hthresh_win]
      exact hlub.1 ⟨⟨thresholdPolicy t, hthresh_adm⟩, rfl⟩
  refine ⟨hsw_eq, ?_, ?_, tendsto_secretaryLPValue⟩
  · refine ⟨thresholdVec n t, thresholdVec_feasible ht1,
      (thresholdVec_objective hn ht1 htn).trans hval_eq.symm,
      t, ht1, Nat.le_succ_of_le htn, ?_, fun i hi => thresholdVec_tight ht1 i hi⟩
    intro i hi
    simp [thresholdVec, hi]
  · exact ⟨t, ht1, Nat.le_succ_of_le htn, hthresh_adm, hthresh_win.trans hsw_eq.symm⟩

end MathlibExt.Probability.SecretaryLP
