/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.InverseAckermann
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Growth of the Davenport–Schinzel inverse Ackermann hierarchy

The growth comparisons are the exercises at the end of the definition in *Computational
Geometry*, ETH Zürich lecture notes, autumn 2013, Chapter 12, p. 138.
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>
-/

public section

open Filter
open scoped Asymptotics

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

private theorem inverseAckermannLevel_le_half : ∀ k n : ℕ,
    inverseAckermannLevel k n ≤ (n + 1) / 2
  | 0, n => by rw [inverseAckermannLevel_zero]
  | k + 1, n => by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ 1
      · rw [inverseAckermannLevel_succ_of_le_one k hn]
        exact Nat.zero_le _
      have hlt : 1 < n := Nat.lt_of_not_ge hn
      rw [inverseAckermannLevel_succ_of_one_lt k hlt]
      have hfk : inverseAckermannLevel k n ≤ (n + 1) / 2 :=
        inverseAckermannLevel_le_half k n
      by_cases hm : inverseAckermannLevel k n ≤ 1
      · rw [inverseAckermannLevel_succ_of_le_one k hm]
        omega
      have := ih (inverseAckermannLevel k n) (by omega)
      omega

private theorem inverseAckermannLevel_lt_self (k : ℕ) {n : ℕ} (hn : 1 < n) :
    inverseAckermannLevel k n < n := by
  have := inverseAckermannLevel_le_half k n
  omega

/-- Each row of the inverse Ackermann hierarchy is monotone in its argument. -/
theorem inverseAckermannLevel_mono : ∀ k : ℕ, Monotone (inverseAckermannLevel k)
  | 0 => fun _ _ hab ↦ by
    simp only [inverseAckermannLevel_zero]
    omega
  | k + 1 => fun a b hab ↦ by
    have hmono : Monotone (inverseAckermannLevel k) := inverseAckermannLevel_mono k
    have hb := (inverseAckermannLevel_succ_isLeast k b).1
    have ha : ((inverseAckermannLevel k)^[inverseAckermannLevel (k + 1) b]) a ≤ 1 :=
      (hmono.iterate _ hab).trans hb
    exact (inverseAckermannLevel_succ_isLeast k a).2 ha

private theorem exists_le_inverseAckermannLevel :
    ∀ k B : ℕ, ∃ N : ℕ, B ≤ inverseAckermannLevel k N
  | 0, B => ⟨2 * B, by rw [inverseAckermannLevel_zero]; omega⟩
  | k + 1, 0 => ⟨0, Nat.zero_le _⟩
  | k + 1, B + 1 => by
    obtain ⟨M, hM⟩ := exists_le_inverseAckermannLevel (k + 1) B
    obtain ⟨N₀, hN₀⟩ := exists_le_inverseAckermannLevel k (max M 2)
    refine ⟨max N₀ 2, ?_⟩
    have h1 : 1 < max N₀ 2 := by omega
    rw [inverseAckermannLevel_succ_of_one_lt k h1]
    have hle1 : M ≤ inverseAckermannLevel k (max N₀ 2) :=
      (le_max_left M 2).trans (hN₀.trans (inverseAckermannLevel_mono k (le_max_left N₀ 2)))
    have hle2 : B ≤ inverseAckermannLevel (k + 1) (inverseAckermannLevel k (max N₀ 2)) :=
      hM.trans (inverseAckermannLevel_mono (k + 1) hle1)
    omega

/-- Each row of the inverse Ackermann hierarchy tends to infinity. -/
theorem inverseAckermannLevel_tendsto_atTop (k : ℕ) :
    Tendsto (inverseAckermannLevel k) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_le_inverseAckermannLevel k B
  exact ⟨N, fun n hn ↦ hN.trans (inverseAckermannLevel_mono k hn)⟩

private theorem iterate_tendsto_atTop {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    ∀ j : ℕ, Tendsto (g^[j]) atTop atTop
  | 0 => tendsto_id
  | j + 1 => by
    rw [Function.iterate_succ]
    exact (iterate_tendsto_atTop hg j).comp hg

private def NatDominates (a b : ℕ → ℕ) : Prop :=
  ∀ M : ℕ, ∃ T : ℕ, ∀ t ≥ T, M * a t ≤ b t

private theorem isLittleO_of_natDominates {a b : ℕ → ℕ} (h : NatDominates a b) :
    (fun t : ℕ ↦ (a t : ℝ)) =o[atTop] (fun t : ℕ ↦ (b t : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨M, hM⟩ := exists_nat_gt c⁻¹
  obtain ⟨T, hT⟩ := h M
  rw [eventually_atTop]
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (1 : ℝ) ≤ c * M := by
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hc).mp hM.le
  have hmul : (M : ℝ) * (a t : ℝ) ≤ (b t : ℝ) := by exact_mod_cast hT t ht
  calc
    (a t : ℝ) = (a t : ℝ) * 1 := (mul_one _).symm
    _ ≤ (a t : ℝ) * (c * M) :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ = c * ((M : ℝ) * (a t : ℝ)) := by ring
    _ ≤ c * (b t : ℝ) := mul_le_mul_of_nonneg_left hmul hc.le

private theorem sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by decide
  | m + 5, _ => by
    have ih := sq_le_two_pow (m + 4) (by omega)
    have hpow : 2 ^ (m + 5) = 2 * 2 ^ (m + 4) := by rw [pow_succ']
    have hlin : (m + 5) * (m + 5) ≤ 2 * ((m + 4) * (m + 4)) := by nlinarith
    omega

private theorem natDominates_level_zero :
    NatDominates (inverseAckermannLevel 1) (inverseAckermannLevel 0) := by
  intro M
  let R : ℕ := max 4 (2 * M + 2)
  refine ⟨2 ^ R + 1, fun t ht ↦ ?_⟩
  rw [inverseAckermannLevel_one, inverseAckermannLevel_zero]
  set r := Nat.clog 2 t
  have hR_lt : R < r := by
    by_contra hle
    have h1 : t ≤ 2 ^ r := Nat.le_pow_clog (by decide : 1 < 2) t
    have h2 : 2 ^ r ≤ 2 ^ R := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hle)
    omega
  have hr_pos : 1 ≤ r := by omega
  have hpow_lt : 2 ^ (r - 1) < t := by
    by_contra hle
    have hclog : Nat.clog 2 t ≤ r - 1 :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.le_of_not_lt hle)
    omega
  set m := r - 1
  have hm4 : 4 ≤ m := by omega
  have hmM : 2 * M + 1 ≤ m := by omega
  have hsq : m * m ≤ 2 ^ m := sq_le_two_pow m hm4
  have hr_eq : r = m + 1 := by omega
  have hmul : 2 * (M * r) ≤ m * m := by
    rw [hr_eq]
    nlinarith
  omega

private theorem level_succ_le_add_iterate (k : ℕ) :
    ∀ j n : ℕ, inverseAckermannLevel (k + 1) n ≤
      j + inverseAckermannLevel (k + 1) (((inverseAckermannLevel k)^[j]) n)
  | 0, _ => by simp
  | j + 1, n => by
    by_cases hn : n ≤ 1
    · rw [inverseAckermannLevel_succ_of_le_one k hn]
      exact Nat.zero_le _
    rw [inverseAckermannLevel_succ_of_one_lt k (Nat.lt_of_not_ge hn),
      Function.iterate_succ_apply]
    have ih := level_succ_le_add_iterate k j (inverseAckermannLevel k n)
    omega

private theorem add_level_succ_iterate_le (k L n : ℕ) (hL : L ≤ inverseAckermannLevel (k + 1) n) :
    L + inverseAckermannLevel (k + 1) (((inverseAckermannLevel k)^[L]) n) ≤
      inverseAckermannLevel (k + 1) n := by
  set r := inverseAckermannLevel (k + 1) n
  have hreach : ((inverseAckermannLevel k)^[r - L]) (((inverseAckermannLevel k)^[L]) n) ≤ 1 := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hL]
    exact (inverseAckermannLevel_succ_isLeast k n).1
  have hle : inverseAckermannLevel (k + 1) (((inverseAckermannLevel k)^[L]) n) ≤ r - L :=
    (inverseAckermannLevel_succ_isLeast k _).2 hreach
  omega

private theorem natDominates_level : ∀ k : ℕ,
    NatDominates (inverseAckermannLevel (k + 1)) (inverseAckermannLevel k)
  | 0 => natDominates_level_zero
  | k + 1 => by
    have ih := natDominates_level k
    intro M
    by_cases hM : M = 0
    · exact ⟨0, fun _ _ ↦ by simp [hM]⟩
    let L : ℕ := 2 * M
    have hL2 : 2 ≤ L := by omega
    obtain ⟨T₂, hT₂⟩ := ih 2
    have hiter_tendsto : Tendsto ((inverseAckermannLevel k)^[L - 1]) atTop atTop :=
      iterate_tendsto_atTop (inverseAckermannLevel_tendsto_atTop k) (L - 1)
    obtain ⟨B₁, hB₁⟩ := tendsto_atTop_atTop.mp (inverseAckermannLevel_tendsto_atTop (k + 1)) L
    obtain ⟨B₂, hB₂⟩ := tendsto_atTop_atTop.mp
      ((inverseAckermannLevel_tendsto_atTop (k + 1)).comp hiter_tendsto) (L - 1)
    obtain ⟨B₃, hB₃⟩ := tendsto_atTop_atTop.mp hiter_tendsto T₂
    let B : ℕ := max 2 (max B₁ (max B₂ B₃))
    have hstep : ∀ m ≥ B,
        inverseAckermannLevel (k + 1) m ≤ ((inverseAckermannLevel k)^[L]) m := by
      intro m hm
      set y := ((inverseAckermannLevel k)^[L - 1]) m
      have hy_ge_T₂ : T₂ ≤ y := hB₃ m (le_trans (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))) hm)
      have hfk_y : 2 * inverseAckermannLevel (k + 1) y ≤ inverseAckermannLevel k y :=
        hT₂ y hy_ge_T₂
      have hL1_le : L - 1 ≤ inverseAckermannLevel (k + 1) y :=
        hB₂ m (le_trans (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_max_right _ _))) hm)
      have hbound : inverseAckermannLevel (k + 1) m ≤
          (L - 1) + inverseAckermannLevel (k + 1) y :=
        level_succ_le_add_iterate k (L - 1) m
      have hiter_eq : inverseAckermannLevel k y = ((inverseAckermannLevel k)^[L]) m := by
        have hL_eq : L = (L - 1) + 1 := by omega
        conv_rhs => rw [hL_eq, Function.iterate_succ_apply']
      rw [← hiter_eq]
      omega
    let C : ℕ := L * inverseAckermannLevel (k + 2) B
    have hlinear : ∀ t : ℕ,
        L * inverseAckermannLevel (k + 2) t ≤ inverseAckermannLevel (k + 1) t + C := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t iht =>
        by_cases ht : t ≤ B
        · have hmono := inverseAckermannLevel_mono (k + 2) ht
          have hmul : L * inverseAckermannLevel (k + 2) t ≤ C := Nat.mul_le_mul_left L hmono
          omega
        have htB : B ≤ t := Nat.le_of_not_ge ht
        have ht1 : 1 < t := by omega
        have hlt_t : inverseAckermannLevel (k + 1) t < t :=
          inverseAckermannLevel_lt_self (k + 1) ht1
        have hrec := iht (inverseAckermannLevel (k + 1) t) hlt_t
        have hL_le_f : L ≤ inverseAckermannLevel (k + 1) t :=
          hB₁ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htB)
        have hmono_jump : inverseAckermannLevel (k + 1) (inverseAckermannLevel (k + 1) t) ≤
            inverseAckermannLevel (k + 1) (((inverseAckermannLevel k)^[L]) t) :=
          inverseAckermannLevel_mono (k + 1) (hstep t htB)
        have hdrop : L + inverseAckermannLevel (k + 1) (((inverseAckermannLevel k)^[L]) t) ≤
            inverseAckermannLevel (k + 1) t :=
          add_level_succ_iterate_le k L t hL_le_f
        change L * inverseAckermannLevel (k + 2) t ≤ inverseAckermannLevel (k + 1) t + C
        rw [inverseAckermannLevel_succ_of_one_lt (k + 1) ht1]
        change L * (1 + inverseAckermannLevel (k + 2) (inverseAckermannLevel (k + 1) t)) ≤ _
        have hmul_eq : L * (1 + inverseAckermannLevel (k + 2) (inverseAckermannLevel (k + 1) t)) =
            L + L * inverseAckermannLevel (k + 2) (inverseAckermannLevel (k + 1) t) := by ring
        omega
    obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp (inverseAckermannLevel_tendsto_atTop (k + 1)) C
    refine ⟨T, fun t ht ↦ ?_⟩
    change M * inverseAckermannLevel (k + 2) t ≤ inverseAckermannLevel (k + 1) t
    have hl := hlinear t
    have hC := hT t ht
    have hLM : L * inverseAckermannLevel (k + 2) t =
        2 * (M * inverseAckermannLevel (k + 2) t) := by
      dsimp only [L]
      ring
    omega

/-- For each fixed `k`, the source's row `k + 2` is little-o of row `k + 1` as the natural input
`t` tends to infinity. Both values are regarded as real numbers. -/
theorem inverseAckermannLevel_succ_isLittleO (k : ℕ) :
    (fun t : ℕ ↦ (inverseAckermannLevel (k + 1) t : ℝ)) =o[atTop]
      (fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ)) :=
  isLittleO_of_natDominates (natDominates_level k)

private theorem level_succ_lt_of_three_lt {k n : ℕ} (h : 3 < inverseAckermannLevel k n) :
    inverseAckermannLevel (k + 1) n < inverseAckermannLevel k n := by
  have hn := inverseAckermannLevel_le_half k n
  have hm := inverseAckermannLevel_le_half (k + 1) (inverseAckermannLevel k n)
  rw [inverseAckermannLevel_succ_of_one_lt k (by omega)]
  omega

private theorem inverseAckermann_le_add_level (k t : ℕ) :
    inverseAckermann t ≤ k + 2 + inverseAckermannLevel (k + 1) t := by
  have hex : ∃ j ≤ inverseAckermannLevel (k + 1) t, inverseAckermannLevel (k + 1 + j) t ≤ 3 := by
    by_contra hall
    push Not at hall
    have hdrop : ∀ j ≤ inverseAckermannLevel (k + 1) t,
        inverseAckermannLevel (k + 1 + j) t + j ≤ inverseAckermannLevel (k + 1) t := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep := level_succ_lt_of_three_lt (hall j (by omega))
        have ih' := ih (by omega)
        have heq : k + 1 + (j + 1) = (k + 1 + j) + 1 := by omega
        rw [heq]
        omega
    have hlast := hdrop (inverseAckermannLevel (k + 1) t) le_rfl
    have hgt := hall (inverseAckermannLevel (k + 1) t) le_rfl
    omega
  obtain ⟨j, hj, hle3⟩ := hex
  have hmem : k + 1 + j + 1 ∈ { m : ℕ | 1 ≤ m ∧ inverseAckermannLevel (m - 1) t ≤ 3 } :=
    ⟨by omega, by simpa using hle3⟩
  have hmin := (inverseAckermann_isLeast t).2 hmem
  omega

/-- The inverse Ackermann function is little-o of each fixed positive source row as the natural
input `t` tends to infinity. Both values are regarded as real numbers. -/
theorem inverseAckermann_isLittleO_level (k : ℕ) :
    (fun t : ℕ ↦ (inverseAckermann t : ℝ)) =o[atTop]
      (fun t : ℕ ↦ (inverseAckermannLevel k t : ℝ)) := by
  apply isLittleO_of_natDominates
  intro M
  obtain ⟨T₁, hT₁⟩ := natDominates_level k (2 * M)
  obtain ⟨T₂, hT₂⟩ := tendsto_atTop_atTop.mp (inverseAckermannLevel_tendsto_atTop k)
    (2 * M * (k + 2))
  refine ⟨max T₁ T₂, fun t ht ↦ ?_⟩
  have h1 := hT₁ t (le_trans (le_max_left _ _) ht)
  have h2 := hT₂ t (le_trans (le_max_right _ _) ht)
  have h3 := inverseAckermann_le_add_level k t
  have h4 : 2 * (M * inverseAckermann t) ≤
      2 * M * (k + 2) + 2 * M * inverseAckermannLevel (k + 1) t := by
    nlinarith
  omega

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
