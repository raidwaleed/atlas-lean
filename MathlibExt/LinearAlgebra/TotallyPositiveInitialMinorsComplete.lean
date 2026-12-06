/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.HyperFibonacciToeplitz
public import MathlibExt.LinearAlgebra.Matrix.PositiveMinors
public import MathlibExt.NumberTheory.Recurrences.GeneralizedHyperFibonacci
public import MathlibExt.NumberTheory.Recurrences.HyperFibonacciBinomial
public import MathlibExt.NumberTheory.Recurrences.HyperFibonacciLogConcave
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Totally positive matrices, initial minors, and generalized hyper-Fibonacci Toeplitz matrices

This module proves the Gasca–Peña criterion for total positivity
(`hasPositiveMinors_iff_initial_minors_pos`), the Hankel determinant formula for generalized
hyper-Fibonacci numbers (`generalizedHyperFibonacci_hankel_det`), and the eventual positivity
and total positivity results for generalized hyper-Fibonacci, hyper `p`-Fibonacci, and hyper
`p`-Lucas Toeplitz matrices from Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui,
*Total Positivity of Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal
of Integer Sequences 29 (2026), Article 26.2.5.
-/

namespace MetaMathlibExt

namespace TotallyPositiveInitialMinorsComplete

open _root_.Matrix Finset Filter
open scoped Topology BigOperators

/-! ### Section 1: Gasca–Peña criterion via Neville elimination -/

/-- Add `m` times row `i - 1` to row `i` (requires `1 ≤ i < n`). -/
private def addRowBelow {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n) (m : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c =>
    if r.val = i then M r c + m * M ⟨i - 1, by omega⟩ c else M r c

/-- Subtract `m` times row `i - 1` from row `i`. -/
private lemma addRowBelow_neg {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n) (m : ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) :
    addRowBelow i hi1 hin m (addRowBelow i hi1 hin (-m) M) = M := by
  ext r c
  simp only [addRowBelow, of_apply]
  split_ifs with h1 h2
  · omega
  · ring
  · rfl

private lemma det_submatrix_addRowBelow_of_not_mem {n k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n)
    (m : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin k → Fin n)
    (hi : ∀ a, (r a).val ≠ i) :
    ((addRowBelow i hi1 hin m M).submatrix r c).det = (M.submatrix r c).det := by
  congr 1
  ext a b
  simp [addRowBelow, hi a]

private lemma det_submatrix_addRowBelow_of_mem_both {n k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n)
    (m : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin k → Fin n) (hr : StrictMono r)
    {a₀ a₁ : Fin k} (ha₀ : (r a₀).val = i - 1) (ha₁ : (r a₁).val = i) :
    ((addRowBelow i hi1 hin m M).submatrix r c).det = (M.submatrix r c).det := by
  have hne : a₁ ≠ a₀ := by
    intro h; subst h; omega
  have heq : (addRowBelow i hi1 hin m M).submatrix r c =
      (M.submatrix r c).updateRow a₁
        ((M.submatrix r c) a₁ + m • (M.submatrix r c) a₀) := by
    ext a b
    simp only [submatrix_apply, addRowBelow, of_apply, updateRow_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases ha : a = a₁
    · subst ha
      simp only [ha₁, ↓reduceIte]
      have hprev : r a₀ = ⟨i - 1, by omega⟩ := Fin.ext ha₀
      rw [hprev]
    · have hne' : (r a).val ≠ i := by
        intro h
        exact ha (hr.injective (Fin.ext (by omega)))
      simp [ha, hne']
  rw [heq, det_updateRow_add_smul_self _ hne]

private lemma det_submatrix_addRowBelow_of_mem_only {n k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n)
    (m : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) (r c : Fin k → Fin n) (hr : StrictMono r)
    {a₁ : Fin k} (ha₁ : (r a₁).val = i) :
    ((addRowBelow i hi1 hin m M).submatrix r c).det =
      (M.submatrix r c).det +
        m * (M.submatrix (Function.update r a₁ ⟨i - 1, by omega⟩) c).det := by
  have heq : (addRowBelow i hi1 hin m M).submatrix r c =
      (M.submatrix r c).updateRow a₁
        ((M.submatrix r c) a₁ +
          m • fun b => M ⟨i - 1, by omega⟩ (c b)) := by
    ext a b
    simp only [submatrix_apply, addRowBelow, of_apply, updateRow_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases ha : a = a₁
    · subst ha; simp [ha₁]
    · have hne' : (r a).val ≠ i := by
        intro h
        exact ha (hr.injective (Fin.ext (by omega)))
      simp [ha, hne']
  rw [heq, det_updateRow_add, det_updateRow_smul, updateRow_eq_self]
  congr 1; congr 1; congr 1
  ext a b
  simp only [submatrix_apply, updateRow_apply, Function.update_apply]
  split_ifs <;> rfl

private lemma strictMono_update_pred {n k : ℕ} {r : Fin k → Fin n} (hr : StrictMono r)
    (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n) {a₁ : Fin k} (ha₁ : (r a₁).val = i)
    (hnot : ∀ a, (r a).val ≠ i - 1) :
    StrictMono (Function.update r a₁ ⟨i - 1, by omega⟩) := by
  intro a b hab
  simp only [Function.update_apply]
  by_cases ha : a = a₁
  · subst ha
    have hne : b ≠ a := hab.ne'
    simp only [↓reduceIte, hne]
    have hlt := hr hab
    exact Fin.mk_lt_mk.mpr (by omega)
  · by_cases hb : b = a₁
    · subst hb
      simp only [ha, ↓reduceIte]
      have hlt := hr hab
      have hne' := hnot a
      exact Fin.mk_lt_mk.mpr (by omega)
    · simp only [ha, hb, ↓reduceIte]
      exact hr hab

/-- Left-applying `addRowBelow` with `m > 0` preserves nonnegativity of all minors. -/
private lemma minors_nonneg_addRowBelow {n : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n)
    {m : ℝ} (hm : 0 ≤ m) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      0 ≤ (M.submatrix r c).det) :
    ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      0 ≤ ((addRowBelow i hi1 hin m M).submatrix r c).det := by
  intro k r c hr hc
  by_cases h1 : ∃ a₁, (r a₁).val = i
  · obtain ⟨a₁, ha₁⟩ := h1
    by_cases h0 : ∃ a₀, (r a₀).val = i - 1
    · obtain ⟨a₀, ha₀⟩ := h0
      rw [det_submatrix_addRowBelow_of_mem_both i hi1 hin m M r c hr ha₀ ha₁]
      exact hM k r c hr hc
    · push Not at h0
      rw [det_submatrix_addRowBelow_of_mem_only i hi1 hin m M r c hr ha₁]
      have h1' := hM k r c hr hc
      have h2' := hM k (Function.update r a₁ ⟨i - 1, by omega⟩) c
        (strictMono_update_pred hr i hi1 hin ha₁ h0) hc
      nlinarith
  · push Not at h1
    rw [det_submatrix_addRowBelow_of_not_mem i hi1 hin m M r c h1]
    exact hM k r c hr hc

/-- Left-applying `addRowBelow` with `m ≥ 0` never decreases any minor when all minors of `M`
are nonnegative. -/
private lemma det_submatrix_le_addRowBelow {n k : ℕ} (i : ℕ) (hi1 : 1 ≤ i) (hin : i < n)
    {m : ℝ} (hm : 0 ≤ m) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      0 ≤ (M.submatrix r c).det)
    (r c : Fin k → Fin n) (hr : StrictMono r) (hc : StrictMono c) :
    (M.submatrix r c).det ≤ ((addRowBelow i hi1 hin m M).submatrix r c).det := by
  by_cases h1 : ∃ a₁, (r a₁).val = i
  · obtain ⟨a₁, ha₁⟩ := h1
    by_cases h0 : ∃ a₀, (r a₀).val = i - 1
    · obtain ⟨a₀, ha₀⟩ := h0
      rw [det_submatrix_addRowBelow_of_mem_both i hi1 hin m M r c hr ha₀ ha₁]
    · push Not at h0
      rw [det_submatrix_addRowBelow_of_mem_only i hi1 hin m M r c hr ha₁]
      have h2' := hM k (Function.update r a₁ ⟨i - 1, by omega⟩) c
        (strictMono_update_pred hr i hi1 hin ha₁ h0) hc
      nlinarith
  · push Not at h1
    rw [det_submatrix_addRowBelow_of_not_mem i hi1 hin m M r c h1]

/-- Apply `addRowBelow t (l t) ... (addRowBelow 1 (l 1) M)` for `t = 1, ..., s`. -/
private def applyRowOps {n : ℕ} (l : ℕ → ℝ) :
    ∀ s : ℕ, s < n → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ
  | 0, _, M => M
  | s + 1, hs, M =>
      addRowBelow (s + 1) (by omega) hs (l (s + 1)) (applyRowOps l s (by omega) M)

private lemma minors_nonneg_applyRowOps {n : ℕ} (l : ℕ → ℝ) (hl : ∀ t, 1 ≤ t → t < n → 0 < l t)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      0 ≤ (M.submatrix r c).det)
    (s : ℕ) (hs : s < n) :
    ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      0 ≤ ((applyRowOps l s hs M).submatrix r c).det := by
  induction s with
  | zero => exact hM
  | succ s ih =>
    exact minors_nonneg_addRowBelow (s + 1) (by omega) hs (hl (s + 1) (by omega) hs).le
      (ih (by omega))

/-- Key propagation lemma: if all minors of `M` are nonnegative and every minor with `r 0 = 0`
(for `c` satisfying `P c`) is positive, then after `applyRowOps l s`, every minor with
`(r 0).val ≤ s` (and `P c`) is positive. -/
private lemma det_pos_applyRowOps {n : ℕ} (l : ℕ → ℝ) (hl : ∀ t, 1 ≤ t → t < n → 0 < l t)
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ (k : ℕ) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      0 ≤ (M.submatrix r c).det)
    (P : ∀ {k : ℕ}, (Fin k → Fin n) → Prop)
    (hM0 : ∀ (k : ℕ) (hk : 0 < k) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      P c → (r ⟨0, hk⟩).val = 0 → 0 < (M.submatrix r c).det)
    (s : ℕ) (hs : s < n) :
    ∀ (k : ℕ) (hk : 0 < k) (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      P c → (r ⟨0, hk⟩).val ≤ s → 0 < ((applyRowOps l s hs M).submatrix r c).det := by
  induction s with
  | zero =>
    intro k hk r c hr hc hPc hr0
    exact hM0 k hk r c hr hc hPc (by omega)
  | succ s ih =>
    intro k hk r c hr hc hPc hr0
    have hnn := minors_nonneg_applyRowOps l hl hM s (by omega)
    by_cases hlt : (r ⟨0, hk⟩).val ≤ s
    · exact lt_of_lt_of_le (ih (by omega) k hk r c hr hc hPc hlt)
        (det_submatrix_le_addRowBelow (s + 1) (by omega) hs (hl (s + 1) (by omega) hs).le hnn
          r c hr hc)
    · have heq : (r ⟨0, hk⟩).val = s + 1 := by omega
      have hnot : ∀ a : Fin k, (r a).val ≠ s := by
        intro a ha
        have hle : (⟨0, hk⟩ : Fin k) ≤ a := Fin.mk_le_mk.mpr (Nat.zero_le _)
        have hle' := hr.monotone hle
        have : (r ⟨0, hk⟩).val ≤ (r a).val := hle'
        omega
      change 0 < ((addRowBelow (s + 1) (by omega) hs (l (s + 1))
        (applyRowOps l s (by omega) M)).submatrix r c).det
      rw [det_submatrix_addRowBelow_of_mem_only (s + 1) (by omega) hs (l (s + 1)) _ r c hr heq]
      have hr' : StrictMono (Function.update r ⟨0, hk⟩ ⟨s, by omega⟩) :=
        strictMono_update_pred hr (s + 1) (by omega) hs heq hnot
      have h1 := hnn k r c hr hc
      have h2 := ih (by omega) k hk (Function.update r ⟨0, hk⟩ ⟨s, by omega⟩) c hr' hc hPc
        (by simp)
      have hl' := hl (s + 1) (by omega) hs
      exact add_pos_of_nonneg_of_pos h1 (mul_pos hl' h2)

/-- Block diagonal matrix `diag(a₀, A')` of size `(n + 1) × (n + 1)`. -/
private def blockDiag1 {n : ℕ} (a₀ : ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j =>
    Fin.cases (Fin.cases a₀ (fun _ => 0) j) (fun i' => Fin.cases 0 (fun j' => A' i' j') j) i

private lemma blockDiag1_zero_zero {n : ℕ} (a₀ : ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) :
    blockDiag1 a₀ A' 0 0 = a₀ := rfl

private lemma blockDiag1_zero_succ {n : ℕ} (a₀ : ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    blockDiag1 a₀ A' 0 j.succ = 0 := rfl

private lemma blockDiag1_succ_zero {n : ℕ} (a₀ : ℝ) (A' : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    blockDiag1 a₀ A' i.succ 0 = 0 := rfl

private lemma blockDiag1_succ_succ {n : ℕ} (a₀ : ℝ) (A' : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : blockDiag1 a₀ A' i.succ j.succ = A' i j := rfl

private lemma det_submatrix_blockDiag1_nonneg {n : ℕ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA' : Matrix.HasPositiveMinors A')
    (k : ℕ) (r c : Fin k → Fin (n + 1)) (hr : StrictMono r) (hc : StrictMono c) :
    0 ≤ ((blockDiag1 a₀ A').submatrix r c).det := by
  cases k with
  | zero => simp
  | succ k =>
    by_cases hr0 : r 0 = 0
    · by_cases hc0 : c 0 = 0
      · -- Both start at 0: Laplace expand along row 0.
        rw [det_succ_row_zero]
        rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp only [Fin.val_zero, pow_zero, one_mul, submatrix_apply, hr0, hc0,
            blockDiag1_zero_zero, Fin.succAbove_zero]
          have hr_ne : ∀ a : Fin k, r a.succ ≠ 0 := fun a => by
            have h := hr (Fin.succ_pos a); rw [hr0] at h; exact h.ne'
          have hc_ne : ∀ b : Fin k, c b.succ ≠ 0 := fun b => by
            have h := hc (Fin.succ_pos b); rw [hc0] at h; exact h.ne'
          have hsub : ((blockDiag1 a₀ A').submatrix r c).submatrix Fin.succ Fin.succ =
              A'.submatrix (fun a : Fin k => (r a.succ).pred (hr_ne a))
                (fun b : Fin k => (c b.succ).pred (hc_ne b)) := by
            ext a b
            simp only [submatrix_apply]
            conv_lhs => rw [← Fin.succ_pred (r a.succ) (hr_ne a),
              ← Fin.succ_pred (c b.succ) (hc_ne b)]
            rfl
          rw [hsub]
          refine mul_nonneg ha₀.le (hA' k _ _ ?_ ?_).le
          · intro a b hab
            have h : (r a.succ).val < (r b.succ).val := hr (Fin.succ_lt_succ_iff.mpr hab)
            have h0 : 0 < (r a.succ).val := Nat.pos_of_ne_zero (fun e => hr_ne a (Fin.ext e))
            rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]; omega
          · intro a b hab
            have h : (c a.succ).val < (c b.succ).val := hc (Fin.succ_lt_succ_iff.mpr hab)
            have h0 : 0 < (c a.succ).val := Nat.pos_of_ne_zero (fun e => hc_ne a (Fin.ext e))
            rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]; omega
        · intro j _ hj
          have hcne : c j ≠ 0 := by
            have h := hc (Fin.pos_of_ne_zero hj)
            rw [hc0] at h; exact h.ne'
          have hzero : blockDiag1 a₀ A' (r 0) (c j) = 0 := by
            rw [hr0, ← Fin.succ_pred (c j) hcne]; rfl
          simp [hzero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- Row 0 of submatrix is all 0.
        rw [det_eq_zero_of_row_eq_zero (0 : Fin (k + 1)) (fun j => by
          have hcne : c j ≠ 0 := by
            by_cases hj : j = 0
            · subst hj; exact hc0
            · have h := hc (Fin.pos_of_ne_zero hj)
              exact (lt_of_le_of_lt (Fin.zero_le _) h).ne'
          simp only [submatrix_apply, hr0]
          rw [← Fin.succ_pred (c j) hcne]
          rfl)]
    · by_cases hc0 : c 0 = 0
      · -- Col 0 of submatrix is all 0.
        rw [det_eq_zero_of_column_eq_zero (0 : Fin (k + 1)) (fun i => by
          have hrne : r i ≠ 0 := by
            by_cases hi : i = 0
            · subst hi; exact hr0
            · have h := hr (Fin.pos_of_ne_zero hi)
              exact (lt_of_le_of_lt (Fin.zero_le _) h).ne'
          simp only [submatrix_apply, hc0]
          rw [← Fin.succ_pred (r i) hrne]
          rfl)]
      · -- Neither starts at 0: submatrix of A'.
        have hr_ne : ∀ a : Fin (k + 1), r a ≠ 0 := fun a => by
          by_cases ha : a = 0
          · subst ha; exact hr0
          · exact (lt_of_le_of_lt (Fin.zero_le _) (hr (Fin.pos_of_ne_zero ha))).ne'
        have hc_ne : ∀ b : Fin (k + 1), c b ≠ 0 := fun b => by
          by_cases hb : b = 0
          · subst hb; exact hc0
          · exact (lt_of_le_of_lt (Fin.zero_le _) (hc (Fin.pos_of_ne_zero hb))).ne'
        have hsub : (blockDiag1 a₀ A').submatrix r c =
            A'.submatrix (fun a : Fin (k + 1) => (r a).pred (hr_ne a))
              (fun b : Fin (k + 1) => (c b).pred (hc_ne b)) := by
          ext a b
          simp only [submatrix_apply]
          conv_lhs => rw [← Fin.succ_pred (r a) (hr_ne a), ← Fin.succ_pred (c b) (hc_ne b)]
          rfl
        rw [hsub]
        exact (hA' (k + 1) _ _
          (fun a b hab => by
            have h : (r a).val < (r b).val := hr hab
            have h0 : 0 < (r a).val := Nat.pos_of_ne_zero (fun e => hr_ne a (Fin.ext e))
            rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]; omega)
          (fun a b hab => by
            have h : (c a).val < (c b).val := hc hab
            have h0 : 0 < (c a).val := Nat.pos_of_ne_zero (fun e => hc_ne a (Fin.ext e))
            rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]; omega)).le

private lemma det_submatrix_blockDiag1_pos_of_zero {n : ℕ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA' : Matrix.HasPositiveMinors A')
    (k : ℕ) (hk : 0 < k) (r c : Fin k → Fin (n + 1)) (hr : StrictMono r) (hc : StrictMono c)
    (hr0 : (r ⟨0, hk⟩).val = 0) (hc0 : (c ⟨0, hk⟩).val = 0) :
    0 < ((blockDiag1 a₀ A').submatrix r c).det := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hr0' : r 0 = 0 := Fin.ext hr0
  have hc0' : c 0 = 0 := Fin.ext hc0
  rw [det_succ_row_zero, Finset.sum_eq_single (0 : Fin (k' + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, submatrix_apply, hr0', hc0',
      blockDiag1_zero_zero, Fin.succAbove_zero]
    have hr_ne : ∀ a : Fin k', r a.succ ≠ 0 := fun a => by
      have h := hr (Fin.succ_pos a); rw [hr0'] at h; exact h.ne'
    have hc_ne : ∀ b : Fin k', c b.succ ≠ 0 := fun b => by
      have h := hc (Fin.succ_pos b); rw [hc0'] at h; exact h.ne'
    have hsub : ((blockDiag1 a₀ A').submatrix r c).submatrix Fin.succ Fin.succ =
        A'.submatrix (fun a : Fin k' => (r a.succ).pred (hr_ne a))
          (fun b : Fin k' => (c b.succ).pred (hc_ne b)) := by
      ext a b
      simp only [submatrix_apply]
      conv_lhs => rw [← Fin.succ_pred (r a.succ) (hr_ne a),
        ← Fin.succ_pred (c b.succ) (hc_ne b)]
      rfl
    rw [hsub]
    refine mul_pos ha₀ (hA' k' _ _ ?_ ?_)
    · intro a b hab
      have h : (r a.succ).val < (r b.succ).val := hr (Fin.succ_lt_succ_iff.mpr hab)
      have h0 : 0 < (r a.succ).val := Nat.pos_of_ne_zero (fun e => hr_ne a (Fin.ext e))
      rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]; omega
    · intro a b hab
      have h : (c a.succ).val < (c b.succ).val := hc (Fin.succ_lt_succ_iff.mpr hab)
      have h0 : 0 < (c a.succ).val := Nat.pos_of_ne_zero (fun e => hc_ne a (Fin.ext e))
      rw [Fin.lt_def, Fin.val_pred, Fin.val_pred]; omega
  · intro j _ hj
    have hcne : c j ≠ 0 := by
      have h := hc (Fin.pos_of_ne_zero hj)
      rw [hc0'] at h; exact h.ne'
    have hzero : blockDiag1 a₀ A' (r 0) (c j) = 0 := by
      rw [hr0', ← Fin.succ_pred (c j) hcne]; rfl
    simp [hzero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- If `A' : Matrix (Fin n) (Fin n) ℝ` is totally positive, `a₀ > 0`, and `l, u` are positive,
then applying row ops `l` and col ops `u` to `blockDiag1 a₀ A'` produces a totally positive
`(n + 1) × (n + 1)` matrix. -/
private lemma hasPositiveMinors_applyRowOps_colOps {n : ℕ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    {A' : Matrix (Fin n) (Fin n) ℝ} (hA' : Matrix.HasPositiveMinors A')
    (l u : ℕ → ℝ) (hl : ∀ t, 1 ≤ t → t < n + 1 → 0 < l t)
    (hu : ∀ t, 1 ≤ t → t < n + 1 → 0 < u t) :
    Matrix.HasPositiveMinors
      (applyRowOps u n (Nat.lt_succ_self n)
        (applyRowOps l n (Nat.lt_succ_self n) (blockDiag1 a₀ A')).transpose).transpose := by
  let C := blockDiag1 a₀ A'
  let B := applyRowOps l n (Nat.lt_succ_self n) C
  have hCnn := det_submatrix_blockDiag1_nonneg ha₀ hA'
  have hBnn := minors_nonneg_applyRowOps l hl hCnn n (Nat.lt_succ_self n)
  have hBpos : ∀ (k : ℕ) (hk : 0 < k) (r c : Fin k → Fin (n + 1)),
      StrictMono r → StrictMono c → (c ⟨0, hk⟩).val = 0 → 0 < (B.submatrix r c).det := by
    intro k hk r c hr hc hc0
    exact det_pos_applyRowOps l hl hCnn (fun {k'} c' => ∃ h : 0 < k', (c' ⟨0, h⟩).val = 0)
      (fun k' hk' r' c' hr' hc' ⟨_, hc0'⟩ hr0' =>
        det_submatrix_blockDiag1_pos_of_zero ha₀ hA' k' hk' r' c' hr' hc' hr0' hc0')
      n (Nat.lt_succ_self n) k hk r c hr hc ⟨hk, hc0⟩ (by omega)
  have hBTnn : ∀ (k : ℕ) (r c : Fin k → Fin (n + 1)), StrictMono r → StrictMono c →
      0 ≤ (B.transpose.submatrix r c).det := by
    intro k r c hr hc
    rw [← det_transpose, transpose_submatrix, transpose_transpose]
    exact hBnn k c r hc hr
  intro k r c hr hc
  cases k with
  | zero => simp
  | succ k =>
    rw [← det_transpose, transpose_submatrix, transpose_transpose]
    exact det_pos_applyRowOps u hu hBTnn (fun _ => True)
      (fun k' hk' r' c' hr' hc' _ hr0' => by
        rw [← det_transpose, transpose_submatrix, transpose_transpose]
        exact hBpos k' hk' c' r' hc' hr' hr0')
      n (Nat.lt_succ_self n) (k + 1) (Nat.succ_pos k) c r hc hr trivial (by omega)

/-- Explicit formula for `applyRowOps l s` when `M` is built by subtracting `l_i * row (i-1)` from
row `i` (bottom-up). -/
private lemma applyRowOps_sub {n : ℕ} (l : ℕ → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (s : ℕ) (hs : s < n) :
    applyRowOps l s hs (Matrix.of fun i j =>
      if h : 1 ≤ i.val ∧ i.val ≤ s then
        A i j - l i.val * A ⟨i.val - 1, by omega⟩ j
      else A i j) = A := by
  induction s generalizing A with
  | zero =>
    ext i j
    simp only [applyRowOps, of_apply]
    split_ifs with h
    · omega
    · rfl
  | succ s ih =>
    let A₁ := addRowBelow (s + 1) (by omega) hs (-l (s + 1)) A
    have hstep : (Matrix.of fun i j : Fin n =>
        if h : 1 ≤ i.val ∧ i.val ≤ s + 1 then
          A i j - l i.val * A ⟨i.val - 1, by omega⟩ j
        else A i j) =
        Matrix.of fun i j : Fin n =>
          if h : 1 ≤ i.val ∧ i.val ≤ s then
            A₁ i j - l i.val * A₁ ⟨i.val - 1, by omega⟩ j
          else A₁ i j := by
      ext i j
      simp only [of_apply, A₁, addRowBelow]
      by_cases h1 : 1 ≤ i.val ∧ i.val ≤ s
      · have hne : i.val ≠ s + 1 := by omega
        have hne' : i.val - 1 ≠ s + 1 := by omega
        simp [h1, show 1 ≤ i.val ∧ i.val ≤ s + 1 by omega, hne, hne']
      · by_cases h2 : i.val = s + 1
        · simp [h2]; ring
        · simp [h1, show ¬(1 ≤ i.val ∧ i.val ≤ s + 1) by omega, h2]
    dsimp only [applyRowOps]
    rw [show (Matrix.of fun i j =>
        if h : 1 ≤ i.val ∧ i.val ≤ s + 1 then
          A i j - l i.val * A ⟨i.val - 1, by omega⟩ j
        else A i j) = _ from hstep, ih A₁ (by omega)]
    exact addRowBelow_neg (s + 1) (by omega) hs (l (s + 1)) A

/-- Contiguous submatrix helper: `submatrix` with consecutive rows `i₀..i₀+k-1` and cols
`j₀..j₀+k-1`. -/
private abbrev contigSubmatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n) : Matrix (Fin k) (Fin k) ℝ :=
  A.submatrix (fun r : Fin k => (⟨i₀ + r.val, by omega⟩ : Fin n))
    (fun c : Fin k => (⟨j₀ + c.val, by omega⟩ : Fin n))

/-- Subtracting `l (i₀ + r) * row (r - 1)` from row `r` (for `r = 1..k`) preserves the
determinant of a `(k + 1) × (k + 1)` matrix. -/
private lemma det_sub_prev_rows {k : ℕ} (l : ℕ → ℝ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    (Matrix.of fun r c : Fin (k + 1) =>
      if h : 1 ≤ r.val then M r c - l r.val * M ⟨r.val - 1, by omega⟩ c else M r c).det =
    M.det := by
  have heq := applyRowOps_sub l M k (Nat.lt_succ_self k)
  have hdet : ∀ (s : ℕ) (hs : s < k + 1) (X : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ),
      (applyRowOps l s hs X).det = X.det := by
    intro s hs X
    induction s with
    | zero => rfl
    | succ s ih =>
      change (addRowBelow (s + 1) (by omega) hs (l (s + 1)) (applyRowOps l s (by omega) X)).det = _
      have h2 := det_submatrix_addRowBelow_of_mem_both (s + 1) (by omega) hs (l (s + 1))
        (applyRowOps l s (by omega) X) id id strictMono_id
        (a₀ := ⟨s, by omega⟩) (a₁ := ⟨s + 1, hs⟩) rfl rfl
      simp only [submatrix_id_id] at h2
      rw [h2, ih (by omega)]
  have hcongr : (Matrix.of fun r c : Fin (k + 1) =>
      if h : 1 ≤ r.val ∧ r.val ≤ k then M r c - l r.val * M ⟨r.val - 1, by omega⟩ c else M r c) =
      Matrix.of fun r c : Fin (k + 1) =>
        if h : 1 ≤ r.val then M r c - l r.val * M ⟨r.val - 1, by omega⟩ c else M r c := by
    ext r c
    simp [Nat.le_of_lt_succ r.isLt]
  rw [← hcongr, ← hdet k (Nat.lt_succ_self k), heq]

/-- Same for columns: subtracting `u c * col (c - 1)` from col `c` (for `c = 1..k`) preserves
the determinant. -/
private lemma det_sub_prev_cols {k : ℕ} (u : ℕ → ℝ) (M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) :
    (Matrix.of fun r c : Fin (k + 1) =>
      if h : 1 ≤ c.val then M r c - u c.val * M r ⟨c.val - 1, by omega⟩ else M r c).det =
    M.det := by
  rw [← det_transpose]
  have hT : (Matrix.of fun r c : Fin (k + 1) =>
      if h : 1 ≤ c.val then M r c - u c.val * M r ⟨c.val - 1, by omega⟩ else M r c).transpose =
      Matrix.of fun r c : Fin (k + 1) =>
        if h : 1 ≤ r.val then M.transpose r c - u r.val * M.transpose ⟨r.val - 1, by omega⟩ c
        else M.transpose r c := by
    ext r c; simp [transpose_apply]
  rw [hT, det_sub_prev_rows, det_transpose]

/-- If `A : Matrix (Fin n) (Fin n) ℝ` has all initial minors positive, then `A` is totally
positive. -/
private lemma hasPositiveMinors_of_initial_minors_pos :
    ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
      (∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), (i₀ = 0 ∨ j₀ = 0) →
        0 < (contigSubmatrix A k i₀ j₀ hi hj).det) →
      Matrix.HasPositiveMinors A
  | 0, A, _ => by
    intro k r c hr hc
    cases k with
    | zero => simp
    | succ k => exact Fin.elim0 (r 0)
  | n + 1, A, hinit => by
    -- Entries in column 0 and row 0 are 1×1 initial minors, hence positive.
    have hcol0 : ∀ i : Fin (n + 1), 0 < A i 0 := fun i => by
      have h := hinit 1 i.val 0 (by omega) (by omega) (Or.inr rfl)
      rw [det_unique] at h
      simpa [contigSubmatrix] using h
    have hrow0 : ∀ j : Fin (n + 1), 0 < A 0 j := fun j => by
      have h := hinit 1 0 j.val (by omega) (by omega) (Or.inl rfl)
      rw [det_unique] at h
      simpa [contigSubmatrix] using h
    -- Neville multipliers.
    let l : ℕ → ℝ := fun i =>
      if h : 1 ≤ i ∧ i < n + 1 then A ⟨i, h.2⟩ 0 / A ⟨i - 1, by omega⟩ 0 else 1
    let u : ℕ → ℝ := fun j =>
      if h : 1 ≤ j ∧ j < n + 1 then A 0 ⟨j, h.2⟩ / A 0 ⟨j - 1, by omega⟩ else 1
    have hl : ∀ t, 1 ≤ t → t < n + 1 → 0 < l t := fun t ht1 htn => by
      simp only [l, ht1, htn, and_self, ↓reduceDIte]
      exact div_pos (hcol0 _) (hcol0 _)
    have hu : ∀ t, 1 ≤ t → t < n + 1 → 0 < u t := fun t ht1 htn => by
      simp only [u, ht1, htn, and_self, ↓reduceDIte]
      exact div_pos (hrow0 _) (hrow0 _)
    -- Row-eliminated matrix B and fully eliminated matrix C = blockDiag1 (A 0 0) A'.
    let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
      if h : 1 ≤ i.val then A i j - l i.val * A ⟨i.val - 1, by omega⟩ j else A i j
    let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := Matrix.of fun i j =>
      if h : 1 ≤ j.val then B i j - u j.val * B i ⟨j.val - 1, by omega⟩ else B i j
    let A' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => C i.succ j.succ
    -- Verify C = blockDiag1 (A 0 0) A'.
    have hC_eq : C = blockDiag1 (A 0 0) A' := by
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp [C, B, blockDiag1_zero_zero]
        · simp only [C, B, of_apply, blockDiag1_zero_succ]
          have h1 : 1 ≤ j'.succ.val := by simp
          have h0 : ¬(1 ≤ (0 : Fin (n + 1)).val) := by simp
          simp only [h1, h0, ↓reduceDIte]
          have hu' : u j'.succ.val = A 0 j'.succ / A 0 j'.castSucc := by
            simp only [u, show 1 ≤ j'.succ.val ∧ j'.succ.val < n + 1 by omega,
              and_self, ↓reduceDIte]
            congr 1
          have hne : A 0 j'.castSucc ≠ 0 := (hrow0 j'.castSucc).ne'
          have hprev : (⟨j'.succ.val - 1, by omega⟩ : Fin (n + 1)) = j'.castSucc := by
            ext; simp
          rw [hu', hprev, div_mul_cancel₀ _ hne, sub_self]
      · refine Fin.cases ?_ (fun j' => ?_) j
        · simp only [C, B, of_apply, blockDiag1_succ_zero]
          have h1 : 1 ≤ i'.succ.val := by simp
          have h0 : ¬(1 ≤ (0 : Fin (n + 1)).val) := by simp
          simp only [h1, h0, ↓reduceDIte]
          have hl' : l i'.succ.val = A i'.succ 0 / A i'.castSucc 0 := by
            simp only [l, show 1 ≤ i'.succ.val ∧ i'.succ.val < n + 1 by omega,
              and_self, ↓reduceDIte]
            congr 1
          have hne : A i'.castSucc 0 ≠ 0 := (hcol0 i'.castSucc).ne'
          have hprev : (⟨i'.succ.val - 1, by omega⟩ : Fin (n + 1)) = i'.castSucc := by
            ext; simp
          rw [hl', hprev, div_mul_cancel₀ _ hne, sub_self]
        · simp [A', blockDiag1_succ_succ]
    -- Verify reconstruction: A = (applyRowOps u n (applyRowOps l n C).transpose).transpose.
    have hB_rec : applyRowOps l n (Nat.lt_succ_self n) B = A := by
      have hB' : B = Matrix.of fun i j : Fin (n + 1) =>
          if h : 1 ≤ i.val ∧ i.val ≤ n then
            A i j - l i.val * A ⟨i.val - 1, by omega⟩ j
          else A i j := by
        ext i j; simp [B, Nat.le_of_lt_succ i.isLt]
      rw [hB', applyRowOps_sub]
    have hA_rec :
        (applyRowOps u n (Nat.lt_succ_self n)
          (applyRowOps l n (Nat.lt_succ_self n) (blockDiag1 (A 0 0) A')).transpose).transpose =
        A := by
      have hcomm : applyRowOps l n (Nat.lt_succ_self n) C =
          Matrix.of fun i j : Fin (n + 1) =>
            if h : 1 ≤ j.val then A i j - u j.val * A i ⟨j.val - 1, by omega⟩ else A i j := by
        have hstep : ∀ (s : ℕ) (hs : s < n + 1) (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ),
            applyRowOps l s hs (Matrix.of fun i j =>
              if h : 1 ≤ j.val then X i j - u j.val * X i ⟨j.val - 1, by omega⟩ else X i j) =
            Matrix.of fun i j =>
              if h : 1 ≤ j.val then
                applyRowOps l s hs X i j - u j.val * applyRowOps l s hs X i ⟨j.val - 1, by omega⟩
              else applyRowOps l s hs X i j := by
          intro s hs X
          induction s with
          | zero => rfl
          | succ s ih =>
            change addRowBelow (s + 1) (by omega) hs (l (s + 1)) (applyRowOps l s (by omega) _) = _
            rw [ih (by omega)]
            ext i j
            simp only [applyRowOps, addRowBelow, of_apply]
            by_cases hj : 1 ≤ j.val <;> by_cases hi : i.val = s + 1
            · simp [hj, hi]; ring
            · simp [hj, hi]
            · simp [hj, hi]
            · simp [hj, hi]
        change applyRowOps l n (Nat.lt_succ_self n) (Matrix.of fun i j =>
          if h : 1 ≤ j.val then B i j - u j.val * B i ⟨j.val - 1, by omega⟩ else B i j) = _
        rw [hstep n (Nat.lt_succ_self n) B, hB_rec]
      rw [← hC_eq, hcomm]
      have hT : (Matrix.of fun i j : Fin (n + 1) =>
          if h : 1 ≤ j.val then A i j - u j.val * A i ⟨j.val - 1, by omega⟩ else A i j).transpose =
          Matrix.of fun i j : Fin (n + 1) =>
            if h : 1 ≤ i.val ∧ i.val ≤ n then
              A.transpose i j - u i.val * A.transpose ⟨i.val - 1, by omega⟩ j
            else A.transpose i j := by
        ext i j; simp [transpose_apply, Nat.le_of_lt_succ i.isLt]
      rw [hT, applyRowOps_sub, transpose_transpose]
    -- Verify all initial minors of A' are positive!
    have hA'_init : ∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), (i₀ = 0 ∨ j₀ = 0) →
        0 < (contigSubmatrix A' k i₀ j₀ hi hj).det := by
      intro k i₀ j₀ hi hj h0
      have hbig := hinit (k + 1) i₀ j₀ (by omega) (by omega) h0
      let M₀ := contigSubmatrix A (k + 1) i₀ j₀ (by omega) (by omega)
      let M₁ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun r c =>
        if h : 1 ≤ r.val then M₀ r c - l (i₀ + r.val) * M₀ ⟨r.val - 1, by omega⟩ c else M₀ r c
      let M₂ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := Matrix.of fun r c =>
        if h : 1 ≤ c.val then M₁ r c - u (j₀ + c.val) * M₁ r ⟨c.val - 1, by omega⟩ else M₁ r c
      have hdet : M₂.det = M₀.det := by
        rw [det_sub_prev_cols (fun c => u (j₀ + c)) M₁,
          det_sub_prev_rows (fun r => l (i₀ + r)) M₀]
      have hM₁_pos : ∀ (r : Fin (k + 1)) (c : Fin (k + 1)), 1 ≤ r.val →
          M₁ r c = B ⟨i₀ + r.val, by omega⟩ ⟨j₀ + c.val, by omega⟩ := by
        intro r c hr
        simp only [M₁, M₀, B, contigSubmatrix, submatrix_apply, of_apply, hr, ↓reduceDIte,
          show 1 ≤ i₀ + r.val by omega]
        have hidx : (⟨i₀ + (r.val - 1), by omega⟩ : Fin (n + 1)) =
            ⟨i₀ + r.val - 1, by omega⟩ := by ext; simp; omega
        rw [hidx]
      have hM₂_br : M₂.submatrix Fin.succ Fin.succ = contigSubmatrix A' k i₀ j₀ hi hj := by
        ext r c
        have h1 : M₁ r.succ c.succ =
            B ⟨i₀ + r.succ.val, by omega⟩ ⟨j₀ + c.succ.val, by omega⟩ :=
          hM₁_pos r.succ c.succ (by simp)
        have h2 : M₁ r.succ ⟨c.succ.val - 1, by omega⟩ =
            B ⟨i₀ + r.succ.val, by omega⟩ ⟨j₀ + (c.succ.val - 1), by omega⟩ :=
          hM₁_pos r.succ ⟨c.succ.val - 1, by omega⟩ (by simp)
        simp only [M₂, submatrix_apply, of_apply, show 1 ≤ c.succ.val by simp, ↓reduceDIte,
          h1, h2, contigSubmatrix, A', C]
        have hri : (⟨i₀ + r.succ.val, by omega⟩ : Fin (n + 1)) =
            (⟨i₀ + r.val, by omega⟩ : Fin n).succ := by ext; simp; omega
        have hcj : (⟨j₀ + c.succ.val, by omega⟩ : Fin (n + 1)) =
            (⟨j₀ + c.val, by omega⟩ : Fin n).succ := by ext; simp; omega
        have hcj' : (⟨j₀ + (c.succ.val - 1), by omega⟩ : Fin (n + 1)) =
            ⟨(⟨j₀ + c.val, by omega⟩ : Fin n).succ.val - 1, by omega⟩ := by ext; simp
        rw [hri, hcj, hcj']
        have h1' : 1 ≤ (⟨j₀ + c.val, by omega⟩ : Fin n).succ.val := by simp
        simp only [h1', ↓reduceDIte]
        have hu_idx : j₀ + c.succ.val = (⟨j₀ + c.val, by omega⟩ : Fin n).succ.val := by
          simp; omega
        rw [hu_idx]
      have hM₂_00 : M₂ 0 0 = A ⟨i₀, by omega⟩ ⟨j₀, by omega⟩ := by
        simp [M₂, M₁, M₀, contigSubmatrix]
      rcases h0 with rfl | rfl
      · -- Case i₀ = 0: row 0 of M₂ has M₂ 0 0 = A 0 j₀ > 0 and M₂ 0 c.succ = 0!
        have hM₂_row0 : ∀ c : Fin k, M₂ 0 c.succ = 0 := by
          intro c
          have hM₁_0 : ∀ x : Fin (k + 1), M₁ 0 x = A 0 ⟨j₀ + x.val, by omega⟩ := fun x => by
            simp only [M₁, M₀, contigSubmatrix, submatrix_apply, of_apply, Fin.val_zero,
              show ¬(1 ≤ 0) by omega, ↓reduceDIte, Nat.zero_add]
            rfl
          simp only [M₂, of_apply, show 1 ≤ c.succ.val by simp, ↓reduceDIte, hM₁_0]
          have hu' : u (j₀ + c.succ.val) =
              A 0 ⟨j₀ + c.succ.val, by omega⟩ / A 0 ⟨j₀ + c.val, by omega⟩ := by
            simp only [u, show 1 ≤ j₀ + c.succ.val ∧ j₀ + c.succ.val < n + 1 by simp; omega,
              and_self, ↓reduceDIte]
            congr 1
          have hne : A 0 ⟨j₀ + c.val, by omega⟩ ≠ 0 := (hrow0 _).ne'
          have h2 : (⟨j₀ + (c.succ.val - 1), by omega⟩ : Fin (n + 1)) = ⟨j₀ + c.val, by omega⟩ := by
            ext; simp
          rw [hu', h2, div_mul_cancel₀ _ hne, sub_self]
        rw [← hdet, det_succ_row_zero, Finset.sum_eq_single (0 : Fin (k + 1))] at hbig
        · simp only [Fin.val_zero, pow_zero, one_mul, hM₂_00, Fin.succAbove_zero, hM₂_br] at hbig
          exact pos_of_mul_pos_right hbig (hrow0 ⟨j₀, by omega⟩).le
        · intro j _ hj
          obtain ⟨j', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
          simp [hM₂_row0 j']
        · intro h; exact absurd (Finset.mem_univ _) h
      · -- Case j₀ = 0: col 0 of M₂ has M₂ 0 0 = A i₀ 0 > 0 and M₂ r.succ 0 = 0!
        have hM₂_col0 : ∀ r : Fin k, M₂ r.succ 0 = 0 := by
          intro r
          have h1 : M₂ r.succ 0 = B ⟨i₀ + r.succ.val, by omega⟩ 0 := by
            simp only [M₂, of_apply, Fin.val_zero, show ¬(1 ≤ 0) by omega, ↓reduceDIte,
              hM₁_pos r.succ 0 (by simp)]
            rfl
          rw [h1]
          simp only [B, of_apply, show 1 ≤ i₀ + r.succ.val by simp; omega, ↓reduceDIte]
          have hl' : l (i₀ + r.succ.val) =
              A ⟨i₀ + r.succ.val, by omega⟩ 0 / A ⟨i₀ + r.val, by omega⟩ 0 := by
            simp only [l, show 1 ≤ i₀ + r.succ.val ∧ i₀ + r.succ.val < n + 1 by simp; omega,
              and_self, ↓reduceDIte]
            congr 1
          have hne : A ⟨i₀ + r.val, by omega⟩ 0 ≠ 0 := (hcol0 _).ne'
          have h2 : (⟨i₀ + r.succ.val - 1, by omega⟩ : Fin (n + 1)) = ⟨i₀ + r.val, by omega⟩ := by
            ext; simp
          rw [hl', h2, div_mul_cancel₀ _ hne, sub_self]
        rw [← hdet, det_succ_column_zero, Finset.sum_eq_single (0 : Fin (k + 1))] at hbig
        · simp only [Fin.val_zero, pow_zero, one_mul, hM₂_00, Fin.succAbove_zero, hM₂_br] at hbig
          exact pos_of_mul_pos_right hbig (hcol0 ⟨i₀, by omega⟩).le
        · intro i _ hi'
          obtain ⟨i', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi'
          simp [hM₂_col0 i']
        · intro h; exact absurd (Finset.mem_univ _) h
    have hA'_tp : Matrix.HasPositiveMinors A' := hasPositiveMinors_of_initial_minors_pos A' hA'_init
    rw [← hA_rec]
    exact hasPositiveMinors_applyRowOps_colOps (hcol0 0) hA'_tp l u hl hu

/-! ### Section 2: Three-term Grassmann–Plücker identity and Fekete's theorem for `TP_K` -/

/-- Three-term Grassmann–Plücker identity for a `(k + 2) × (k + 3)` matrix `B` and an interior
column `j₂ = b.succ.castSucc` (`0 < j₂ < Fin.last (k + 2)`):
`det B[1.., {0, last}ᶜ] * det B[:, {j₂}ᶜ] =
  det B[1.., {0, j₂}ᶜ] * det B[:, {last}ᶜ] + det B[1.., {j₂, last}ᶜ] * det B[:, {0}ᶜ]`. -/
private lemma plucker_three_term {k : ℕ} (B : Matrix (Fin (k + 2)) (Fin (k + 3)) ℝ)
    (b : Fin (k + 1)) :
    (B.submatrix Fin.succ (fun t : Fin (k + 1) => t.succ.castSucc)).det *
        (B.submatrix id b.succ.castSucc.succAbove).det =
      (B.submatrix Fin.succ (fun t : Fin (k + 1) => (b.castSucc.succAbove t).succ)).det *
          (B.submatrix id (Fin.last (k + 2)).succAbove).det +
        (B.submatrix Fin.succ (fun t : Fin (k + 1) => (b.succ.succAbove t).castSucc)).det *
          (B.submatrix id (0 : Fin (k + 3)).succAbove).det := by
  let v : Fin (k + 3) → ℝ := fun j => (-1 : ℝ) ^ j.val * (B.submatrix id j.succAbove).det
  -- B * v = 0 by repeating each row of B.
  have hBv : ∀ i : Fin (k + 2), ∑ j : Fin (k + 3), B i j * v j = 0 := by
    intro i
    let M : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ :=
      Matrix.of fun r c => Fin.cases (B i c) (fun r' => B r' c) r
    have hM0 : M.det = 0 := by
      apply det_zero_of_row_eq (i := (0 : Fin (k + 3))) (j := i.succ) (Fin.succ_ne_zero i).symm
      ext c; simp [M]
    rw [det_succ_row_zero] at hM0
    rw [← hM0]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : M.submatrix Fin.succ j.succAbove = B.submatrix id j.succAbove := by
      ext r c; simp [M]
    rw [hsub]; simp only [v, M, of_apply, Fin.cases_zero]; ring
  -- Build a (k + 1) × (k + 1) matrix C with col 0 = ∑ j, v j • col j of B[1..] = 0,
  -- and cols t.succ = col (b.succAbove t).succ.castSucc of B[1..].
  let S : Fin k → Fin (k + 3) := fun t => (b.succAbove t).succ.castSucc
  let C : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    Matrix.of fun r c => Fin.cases (∑ j : Fin (k + 3), v j * B r.succ j)
      (fun t => B r.succ (S t)) c
  have hC0 : C.det = 0 := by
    apply det_eq_zero_of_column_eq_zero (0 : Fin (k + 1))
    intro r
    simp only [C, of_apply, Fin.cases_zero]
    simpa only [mul_comm] using hBv r.succ
  -- Expand det C by linearity in column 0.
  let Cj (j : Fin (k + 3)) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    C.updateCol 0 (fun r => B r.succ j)
  have hC_sum : C.det = ∑ j : Fin (k + 3), v j * (Cj j).det := by
    have hupd : C = C.updateCol 0 (∑ j ∈ Finset.univ, v j • fun r : Fin (k + 1) => B r.succ j) := by
      ext r c
      refine Fin.cases ?_ (fun t => ?_) c
      · simp [C, updateCol_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      · simp
    have hlin : ∀ (s : Finset (Fin (k + 3))),
        (C.updateCol 0 (∑ j ∈ s, v j • fun r : Fin (k + 1) => B r.succ j)).det =
          ∑ j ∈ s, v j * (Cj j).det := by
      intro s
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact det_eq_zero_of_column_eq_zero (0 : Fin (k + 1)) (fun r => by simp [updateCol_self])
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, det_updateCol_add, det_updateCol_smul, ih]
    conv_lhs => rw [hupd]
    exact hlin Finset.univ
  rw [hC_sum] at hC0
  -- All terms except j ∈ {0, b.succ.castSucc, Fin.last (k + 2)} vanish (duplicate column).
  let j₀ : Fin (k + 3) := 0
  let j₂ : Fin (k + 3) := b.succ.castSucc
  let j₃ : Fin (k + 3) := Fin.last (k + 2)
  have hne02 : j₀ ≠ j₂ := fun h => by have := congrArg Fin.val h; simp [j₀, j₂] at this
  have hne03 : j₀ ≠ j₃ := fun h => by have := congrArg Fin.val h; simp [j₀, j₃] at this
  have hne23 : j₂ ≠ j₃ := fun h => by have := congrArg Fin.val h; simp [j₂, j₃] at this; omega
  have hvanish : ∀ j : Fin (k + 3), j ≠ j₀ → j ≠ j₂ → j ≠ j₃ → (Cj j).det = 0 := by
    intro j h0 h2 h3
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun e => h0 (Fin.ext e))
    have hj_lt : j.val < k + 2 := by
      have := j.isLt
      have : j.val ≠ k + 2 := fun e => h3 (Fin.ext e)
      omega
    let m : Fin (k + 1) := ⟨j.val - 1, by omega⟩
    have hm_ne : m ≠ b := by
      intro e
      apply h2; ext; simp only [j₂, Fin.val_castSucc, Fin.val_succ, ← e, m]; omega
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hm_ne
    apply det_zero_of_column_eq (i := (0 : Fin (k + 1))) (j := t.succ) (Fin.succ_ne_zero t).symm
    intro r
    simp only [Cj, C, updateCol_self, updateCol_ne (Fin.succ_ne_zero t), of_apply, Fin.cases_succ,
      S, ht]
    congr 1; ext; simp [m]; omega
  have hsum3 : ∑ j : Fin (k + 3), v j * (Cj j).det =
      v j₀ * (Cj j₀).det + v j₂ * (Cj j₂).det + v j₃ * (Cj j₃).det := by
    have hsub : ({j₀, j₂, j₃} : Finset (Fin (k + 3))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_insert (by simp [hne02, hne03]), Finset.sum_insert (by simp [hne23]),
        Finset.sum_singleton]
      ring
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [hvanish j hj.1 hj.2.1 hj.2.2, mul_zero]
  rw [hsum3] at hC0
  -- Compute det (Cj j₀), det (Cj j₂), det (Cj j₃).
  have hCj₀ : (Cj j₀).det =
      (B.submatrix Fin.succ (fun t : Fin (k + 1) => (b.succ.succAbove t).castSucc)).det := by
    congr 1; ext r c
    refine Fin.cases ?_ (fun t => ?_) c
    · simp [Cj, updateCol_self, j₀]
    · simp only [Cj, C, updateCol_ne (Fin.succ_ne_zero t), of_apply, Fin.cases_succ, S,
        submatrix_apply]
      congr 1
      by_cases htb : t.castSucc < b
      · have h1 : t.succ.castSucc < b.succ := Fin.lt_def.mpr (by
          rw [Fin.lt_def] at htb; simp at htb ⊢; omega)
        rw [Fin.succAbove_of_castSucc_lt _ _ htb, Fin.succAbove_of_castSucc_lt _ _ h1]
        ext; simp
      · have h1 : b.succ ≤ t.succ.castSucc := Fin.le_def.mpr (by
          rw [Fin.lt_def] at htb; simp at htb ⊢; omega)
        rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp htb),
          Fin.succAbove_of_le_castSucc _ _ h1]
  have hCj₂ : (Cj j₂).det =
      (-1 : ℝ) ^ b.val * (B.submatrix Fin.succ (fun t : Fin (k + 1) => t.succ.castSucc)).det := by
    let σ : Equiv.Perm (Fin (k + 1)) := (Fin.cycleRange b).symm
    have hσ0 : σ 0 = b := by
      apply (Fin.cycleRange b).injective
      simp [σ, Fin.cycleRange_self]
    have hσs : ∀ t : Fin k, σ t.succ = b.succAbove t := fun t => by
      apply (Fin.cycleRange b).injective
      simp only [σ, Equiv.apply_symm_apply]
      by_cases htb : t.castSucc < b
      · rw [Fin.succAbove_of_castSucc_lt _ _ htb]
        ext; rw [Fin.coe_cycleRange_of_lt htb]; simp
      · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp htb)]
        have hgt : b < t.succ := by
          rw [Fin.lt_def] at htb ⊢; simp at htb ⊢; omega
        rw [Fin.cycleRange_of_gt hgt]
    have hperm : Cj j₂ = (B.submatrix Fin.succ (fun t : Fin (k + 1) => t.succ.castSucc)).submatrix
        id σ := by
      ext r c
      refine Fin.cases ?_ (fun t => ?_) c
      · simp [Cj, updateCol_self, j₂, hσ0]
      · simp [Cj, C, S, hσs]
    rw [hperm, det_permute']
    have hsign : (Equiv.Perm.sign σ : ℝ) = (-1 : ℝ) ^ b.val := by
      change (Equiv.Perm.sign (Fin.cycleRange b)⁻¹ : ℝ) = _
      rw [map_inv, Fin.sign_cycleRange]
      simp [Units.val_pow_eq_pow_val]
    rw [hsign]
  have hCj₃ : (Cj j₃).det =
      (-1 : ℝ) ^ k *
        (B.submatrix Fin.succ (fun t : Fin (k + 1) => (b.castSucc.succAbove t).succ)).det := by
    let σ : Equiv.Perm (Fin (k + 1)) := (Fin.cycleRange (Fin.last k)).symm
    have hσ0 : σ 0 = Fin.last k := by
      apply (Fin.cycleRange (Fin.last k)).injective
      simp [σ]
    have hσs : ∀ t : Fin k, σ t.succ = t.castSucc := fun t => by
      apply (Fin.cycleRange (Fin.last k)).injective
      simp only [σ, Equiv.apply_symm_apply]
      have hlt : t.castSucc < Fin.last k := Fin.castSucc_lt_last t
      ext; rw [Fin.coe_cycleRange_of_lt hlt]; simp
    have hperm : Cj j₃ =
        (B.submatrix Fin.succ (fun t : Fin (k + 1) => (b.castSucc.succAbove t).succ)).submatrix
          id σ := by
      ext r c
      refine Fin.cases ?_ (fun t => ?_) c
      · simp only [Cj, updateCol_self, submatrix_apply, id_eq, hσ0, j₃]
        congr 1
        have hle' : b.castSucc ≤ (Fin.last k).castSucc :=
          Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last b)
        rw [Fin.succAbove_of_le_castSucc _ _ hle']
        ext; simp
      · simp only [Cj, C, updateCol_ne (Fin.succ_ne_zero t), of_apply, Fin.cases_succ, S,
          submatrix_apply, id_eq, hσs]
        congr 1
        by_cases htb : t.castSucc < b
        · have h1 : t.castSucc.castSucc < b.castSucc := by
            rw [Fin.lt_def] at htb ⊢; simp at htb ⊢; omega
          rw [Fin.succAbove_of_castSucc_lt _ _ htb, Fin.succAbove_of_castSucc_lt _ _ h1]
          ext; simp
        · have h1 : b.castSucc ≤ t.castSucc.castSucc := by
            rw [Fin.lt_def] at htb; rw [Fin.le_def]; simp at htb ⊢; omega
          rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp htb),
            Fin.succAbove_of_le_castSucc _ _ h1]
          ext; simp
    rw [hperm, det_permute']
    have hsign : (Equiv.Perm.sign σ : ℝ) = (-1 : ℝ) ^ k := by
      change (Equiv.Perm.sign (Fin.cycleRange (Fin.last k))⁻¹ : ℝ) = _
      rw [map_inv, Fin.sign_cycleRange]
      simp [Units.val_pow_eq_pow_val]
    rw [hsign]
  rw [hCj₀, hCj₂, hCj₃] at hC0
  simp only [v, j₀, j₂, j₃, Fin.val_zero, pow_zero, one_mul, Fin.val_castSucc, Fin.val_succ,
    Fin.val_last] at hC0
  have hsign₂ : (-1 : ℝ) ^ (b.val + 1) * (-1 : ℝ) ^ b.val = -1 := by
    rw [← pow_add, show b.val + 1 + b.val = 2 * b.val + 1 by omega, pow_succ, pow_mul]
    norm_num
  have hsign₃ : (-1 : ℝ) ^ (k + 2) * (-1 : ℝ) ^ k = 1 := by
    rw [← pow_add, show k + 2 + k = 2 * (k + 1) by omega, pow_mul]
    norm_num
  linear_combination -hC0 +
    (B.submatrix id b.succ.castSucc.succAbove).det *
      (B.submatrix Fin.succ (fun t : Fin (k + 1) => t.succ.castSucc)).det * hsign₂ +
    (B.submatrix id (Fin.last (k + 2)).succAbove).det *
      (B.submatrix Fin.succ (fun t : Fin (k + 1) => (b.castSucc.succAbove t).succ)).det *
      hsign₃

/-- Dispersion (number of missing interior indices) of a strictly increasing `Fin k → Fin n`. -/
private def disp {n k : ℕ} (r : Fin k → Fin n) : ℕ :=
  if h : 0 < k then (r ⟨k - 1, by omega⟩).val - (r ⟨0, h⟩).val - (k - 1) else 0

private lemma strictMono_val_add_le {n k : ℕ} {r : Fin k → Fin n} (hr : StrictMono r)
    (a b : Fin k) (hab : a ≤ b) : (r a).val + (b.val - a.val) ≤ (r b).val := by
  obtain ⟨d, hd⟩ : ∃ d, b.val = a.val + d := ⟨b.val - a.val, by omega⟩
  induction d generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; omega
  | succ d ih =>
    let b' : Fin k := ⟨a.val + d, by omega⟩
    have h1 := ih b' (Fin.le_def.mpr (by simp [b'])) (by simp [b'])
    have h2 : (r b').val < (r b).val := hr (Fin.lt_def.mpr (by simp [b']; omega))
    have hb' : b'.val = a.val + d := rfl
    rw [hb'] at h1
    omega

private lemma contig_of_disp_zero {n k : ℕ} {r : Fin k → Fin n} (hr : StrictMono r)
    (hd : disp r = 0) (hk : 0 < k) (a : Fin k) :
    (r a).val = (r ⟨0, hk⟩).val + a.val := by
  have h1 := strictMono_val_add_le hr ⟨0, hk⟩ a (Fin.le_def.mpr (Nat.zero_le _))
  have h2 := strictMono_val_add_le hr a ⟨k - 1, by omega⟩ (Fin.le_def.mpr (by simp; omega))
  simp only [disp, hk, ↓reduceDIte] at hd
  simp only [Nat.sub_zero] at h1 h2
  have ha : a.val ≤ k - 1 := by omega
  omega

/-- If `disp c > 0` (so `k ≥ 2`), there exists an interior column `y` missing from `c`,
producing a strictly increasing `c' : Fin (k + 1) → Fin n` and an interior position `b` such that
`c' ∘ b.succ.castSucc.succAbove = c`, while dropping `0` or `last` from `c'` strictly decreases
dispersion. -/
private lemma insert_gap {n k : ℕ} {c : Fin (k + 2) → Fin n} (hc : StrictMono c)
    (hd : 0 < disp c) :
    ∃ (c' : Fin (k + 3) → Fin n) (b : Fin (k + 1)),
      StrictMono c' ∧
      (∀ t : Fin (k + 2), c' (b.succ.castSucc.succAbove t) = c t) ∧
      disp (c' ∘ (0 : Fin (k + 3)).succAbove) < disp c ∧
      disp (c' ∘ (Fin.last (k + 2)).succAbove) < disp c := by
  -- Find the first index a : Fin (k + 1) where c a.succ > c a.castSucc + 1.
  have hex : ∃ a : Fin (k + 1), (c a.castSucc).val + 1 < (c a.succ).val := by
    by_contra h
    push Not at h
    have hlin : ∀ m : ℕ, (hm : m < k + 2) → (c ⟨m, hm⟩).val ≤ (c 0).val + m := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := h ⟨m, by omega⟩
        have hprev := ih (by omega)
        simp only [Fin.castSucc_mk, Fin.succ_mk] at hstep
        omega
    have hlast := hlin (k + 1) (by omega)
    simp only [disp, Nat.succ_pos, ↓reduceDIte] at hd
    have h0 : (⟨0, Nat.succ_pos (k + 1)⟩ : Fin (k + 2)) = 0 := rfl
    have h1 : (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)) = ⟨k + 1, by omega⟩ := rfl
    rw [h0, h1] at hd
    omega
  obtain ⟨b, hb⟩ := hex
  let y : Fin n := ⟨(c b.castSucc).val + 1, by have := (c b.succ).isLt; omega⟩
  let c' : Fin (k + 3) → Fin n := fun j =>
    if h : j.val ≤ b.val then c ⟨j.val, by omega⟩
    else if h' : j.val = b.val + 1 then y
    else c ⟨j.val - 1, by omega⟩
  refine ⟨c', b, ?_, ?_, ?_, ?_⟩
  · -- StrictMono c'
    intro i j hij
    have hij' : i.val < j.val := hij
    simp only [c']
    split_ifs with hi1 hj1 hj2 hj1' hj2' hi2 hj1'' hj2''
    · exact hc (Fin.lt_def.mpr hij')
    · have hle : (c ⟨i.val, by omega⟩).val ≤ (c b.castSucc).val :=
        hc.monotone (Fin.le_def.mpr hi1)
      exact Fin.lt_def.mpr (by simp [y]; omega)
    · exact hc (Fin.lt_def.mpr (by simp; omega))
    · omega
    · omega
    · have hle : (c b.succ).val ≤ (c ⟨j.val - 1, by omega⟩).val :=
        hc.monotone (Fin.le_def.mpr (by simp; omega))
      exact Fin.lt_def.mpr (by simp [y]; omega)
    · omega
    · omega
    · exact hc (Fin.lt_def.mpr (by simp; omega))
  · -- c' ∘ b.succ.castSucc.succAbove = c
    intro t
    by_cases htb : t.val ≤ b.val
    · have hlt : t.castSucc < b.succ.castSucc := Fin.lt_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
      simp only [c', Fin.val_castSucc, htb, ↓reduceDIte]
    · have hle : b.succ.castSucc ≤ t.castSucc := Fin.le_def.mpr (by simp; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      simp only [c', Fin.val_succ, show ¬(t.val + 1 ≤ b.val) by omega,
        show ¬(t.val + 1 = b.val + 1) by omega, ↓reduceDIte, Nat.add_sub_cancel]
  · -- disp (c' ∘ 0.succAbove) < disp c
    simp only [disp, Nat.succ_pos, ↓reduceDIte, Function.comp_apply, Fin.succAbove_zero] at hd ⊢
    have hfirst : (c' (⟨0, Nat.succ_pos (k + 1)⟩ : Fin (k + 2)).succ).val >
        (c ⟨0, Nat.succ_pos (k + 1)⟩).val := by
      simp only [c', Fin.val_succ, Nat.zero_add]
      split_ifs with h1 h2
      · exact hc (Fin.lt_def.mpr (by simp))
      · have : b.val = 0 := by omega
        have hb0 : b.castSucc = ⟨0, Nat.succ_pos (k + 1)⟩ := Fin.ext (by simp [this])
        simp [y, hb0]
      · omega
    have hlast : (c' (⟨k + 2 - 1, by omega⟩ : Fin (k + 2)).succ).val =
        (c ⟨k + 2 - 1, by omega⟩).val := by
      simp only [c', Fin.val_succ, show ¬(k + 2 - 1 + 1 ≤ b.val) by omega,
        show ¬(k + 2 - 1 + 1 = b.val + 1) by omega, ↓reduceDIte, Nat.add_sub_cancel]
    have hle := strictMono_val_add_le hc ⟨0, Nat.succ_pos (k + 1)⟩ ⟨k + 2 - 1, by omega⟩
      (Fin.le_def.mpr (Nat.zero_le _))
    simp only [Nat.sub_zero] at hle
    have hfirst' : (c ⟨0, Nat.succ_pos (k + 1)⟩).val <
        (c' (⟨0, Nat.succ_pos (k + 1)⟩ : Fin (k + 2)).succ).val := hfirst
    rw [hlast]
    omega
  · -- disp (c' ∘ last.succAbove) < disp c
    simp only [disp, Nat.succ_pos, ↓reduceDIte, Function.comp_apply] at hd ⊢
    have hfirst : (c' ((Fin.last (k + 2)).succAbove ⟨0, Nat.succ_pos (k + 1)⟩)).val =
        (c ⟨0, Nat.succ_pos (k + 1)⟩).val := by
      rw [Fin.succAbove_last]
      simp only [c', Fin.val_castSucc, Nat.zero_le, ↓reduceDIte]
    have hlast : (c' ((Fin.last (k + 2)).succAbove ⟨k + 2 - 1, by omega⟩)).val <
        (c ⟨k + 2 - 1, by omega⟩).val := by
      rw [Fin.succAbove_last]
      simp only [c', Fin.val_castSucc]
      split_ifs with h1 h2
      · omega
      · have hle : (c b.succ).val ≤ (c ⟨k + 2 - 1, by omega⟩).val :=
          hc.monotone (Fin.le_def.mpr (by simp; omega))
        simp only [y]; omega
      · exact hc (Fin.lt_def.mpr (by simp))
    have hle := strictMono_val_add_le hc ⟨0, Nat.succ_pos (k + 1)⟩ ⟨k + 2 - 1, by omega⟩
      (Fin.le_def.mpr (Nat.zero_le _))
    simp only [Nat.sub_zero] at hle
    rw [hfirst]
    omega

/-- **Fekete's theorem for `TP_K`**: if every contiguous minor of `A : Matrix (Fin n) (Fin n) ℝ`
of order at most `K` is positive, then every minor of `A` of order at most `K` is positive. -/
private lemma tp_le_of_contiguous_minors_pos {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hcontig : ∀ (k : ℕ), k ≤ K → ∀ (i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n),
      0 < (contigSubmatrix A k i₀ j₀ hi hj).det) :
    ∀ (k : ℕ), k ≤ K → ∀ (r c : Fin k → Fin n), StrictMono r → StrictMono c →
      0 < (A.submatrix r c).det := by
  intro k hk
  induction k with
  | zero =>
    intro r c _ _; simp
  | succ k ihk =>
    -- Inner strong induction on disp r + disp c.
    suffices hdisp : ∀ d : ℕ, ∀ (r c : Fin (k + 1) → Fin n), StrictMono r → StrictMono c →
        disp r + disp c = d → 0 < (A.submatrix r c).det from
      fun r c hr hc => hdisp (disp r + disp c) r c hr hc rfl
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ihd =>
      intro r c hr hc hd
      by_cases hrc : disp r + disp c = 0
      · -- Both r and c are contiguous!
        have hdr : disp r = 0 := by omega
        have hdc : disp c = 0 := by omega
        have hi0 : (r 0).val + (k + 1) ≤ n := by
          have h := contig_of_disp_zero hr hdr (Nat.succ_pos k) (Fin.last k)
          have hlt := (r (Fin.last k)).isLt
          have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
          simp only [Fin.val_last, h0] at h
          omega
        have hj0 : (c 0).val + (k + 1) ≤ n := by
          have h := contig_of_disp_zero hc hdc (Nat.succ_pos k) (Fin.last k)
          have hlt := (c (Fin.last k)).isLt
          have h0 : (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) = 0 := rfl
          simp only [Fin.val_last, h0] at h
          omega
        have hsub : A.submatrix r c = contigSubmatrix A (k + 1) (r 0).val (c 0).val hi0 hj0 := by
          ext a b
          simp only [submatrix_apply, contigSubmatrix]
          congr 1
          · exact Fin.ext (contig_of_disp_zero hr hdr (Nat.succ_pos k) a)
          · exact Fin.ext (contig_of_disp_zero hc hdc (Nat.succ_pos k) b)
        rw [hsub]
        exact hcontig (k + 1) hk (r 0).val (c 0).val hi0 hj0
      · -- Either disp c > 0 or disp r > 0; in either case k + 1 ≥ 2.
        have hk2 : ∃ k', k = k' + 1 := by
          cases k with
          | zero =>
            have hdr0 : disp r = 0 := by simp [disp]
            have hdc0 : disp c = 0 := by simp [disp]
            omega
          | succ k' => exact ⟨k', rfl⟩
        obtain ⟨k', rfl⟩ := hk2
        have hsucc : StrictMono (Fin.succ : Fin (k' + 1) → Fin (k' + 2)) :=
          fun _ _ h => Fin.succ_lt_succ_iff.mpr h
        by_cases hdc : 0 < disp c
        · obtain ⟨c', b, hc', hc'_eq, hd0, hdlast⟩ := insert_gap hc hdc
          let B : Matrix (Fin (k' + 2)) (Fin (k' + 3)) ℝ := A.submatrix r c'
          have hpl := plucker_three_term B b
          have htarget : B.submatrix id b.succ.castSucc.succAbove = A.submatrix r c := by
            ext a j; simp only [B, submatrix_apply, id_eq, hc'_eq]
          have hm1 : 0 < (B.submatrix Fin.succ (fun t : Fin (k' + 1) => t.succ.castSucc)).det := by
            simpa [B, submatrix_submatrix] using ihk (by omega)
              (r ∘ Fin.succ) (c' ∘ fun t : Fin (k' + 1) => t.succ.castSucc)
              (hr.comp hsucc)
              (hc'.comp (fun a₁ a₂ h =>
                Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr h)))
          have hm2 : 0 < (B.submatrix Fin.succ
              (fun t : Fin (k' + 1) => (b.castSucc.succAbove t).succ)).det := by
            simpa [B, submatrix_submatrix] using ihk (by omega)
              (r ∘ Fin.succ) (c' ∘ fun t : Fin (k' + 1) => (b.castSucc.succAbove t).succ)
              (hr.comp hsucc)
              (hc'.comp (fun a₁ a₂ h => Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove _ h)))
          have hm3 : 0 < (B.submatrix Fin.succ
              (fun t : Fin (k' + 1) => (b.succ.succAbove t).castSucc)).det := by
            simpa [B, submatrix_submatrix] using ihk (by omega)
              (r ∘ Fin.succ) (c' ∘ fun t : Fin (k' + 1) => (b.succ.succAbove t).castSucc)
              (hr.comp hsucc)
              (hc'.comp (fun a₁ a₂ h =>
                Fin.castSucc_lt_castSucc_iff.mpr (Fin.strictMono_succAbove _ h)))
          have hk0 : 0 < (B.submatrix id (0 : Fin (k' + 3)).succAbove).det := by
            simpa [B, submatrix_submatrix] using
              ihd (disp r + disp (c' ∘ (0 : Fin (k' + 3)).succAbove))
                (by omega) r (c' ∘ (0 : Fin (k' + 3)).succAbove) hr
                (hc'.comp (Fin.strictMono_succAbove _)) rfl
          have hklast : 0 < (B.submatrix id (Fin.last (k' + 2)).succAbove).det := by
            simpa [B, submatrix_submatrix] using
              ihd (disp r + disp (c' ∘ (Fin.last (k' + 2)).succAbove))
                (by omega) r (c' ∘ (Fin.last (k' + 2)).succAbove) hr
                (hc'.comp (Fin.strictMono_succAbove _)) rfl
          rw [htarget] at hpl
          have hrhs : 0 < (B.submatrix Fin.succ
                (fun t : Fin (k' + 1) => (b.castSucc.succAbove t).succ)).det *
              (B.submatrix id (Fin.last (k' + 2)).succAbove).det +
            (B.submatrix Fin.succ
                (fun t : Fin (k' + 1) => (b.succ.succAbove t).castSucc)).det *
              (B.submatrix id (0 : Fin (k' + 3)).succAbove).det := by positivity
          rw [← hpl] at hrhs
          exact pos_of_mul_pos_right hrhs hm1.le
        · -- disp r > 0: apply the exact same argument to A.transpose!
          have hdr : 0 < disp r := by omega
          obtain ⟨r', b, hr', hr'_eq, hd0, hdlast⟩ := insert_gap hr hdr
          let B : Matrix (Fin (k' + 2)) (Fin (k' + 3)) ℝ := A.transpose.submatrix c r'
          have hpl := plucker_three_term B b
          have htarget :
              (B.submatrix id b.succ.castSucc.succAbove).det = (A.submatrix r c).det := by
            rw [← det_transpose]
            congr 1; ext a j; simp only [B, transpose_apply, submatrix_apply, id_eq, hr'_eq]
          have hm1 : 0 < (B.submatrix Fin.succ (fun t : Fin (k' + 1) => t.succ.castSucc)).det := by
            rw [← det_transpose]
            have hT : (B.submatrix Fin.succ (fun t : Fin (k' + 1) => t.succ.castSucc)).transpose =
                A.submatrix (r' ∘ fun t : Fin (k' + 1) => t.succ.castSucc) (c ∘ Fin.succ) := by
              ext a j; simp [B]
            rw [hT]
            exact ihk (by omega) _ _
              (hr'.comp (fun a₁ a₂ h =>
                Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr h)))
              (hc.comp hsucc)
          have hm2 : 0 < (B.submatrix Fin.succ
              (fun t : Fin (k' + 1) => (b.castSucc.succAbove t).succ)).det := by
            rw [← det_transpose]
            have hT : (B.submatrix Fin.succ
                (fun t : Fin (k' + 1) => (b.castSucc.succAbove t).succ)).transpose =
                A.submatrix (r' ∘ fun t : Fin (k' + 1) => (b.castSucc.succAbove t).succ)
                  (c ∘ Fin.succ) := by
              ext a j; simp [B]
            rw [hT]
            exact ihk (by omega) _ _
              (hr'.comp (fun a₁ a₂ h => Fin.succ_lt_succ_iff.mpr (Fin.strictMono_succAbove _ h)))
              (hc.comp hsucc)
          have hm3 : 0 < (B.submatrix Fin.succ
              (fun t : Fin (k' + 1) => (b.succ.succAbove t).castSucc)).det := by
            rw [← det_transpose]
            have hT : (B.submatrix Fin.succ
                (fun t : Fin (k' + 1) => (b.succ.succAbove t).castSucc)).transpose =
                A.submatrix (r' ∘ fun t : Fin (k' + 1) => (b.succ.succAbove t).castSucc)
                  (c ∘ Fin.succ) := by
              ext a j; simp [B]
            rw [hT]
            exact ihk (by omega) _ _
              (hr'.comp (fun a₁ a₂ h =>
                Fin.castSucc_lt_castSucc_iff.mpr (Fin.strictMono_succAbove _ h)))
              (hc.comp hsucc)
          have hk0 : 0 < (B.submatrix id (0 : Fin (k' + 3)).succAbove).det := by
            rw [← det_transpose]
            have hT : (B.submatrix id (0 : Fin (k' + 3)).succAbove).transpose =
                A.submatrix (r' ∘ (0 : Fin (k' + 3)).succAbove) c := by
              ext a j; simp [B]
            rw [hT]
            exact ihd (disp (r' ∘ (0 : Fin (k' + 3)).succAbove) + disp c) (by omega)
              (r' ∘ (0 : Fin (k' + 3)).succAbove) c
              (hr'.comp (Fin.strictMono_succAbove _)) hc rfl
          have hklast : 0 < (B.submatrix id (Fin.last (k' + 2)).succAbove).det := by
            rw [← det_transpose]
            have hT : (B.submatrix id (Fin.last (k' + 2)).succAbove).transpose =
                A.submatrix (r' ∘ (Fin.last (k' + 2)).succAbove) c := by
              ext a j; simp [B]
            rw [hT]
            exact ihd (disp (r' ∘ (Fin.last (k' + 2)).succAbove) + disp c) (by omega)
              (r' ∘ (Fin.last (k' + 2)).succAbove) c
              (hr'.comp (Fin.strictMono_succAbove _)) hc rfl
          rw [htarget] at hpl
          have hrhs : 0 < (B.submatrix Fin.succ
                (fun t : Fin (k' + 1) => (b.castSucc.succAbove t).succ)).det *
              (B.submatrix id (Fin.last (k' + 2)).succAbove).det +
            (B.submatrix Fin.succ
                (fun t : Fin (k' + 1) => (b.succ.succAbove t).castSucc)).det *
              (B.submatrix id (0 : Fin (k' + 3)).succAbove).det := by positivity
          rw [← hpl] at hrhs
          exact pos_of_mul_pos_right hrhs hm1.le

/-! ### Section 3: Hankel determinant formula for generalized hyper-Fibonacci numbers -/

/-- Coefficients of the shift operator `(E^2 - p E - 1) (E - p)^r`. -/
private def annCoeff (p : ℤ) : ℕ → ℕ → ℤ
  | 0, 2 => 1
  | 0, 1 => -p
  | 0, 0 => -1
  | 0, _ + 3 => 0
  | r + 1, 0 => -p * annCoeff p r 0
  | r + 1, j + 1 => annCoeff p r j - p * annCoeff p r (j + 1)

private lemma annCoeff_eq_zero_of_gt (p : ℤ) (r : ℕ) :
    ∀ j, r + 2 < j → annCoeff p r j = 0 := by
  induction r with
  | zero =>
    intro j hj
    match j with
    | 0 | 1 | 2 => omega
    | _ + 3 => rfl
  | succ r ih =>
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      simp only [annCoeff, ih j (by omega), ih (j + 1) (by omega), mul_zero, sub_zero]

private lemma annCoeff_top (p : ℤ) (r : ℕ) : annCoeff p r (r + 2) = 1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [annCoeff, ih, annCoeff_eq_zero_of_gt p r (r + 3) (by omega), mul_zero, sub_zero]

private lemma sum_annCoeff_succ (p : ℤ) (r n : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range (r + 4), annCoeff p (r + 1) j * f (n + j) =
      ∑ j ∈ Finset.range (r + 3), annCoeff p r j * (f (n + 1 + j) - p * f (n + j)) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ (fun j => annCoeff p (r + 1) (j + 1) * _)]
  simp only [annCoeff, annCoeff_eq_zero_of_gt p r (r + 3) (by omega), mul_zero, sub_zero,
    Nat.add_zero]
  have hsplit : ∑ j ∈ Finset.range (r + 2),
      (annCoeff p r j - p * annCoeff p r (j + 1)) * f (n + (j + 1)) =
      (∑ j ∈ Finset.range (r + 2), annCoeff p r j * f (n + (j + 1))) -
        ∑ j ∈ Finset.range (r + 2), p * annCoeff p r (j + 1) * f (n + (j + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  have hrhs : ∑ j ∈ Finset.range (r + 3), annCoeff p r j * (f (n + 1 + j) - p * f (n + j)) =
      (∑ j ∈ Finset.range (r + 3), annCoeff p r j * f (n + 1 + j)) -
        ∑ j ∈ Finset.range (r + 3), p * annCoeff p r j * f (n + j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs, Finset.sum_range_succ (fun j => annCoeff p r j * f (n + 1 + j)),
    Finset.sum_range_succ' (fun j => p * annCoeff p r j * f (n + j))]
  have h1 : ∑ j ∈ Finset.range (r + 2), annCoeff p r j * f (n + (j + 1)) =
      ∑ j ∈ Finset.range (r + 2), annCoeff p r j * f (n + 1 + j) :=
    Finset.sum_congr rfl fun j _ => by rw [show n + (j + 1) = n + 1 + j by omega]
  have h2 : ∑ j ∈ Finset.range (r + 2), p * annCoeff p r (j + 1) * f (n + (j + 1)) =
      ∑ j ∈ Finset.range (r + 2), p * annCoeff p r (j + 1) * f (n + (j + 1)) := rfl
  rw [h1, show n + (r + 2 + 1) = n + 1 + (r + 2) by omega]
  simp only [Nat.add_zero]
  ring

private lemma annCoeff_annihilates (p a b : ℤ) (r : ℕ) :
    ∀ n : ℕ, ∑ j ∈ Finset.range (r + 3),
      annCoeff p r j * generalizedHyperFibonacci p a b r (n + j) = 0 := by
  induction r with
  | zero =>
    intro n
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, annCoeff,
      generalizedHyperFibonacci, generalizedPFibonacci, Nat.add_zero]
    ring
  | succ r ih =>
    intro n
    rw [sum_annCoeff_succ]
    have heq : ∀ j, generalizedHyperFibonacci p a b (r + 1) (n + 1 + j) -
        p * generalizedHyperFibonacci p a b (r + 1) (n + j) =
        generalizedHyperFibonacci p a b r (n + 1 + j) := fun j => by
      rw [show n + 1 + j = (n + j) + 1 by omega, generalizedHyperFibonacci_succ_succ]
      ring
    simp_rw [heq]
    exact ih (n + 1)

private lemma generalizedHyperFibonacci_one_eq (p a b : ℤ) (n : ℕ) :
    generalizedHyperFibonacci p a b 1 n =
      generalizedPFibonacci p a b (n + 2) - b * p ^ (n + 1) := by
  induction n with
  | zero =>
    rw [(generalizedHyperFibonacci_zero_one p a b 1).1]
    simp only [Nat.zero_add, pow_one, generalizedPFibonacci]
    ring
  | succ n ih =>
    rw [generalizedHyperFibonacci_succ_succ, ih]
    have h0 : generalizedHyperFibonacci p a b 0 (n + 1) = generalizedPFibonacci p a b (n + 1) := rfl
    have hrec : generalizedPFibonacci p a b (n + 3) =
        p * generalizedPFibonacci p a b (n + 2) + generalizedPFibonacci p a b (n + 1) := rfl
    rw [h0, show n + 1 + 2 = n + 3 by omega, hrec]
    ring

private lemma annCoeff_top_row (p a b : ℤ) (r : ℕ) :
    ∀ n : ℕ, ∑ j ∈ Finset.range (r + 3),
      annCoeff p r j * generalizedHyperFibonacci p a b (r + 1) (n + j) = b * p ^ (n + r + 1) := by
  induction r with
  | zero =>
    intro n
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, annCoeff, Nat.add_zero]
    have h1 := generalizedHyperFibonacci_succ_succ p a b 0 (n + 1)
    have h2 := generalizedHyperFibonacci_one_eq p a b n
    have h3 : generalizedHyperFibonacci p a b 0 (n + 2) = generalizedPFibonacci p a b (n + 2) := rfl
    have hidx : n + 2 = (n + 1) + 1 := by omega
    rw [hidx] at h3 ⊢
    linear_combination h1 - h2 + h3
  | succ r ih =>
    intro n
    rw [sum_annCoeff_succ]
    have heq : ∀ j, generalizedHyperFibonacci p a b (r + 2) (n + 1 + j) -
        p * generalizedHyperFibonacci p a b (r + 2) (n + j) =
        generalizedHyperFibonacci p a b (r + 1) (n + 1 + j) := fun j => by
      rw [show n + 1 + j = (n + j) + 1 by omega, generalizedHyperFibonacci_succ_succ]
      ring
    simp_rw [heq]
    rw [ih (n + 1), show n + 1 + r + 1 = n + (r + 1) + 1 by omega]

/-- Subtracting `p * row (i - 1)` from `row i` (for `i = 1..m`) preserves `det` over `ℤ`. -/
private lemma det_sub_p_prev_rows_int {m : ℕ} (p : ℤ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :
    (Matrix.of fun i j : Fin (m + 1) =>
      if h : 1 ≤ i.val then M i j - p * M ⟨i.val - 1, by omega⟩ j else M i j).det = M.det := by
  -- Induct on how many bottom rows have been updated (from m down to 1).
  suffices h : ∀ (s : ℕ) (hs : s ≤ m),
      (Matrix.of fun i j : Fin (m + 1) =>
        if h : m + 1 - s ≤ i.val then M i j - p * M ⟨i.val - 1, by omega⟩ j else M i j).det =
      M.det by
    simpa only [show m + 1 - m = 1 by omega] using h m le_rfl
  intro s hs
  induction s with
  | zero =>
    congr 1; ext i j
    have hlt : ¬(m + 1 - 0 ≤ i.val) := by omega
    simp only [of_apply, hlt, ↓reduceDIte]
  | succ s ih =>
    let k : Fin (m + 1) := ⟨m - s, by omega⟩
    let kprev : Fin (m + 1) := ⟨m - s - 1, by omega⟩
    have hne : k ≠ kprev := by simp [k, kprev, Fin.ext_iff]; omega
    let prev : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ := Matrix.of fun i j =>
      if h : m + 1 - s ≤ i.val then M i j - p * M ⟨i.val - 1, by omega⟩ j else M i j
    have hupd : (Matrix.of fun i j : Fin (m + 1) =>
        if h : m + 1 - (s + 1) ≤ i.val then M i j - p * M ⟨i.val - 1, by omega⟩ j else M i j) =
        prev.updateRow k (prev k + (-p) • prev kprev) := by
      ext i j
      simp only [of_apply, prev, updateRow_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = k
      · subst hi
        have h1 : m + 1 - (s + 1) ≤ k.val := by simp [k]
        have h2 : ¬(m + 1 - s ≤ k.val) := by simp [k]; omega
        have h3 : ¬(m + 1 - s ≤ kprev.val) := by simp [kprev]; omega
        simp only [h1, h2, h3, ↓reduceDIte, ↓reduceIte]
        have hkprev : (⟨k.val - 1, by omega⟩ : Fin (m + 1)) = kprev := rfl
        rw [hkprev]; ring
      · have hne' : i.val ≠ m - s := fun e => hi (Fin.ext e)
        simp only [hi, ↓reduceIte]
        by_cases hle : m + 1 - s ≤ i.val
        · have hle' : m + 1 - (s + 1) ≤ i.val := by omega
          simp only [hle, hle', ↓reduceDIte]
        · have hle' : ¬(m + 1 - (s + 1) ≤ i.val) := by omega
          simp only [hle, hle', ↓reduceDIte]
    rw [hupd, det_updateRow_add_smul_self _ hne]
    exact ih (by omega)

/-- Adding `∑ j : Fin m, c j • col j` to `col (Fin.last m)` preserves `det` over `ℤ`. -/
private lemma det_add_cols_to_last_int {m : ℕ} (c : Fin m → ℤ)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :
    (M.updateCol (Fin.last m) (fun i => M i (Fin.last m) + ∑ j : Fin m, c j * M i j.castSucc)).det =
      M.det := by
  let c' : Fin (m + 1) → ℤ := Fin.snoc c 1
  have heq : (fun i => M i (Fin.last m) + ∑ j : Fin m, c j * M i j.castSucc) =
      fun i => ∑ j : Fin (m + 1), c' j • M i j := by
    ext i
    rw [Fin.sum_univ_castSucc]
    simp [c', Fin.snoc_last, Fin.snoc_castSucc, add_comm]
  rw [heq, det_updateCol_sum]
  simp [c']

private lemma generalizedPFibonacci_cassini (p a b : ℤ) (n : ℕ) :
    generalizedPFibonacci p a b n * generalizedPFibonacci p a b (n + 2) -
        generalizedPFibonacci p a b (n + 1) ^ 2 =
      (-1) ^ n * (a ^ 2 + p * a * b - b ^ 2) := by
  induction n with
  | zero =>
    simp [generalizedPFibonacci]; ring
  | succ n ih =>
    have h1 : generalizedPFibonacci p a b (n + 2) =
        p * generalizedPFibonacci p a b (n + 1) + generalizedPFibonacci p a b n := rfl
    have h2 : generalizedPFibonacci p a b (n + 3) =
        p * generalizedPFibonacci p a b (n + 2) + generalizedPFibonacci p a b (n + 1) := rfl
    rw [show n + 1 + 2 = n + 3 by omega, pow_succ]
    linear_combination -ih + generalizedPFibonacci p a b (n + 1) * h2 -
      generalizedPFibonacci p a b (n + 2) * h1

/-! ### Section 4: Eventual positivity of lower-order hyper-Fibonacci Toeplitz determinants -/

/-- Sign of `Fin.revPerm` on `Fin n` is `(-1)^(n / 2)`. -/
private lemma sign_revPerm (n : ℕ) :
    Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) = (-1 : ℤˣ) ^ (n / 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h : (Fin.revPerm : Equiv.Perm (Fin 0)) = 1 := by ext i; exact Fin.elim0 i
    rw [h]; simp
  | one =>
    have h : (Fin.revPerm : Equiv.Perm (Fin 1)) = 1 := by ext i; omega
    rw [h]; simp
  | more n ih _ =>
    -- Decompose Fin.revPerm on Fin (n + 2) into swap 0 (last (n+1)) and inner revPerm on Fin n.
    let emb : Fin n ↪ Fin (n + 2) :=
      ⟨fun i => i.succ.castSucc, fun a b h =>
        Fin.succ_injective _ (Fin.castSucc_injective _ h)⟩
    let inner : Equiv.Perm (Fin (n + 2)) :=
      (Fin.revPerm : Equiv.Perm (Fin n)).extendDomain emb.toEquivRange
    have hdecomp : (Fin.revPerm : Equiv.Perm (Fin (n + 2))) =
        Equiv.swap (0 : Fin (n + 2)) (Fin.last (n + 1)) * inner := by
      ext i
      simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply]
      by_cases h0 : i = 0
      · subst h0
        have hnot : (0 : Fin (n + 2)) ∉ Set.range emb := by
          rintro ⟨x, hx⟩; have := congrArg Fin.val hx; simp [emb] at this
        have hinner0 : inner 0 = 0 := by
          dsimp [inner]; rw [Equiv.Perm.extendDomain_apply_not_subtype]; simpa using hnot
        rw [hinner0, Equiv.swap_apply_left]; simp
      · by_cases hlast : i = Fin.last (n + 1)
        · subst hlast
          have hnot : Fin.last (n + 1) ∉ Set.range emb := by
            rintro ⟨x, hx⟩; have := congrArg Fin.val hx; simp [emb] at this; omega
          have hinnerL : inner (Fin.last (n + 1)) = Fin.last (n + 1) := by
            dsimp [inner]; rw [Equiv.Perm.extendDomain_apply_not_subtype]; simpa using hnot
          rw [hinnerL, Equiv.swap_apply_right]; simp
        · have hi_pos : 0 < i.val := Nat.pos_of_ne_zero (fun e => h0 (Fin.ext e))
          have hi_lt : i.val < n + 1 := by
            have := i.isLt; have : i.val ≠ n + 1 := fun e => hlast (Fin.ext e); omega
          let x : Fin n := ⟨i.val - 1, by omega⟩
          have hx : emb x = i := by ext; simp [emb, x]; omega
          have hin : i ∈ Set.range emb := ⟨x, hx⟩
          have hinner : inner i = emb x.rev := by
            dsimp [inner]
            rw [Equiv.Perm.extendDomain_apply_subtype _ _ hin]
            have hsymm : emb.toEquivRange.symm ⟨i, hin⟩ = x := by
              apply emb.toEquivRange.injective
              simp [hx]
            rw [hsymm]; rfl
          rw [hinner]
          have hne0 : emb x.rev ≠ 0 := by
            intro e; have := congrArg Fin.val e; simp [emb] at this
          have hneL : emb x.rev ≠ Fin.last (n + 1) := by
            intro e; have := congrArg Fin.val e; simp [emb] at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne0 hneL]
          simp [emb, x, Fin.val_rev]; omega
    rw [hdecomp, map_mul, Equiv.Perm.sign_swap (by simp [Fin.ext_iff]),
      show Equiv.Perm.sign inner = Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) from
        Equiv.Perm.sign_extendDomain _ _, ih, show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ']

private def polyCoeff (c : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => c k * polyCoeff c k 0
  | k + 1, l + 1 => polyCoeff c k l + c k * polyCoeff c k (l + 1)

/-- Polynomial expansion of falling-like product `∏ t ∈ range k, (x + c t)`. -/
private lemma prod_add_eq_sum_upper {s : ℕ} (c : ℕ → ℝ) :
    ∃ U : Matrix (Fin s) (Fin s) ℝ,
      U.BlockTriangular id ∧ (∀ j : Fin s, U j j = 1) ∧
      ∀ (x : ℝ) (j : Fin s),
        ∏ t ∈ Finset.range j.val, (x + c t) = ∑ l : Fin s, x ^ l.val * U l j := by
  have hzero : ∀ k l, k < l → polyCoeff c k l = 0 := by
    intro k
    induction k with
    | zero => intro l hl; cases l with | zero => omega | succ l => rfl
    | succ k ih =>
      intro l hl; cases l with
      | zero => omega
      | succ l =>
        simp only [polyCoeff, ih l (by omega), ih (l + 1) (by omega), mul_zero, add_zero]
  have hdiag : ∀ k, polyCoeff c k k = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [polyCoeff, ih, hzero k (k + 1) (by omega), mul_zero, add_zero]
  have heval : ∀ (x : ℝ) (k : ℕ),
      ∏ t ∈ Finset.range k, (x + c t) = ∑ l ∈ Finset.range (k + 1), x ^ l * polyCoeff c k l := by
    intro x k
    induction k with
    | zero => simp [polyCoeff]
    | succ k ih =>
      rw [Finset.prod_range_succ, ih,
        Finset.sum_range_succ' (fun l => x ^ l * polyCoeff c (k + 1) l)]
      simp only [polyCoeff, pow_zero, one_mul]
      have hsplit : ∑ l ∈ Finset.range (k + 1),
          x ^ (l + 1) * (polyCoeff c k l + c k * polyCoeff c k (l + 1)) =
          (∑ l ∈ Finset.range (k + 1), x ^ (l + 1) * polyCoeff c k l) +
            ∑ l ∈ Finset.range (k + 1), x ^ (l + 1) * (c k * polyCoeff c k (l + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [hsplit]
      have h1 : ∑ l ∈ Finset.range (k + 1), x ^ l * polyCoeff c k l * x =
          ∑ l ∈ Finset.range (k + 1), x ^ (l + 1) * polyCoeff c k l :=
        Finset.sum_congr rfl fun l _ => by rw [pow_succ]; ring
      have h2 : ∑ l ∈ Finset.range (k + 1), x ^ l * polyCoeff c k l * c k =
          c k * polyCoeff c k 0 +
            ∑ l ∈ Finset.range k, x ^ (l + 1) * (c k * polyCoeff c k (l + 1)) := by
        rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun l _ => by ring
      have h3 : ∑ l ∈ Finset.range (k + 1), x ^ (l + 1) * (c k * polyCoeff c k (l + 1)) =
          ∑ l ∈ Finset.range k, x ^ (l + 1) * (c k * polyCoeff c k (l + 1)) := by
        rw [Finset.sum_range_succ, hzero k (k + 1) (by omega), mul_zero, mul_zero, add_zero]
      have hadd : (∑ l ∈ Finset.range (k + 1), x ^ l * polyCoeff c k l) * (x + c k) =
          (∑ l ∈ Finset.range (k + 1), x ^ l * polyCoeff c k l * x) +
            ∑ l ∈ Finset.range (k + 1), x ^ l * polyCoeff c k l * c k := by
        rw [mul_add, Finset.sum_mul, Finset.sum_mul]
      rw [hadd, h1, h2, h3]
      ring
  refine ⟨Matrix.of fun l j => polyCoeff c j.val l.val, ?_, ?_, ?_⟩
  · intro l j hlj
    change j.val < l.val at hlj
    exact hzero j.val l.val hlj
  · intro j; exact hdiag j.val
  · intro x j
    rw [heval x j.val, ← Fin.sum_univ_eq_sum_range]
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.image (Fin.castLE (by omega : j.val + 1 ≤ s)) Finset.univ))]
    · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective _ h)]
      refine Finset.sum_congr rfl fun l _ => by simp
    · intro l _ hl
      have hlt : j.val < l.val := by
        by_contra hle
        apply hl
        exact Finset.mem_image.mpr ⟨⟨l.val, by omega⟩, Finset.mem_univ _, by ext; simp⟩
      simp [hzero j.val l.val hlt]

/-- The `s × s` factorial Toeplitz matrix `(1 / (d + j - i)!)` (0 if `d + j < i`) has positive
determinant. -/
private lemma det_factorial_toeplitz_pos (d s : ℕ) :
    0 < (Matrix.of fun i j : Fin s =>
      if i.val ≤ d + j.val then (1 : ℝ) / ((d + j.val - i.val).factorial : ℝ) else 0).det := by
  let M : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j =>
    if i.val ≤ d + j.val then (1 : ℝ) / ((d + j.val - i.val).factorial : ℝ) else 0
  let v : Fin s → ℝ := fun i => ((d + s - 1 - i.val).factorial : ℝ)
  have hv : ∀ i : Fin s, 0 < v i := fun i => by positivity
  -- Scale row i by (d + s - 1 - i)! > 0.
  let M' : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j => v i * M i j
  have hdet_scale : M'.det = (∏ i : Fin s, v i) * M.det := det_mul_column v M
  suffices hM' : 0 < M'.det by
    exact pos_of_mul_pos_right (hdet_scale ▸ hM') (Finset.prod_pos fun i _ => hv i).le
  -- Express M' i j as ∏ t ∈ range j.rev.val, (-(i.val : ℝ) + (d + s - 1 - t : ℝ)).
  let c : ℕ → ℝ := fun t => ((d + s - 1 - t : ℕ) : ℝ)
  let x : Fin s → ℝ := fun i => -(i.val : ℝ)
  have hM'_eq : ∀ i j : Fin s, M' i j = ∏ t ∈ Finset.range j.rev.val, (x i + c t) := by
    intro i j
    simp only [M', M, v, of_apply, x, c]
    have hjrev : j.rev.val = s - 1 - j.val := by rw [Fin.val_rev]; omega
    by_cases hle : i.val ≤ d + j.val
    · simp only [hle, ↓reduceIte, mul_one_div]
      rw [div_eq_iff (by positivity : ((d + j.val - i.val).factorial : ℝ) ≠ 0)]
      -- Prove ∏ t ∈ range k, ((d + s - 1 - t) - i) * (d + s - 1 - k - i)! = (d + s - 1 - i)!
      have hprod : ∀ k : ℕ, k ≤ s - 1 - j.val →
          (∏ t ∈ Finset.range k, (-(i.val : ℝ) + ((d + s - 1 - t : ℕ) : ℝ))) *
            ((d + s - 1 - k - i.val).factorial : ℝ) = ((d + s - 1 - i.val).factorial : ℝ) := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, mul_assoc]
          have hstep : (-(i.val : ℝ) + ((d + s - 1 - k : ℕ) : ℝ)) *
              ((d + s - 1 - (k + 1) - i.val).factorial : ℝ) =
              ((d + s - 1 - k - i.val).factorial : ℝ) := by
            have h1 : d + s - 1 - k - i.val = (d + s - 1 - (k + 1) - i.val) + 1 := by omega
            rw [h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            have h2 : -(i.val : ℝ) + ((d + s - 1 - k : ℕ) : ℝ) =
                ((d + s - 1 - (k + 1) - i.val : ℕ) : ℝ) + 1 := by
              have h3 : (d + s - 1 - (k + 1) - i.val) + 1 + i.val = d + s - 1 - k := by omega
              have h4 : (((d + s - 1 - (k + 1) - i.val) + 1 + i.val : ℕ) : ℝ) =
                  ((d + s - 1 - k : ℕ) : ℝ) := congrArg Nat.cast h3
              push_cast at h4; linarith
            rw [h2]
          rw [hstep, ih (by omega)]
      have hfinal := hprod j.rev.val (by omega)
      rw [show d + s - 1 - j.rev.val - i.val = d + j.val - i.val by omega] at hfinal
      exact hfinal.symm
    · simp only [hle, ↓reduceIte, mul_zero]
      symm
      apply Finset.prod_eq_zero (i := d + s - 1 - i.val)
      · exact Finset.mem_range.mpr (by omega)
      · have hsub : d + s - 1 - (d + s - 1 - i.val) = i.val := by omega
        rw [hsub]; ring
  obtain ⟨U, hUtri, hUdiag, hUeval⟩ := prod_add_eq_sum_upper (s := s) c
  have hM'_mul : M' = (vandermonde x * U).submatrix id Fin.revPerm := by
    ext i j
    rw [submatrix_apply, id_eq, Fin.revPerm_apply, Matrix.mul_apply, hM'_eq, hUeval]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [vandermonde_apply]
  rw [hM'_mul, det_permute', det_mul, det_of_isUpperTriangular hUtri,
    Finset.prod_eq_one (fun j _ => hUdiag j), mul_one, det_vandermonde, sign_revPerm]
  -- Evaluate the sign: each factor x j - x i = -(j - i) < 0, and there are s*(s-1)/2 pairs!
  have hprod_neg : ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (x j - x i) =
      (-1 : ℝ) ^ (s * (s - 1) / 2) *
        ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, ((j.val : ℝ) - (i.val : ℝ)) := by
    have hfactor : ∀ (i : Fin s) (j : Fin s),
        x j - x i = (-1 : ℝ) * ((j.val : ℝ) - (i.val : ℝ)) := fun i j => by simp [x]; ring
    have h1 : ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, (x j - x i) =
        (∏ i : Fin s, ∏ _j ∈ Finset.Ioi i, (-1 : ℝ)) *
          ∏ i : Fin s, ∏ j ∈ Finset.Ioi i, ((j.val : ℝ) - (i.val : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => hfactor i j
    rw [h1]
    congr 1
    simp only [Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    congr 1
    -- Prove ∑ i : Fin s, (Finset.Ioi i).card = s * (s - 1) / 2 by induction on s.
    clear h1 hfactor M' M v hv hdet_scale c x hM'_eq U hUtri hUdiag hUeval hM'_mul
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Fin.sum_univ_succ]
      have h0 : (Finset.Ioi (0 : Fin (s + 1))).card = s := by
        have heq : Finset.Ioi (0 : Fin (s + 1)) = Finset.image Fin.succ Finset.univ := by
          ext a
          simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · intro ha; exact Fin.exists_succ_eq_of_ne_zero ha.ne'
          · rintro ⟨b, rfl⟩; exact Fin.succ_pos b
        rw [heq, Finset.card_image_of_injective _ (Fin.succ_injective _), Finset.card_fin]
      have hsucc : ∀ i : Fin s, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := fun i => by
        have heq : Finset.Ioi i.succ = Finset.image Fin.succ (Finset.Ioi i) := by
          ext a
          simp only [Finset.mem_Ioi, Finset.mem_image]
          constructor
          · intro ha
            obtain ⟨b, rfl⟩ := Fin.exists_succ_eq_of_ne_zero
              (lt_of_le_of_lt (Fin.zero_le _) ha).ne'
            exact ⟨b, Fin.succ_lt_succ_iff.mp ha, rfl⟩
          · rintro ⟨b, hb, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hb
        rw [heq, Finset.card_image_of_injective _ (Fin.succ_injective _)]
      simp_rw [hsucc]
      rw [h0, ih]
      cases s with
      | zero => simp
      | succ s =>
        have hev : 2 ∣ (s + 1) * s := by
          rcases Nat.even_or_odd s with ⟨m, hm⟩ | ⟨m, hm⟩
          · exact ⟨(s + 1) * m, by rw [hm]; ring⟩
          · exact ⟨(m + 1) * s, by rw [hm]; ring⟩
        obtain ⟨q, hq⟩ := hev
        have hq' : (s + 1) * s / 2 = q := by omega
        have hq2 : (s + 1 + 1) * (s + 1) / 2 = s + 1 + q := by
          have : (s + 1 + 1) * (s + 1) = 2 * (s + 1 + q) := by linarith
          omega
        simp only [Nat.add_sub_cancel] at hq' hq2 ⊢
        omega
  rw [hprod_neg]
  have hsign_eq : (((-1 : ℤˣ) ^ (s / 2) : ℤˣ) : ℝ) * (-1 : ℝ) ^ (s * (s - 1) / 2) = 1 := by
    simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
      Int.cast_one]
    rw [← pow_add]
    have heven : (s / 2 + s * (s - 1) / 2) % 2 = 0 := by
      have h4 : ∀ n : ℕ, (n / 2 + n * (n - 1) / 2) % 2 = 0 := by
        intro n
        obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ n = 4 * q + r :=
          ⟨n / 4, n % 4, Nat.mod_lt n (by decide), (Nat.div_add_mod n 4).symm⟩
        rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
        · cases q with
          | zero => decide
          | succ q =>
            have hsub : 4 * (q + 1) + 0 - 1 = 4 * q + 3 := by omega
            have h1 : (4 * (q + 1) + 0) * (4 * (q + 1) + 0 - 1) =
                2 * ((2 * (q + 1)) * (4 * q + 3)) := by rw [hsub]; ring
            rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
            have h2 : (4 * (q + 1) + 0) / 2 = 2 * (q + 1) := by omega
            rw [h2]
            have h3 : 2 * (q + 1) + 2 * (q + 1) * (4 * q + 3) =
                2 * ((q + 1) * (4 * q + 4)) := by ring
            rw [h3]; omega
        · have hsub : 4 * q + 1 - 1 = 4 * q := by omega
          have h1 : (4 * q + 1) * (4 * q + 1 - 1) = 2 * ((4 * q + 1) * (2 * q)) := by
            rw [hsub]; ring
          rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          have h2 : (4 * q + 1) / 2 = 2 * q := by omega
          rw [h2]
          have h3 : 2 * q + (4 * q + 1) * (2 * q) = 2 * (q * (4 * q + 2)) := by ring
          rw [h3]; omega
        · have hsub : 4 * q + 2 - 1 = 4 * q + 1 := by omega
          have h1 : (4 * q + 2) * (4 * q + 2 - 1) = 2 * ((2 * q + 1) * (4 * q + 1)) := by
            rw [hsub]; ring
          rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          have h2 : (4 * q + 2) / 2 = 2 * q + 1 := by omega
          rw [h2]
          have h3 : 2 * q + 1 + (2 * q + 1) * (4 * q + 1) = 2 * ((2 * q + 1) * (2 * q + 1)) := by
            ring
          rw [h3]; omega
        · have hsub : 4 * q + 3 - 1 = 4 * q + 2 := by omega
          have h1 : (4 * q + 3) * (4 * q + 3 - 1) = 2 * ((4 * q + 3) * (2 * q + 1)) := by
            rw [hsub]; ring
          rw [h1, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
          have h2 : (4 * q + 3) / 2 = 2 * q + 1 := by omega
          rw [h2]
          have h3 : 2 * q + 1 + (4 * q + 3) * (2 * q + 1) = 2 * ((2 * q + 2) * (2 * q + 1)) := by
            ring
          rw [h3]; omega
      exact h4 s
    rw [← Nat.div_add_mod (s / 2 + s * (s - 1) / 2) 2, heven, add_zero, pow_mul]
    norm_num
  rw [← mul_assoc, hsign_eq, one_mul]
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  have hlt : i < j := Finset.mem_Ioi.mp hj
  have hlt' : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hlt
  linarith

/-- Integer correction term `C^{(k)}_n` satisfying `W^{(k)}_n = W_{n + 2k} - p^{n+1} C^{(k)}_n`. -/
private def hCorr (p a b : ℤ) (k n : ℕ) : ℤ :=
  ∑ t ∈ Finset.range k,
    ((n + (k - 1 - t)).choose (k - 1 - t) : ℤ) * generalizedPFibonacci p a b (2 * t + 1)

private lemma hCorr_zero (p a b : ℤ) (k : ℕ) :
    hCorr p a b k 0 = ∑ t ∈ Finset.range k, generalizedPFibonacci p a b (2 * t + 1) := by
  simp only [hCorr, zero_add, Nat.choose_self, Nat.cast_one, one_mul]

private lemma hCorr_step (p a b : ℤ) (k n : ℕ) :
    hCorr p a b (k + 1) (n + 1) = hCorr p a b (k + 1) n + hCorr p a b k (n + 1) := by
  unfold hCorr
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Nat.add_sub_cancel, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
  rw [add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have htk := Finset.mem_range.mp ht
  have hdiff : k - t = (k - 1 - t) + 1 := by omega
  rw [hdiff, show n + 1 + (k - 1 - t + 1) = (n + 1 + (k - 1 - t)) + 1 by omega,
    Nat.choose_succ_succ', Nat.cast_add,
    show n + (k - 1 - t + 1) = n + 1 + (k - 1 - t) by omega]
  ring

private lemma W_even_eq (p a b : ℤ) (k : ℕ) :
    generalizedPFibonacci p a b (2 * k) =
      a + p * ∑ t ∈ Finset.range k, generalizedPFibonacci p a b (2 * t + 1) := by
  induction k with
  | zero => simp [generalizedPFibonacci]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, generalizedPFibonacci, ih, Finset.sum_range_succ]
    ring

private lemma hyperFib_eq_sub_hCorr (p a b : ℤ) (k n : ℕ) :
    generalizedHyperFibonacci p a b k n =
      generalizedPFibonacci p a b (n + 2 * k) - p ^ (n + 1) * hCorr p a b k n := by
  induction k generalizing n with
  | zero => simp [hCorr, generalizedHyperFibonacci]
  | succ k ihk =>
    induction n with
    | zero =>
      rw [(generalizedHyperFibonacci_zero_one p a b (k + 1)).1, hCorr_zero, zero_add, pow_one,
        W_even_eq]
      ring
    | succ n ihn =>
      rw [generalizedHyperFibonacci_succ_succ, ihn, ihk (n + 1), hCorr_step,
        show n + 1 + 2 * (k + 1) = (n + 1 + 2 * k) + 2 by omega, generalizedPFibonacci,
        show n + 1 + 2 * k + 1 = n + 2 * (k + 1) by omega, pow_succ]
      ring

private lemma choose_mul_factorial_eq_prod (m q : ℕ) :
    ((m + q).choose q : ℝ) * (q.factorial : ℝ) =
      ∏ t ∈ Finset.range q, ((m : ℝ) + 1 + (t : ℝ)) := by
  have hfac : ((m + q).factorial : ℝ) =
      (m.factorial : ℝ) * ∏ t ∈ Finset.range q, ((m : ℝ) + 1 + (t : ℝ)) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
      push_cast; ring
  have hch : (((m + q).choose q * q.factorial * m.factorial : ℕ) : ℝ) =
      ((m + q).factorial : ℝ) := by
    congr 1
    simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left q m)
  rw [hfac] at hch
  push_cast at hch
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact mul_right_cancel₀ hm (by linarith)

private lemma tendsto_choose_div_pow (q shift : ℕ) :
    Tendsto (fun n : ℕ => ((n + shift + q).choose q : ℝ) / (n : ℝ) ^ q) atTop
      (𝓝 ((1 : ℝ) / (q.factorial : ℝ))) := by
  have hfac : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hprod : Tendsto (fun n : ℕ => ∏ t ∈ Finset.range q, (1 + ((shift + 1 + t : ℕ) : ℝ) / n))
      atTop (𝓝 1) := by
    have hfin : ∀ (s : Finset ℕ),
        Tendsto (fun n : ℕ => ∏ t ∈ s, (1 + ((shift + 1 + t : ℕ) : ℝ) / n)) atTop (𝓝 1) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.prod_cons]
        have h0 : Tendsto (fun n : ℕ => ((shift + 1 + a : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1 : Tendsto (fun n : ℕ => 1 + ((shift + 1 + a : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.add h0
        simpa using h1.mul ih
    exact hfin (Finset.range q)
  have hlim := hprod.const_mul ((1 : ℝ) / (q.factorial : ℝ))
  rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hprod_eq : ∏ t ∈ Finset.range q, (1 + ((shift + 1 + t : ℕ) : ℝ) / (n : ℝ)) =
      (∏ t ∈ Finset.range q, ((n + shift : ℕ) + 1 + (t : ℝ))) / (n : ℝ) ^ q := by
    rw [show (n : ℝ) ^ q = ∏ _t ∈ Finset.range q, (n : ℝ) by simp, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    push_cast; field_simp; ring
  rw [hprod_eq, ← choose_mul_factorial_eq_prod (n + shift) q]
  field_simp

private lemma tendsto_choose_div_pow_zero {q q' : ℕ} (hlt : q' < q) (shift : ℕ) :
    Tendsto (fun n : ℕ => ((n + shift + q').choose q' : ℝ) / (n : ℝ) ^ q) atTop (𝓝 0) := by
  have h1 := tendsto_choose_div_pow q' shift
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (q - q')) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by omega : q - q' ≠ 0)).comp
      tendsto_natCast_atTop_atTop)
  have h3 := h1.mul h2
  rw [mul_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [div_mul_div_comm, mul_one, ← pow_add, show q' + (q - q') = q by omega]

private lemma tendsto_hCorr_div_pow (p a b : ℤ) (k shift : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (hCorr p a b k (n + shift) : ℝ) / (n : ℝ) ^ (k - 1)) atTop
      (𝓝 ((b : ℝ) / ((k - 1).factorial : ℝ))) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hsplit : ∀ n : ℕ, (hCorr p a b (k' + 1) (n + shift) : ℝ) / (n : ℝ) ^ k' =
      ((n + shift + k').choose k' : ℝ) / (n : ℝ) ^ k' * (b : ℝ) +
        ∑ t ∈ Finset.range k',
          ((n + shift + (k' - 1 - t)).choose (k' - 1 - t) : ℝ) / (n : ℝ) ^ k' *
            (generalizedPFibonacci p a b (2 * (t + 1) + 1) : ℝ) := by
    intro n
    simp only [hCorr, Int.cast_sum, Int.cast_mul, Int.cast_natCast, div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel, Nat.sub_zero, generalizedPFibonacci]
    rw [add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [show k' - (t + 1) = k' - 1 - t by omega]; ring
  simp_rw [hsplit]
  have h0 : Tendsto (fun n : ℕ => ((n + shift + k').choose k' : ℝ) / (n : ℝ) ^ k' * (b : ℝ))
      atTop (𝓝 ((b : ℝ) / (k'.factorial : ℝ))) := by
    simpa [one_div, div_eq_inv_mul, mul_comm] using
      (tendsto_choose_div_pow k' shift).mul_const (b : ℝ)
  have hrest : Tendsto (fun n : ℕ => ∑ t ∈ Finset.range k',
      ((n + shift + (k' - 1 - t)).choose (k' - 1 - t) : ℝ) / (n : ℝ) ^ k' *
        (generalizedPFibonacci p a b (2 * (t + 1) + 1) : ℝ)) atTop (𝓝 0) := by
    have hfin : ∀ (s : Finset ℕ), (∀ t ∈ s, t < k') →
        Tendsto (fun n : ℕ => ∑ t ∈ s,
          ((n + shift + (k' - 1 - t)).choose (k' - 1 - t) : ℝ) / (n : ℝ) ^ k' *
            (generalizedPFibonacci p a b (2 * (t + 1) + 1) : ℝ)) atTop (𝓝 0) := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons t s ht ih =>
        simp_rw [Finset.sum_cons]
        have htk : t < k' := hs t (Finset.mem_cons_self t s)
        have ht0 : Tendsto (fun n : ℕ =>
            ((n + shift + (k' - 1 - t)).choose (k' - 1 - t) : ℝ) / (n : ℝ) ^ k' *
              (generalizedPFibonacci p a b (2 * (t + 1) + 1) : ℝ)) atTop (𝓝 0) := by
          simpa using (tendsto_choose_div_pow_zero (q := k') (q' := k' - 1 - t) (by omega)
            shift).mul_const (generalizedPFibonacci p a b (2 * (t + 1) + 1) : ℝ)
        simpa using ht0.add (ih fun u hu => hs u (Finset.mem_cons_of_mem hu))
    exact hfin (Finset.range k') (fun t ht => Finset.mem_range.mp ht)
  simpa using h0.add hrest

-- Difference operators (same as HyperFibonacciToeplitz, generalized to any order r ≥ s).
private def diffOp (d : ℕ → ℝ) (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, n => f n
  | k + 1, n => diffOp d f k (n + 1) - d k * diffOp d f k n

private lemma diffOp_congr (d : ℕ → ℝ) (f g : ℕ → ℝ) (k n : ℕ)
    (h : ∀ t ≤ k, f (n + t) = g (n + t)) : diffOp d f k n = diffOp d g k n := by
  induction k generalizing n with
  | zero => simpa [diffOp] using h 0 le_rfl
  | succ k ih =>
    rw [diffOp, diffOp, ih (n + 1) (fun t ht => by
      simpa only [Nat.add_right_comm n 1 t, Nat.add_assoc] using h (t + 1) (by omega)),
      ih n (fun t ht => h t (by omega))]

private lemma diffOp_sum {ι : Type*} (s : Finset ι) (d : ℕ → ℝ) (f : ι → ℕ → ℝ)
    (a : ι → ℝ) (k n : ℕ) :
    diffOp d (fun t => ∑ j ∈ s, f j t * a j) k n = ∑ j ∈ s, diffOp d (f j) k n * a j := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [diffOp, ih, mul_sum, ← sum_sub_distrib, sub_mul, mul_assoc]

private lemma diffOp_delta (d : ℕ → ℝ) (j k n : ℕ) (h : n + k ≤ j) :
    diffOp d (fun t => if t = j then 1 else 0) k n = if n + k = j then 1 else 0 := by
  induction k generalizing n with
  | zero => simp [diffOp]
  | succ k ih =>
    have hn : n + k < j := by omega
    rw [diffOp, ih (n + 1) (by omega), ih n hn.le, ite_eq_right hn.ne]
    simp [Nat.add_right_comm n 1 k, Nat.add_assoc]

private def diffMat (d : ℕ → ℝ) (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  of fun i j => diffOp d (fun t => if t = j.val then 1 else 0) i 0

private lemma det_diffMat (d : ℕ → ℝ) (m : ℕ) : (diffMat d m).det = 1 := by
  have h (i j : Fin m) (hij : i ≤ j) : diffMat d m i j = if i = j then 1 else 0 := by
    simpa [diffMat, Fin.ext_iff] using diffOp_delta d j i 0 (by simpa using hij)
  rw [det_of_isLowerTriangular]
  · simp [h _ _ le_rfl]
  · intro i j hij
    change i < j at hij
    simp [h _ _ hij.le, hij.ne]

private lemma apply_diffMat (d : ℕ → ℝ) (m : ℕ) (f : ℕ → ℝ) (i : Fin m) :
    ∑ j : Fin m, diffMat d m i j * f j = diffOp d f i 0 := by
  change ∑ j : Fin m, diffOp d (fun t => if t = j.val then 1 else 0) i 0 * f j = _
  rw [← diffOp_sum]
  apply diffOp_congr
  intro t ht
  have ht' : t < m := lt_of_le_of_lt ht i.isLt
  simp only [zero_add, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single (⟨t, ht'⟩ : Fin m)]
  · simp
  · intro j _ hj
    simp [show t ≠ j.val from fun e => hj (Fin.ext e.symm)]
  · simp

private lemma diffOp_shift (d : ℕ → ℝ) (f : ℕ → ℝ) (s k n : ℕ) :
    diffOp d (fun t => f (s + t)) k n = diffOp d f k (s + n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diffOp, ih, Nat.add_assoc]

private lemma det_diffOp (u v : ℕ → ℝ) (f : ℕ → ℝ) (s n : ℕ) :
    (of fun i j : Fin (s + 1) => diffOp v (diffOp u f i) j.rev n).det =
      (of fun i j : Fin (s + 1) => f (n + i + j.rev)).det := by
  let A : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := of fun i j => f (n + i + j.rev)
  let B : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := of fun i j => diffOp u f i (n + j.rev)
  let C := (diffMat v (s + 1)).submatrix Fin.revPerm Fin.revPerm
  have hB : diffMat u _ * A = B := by
    ext i j
    change (∑ k : Fin (s + 1), diffMat u _ i k * f (n + k + j.rev)) = _
    have e := apply_diffMat u _ (fun t => f ((n + j.rev.val) + t)) i
    rw [diffOp_shift] at e
    simpa only [B, of_apply, Nat.add_zero, Nat.add_right_comm n j.rev.val] using e
  have hC : B * C.transpose = of fun i j : Fin (s + 1) => diffOp v (diffOp u f i) j.rev n := by
    ext i j
    change (∑ k : Fin (s + 1), B i k * C j k) = _
    rw [← Equiv.sum_comp Fin.revPerm (fun k => B i k * C j k)]
    change (∑ k : Fin (s + 1), diffOp u f i (n + k.rev.rev.val) *
      diffMat v _ j.rev k.rev.rev) = _
    simp only [Fin.rev_rev]
    simpa only [of_apply, mul_comm, diffOp_shift, Nat.add_zero] using
      apply_diffMat v _ (fun t => diffOp u f i (n + t)) j.rev
  change _ = A.det
  rw [← hC, det_mul, det_transpose, show C.det = 1 by
    rw [show C = _ from rfl, det_submatrix_equiv_self, det_diffMat], ← hB,
    det_mul, det_diffMat, one_mul, mul_one]

private noncomputable abbrev seqH (p a b : ℤ) (r n : ℕ) : ℝ :=
  generalizedHyperFibonacci p a b r n

private lemma seqH_step (p a b : ℤ) (r n : ℕ) :
    seqH p a b (r + 1) (n + 1) = p * seqH p a b (r + 1) n + seqH p a b r (n + 1) := by
  exact_mod_cast generalizedHyperFibonacci_succ_succ p a b r n

private lemma roots_p (p : ℝ) (hp : 1 ≤ p) : ∃ x y : ℝ, p < x ∧ y < 0 ∧ |y| < 1 ∧
    x + y = p ∧ x * y = -1 := by
  let s := Real.sqrt (p ^ 2 + 4)
  have hs : s ^ 2 = p ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hps : p < s := by nlinarith
  refine ⟨(p + s) / 2, (p - s) / 2, by linarith, by linarith, ?_, by ring, by nlinarith⟩
  rw [abs_of_neg (by linarith : (p - s) / 2 < 0)]
  by_contra! h
  nlinarith [mul_nonneg (show 0 ≤ s - (p + 2) by linarith) (show 0 ≤ s + (p + 2) by linarith)]

private lemma binet_p (p a b : ℤ) {x y : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hx : 0 < x) (hy : y < 0) (hs : x + y = p) (hm : x * y = -1) :
    ∃ A B : ℝ, 0 < A ∧ ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n := by
  let A := ((b : ℝ) - a * y) / (x - y)
  have he : A * (x - y) = (b : ℝ) - a * y := div_mul_cancel₀ _ (by linarith)
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨A, a - A, div_pos (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha' hy.le])
    (by linarith), fun n => ?_⟩
  induction n using Nat.twoStepInduction with
  | zero => change (a : ℝ) = _; ring
  | one => change (b : ℝ) = _; nlinarith
  | more n ih₀ ih₁ =>
    have hstep : seqH p a b 0 (n + 2) = p * seqH p a b 0 (n + 1) + seqH p a b 0 n := by
      exact_mod_cast (rfl : generalizedPFibonacci p a b (n + 2) = _)
    rw [hstep, ih₀, ih₁, ← hs]
    simp only [pow_succ]
    linear_combination (A * x ^ n + (a - A) * y ^ n) * hm

private def resid (x : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ := f (n + 1) - x * f n

private abbrev wt (p : ℝ) := diffOp (fun _ => p)

private lemma wt_add (p : ℝ) (f : ℕ → ℝ) (i k n : ℕ) :
    wt p (wt p f i) k n = wt p f (i + k) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diffOp, ih, Nat.add_succ]

private lemma mixed_diff_succ (p x : ℝ) (f : ℕ → ℝ) (i n : ℕ) :
    diffOp (fun k => if k = 0 then x else p) f (i + 1) n = wt p (resid x f) i n := by
  induction i generalizing n with
  | zero => simp [diffOp, resid]
  | succ i ih => rw [diffOp, ih, ih]; rfl

private lemma lower_ord (p a b : ℤ) (r k n : ℕ) :
    wt p (seqH p a b (r + k)) k n = seqH p a b r (n + k) := by
  induction k generalizing r n with
  | zero => rfl
  | succ k ih =>
    rw [show r + (k + 1) = r + 1 + k by omega]
    change wt p (seqH p a b (r + 1 + k)) k (n + 1) - p * wt p (seqH p a b (r + 1 + k)) k n = _
    rw [ih (r + 1) (n + 1), ih (r + 1) n, Nat.add_right_comm n 1 k, seqH_step]
    simp only [add_sub_cancel_left, Nat.add_assoc]

private lemma wt_resid (p x : ℝ) (f : ℕ → ℝ) (k n : ℕ) :
    wt p (resid x f) k n = resid x (wt p f k) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [diffOp, resid, ih]; ring

private lemma lower_res (p a b : ℤ) (x : ℝ) (r k n : ℕ) :
    wt p (resid x (seqH p a b (r + k))) k n = resid x (seqH p a b r) (n + k) := by
  rw [wt_resid]; simp only [resid, lower_ord, Nat.add_right_comm n 1 k]

private lemma wt_geo (p y c : ℝ) (k n : ℕ) :
    wt p (fun t => c * y ^ t) k n = (y - p) ^ k * c * y ^ n := by
  induction k generalizing n with
  | zero => simp [diffOp]
  | succ k ih =>
    change wt p (fun t => c * y ^ t) k (n + 1) - p * wt p (fun t => c * y ^ t) k n = _
    rw [ih, ih, pow_succ, pow_succ]; ring

private lemma tendsto_pow_mul_geo_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (e : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ e * r ^ n) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_abs_lt_one e (by rwa [abs_of_nonneg hr0])
  exact h

private lemma tendsto_seqH_div_x (p a b : ℤ) {x y A B : ℝ} (hp : 0 < (p : ℝ)) (hx : (p : ℝ) < x)
    (hy : |y| < (p : ℝ)) (hbinet : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n)
    (k shift : ℕ) :
    Tendsto (fun n : ℕ => seqH p a b k (n + shift) / x ^ n) atTop
      (𝓝 (A * x ^ (shift + 2 * k))) := by
  have hx0 : 0 < x := hp.trans hx
  have hyx : Tendsto (fun n : ℕ => (y / x) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
      rw [abs_div, abs_of_pos hx0]; exact (div_lt_one hx0).mpr (hy.trans hx))
  cases k with
  | zero =>
    have hlim : Tendsto (fun n : ℕ =>
        A * x ^ shift + (B * y ^ shift) * (y / x) ^ n) atTop (𝓝 (A * x ^ shift)) := by
      simpa using (tendsto_const_nhds.add (hyx.const_mul (B * y ^ shift)))
    simp only [Nat.mul_zero, Nat.add_zero]
    refine hlim.congr fun n => ?_
    rw [hbinet, pow_add, pow_add, div_pow]
    field_simp
  | succ k =>
    have hcorr := tendsto_hCorr_div_pow p a b (k + 1) shift (Nat.succ_pos k)
    have hpx : Tendsto (fun n : ℕ => (n : ℝ) ^ k * ((p : ℝ) / x) ^ n) atTop (𝓝 0) :=
      tendsto_pow_mul_geo_zero (by positivity) ((div_lt_one hx0).mpr hx) k
    have hterm3 : Tendsto (fun n : ℕ =>
        (p : ℝ) ^ (shift + 1) *
          ((hCorr p a b (k + 1) (n + shift) : ℝ) / (n : ℝ) ^ k) *
          ((n : ℝ) ^ k * ((p : ℝ) / x) ^ n)) atTop (𝓝 0) := by
      simpa using (((hcorr.const_mul ((p : ℝ) ^ (shift + 1))).mul hpx))
    have hlim : Tendsto (fun n : ℕ =>
        A * x ^ (shift + 2 * (k + 1)) +
          (B * y ^ (shift + 2 * (k + 1))) * (y / x) ^ n -
          (p : ℝ) ^ (shift + 1) *
            ((hCorr p a b (k + 1) (n + shift) : ℝ) / (n : ℝ) ^ k) *
            ((n : ℝ) ^ k * ((p : ℝ) / x) ^ n))
        atTop (𝓝 (A * x ^ (shift + 2 * (k + 1)))) := by
      simpa using ((tendsto_const_nhds.add (hyx.const_mul _)).sub hterm3)
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have heq : seqH p a b (k + 1) (n + shift) =
        seqH p a b 0 (n + shift + 2 * (k + 1)) -
          (p : ℝ) ^ (n + shift + 1) * hCorr p a b (k + 1) (n + shift) := by
      exact_mod_cast hyperFib_eq_sub_hCorr p a b (k + 1) (n + shift)
    rw [heq, hbinet, show n + shift + 2 * (k + 1) = n + (shift + 2 * (k + 1)) by omega,
      pow_add, pow_add, show n + shift + 1 = n + (shift + 1) by omega,
      pow_add, div_pow, div_pow]
    field_simp; ring

private lemma tendsto_resid_seqH (p a b : ℤ) {x y A B : ℝ} (hp : 0 < (p : ℝ))
    (hy : |y| < (p : ℝ)) (hbinet : ∀ n, seqH p a b 0 n = A * x ^ n + B * y ^ n)
    (k shift : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ =>
        resid x (seqH p a b k) (n + shift) / ((n : ℝ) ^ (k - 1) * (p : ℝ) ^ (n + shift)))
      atTop (𝓝 ((b : ℝ) * (p : ℝ) * (x - p) / ((k - 1).factorial : ℝ))) := by
  have hydiv : Tendsto (fun n : ℕ => (y / (p : ℝ)) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by
      rw [abs_div, abs_of_pos hp]; exact (div_lt_one hp).mpr hy)
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ (k - 1)) atTop
      (𝓝 (if k = 1 then 1 else 0)) := by
    by_cases hk1 : k = 1
    · subst hk1; simp
    · simp only [hk1, ↓reduceIte]
      exact tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by omega : k - 1 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hterm1 : Tendsto (fun n : ℕ =>
      (B * (y - x) * y ^ (shift + 2 * k) / (p : ℝ) ^ shift) *
        (y / (p : ℝ)) ^ n * ((1 : ℝ) / (n : ℝ) ^ (k - 1))) atTop (𝓝 0) := by
    simpa using ((hydiv.const_mul _).mul hinv)
  have hc0 := tendsto_hCorr_div_pow p a b k shift hk
  have hc1 := tendsto_hCorr_div_pow p a b k (shift + 1) hk
  have hterm2 : Tendsto (fun n : ℕ =>
      (p : ℝ) * (x * ((hCorr p a b k (n + shift) : ℝ) / (n : ℝ) ^ (k - 1)) -
        (p : ℝ) * ((hCorr p a b k (n + (shift + 1)) : ℝ) / (n : ℝ) ^ (k - 1))))
      atTop (𝓝 ((b : ℝ) * (p : ℝ) * (x - p) / ((k - 1).factorial : ℝ))) := by
    have h := ((hc0.const_mul x).sub (hc1.const_mul (p : ℝ))).const_mul (p : ℝ)
    convert h using 2; ring
  have hlim := hterm1.add hterm2
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : seqH p a b k (n + shift) =
      seqH p a b 0 (n + shift + 2 * k) - (p : ℝ) ^ (n + shift + 1) * hCorr p a b k (n + shift) := by
    exact_mod_cast hyperFib_eq_sub_hCorr p a b k (n + shift)
  have h2 : seqH p a b k (n + shift + 1) =
      seqH p a b 0 (n + shift + 1 + 2 * k) -
        (p : ℝ) ^ (n + shift + 2) * hCorr p a b k (n + shift + 1) := by
    exact_mod_cast hyperFib_eq_sub_hCorr p a b k (n + shift + 1)
  simp only [resid, h1, h2, hbinet]
  rw [show n + shift + 1 + 2 * k = (n + (shift + 2 * k)) + 1 by omega,
    show n + shift + 2 * k = n + (shift + 2 * k) by omega,
    show n + shift + 2 = (n + shift) + 2 by omega,
    show n + shift + 1 = (n + shift) + 1 by omega,
    show n + (shift + 1) = n + shift + 1 by omega]
  simp only [pow_succ, pow_add, div_pow]
  field_simp
  ring

private lemma det_pos_of_scaled' {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (v w : Fin m → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ j, 0 < w j)
    (h : 0 < (of fun i j => v i * (w j * U i j)).det) : 0 < U.det := by
  have e := det_mul_column v (of fun i j => w j * U i j)
  change (of fun i j => v i * ((of fun i j => w j * U i j) i j)).det > 0 at h
  rw [e, det_mul_row] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (prod_pos fun i _ => hv i).le)
    (prod_pos fun j _ => hw j).le

private lemma eventually_det_of_le (p a b : ℤ) (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b)
    (r s : ℕ) (hsr : s ≤ r) :
    ∀ᶠ n : ℕ in atTop, 0 < (of fun i j : Fin (s + 1) =>
      seqH p a b r (n + i + j.rev)).det := by
  have hp₁ : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hp₀ : 0 < (p : ℝ) := zero_lt_one.trans_le hp₁
  have hb₀ : 0 < (b : ℝ) := by exact_mod_cast hb
  obtain ⟨x, y, hx, hy, hy₁, hs_xy, hm_xy⟩ := roots_p (p : ℝ) hp₁
  have hx₀ := hp₀.trans hx
  obtain ⟨A, B, hA, hbinet⟩ := binet_p p a b ha hb hx₀ hy hs_xy hm_xy
  let d := r - s
  -- Entry matrix U n after row ops diffOp (if k=0 then x else p) and col ops wt p.
  let U (n : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    of fun i j => wt (p : ℝ) (diffOp (fun k => if k = 0 then x else (p : ℝ))
      (seqH p a b r) i.val) j.rev.val n
  -- Positive row/col scalings for n ≥ 1.
  let v (n : ℕ) (i : Fin (s + 1)) : ℝ :=
    if i.val = 0 then 1 / x ^ n
    else (n : ℝ) ^ i.val / ((n : ℝ) ^ d * (p : ℝ) ^ (n + i.val - 1 + s))
  let w (n : ℕ) (j : Fin (s + 1)) : ℝ :=
    if j.val = 0 then 1 else (p : ℝ) ^ j.val / (n : ℝ) ^ j.val
  let V (n : ℕ) : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ :=
    of fun i j => v n i * (w n j * U n i j)
  -- Block lower triangular limit matrix L.
  let c₀ : ℝ := (b : ℝ) * (p : ℝ) * (x - p)
  let L : Matrix (Fin (s + 1)) (Fin (s + 1)) ℝ := of fun i j =>
    if i.val = 0 then
      if j.val = 0 then A * x ^ (s + 2 * d) else 0
    else
      if i.val ≤ d + j.val then c₀ / ((d + j.val - i.val).factorial : ℝ) else 0
  have hlim : Tendsto V atTop (𝓝 L) := by
    apply tendsto_pi_nhds.mpr; intro i; apply tendsto_pi_nhds.mpr; intro j
    have hjrev : j.rev.val = s - j.val := by rw [Fin.val_rev]; omega
    simp only [V, U, L, of_apply, hjrev]
    cases hi : i.val with
    | zero =>
      have hU0 : ∀ n, wt (p : ℝ) (diffOp (fun k => if k = 0 then x else (p : ℝ))
          (seqH p a b r) 0) (s - j.val) n = seqH p a b (d + j.val) (n + (s - j.val)) := fun n => by
        simpa [diffOp, show d + j.val + (s - j.val) = r by omega] using
          lower_ord p a b (d + j.val) (s - j.val) n
      simp_rw [hU0]
      cases hj : j.val with
      | zero =>
        simp only [v, w, hi, hj, ↓reduceIte, one_mul, one_div, inv_mul_eq_div, Nat.add_zero,
          Nat.sub_zero]
        exact tendsto_seqH_div_x p a b hp₀ hx (hy₁.trans_le hp₁) hbinet d s
      | succ j' =>
        simp only [v, w, hi, hj, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have h1 := tendsto_seqH_div_x p a b hp₀ hx (hy₁.trans_le hp₁) hbinet (d + (j' + 1))
          (s - (j' + 1))
        have h2 : Tendsto (fun n : ℕ => (p : ℝ) ^ (j' + 1) / (n : ℝ) ^ (j' + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (Nat.succ_ne_zero j')).comp tendsto_natCast_atTop_atTop)
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1.mul h2
    | succ i' =>
      have hUi : ∀ n, wt (p : ℝ) (diffOp (fun k => if k = 0 then x else (p : ℝ))
          (seqH p a b r) (i' + 1)) (s - j.val) n =
          wt (p : ℝ) (resid x (seqH p a b r)) (i' + (s - j.val)) n := fun n => by
        rw [funext (mixed_diff_succ (p : ℝ) x (seqH p a b r) i'), wt_add]
      simp_rw [hUi]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hle : i' + 1 ≤ d + j.val
      · simp only [hle, ↓reduceIte]
        have hord : ∀ n, wt (p : ℝ) (resid x (seqH p a b r)) (i' + (s - j.val)) n =
            resid x (seqH p a b (d + j.val - i')) (n + (i' + (s - j.val))) := fun n => by
          simpa [show d + j.val - i' + (i' + (s - j.val)) = r by omega] using
            lower_res p a b x (d + j.val - i') (i' + (s - j.val)) n
        simp_rw [hord]
        have hres := tendsto_resid_seqH p a b hp₀ (hy₁.trans_le hp₁) hbinet
          (d + j.val - i') (i' + (s - j.val)) (by omega)
        rw [show d + j.val - i' - 1 = d + j.val - (i' + 1) by omega] at hres
        refine hres.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp only [v, w, hi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte, one_mul, Nat.add_zero, Nat.sub_zero]
          have he1 : n + (i' + 1) - 1 + s = n + (i' + s) := by omega
          have hnd : (n : ℝ) ^ d = (n : ℝ) ^ (i' + 1) * (n : ℝ) ^ (d - (i' + 1)) := by
            rw [← pow_add, show (i' + 1) + (d - (i' + 1)) = d by omega]
          rw [he1, hnd]; field_simp
        · simp only [hj0, ↓reduceIte]
          have hjle : j.val ≤ s := by omega
          have he1 : n + (i' + 1) - 1 + s = n + (i' + (s - j.val)) + j.val := by omega
          have hpow : (n : ℝ) ^ (i' + 1) / ((n : ℝ) ^ d * (n : ℝ) ^ j.val) =
              1 / (n : ℝ) ^ (d + j.val - (i' + 1)) := by
            have hndj : (n : ℝ) ^ d * (n : ℝ) ^ j.val =
                (n : ℝ) ^ (i' + 1) * (n : ℝ) ^ (d + j.val - (i' + 1)) := by
              rw [← pow_add, ← pow_add, show (i' + 1) + (d + j.val - (i' + 1)) = d + j.val by omega]
            rw [hndj]; field_simp
          symm
          rw [he1, pow_add (p : ℝ)]
          calc (n : ℝ) ^ (i' + 1) / ((n : ℝ) ^ d * ((p : ℝ) ^ (n + (i' + (s - j.val))) *
                  (p : ℝ) ^ j.val)) *
                ((p : ℝ) ^ j.val / (n : ℝ) ^ j.val *
                  resid x (seqH p a b (d + j.val - i')) (n + (i' + (s - j.val))))
              = ((n : ℝ) ^ (i' + 1) / ((n : ℝ) ^ d * (n : ℝ) ^ j.val)) *
                  (resid x (seqH p a b (d + j.val - i')) (n + (i' + (s - j.val))) /
                    (p : ℝ) ^ (n + (i' + (s - j.val)))) := by field_simp
            _ = resid x (seqH p a b (d + j.val - i')) (n + (i' + (s - j.val))) /
                  ((n : ℝ) ^ (d + j.val - (i' + 1)) * (p : ℝ) ^ (n + (i' + (s - j.val)))) := by
                rw [hpow]; ring
      · -- Below the factorial band: order drops to 0, so entry is O(|y|^n) and limit is 0!
        simp only [hle, ↓reduceIte]
        dsimp only [d] at hle
        have hjle : j.val ≤ s := by omega
        have hdeep : ∀ n, wt (p : ℝ) (resid x (seqH p a b r)) (i' + (s - j.val)) n =
            ((y - p) ^ (i' + (s - j.val) - r) * (B * (y - x) * y ^ r)) * y ^ n := fun n => by
          rw [show i' + (s - j.val) = r + (i' + (s - j.val) - r) by omega, ← wt_add]
          have he : wt (p : ℝ) (resid x (seqH p a b r)) r =
              fun t => (B * (y - x) * y ^ r) * y ^ t := by
            funext t
            have h0 := lower_res p a b x 0 r t
            rw [Nat.zero_add] at h0
            rw [h0]; simp only [resid, hbinet, pow_succ, pow_add]; ring
          rw [he, wt_geo, Nat.add_sub_cancel_left]
        simp_rw [hdeep]
        have habs : Tendsto (fun n : ℕ =>
            (n : ℝ) ^ (i' + 1) * (|y| / (p : ℝ)) ^ n) atTop (𝓝 0) :=
          tendsto_pow_mul_geo_zero (by positivity)
            ((div_lt_one hp₀).mpr (hy₁.trans_le hp₁)) (i' + 1)
        have hgeo : Tendsto (fun n : ℕ =>
            (n : ℝ) ^ (i' + 1) * (y / (p : ℝ)) ^ n) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine habs.congr fun n => ?_
          simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_div, abs_of_pos hp₀,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
        have hinv : Tendsto (fun n : ℕ =>
            (1 : ℝ) / (n : ℝ) ^ (d + j.val)) atTop (𝓝 (if d + j.val = 0 then 1 else 0)) := by
          by_cases h0 : d + j.val = 0
          · simp [h0]
          · simp only [h0, ↓reduceIte]
            exact tendsto_const_nhds.div_atTop
              ((tendsto_pow_atTop h0).comp tendsto_natCast_atTop_atTop)
        let C : ℝ := ((y - p) ^ (i' + (s - j.val) - r) * (B * (y - x) * y ^ r)) *
          (if j.val = 0 then 1 else (p : ℝ) ^ j.val) / (p : ℝ) ^ (i' + s)
        have h0 : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ (i' + 1) * (y / (p : ℝ)) ^ n) *
            ((1 : ℝ) / (n : ℝ) ^ (d + j.val))) atTop (𝓝 0) := by
          simpa using ((hgeo.const_mul C).mul hinv)
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
        simp only [v, w, C, hi, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        rw [show n + (i' + 1) - 1 + s = n + (i' + s) by omega, pow_add, div_pow]
        by_cases hj0 : j.val = 0
        · simp only [hj0, ↓reduceIte, one_mul, Nat.add_zero]
          field_simp; rw [pow_add, pow_add]; ring
        · simp only [hj0, ↓reduceIte, pow_add]; field_simp
  -- Compute det L > 0: L is block lower triangular with L 0 0 > 0 and bottom-right = c₀ • M d s.
  have hdetL : 0 < L.det := by
    rw [det_succ_row_zero, Finset.sum_eq_single (0 : Fin (s + 1))]
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
      have hL00 : 0 < L 0 0 := by
        simp only [L, of_apply, Fin.val_zero, ↓reduceIte]
        positivity
      have hLbr : L.submatrix Fin.succ Fin.succ =
          c₀ • Matrix.of fun i j : Fin s =>
            if i.val ≤ d + j.val then (1 : ℝ) / ((d + j.val - i.val).factorial : ℝ) else 0 := by
        ext i j
        simp only [submatrix_apply, L, of_apply, Fin.val_succ,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hiff : i.val + 1 ≤ d + (j.val + 1) ↔ i.val ≤ d + j.val := by omega
        by_cases h : i.val ≤ d + j.val
        · simp only [hiff.mpr h, ↓reduceIte,
            show d + (j.val + 1) - (i.val + 1) = d + j.val - i.val by omega]
          change c₀ / _ = c₀ * (if i.val ≤ d + j.val then _ else _)
          simp only [h, ↓reduceIte, mul_one_div]
        · simp [h, mt hiff.mp h]
      rw [hLbr, det_smul]
      have hc₀ : 0 < c₀ := by dsimp [c₀]; exact mul_pos (mul_pos hb₀ hp₀) (sub_pos.mpr hx)
      have hMpos := det_factorial_toeplitz_pos d s
      exact mul_pos hL00 (mul_pos (pow_pos hc₀ _) hMpos)
    · intro j _ hj
      have hL0j : L 0 j = 0 := by simp [L, hj]
      simp [hL0j]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hd_ev := (continuous_id.matrix_det.continuousAt.tendsto.comp hlim).eventually_const_lt hdetL
  filter_upwards [hd_ev, eventually_gt_atTop 0] with n hn hnpos
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
  have hU : 0 < (U n).det := by
    apply det_pos_of_scaled' (U n) (v n) (w n)
    · intro i; dsimp [v]; split_ifs <;> positivity
    · intro j; dsimp [w]; split_ifs <;> positivity
    · exact hn
  rw [← det_diffOp (fun k => if k = 0 then x else (p : ℝ)) (fun _ => (p : ℝ))]
  exact hU

end TotallyPositiveInitialMinorsComplete

open TotallyPositiveInitialMinorsComplete in
/-- **Gasca–Peña criterion for total positivity.** Let $A$ be a real $n \times n$ matrix whose
rows and columns are indexed by $0, \dots, n - 1$. Then $A$ is totally positive (has positive
minors) if and only if all its initial minors are positive: for all natural numbers $k$, $i_0$
and $j_0$ with $i_0 + k \le n$, $j_0 + k \le n$ and $i_0 = 0$ or $j_0 = 0$, the $k \times k$
submatrix of $A$ with rows $i_0, \dots, i_0 + k - 1$ and columns $j_0, \dots, j_0 + k - 1$ has
positive determinant.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of Toeplitz
Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer Sequences 29 (2026),
Article 26.2.5, Theorem 3, quoting Gasca and Peña (`jis-2026-26.2.5-thm-3`). -/
public theorem hasPositiveMinors_iff_initial_minors_pos {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.HasPositiveMinors A ↔
      ∀ (k i₀ j₀ : ℕ) (hi : i₀ + k ≤ n) (hj : j₀ + k ≤ n), (i₀ = 0 ∨ j₀ = 0) →
        0 < (A.submatrix (fun r : Fin k => (⟨i₀ + r, by omega⟩ : Fin n))
          (fun c : Fin k => (⟨j₀ + c, by omega⟩ : Fin n))).det := by
  constructor
  · intro hA k i₀ j₀ hi hj _
    exact hA k (fun r : Fin k => ⟨i₀ + r, by omega⟩) (fun c : Fin k => ⟨j₀ + c, by omega⟩)
      (fun a b hab => Fin.mk_lt_mk.mpr (by omega))
      (fun a b hab => Fin.mk_lt_mk.mpr (by omega))
  · exact hasPositiveMinors_of_initial_minors_pos A

open TotallyPositiveInitialMinorsComplete in
/-- **Hankel determinants of generalized hyper-Fibonacci numbers.** Let $p, a, b$ be integers, let
$W^{(r)}_{p,n}$ denote the generalized hyper-Fibonacci numbers and put $\Delta = a^2 + pab - b^2$.
For all natural numbers $r$ and $n$, the $(r+2) \times (r+2)$ Hankel matrix
$H_{r,n} = (W^{(r)}_{p,n+i+j})_{0 \le i, j \le r+1}$ has determinant
$\det H_{r,n} = (-1)^{n+1+\lfloor (r+3)/2 \rfloor} p^{nr+r^2} b^r \Delta$.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Proposition 7, quoting Ait-Amrane et al.
(`jis-2026-26.2.5-prop-7`). -/
public theorem generalizedHyperFibonacci_hankel_det (p a b : ℤ) (r n : ℕ) :
    (Matrix.of fun i j : Fin (r + 2) =>
        generalizedHyperFibonacci p a b r (n + i + j)).det =
      (-1) ^ (n + 1 + (r + 3) / 2) * p ^ (n * r + r ^ 2) * b ^ r * (a ^ 2 + p * a * b - b ^ 2) := by
  induction r generalizing n with
  | zero =>
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.add_zero, generalizedHyperFibonacci,
      mul_zero, zero_pow (by decide : 2 ≠ 0), pow_zero, mul_one]
    have h1 : n + 1 + 1 = n + 2 := rfl
    rw [show (0 + 3) / 2 = 1 by decide, h1,
      show (-1 : ℤ) ^ (n + 2) = (-1 : ℤ) ^ n by rw [pow_add]; norm_num]
    have hc := generalizedPFibonacci_cassini p a b n
    linear_combination hc
  | succ r ih =>
    let H : Matrix (Fin (r + 3)) (Fin (r + 3)) ℤ :=
      Matrix.of fun i j => generalizedHyperFibonacci p a b (r + 1) (n + i.val + j.val)
    let M₁ : Matrix (Fin (r + 3)) (Fin (r + 3)) ℤ :=
      Matrix.of fun i j =>
        if h : 1 ≤ i.val then H i j - p * H ⟨i.val - 1, by omega⟩ j else H i j
    have hdet1 : M₁.det = H.det := det_sub_p_prev_rows_int p H
    have hM₁_pos : ∀ (i : Fin (r + 2)) (j : Fin (r + 3)),
        M₁ i.succ j = generalizedHyperFibonacci p a b r (n + 1 + i.val + j.val) := by
      intro i j
      simp only [M₁, H, Matrix.of_apply, show 1 ≤ i.succ.val by simp, ↓reduceDIte]
      have hidx : n + i.succ.val + j.val = (n + (i.succ.val - 1) + j.val) + 1 := by simp; omega
      rw [hidx, generalizedHyperFibonacci_succ_succ]
      have hidx2 : n + (i.succ.val - 1) + j.val + 1 = n + 1 + i.val + j.val := by simp; omega
      rw [hidx2]; ring
    let M₂ : Matrix (Fin (r + 3)) (Fin (r + 3)) ℤ :=
      M₁.updateCol (Fin.last (r + 2))
        (fun i => M₁ i (Fin.last (r + 2)) + ∑ j : Fin (r + 2), annCoeff p r j.val * M₁ i j.castSucc)
    have hdet2 : M₂.det = M₁.det := det_add_cols_to_last_int (fun j => annCoeff p r j.val) M₁
    have hM₂_last_0 : M₂ 0 (Fin.last (r + 2)) = b * p ^ (n + r + 1) := by
      simp only [M₂, Matrix.updateCol_self]
      have hM₁_0 : ∀ j : Fin (r + 3),
          M₁ 0 j = generalizedHyperFibonacci p a b (r + 1) (n + j.val) :=
        fun j => by simp [M₁, H]
      simp_rw [hM₁_0, Fin.val_castSucc]
      have hsum : generalizedHyperFibonacci p a b (r + 1) (n + (Fin.last (r + 2)).val) +
          ∑ j : Fin (r + 2), annCoeff p r j.val *
            generalizedHyperFibonacci p a b (r + 1) (n + j.val) =
          ∑ j ∈ Finset.range (r + 3), annCoeff p r j *
            generalizedHyperFibonacci p a b (r + 1) (n + j) := by
        rw [Finset.sum_range_succ, annCoeff_top, one_mul, add_comm, ← Fin.sum_univ_eq_sum_range]
        rfl
      rw [hsum, annCoeff_top_row]
    have hM₂_last_succ : ∀ i : Fin (r + 2), M₂ i.succ (Fin.last (r + 2)) = 0 := by
      intro i
      simp only [M₂, Matrix.updateCol_self, hM₁_pos, Fin.val_castSucc]
      have hsum : generalizedHyperFibonacci p a b r (n + 1 + i.val + (Fin.last (r + 2)).val) +
          ∑ j : Fin (r + 2), annCoeff p r j.val *
            generalizedHyperFibonacci p a b r (n + 1 + i.val + j.val) =
          ∑ j ∈ Finset.range (r + 3), annCoeff p r j *
            generalizedHyperFibonacci p a b r (n + 1 + i.val + j) := by
        rw [Finset.sum_range_succ, annCoeff_top, one_mul, add_comm, ← Fin.sum_univ_eq_sum_range]
        rfl
      rw [hsum, annCoeff_annihilates]
    have hM₂_det : M₂.det = (-1 : ℤ) ^ (r + 2) * (b * p ^ (n + r + 1)) *
        (Matrix.of fun i j : Fin (r + 2) =>
          generalizedHyperFibonacci p a b r (n + 1 + i.val + j.val)).det := by
      rw [Matrix.det_succ_column M₂ (Fin.last (r + 2)), Finset.sum_eq_single (0 : Fin (r + 3))]
      · simp only [Fin.val_zero, zero_add, Fin.val_last, hM₂_last_0]
        congr 1
        congr 1
        ext i j
        simp only [Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last, M₂,
          Matrix.updateCol_ne (Fin.castSucc_lt_last j).ne, hM₁_pos, Matrix.of_apply,
          Fin.val_castSucc]
      · intro i _ hi
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        simp [hM₂_last_succ i']
      · intro h; exact absurd (Finset.mem_univ _) h
    change H.det = _
    rw [← hdet1, ← hdet2, hM₂_det, ih (n + 1)]
    have hsign : (-1 : ℤ) ^ (r + 2) * (-1 : ℤ) ^ (n + 1 + 1 + (r + 3) / 2) =
        (-1 : ℤ) ^ (n + 1 + (r + 1 + 3) / 2) := by
      rw [← pow_add]
      have hpow_mod : ∀ m : ℕ, (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m % 2) := fun m => by
        conv_lhs => rw [← Nat.div_add_mod m 2]
        rw [pow_add, pow_mul]; norm_num
      rw [hpow_mod, hpow_mod (n + 1 + (r + 1 + 3) / 2)]
      congr 1; omega
    have hp_exp : n + r + 1 + ((n + 1) * r + r ^ 2) = n * (r + 1) + (r + 1) ^ 2 := by ring
    calc (-1 : ℤ) ^ (r + 2) * (b * p ^ (n + r + 1)) *
          ((-1) ^ (n + 1 + 1 + (r + 3) / 2) * p ^ ((n + 1) * r + r ^ 2) * b ^ r *
            (a ^ 2 + p * a * b - b ^ 2))
        = ((-1 : ℤ) ^ (r + 2) * (-1) ^ (n + 1 + 1 + (r + 3) / 2)) *
            (p ^ (n + r + 1) * p ^ ((n + 1) * r + r ^ 2)) * (b * b ^ r) *
            (a ^ 2 + p * a * b - b ^ 2) := by ring
      _ = (-1) ^ (n + 1 + (r + 1 + 3) / 2) * p ^ (n * (r + 1) + (r + 1) ^ 2) * b ^ (r + 1) *
            (a ^ 2 + p * a * b - b ^ 2) := by
          rw [hsign, ← pow_add, hp_exp, ← pow_succ']

open TotallyPositiveInitialMinorsComplete in
/-- **Eventual positivity of lower-order hyper-Fibonacci Toeplitz determinants.** Let $p, a, b$ be
integers with $p \ge 1$, $a \ge 0$ and $b > 0$, and let $W^{(r)}_{p,n}$ denote the generalized
hyper-Fibonacci numbers. For natural numbers $r$, $m$ and $n$ write $T^{(r)}_{m,n}$ for the
$m \times m$ Toeplitz matrix with entry $W^{(r)}_{p,n+i-j}$ in row $i$ and column $j$
($0 \le i, j < m$). If $r \ge 1$ and $1 \le m \le r + 1$, then there is a natural number $N$ such
that $\det T^{(r)}_{m,n} > 0$ for every $n \ge N$.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Corollary 9 (`jis-2026-26.2.5-cor-9`). -/
public theorem generalizedHyperFibonacci_toeplitz_det_eventually_pos_of_le (p a b : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r m : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hmr : m ≤ r + 1) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < (Matrix.of fun i j : Fin m =>
      generalizedHyperFibonacci p a b r (n + i - j)).det := by
  have _ := hr
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 1 := ⟨m - 1, by omega⟩
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (eventually_det_of_le p a b hp ha hb r s (by omega))
  refine ⟨K + s, fun n hn => ?_⟩
  have hd := hK (n - s) (by omega)
  let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℤ := Matrix.of fun i j =>
    generalizedHyperFibonacci p a b r (n + i - j)
  have hM : M.map (Int.castRingHom ℝ) = Matrix.of fun i j : Fin (s + 1) =>
      seqH p a b r (n - s + i + j.rev) := by
    ext i j
    have e : n + i.val - j.val = n - s + i.val + j.rev.val := by rw [Fin.val_rev]; omega
    change (generalizedHyperFibonacci p a b r (n + i.val - j.val) : ℝ) = _
    rw [e]; rfl
  rw [← hM] at hd
  have e := (Int.castRingHom ℝ).map_det M
  change (M.det : ℝ) = (M.map (Int.castRingHom ℝ)).det at e
  rw [← e] at hd
  change 0 < M.det
  exact_mod_cast hd

open TotallyPositiveInitialMinorsComplete in
/-- **Eventual total positivity of hyper-Fibonacci Toeplitz matrices.** Let $p, a, b$ be integers
with $p \ge 1$, $a \ge 0$ and $b > 0$, put $\Delta = a^2 + pab - b^2$, let $W^{(r)}_{p,n}$
denote the generalized hyper-Fibonacci numbers, and let $r \ge 1$ be a natural number. For a
natural number $s$ write $T_s$ for the real $(r+2) \times (r+2)$ Toeplitz matrix with entry
$W^{(r)}_{p,s+i-j}$ in row $i$ and column $j$ ($0 \le i, j \le r+1$). If $\Delta > 0$, there is a
natural number $N$ such that $T_{2n}$ has positive minors (is totally positive) for every
$n \ge N$; if $\Delta < 0$, there is a natural number $N$ such that $T_{2n+1}$ has positive
minors for every $n \ge N$.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Theorem 12 (`jis-2026-26.2.5-thm-12`). -/
public theorem generalizedHyperFibonacci_toeplitz_hasPositiveMinors (p a b : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r : ℕ) (hr : 1 ≤ r) :
    (0 < a ^ 2 + p * a * b - b ^ 2 → ∃ N : ℕ, ∀ n ≥ N,
      Matrix.HasPositiveMinors (Matrix.of fun i j : Fin (r + 2) =>
        (generalizedHyperFibonacci p a b r (2 * n + i - j) : ℝ))) ∧
    (a ^ 2 + p * a * b - b ^ 2 < 0 → ∃ N : ℕ, ∀ n ≥ N,
      Matrix.HasPositiveMinors (Matrix.of fun i j : Fin (r + 2) =>
        (generalizedHyperFibonacci p a b r (2 * n + 1 + i - j) : ℝ))) := by
  -- Uniform threshold N₀ for all lower-order Toeplitz determinants of order 1 ≤ k ≤ r + 1.
  have hlower : ∃ N₀ : ℕ, ∀ k, 1 ≤ k → k ≤ r + 1 → ∀ m ≥ N₀,
      0 < (Matrix.of fun i j : Fin k =>
        (generalizedHyperFibonacci p a b r (m + i - j) : ℝ)).det := by
    have hchoose : ∀ k : Fin (r + 1), ∃ Nk : ℕ, ∀ m ≥ Nk,
        0 < (Matrix.of fun i j : Fin (k.val + 1) =>
          generalizedHyperFibonacci p a b r (m + i - j)).det := fun k =>
      generalizedHyperFibonacci_toeplitz_det_eventually_pos_of_le p a b hp ha hb r (k.val + 1) hr
        (Nat.succ_pos _) (by omega)
    choose Nf hNf using hchoose
    refine ⟨Finset.univ.sup Nf, fun k hk1 hkr m hm => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    let kf : Fin (r + 1) := ⟨k', by omega⟩
    have hdet := hNf kf m (le_trans (Finset.le_sup (Finset.mem_univ kf)) hm)
    let M : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := Matrix.of fun i j =>
      generalizedHyperFibonacci p a b r (m + i - j)
    have hmap : M.map (Int.castRingHom ℝ) = Matrix.of fun i j : Fin (k' + 1) =>
        (generalizedHyperFibonacci p a b r (m + i - j) : ℝ) := by ext i j; rfl
    have hdet_map := (Int.castRingHom ℝ).map_det M
    change (M.det : ℝ) = (M.map (Int.castRingHom ℝ)).det at hdet_map
    rw [← hmap, ← hdet_map]
    exact_mod_cast hdet
  obtain ⟨N₀, hN₀⟩ := hlower
  -- Exact formula for the full (r + 2) × (r + 2) Toeplitz determinant for s ≥ r + 1.
  have hfull : ∀ s ≥ r + 1,
      (Matrix.of fun i j : Fin (r + 2) =>
        (generalizedHyperFibonacci p a b r (s + i - j) : ℝ)).det =
      ((-1 : ℤ) ^ s * p ^ ((s - (r + 1)) * r + r ^ 2) * b ^ r *
        (a ^ 2 + p * a * b - b ^ 2) : ℤ) := by
    intro s hs
    let T : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ := Matrix.of fun i j =>
      generalizedHyperFibonacci p a b r (s + i - j)
    let H : Matrix (Fin (r + 2)) (Fin (r + 2)) ℤ := Matrix.of fun i j =>
      generalizedHyperFibonacci p a b r (s - (r + 1) + i + j)
    have hTH : T = H.submatrix id Fin.revPerm := by
      ext i j
      simp only [T, H, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Matrix.of_apply]
      congr 1; rw [Fin.val_rev]; omega
    have hTdet : T.det = (-1 : ℤ) ^ s * p ^ ((s - (r + 1)) * r + r ^ 2) * b ^ r *
        (a ^ 2 + p * a * b - b ^ 2) := by
      rw [hTH, Matrix.det_permute', sign_revPerm, generalizedHyperFibonacci_hankel_det]
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
      have hsign : (-1 : ℤ) ^ ((r + 2) / 2) * (-1 : ℤ) ^ (s - (r + 1) + 1 + (r + 3) / 2) =
          (-1 : ℤ) ^ s := by
        rw [← pow_add]
        have hpow_mod : ∀ m : ℕ, (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m % 2) := fun m => by
          conv_lhs => rw [← Nat.div_add_mod m 2]
          rw [pow_add, pow_mul]; norm_num
        rw [hpow_mod, hpow_mod s]
        congr 1; omega
      calc (-1 : ℤ) ^ ((r + 2) / 2) *
            ((-1) ^ (s - (r + 1) + 1 + (r + 3) / 2) *
              p ^ ((s - (r + 1)) * r + r ^ 2) * b ^ r * (a ^ 2 + p * a * b - b ^ 2))
          = ((-1 : ℤ) ^ ((r + 2) / 2) * (-1) ^ (s - (r + 1) + 1 + (r + 3) / 2)) *
              p ^ ((s - (r + 1)) * r + r ^ 2) * b ^ r * (a ^ 2 + p * a * b - b ^ 2) := by ring
        _ = (-1 : ℤ) ^ s * p ^ ((s - (r + 1)) * r + r ^ 2) * b ^ r *
              (a ^ 2 + p * a * b - b ^ 2) := by rw [hsign]
    have hmap : T.map (Int.castRingHom ℝ) = Matrix.of fun i j : Fin (r + 2) =>
        (generalizedHyperFibonacci p a b r (s + i - j) : ℝ) := by ext i j; rfl
    have hdet_map := (Int.castRingHom ℝ).map_det T
    change (T.det : ℝ) = (T.map (Int.castRingHom ℝ)).det at hdet_map
    rw [← hmap, ← hdet_map, hTdet]
  -- Helper: given s ≥ N₀ + (r + 2) and positive full determinant, T_s has positive minors!
  have htp_of_s : ∀ s : ℕ, N₀ + (r + 2) ≤ s →
      0 < (Matrix.of fun i j : Fin (r + 2) =>
        (generalizedHyperFibonacci p a b r (s + i - j) : ℝ)).det →
      Matrix.HasPositiveMinors (Matrix.of fun i j : Fin (r + 2) =>
        (generalizedHyperFibonacci p a b r (s + i - j) : ℝ)) := by
    intro s hs hdet_full
    rw [hasPositiveMinors_iff_initial_minors_pos]
    intro k i₀ j₀ hi hj _
    by_cases hk0 : k = 0
    · subst hk0; simp
    · by_cases hkf : k = r + 2
      · subst hkf
        have hi0 : i₀ = 0 := by omega
        have hj0 : j₀ = 0 := by omega
        subst hi0; subst hj0
        simpa [Matrix.submatrix] using hdet_full
      · have hsub : ((Matrix.of fun i j : Fin (r + 2) =>
            (generalizedHyperFibonacci p a b r (s + i - j) : ℝ)).submatrix
              (fun u : Fin k => (⟨i₀ + u, by omega⟩ : Fin (r + 2)))
              (fun v : Fin k => (⟨j₀ + v, by omega⟩ : Fin (r + 2)))) =
            Matrix.of fun u v : Fin k =>
              (generalizedHyperFibonacci p a b r ((s + i₀ - j₀) + u - v) : ℝ) := by
          ext u v
          simp only [Matrix.submatrix_apply, Matrix.of_apply]
          congr 2; omega
        rw [hsub]
        exact hN₀ k (by omega) (by omega) (s + i₀ - j₀) (by omega)
  constructor
  · intro hΔ
    refine ⟨N₀ + (r + 2), fun n hn => htp_of_s (2 * n) (by omega) ?_⟩
    rw [hfull (2 * n) (by omega)]
    have hpos : (0 : ℤ) < (-1 : ℤ) ^ (2 * n) * p ^ ((2 * n - (r + 1)) * r + r ^ 2) * b ^ r *
        (a ^ 2 + p * a * b - b ^ 2) := by
      rw [pow_mul]; norm_num
      have hp0 : 0 < p := by omega
      positivity
    exact_mod_cast hpos
  · intro hΔ
    refine ⟨N₀ + (r + 2), fun n hn => htp_of_s (2 * n + 1) (by omega) ?_⟩
    rw [hfull (2 * n + 1) (by omega)]
    have hpos : (0 : ℤ) < (-1 : ℤ) ^ (2 * n + 1) * p ^ ((2 * n + 1 - (r + 1)) * r + r ^ 2) *
        b ^ r * (a ^ 2 + p * a * b - b ^ 2) := by
      rw [pow_succ, pow_mul]; norm_num
      have hp0 : 0 < p := by omega
      have hneg : 0 < -(a ^ 2 + p * a * b - b ^ 2) := by linarith
      have h1 : 0 < p ^ ((2 * n - r) * r + r ^ 2) * b ^ r := by positivity
      nlinarith
    exact_mod_cast hpos

open TotallyPositiveInitialMinorsComplete in
/-- **Eventually positive bounded-order minors of hyper-Fibonacci Toeplitz matrices.** Let
$p, a, b$ be integers with $p \ge 1$, $a \ge 0$ and $b > 0$, let $W^{(r)}_{p,n}$ denote the
generalized hyper-Fibonacci numbers, and let $r \ge 1$ be a natural number. For a natural number
$n$ let $T_n$ be the real $(r+2) \times (r+2)$ Toeplitz matrix with entry $W^{(r)}_{p,n+i-j}$ in
row $i$ and column $j$ ($0 \le i, j \le r+1$). Then there is a natural number $N$ such that for
every $n \ge N$, every natural number $k \le r + 1$ and all strictly increasing maps
$\rho, \gamma : \{0, \dots, k-1\} \to \{0, \dots, r+1\}$, the $k \times k$ submatrix
$((T_n)_{\rho(u), \gamma(v)})_{0 \le u, v < k}$ has positive determinant; that is, every minor
of $T_n$ of order at most $r + 1$ is positive.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Corollary 13 (`jis-2026-26.2.5-cor-13`). -/
public theorem generalizedHyperFibonacci_toeplitz_positiveMinors_le (p a b : ℤ)
    (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 < b) (r : ℕ) (hr : 1 ≤ r) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ r + 1, ∀ (rows cols : Fin k → Fin (r + 2)),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin (r + 2) =>
          (generalizedHyperFibonacci p a b r (n + i - j) : ℝ)).submatrix rows cols).det := by
  have hchoose : ∀ k : Fin (r + 1), ∃ Nk : ℕ, ∀ m ≥ Nk,
      0 < (Matrix.of fun i j : Fin (k.val + 1) =>
        generalizedHyperFibonacci p a b r (m + i - j)).det := fun k =>
    generalizedHyperFibonacci_toeplitz_det_eventually_pos_of_le p a b hp ha hb r (k.val + 1) hr
      (Nat.succ_pos _) (by omega)
  choose Nf hNf using hchoose
  refine ⟨Finset.univ.sup Nf + (r + 2), fun n hn => ?_⟩
  apply tp_le_of_contiguous_minors_pos (K := r + 1)
  intro k hk i₀ j₀ hi hj
  cases k with
  | zero => simp [contigSubmatrix]
  | succ k =>
    let kf : Fin (r + 1) := ⟨k, by omega⟩
    have hdet := hNf kf (n + i₀ - j₀) (by
      have hle := Finset.le_sup (f := Nf) (Finset.mem_univ kf)
      omega)
    let M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ := Matrix.of fun i j =>
      generalizedHyperFibonacci p a b r (n + i₀ - j₀ + i - j)
    have hsub : contigSubmatrix (Matrix.of fun i j : Fin (r + 2) =>
        (generalizedHyperFibonacci p a b r (n + i - j) : ℝ)) (k + 1) i₀ j₀ hi hj =
        M.map (Int.castRingHom ℝ) := by
      ext a c
      simp only [contigSubmatrix, Matrix.submatrix_apply, Matrix.of_apply, Matrix.map_apply,
        Int.coe_castRingHom, M]
      congr 2; omega
    have hdet_map := (Int.castRingHom ℝ).map_det M
    change (M.det : ℝ) = (M.map (Int.castRingHom ℝ)).det at hdet_map
    rw [hsub, ← hdet_map]
    exact_mod_cast hdet

/-- **Total positivity of hyper $p$-Fibonacci Toeplitz matrices.** Let $p \ge 1$ be an integer
and $r \ge 1$ a natural number, and let $F_{p,n}^{(r)}$ be the hyper $p$-Fibonacci numbers, the
generalized hyper-Fibonacci numbers $W_{p,n}^{(r)}$ with initial values $a = 0$ and $b = 1$.
Consider real $(r + 2) \times (r + 2)$ matrices with rows and columns indexed by
$0, \dots, r + 1$. For all sufficiently large $n$, the Toeplitz matrix with entry
$F_{p,2n+1+i-j}^{(r)}$ in row $i$ and column $j$ is totally positive. Moreover, for all
sufficiently large $n$, the Toeplitz matrix with entry $F_{p,n+i-j}^{(r)}$ in row $i$ and
column $j$ is $\mathrm{TP}_{r+1}$: each of its minors of order at most $r + 1$ is positive.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Corollary 14 (`jis-2026-26.2.5-cor-14`). -/
public theorem hyperPFibonacci_toeplitz_hasPositiveMinors (p : ℤ) (hp : 1 ≤ p) (r : ℕ)
    (hr : 1 ≤ r) :
    (∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (Matrix.of fun i j : Fin (r + 2) =>
      (generalizedHyperFibonacci p 0 1 r (2 * n + 1 + i - j) : ℝ))) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ r + 1, ∀ (rows cols : Fin k → Fin (r + 2)),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin (r + 2) =>
          (generalizedHyperFibonacci p 0 1 r (n + i - j) : ℝ)).submatrix rows cols).det) :=
  ⟨(generalizedHyperFibonacci_toeplitz_hasPositiveMinors p 0 1 hp le_rfl one_pos r hr).2
      (by norm_num),
    generalizedHyperFibonacci_toeplitz_positiveMinors_le p 0 1 hp le_rfl one_pos r hr⟩

/-- **Total positivity of hyper $p$-Lucas Toeplitz matrices.** Let $p \ge 1$ be an integer and
$r \ge 1$ a natural number, and let $L_{p,n}^{(r)}$ be the hyper $p$-Lucas numbers, the
generalized hyper-Fibonacci numbers $W_{p,n}^{(r)}$ with initial values $a = 2$ and $b = p$.
Consider real $(r + 2) \times (r + 2)$ matrices with rows and columns indexed by
$0, \dots, r + 1$. For all sufficiently large $n$, the Toeplitz matrix with entry
$L_{p,2n+i-j}^{(r)}$ in row $i$ and column $j$ is totally positive. Moreover, for all
sufficiently large $n$, the Toeplitz matrix with entry $L_{p,n+i-j}^{(r)}$ in row $i$ and
column $j$ is $\mathrm{TP}_{r+1}$: each of its minors of order at most $r + 1$ is positive.

Source: Abdelhak Taane, Ihab-Eddine Djellas and Mohammed Mekkaoui, *Total Positivity of
Toeplitz Matrices Involving Generalized Hyper-Fibonacci Numbers*, Journal of Integer
Sequences 29 (2026), Article 26.2.5, Corollary 15 (`jis-2026-26.2.5-cor-15`). -/
public theorem hyperPLucas_toeplitz_hasPositiveMinors (p : ℤ) (hp : 1 ≤ p) (r : ℕ)
    (hr : 1 ≤ r) :
    (∃ N : ℕ, ∀ n ≥ N, Matrix.HasPositiveMinors (Matrix.of fun i j : Fin (r + 2) =>
      (generalizedHyperFibonacci p 2 p r (2 * n + i - j) : ℝ))) ∧
    (∃ N : ℕ, ∀ n ≥ N, ∀ k ≤ r + 1, ∀ (rows cols : Fin k → Fin (r + 2)),
      StrictMono rows → StrictMono cols →
        0 < ((Matrix.of fun i j : Fin (r + 2) =>
          (generalizedHyperFibonacci p 2 p r (n + i - j) : ℝ)).submatrix rows cols).det) :=
  ⟨(generalizedHyperFibonacci_toeplitz_hasPositiveMinors p 2 p hp (by omega) (by omega) r hr).1
      (by nlinarith),
    generalizedHyperFibonacci_toeplitz_positiveMinors_le p 2 p hp (by omega) (by omega) r hr⟩

end MetaMathlibExt
