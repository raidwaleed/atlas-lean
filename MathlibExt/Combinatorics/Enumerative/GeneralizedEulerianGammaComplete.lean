/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CyclicExcedanceEGF
public import MathlibExt.Combinatorics.Enumerative.GeneralizedEulerianUnimodal
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.Ring

/-!
# Generalized Eulerian polynomials with a nonnegative gamma vector

Statements from Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5.

The paper treats `q, t, x, y` as indeterminates over `ℚ`; here they are rational numbers
(a polynomial identity over `ℚ` is equivalent to the identity at all rational points), and
the generating function `((x - y) / (x e^(yz) - y e^(xz)))^q e^((x+y)qtz)` is formed for
`x ≠ y`, where its denominator has nonzero constant term. Permutations of `Fin n` are
zero-indexed; excedances `w(i) > i` are `MetaMathlibExt.excedanceCount`, and the
`n`-cycles (all points in one cycle, so the identity of `Fin 1` counts) are those counted by
`MetaMathlibExt.circularEulerian`. The cycle count `cyc(w)` (fixed points included) is
`MetaMathlibExt.cycleQuotientCount` and `fix(w)` is `Fintype.card (Function.fixedPoints w)`.
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

namespace generalizedEulerianP_gamma_eq

/-! ### Cycle-type classification of elements in `Equiv.Perm (Fin n)` -/

private def isDR {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  w⁻¹ i < i ∧ i < w i

private def isDF {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  w i < i ∧ i < w⁻¹ i

private def isCVal {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  i < w i ∧ i < w⁻¹ i

private def isCPeak {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : Prop :=
  w i < i ∧ w⁻¹ i < i

private instance {n : ℕ} (w : Equiv.Perm (Fin n)) : DecidablePred (isDR w) :=
  fun i => inferInstanceAs (Decidable (w⁻¹ i < i ∧ i < w i))

private instance {n : ℕ} (w : Equiv.Perm (Fin n)) : DecidablePred (isDF w) :=
  fun i => inferInstanceAs (Decidable (w i < i ∧ i < w⁻¹ i))

private instance {n : ℕ} (w : Equiv.Perm (Fin n)) : DecidablePred (isCVal w) :=
  fun i => inferInstanceAs (Decidable (i < w i ∧ i < w⁻¹ i))

private instance {n : ℕ} (w : Equiv.Perm (Fin n)) : DecidablePred (isCPeak w) :=
  fun i => inferInstanceAs (Decidable (w i < i ∧ w⁻¹ i < i))

private def cvalCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (isCVal w)).card

private def cpeakCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (isCPeak w)).card

private def dfCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (isDF w)).card

private def dfLt {n : ℕ} (m : ℕ) (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val < m ∧ isDF w i)).card

private def drGe {n : ℕ} (m : ℕ) (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => m ≤ i.val ∧ isDR w i)).card

private def dfGe {n : ℕ} (m : ℕ) (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => m ≤ i.val ∧ isDF w i)).card

private lemma perm_apply_inv {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) :
    w (w⁻¹ x) = x :=
  Equiv.apply_symm_apply w x

private lemma perm_inv_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) :
    w⁻¹ (w x) = x :=
  Equiv.symm_apply_apply w x

private lemma fix_iff_inv {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    w⁻¹ i = i ↔ w i = i := by
  constructor
  · intro h; simpa [h] using perm_apply_inv w i
  · intro h; simpa [h] using perm_inv_apply w i

private lemma excedanceCount_eq_cval_add_dr {n : ℕ} (w : Equiv.Perm (Fin n)) :
    excedanceCount n w = cvalCount w + doubleExcedanceCount w := by
  rw [excedanceCount, cvalCount, doubleExcedanceCount, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, isCVal]
    constructor
    · intro hi
      have hne : w⁻¹ i ≠ i := fun h => by
        have := (fix_iff_inv w i).mp h
        exact absurd this (ne_of_gt hi)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hlt, hi⟩
      · exact Or.inl ⟨hi, hgt⟩
    · rintro (⟨hi, _⟩ | ⟨_, hi⟩) <;> exact hi
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact absurd h1.2 (not_lt.mpr (le_of_lt h2.1))

private lemma excedanceCount_inv_eq_cval_add_df {n : ℕ} (w : Equiv.Perm (Fin n)) :
    excedanceCount n w⁻¹ = cvalCount w + dfCount w := by
  rw [excedanceCount, cvalCount, dfCount, ← Finset.card_union_of_disjoint]
  · congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, isCVal, isDF]
    constructor
    · intro hi
      have hne : w i ≠ i := fun h => by
        have := (fix_iff_inv w i).mpr h
        exact absurd this (ne_of_gt hi)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inr ⟨hlt, hi⟩
      · exact Or.inl ⟨hgt, hi⟩
    · rintro (⟨_, hi⟩ | ⟨_, hi⟩) <;> exact hi
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact absurd h1.1 (not_lt.mpr (le_of_lt h2.1))

private lemma cvalCount_eq_cpeakCount {n : ℕ} (w : Equiv.Perm (Fin n)) :
    cvalCount w = cpeakCount w := by
  have h1 : excedanceCount n w = (Finset.univ.filter fun j : Fin n => w⁻¹ j < j).card := by
    rw [excedanceCount]
    refine Finset.card_bij (fun i _ => w i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa using hi
    · intro a _ b _ hab
      exact w.injective hab
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨w⁻¹ j, ?_, perm_apply_inv w j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, perm_apply_inv]
      exact hj
  have h2 : (Finset.univ.filter fun j : Fin n => w⁻¹ j < j).card =
      cpeakCount w + doubleExcedanceCount w := by
    rw [cpeakCount, doubleExcedanceCount, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, isCPeak]
      constructor
      · intro hi
        have hne : w i ≠ i := fun h => by
          have := (fix_iff_inv w i).mpr h
          exact absurd this (ne_of_lt hi)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hlt, hi⟩
        · exact Or.inr ⟨hi, hgt⟩
      · rintro (⟨_, hi⟩ | ⟨hi, _⟩) <;> exact hi
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact absurd h1.1 (not_lt.mpr (le_of_lt h2.2))
  have h3 := excedanceCount_eq_cval_add_dr w
  omega

private lemma card_partition {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Fintype.card (Function.fixedPoints w) + 2 * cvalCount w +
      doubleExcedanceCount w + dfCount w = n := by
  have hfix : Fintype.card (Function.fixedPoints w) =
      (Finset.univ.filter fun i : Fin n => w i = i).card := by
    rw [Fintype.card_subtype]
    rfl
  have hex : (Finset.univ.filter fun i : Fin n => w i = i).card +
      (Finset.univ.filter fun i : Fin n => i < w i).card +
      (Finset.univ.filter fun i : Fin n => w i < i).card = n := by
    have h12 : Disjoint (Finset.univ.filter fun i : Fin n => w i = i)
        (Finset.univ.filter fun i : Fin n => i < w i) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; exact ne_of_lt h2 h1.symm
    have h123 : Disjoint ((Finset.univ.filter fun i : Fin n => w i = i) ∪
        (Finset.univ.filter fun i : Fin n => i < w i))
        (Finset.univ.filter fun i : Fin n => w i < i) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      rcases hi1 with h1 | h2
      · exact ne_of_lt hi2 h1
      · exact not_lt.mpr (le_of_lt h2) hi2
    rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h123]
    have huniv : (Finset.univ.filter fun i : Fin n => w i = i) ∪
        (Finset.univ.filter fun i : Fin n => i < w i) ∪
        (Finset.univ.filter fun i : Fin n => w i < i) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy (w i) i with hlt | heq | hgt
      · exact Or.inr hlt
      · exact Or.inl (Or.inl heq)
      · exact Or.inl (Or.inr hgt)
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  have hlt_eq : (Finset.univ.filter fun i : Fin n => w i < i).card =
      cpeakCount w + dfCount w := by
    rw [cpeakCount, dfCount, ← Finset.card_union_of_disjoint]
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, isCPeak, isDF]
      constructor
      · intro hi
        have hne : w⁻¹ i ≠ i := fun h => by
          have := (fix_iff_inv w i).mp h
          exact ne_of_lt hi this
        rcases lt_or_gt_of_ne hne with h1 | h2
        · exact Or.inl ⟨hi, h1⟩
        · exact Or.inr ⟨hi, h2⟩
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    · rw [Finset.disjoint_filter]
      intro i _ h1 h2
      exact absurd h1.2 (not_lt.mpr (le_of_lt h2.2))
  have hgt_eq : (Finset.univ.filter fun i : Fin n => i < w i).card =
      cvalCount w + doubleExcedanceCount w := excedanceCount_eq_cval_add_dr w
  have hcp := cvalCount_eq_cpeakCount w
  omega

/-! ### Cycle valley-hopping involution `hop x` (3-cycle rewiring) -/

private lemma exists_pow_lt {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n)
    (h : w⁻¹ x < x ∧ x < w x) : ∃ k : ℕ, 1 ≤ k ∧ (w ^ k) x < x := by
  have hpos : 0 < orderOf w := orderOf_pos w
  have hne1 : orderOf w ≠ 1 := by
    intro h1
    have hw1 : w = 1 := orderOf_eq_one_iff.mp h1
    rw [hw1] at h
    exact lt_irrefl x h.2
  refine ⟨orderOf w - 1, by omega, ?_⟩
  have hpow : w ^ (orderOf w - 1) = w⁻¹ := by
    have : w ^ (orderOf w - 1) * w = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
    exact eq_inv_of_mul_eq_one_left this
  rw [hpow]
  exact h.1

private noncomputable def firstLtK {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n)
    (h : w⁻¹ x < x ∧ x < w x) : ℕ :=
  Nat.find (exists_pow_lt w x h)

private lemma firstLtK_spec {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n)
    (h : w⁻¹ x < x ∧ x < w x) :
    let k := firstLtK w x h
    2 ≤ k ∧ (w ^ k) x < x ∧ ∀ j, 1 ≤ j → j < k → x < (w ^ j) x := by
  classical
  set k := firstLtK w x h
  have hspec := Nat.find_spec (exists_pow_lt w x h)
  have hmin : ∀ j, j < k → ¬ (1 ≤ j ∧ (w ^ j) x < x) := fun j hj => Nat.find_min _ hj
  have hk2 : 2 ≤ k := by
    have hk1_le : 1 ≤ k := hspec.1
    by_contra hlt
    have hk1 : k = 1 := by omega
    have h1 : (w ^ 1) x < x := hk1 ▸ hspec.2
    rw [pow_one] at h1
    exact not_lt.mpr (le_of_lt h.2) h1
  refine ⟨hk2, hspec.2, fun j hj1 hjk => ?_⟩
  have hge : x ≤ (w ^ j) x := not_lt.mp (fun hlt => hmin j hjk ⟨hj1, hlt⟩)
  have hne : (w ^ j) x ≠ x := by
    intro heq
    have hprev : (w ^ (j - 1)) x = w⁻¹ x := by
      have : w ((w ^ (j - 1)) x) = x := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hj1, heq]
      exact (w.symm_apply_eq.mpr this.symm).symm
    by_cases hj2 : j = 1
    · subst hj2; rw [pow_one] at heq; exact ne_of_gt h.2 heq
    · exact hmin (j - 1) (by omega) ⟨by omega, hprev ▸ h.1⟩
  exact lt_of_le_of_ne hge hne.symm

private noncomputable def hopFwd {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n)
    (h : isDR w x) : Equiv.Perm (Fin n) :=
  let k := firstLtK w x h
  Equiv.swap x ((w ^ k) x) * Equiv.swap x (w x) * w

private noncomputable def hopBwd {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n)
    (h : isDF w x) : Equiv.Perm (Fin n) :=
  have hinv : w⁻¹⁻¹ x < x ∧ x < w⁻¹ x := ⟨by simpa using h.1, h.2⟩
  let k := firstLtK w⁻¹ x hinv
  Equiv.swap x ((w⁻¹ ^ (k - 1)) x) * Equiv.swap x (w x) * w

private noncomputable def hop {n : ℕ} (x : Fin n) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if h1 : isDR w x then hopFwd w x h1
  else if h2 : isDF w x then hopBwd w x h2
  else w

private lemma hopFwd_apply_eq {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) (h : isDR w x) :
    let k := firstLtK w x h
    let a := w⁻¹ x
    let b := w x
    let c := (w ^ (k - 1)) x
    let r := (w ^ k) x
    let w' := hopFwd w x h
    w' a = b ∧ w' x = r ∧ w' c = x ∧
      (∀ z, z ≠ a → z ≠ x → z ≠ c → w' z = w z) ∧
      w'⁻¹ b = a ∧ w'⁻¹ r = x ∧ w'⁻¹ x = c ∧
      (∀ z, z ≠ b → z ≠ r → z ≠ x → w'⁻¹ z = w⁻¹ z) := by
  obtain ⟨hk2, hr_lt, hmid⟩ := firstLtK_spec w x h
  set k := firstLtK w x h
  set a := w⁻¹ x
  set b := w x
  set c := (w ^ (k - 1)) x
  set r := (w ^ k) x
  set w' := hopFwd w x h
  have hxb : x ≠ b := ne_of_lt h.2
  have hxr : x ≠ r := ne_of_gt hr_lt
  have hbr : b ≠ r := ne_of_gt (lt_trans hr_lt h.2)
  have hwc : w c = r := by
    change w ((w ^ (k - 1)) x) = (w ^ k) x
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hwa : w a = x := w.apply_symm_apply x
  have h1 : w' a = b := by
    change (Equiv.swap x r * Equiv.swap x b * w) a = b
    simp [hwa, Equiv.swap_apply_of_ne_of_ne hxb.symm hbr]
  have h2 : w' x = r := by
    change (Equiv.swap x r * Equiv.swap x b * w) x = r
    simp [b]
  have h3 : w' c = x := by
    change (Equiv.swap x r * Equiv.swap x b * w) c = x
    simp [hwc, Equiv.swap_apply_of_ne_of_ne hxr.symm hbr.symm]
  have h4 : ∀ z, z ≠ a → z ≠ x → z ≠ c → w' z = w z := by
    intro z hza hzx hzc
    change (Equiv.swap x r * Equiv.swap x b * w) z = w z
    have hwz_x : w z ≠ x := fun heq => hza (w.injective (heq.trans hwa.symm))
    have hwz_b : w z ≠ b := fun heq => hzx (w.injective heq)
    have hwz_r : w z ≠ r := fun heq => hzc (w.injective (heq.trans hwc.symm))
    simp [Equiv.swap_apply_of_ne_of_ne hwz_x hwz_b, Equiv.swap_apply_of_ne_of_ne hwz_x hwz_r]
  have hi1 : w'⁻¹ b = a := w'.symm_apply_eq.mpr h1.symm
  have hi2 : w'⁻¹ r = x := w'.symm_apply_eq.mpr h2.symm
  have hi3 : w'⁻¹ x = c := w'.symm_apply_eq.mpr h3.symm
  have hi4 : ∀ z, z ≠ b → z ≠ r → z ≠ x → w'⁻¹ z = w⁻¹ z := by
    intro z hzb hzr hzx
    apply w'.symm_apply_eq.mpr
    have hne_a : w⁻¹ z ≠ a := fun heq => hzx (w⁻¹.injective heq)
    have hne_x : w⁻¹ z ≠ x := fun heq => hzb (w⁻¹.injective (heq.trans (w.symm_apply_apply x).symm))
    have hne_c : w⁻¹ z ≠ c := fun heq => hzr (by
      have := congrArg w heq; simpa [hwc] using this)
    rw [h4 (w⁻¹ z) hne_a hne_x hne_c, perm_apply_inv]
  exact ⟨h1, h2, h3, h4, hi1, hi2, hi3, hi4⟩

private lemma hopBwd_apply_eq {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) (h : isDF w x) :
    have hinv : w⁻¹⁻¹ x < x ∧ x < w⁻¹ x := ⟨by simpa using h.1, h.2⟩
    let k := firstLtK w⁻¹ x hinv
    let a := (w⁻¹ ^ k) x
    let b := (w⁻¹ ^ (k - 1)) x
    let c := w⁻¹ x
    let r := w x
    let w' := hopBwd w x h
    w' a = x ∧ w' x = b ∧ w' c = r ∧
      (∀ z, z ≠ a → z ≠ x → z ≠ c → w' z = w z) ∧
      w'⁻¹ x = a ∧ w'⁻¹ b = x ∧ w'⁻¹ r = c ∧
      (∀ z, z ≠ x → z ≠ b → z ≠ r → w'⁻¹ z = w⁻¹ z) := by
  have hinv : w⁻¹⁻¹ x < x ∧ x < w⁻¹ x := ⟨by simpa using h.1, h.2⟩
  obtain ⟨hk2, ha_lt, hmid⟩ := firstLtK_spec w⁻¹ x hinv
  set k := firstLtK w⁻¹ x hinv
  set a := (w⁻¹ ^ k) x
  set b := (w⁻¹ ^ (k - 1)) x
  set c := w⁻¹ x
  set r := w x
  set w' := hopBwd w x h
  have hb_gt : x < b := hmid (k - 1) (by omega) (by omega)
  have hxb : x ≠ b := ne_of_lt hb_gt
  have hxr : x ≠ r := ne_of_gt h.1
  have hbr : b ≠ r := ne_of_gt (lt_trans h.1 hb_gt)
  have hwa : w a = b := by
    have : w⁻¹ b = a := by
      change w⁻¹ ((w⁻¹ ^ (k - 1)) x) = (w⁻¹ ^ k) x
      rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
    exact (w.symm_apply_eq.mp this).symm
  have hwc : w c = x := w.apply_symm_apply x
  have h1 : w' a = x := by
    change (Equiv.swap x b * Equiv.swap x r * w) a = x
    simp [hwa, Equiv.swap_apply_of_ne_of_ne hxb.symm hbr]
  have h2 : w' x = b := by
    change (Equiv.swap x b * Equiv.swap x r * w) x = b
    simp [r]
  have h3 : w' c = r := by
    change (Equiv.swap x b * Equiv.swap x r * w) c = r
    simp [hwc, Equiv.swap_apply_of_ne_of_ne hxr.symm hbr.symm]
  have h4 : ∀ z, z ≠ a → z ≠ x → z ≠ c → w' z = w z := by
    intro z hza hzx hzc
    change (Equiv.swap x b * Equiv.swap x r * w) z = w z
    have hwz_b : w z ≠ b := fun heq => hza (w.injective (heq.trans hwa.symm))
    have hwz_r : w z ≠ r := fun heq => hzx (w.injective heq)
    have hwz_x : w z ≠ x := fun heq => hzc (w.injective (heq.trans hwc.symm))
    simp [Equiv.swap_apply_of_ne_of_ne hwz_x hwz_r, Equiv.swap_apply_of_ne_of_ne hwz_x hwz_b]
  have hi1 : w'⁻¹ x = a := w'.symm_apply_eq.mpr h1.symm
  have hi2 : w'⁻¹ b = x := w'.symm_apply_eq.mpr h2.symm
  have hi3 : w'⁻¹ r = c := w'.symm_apply_eq.mpr h3.symm
  have hi4 : ∀ z, z ≠ x → z ≠ b → z ≠ r → w'⁻¹ z = w⁻¹ z := by
    intro z hzx hzb hzr
    apply w'.symm_apply_eq.mpr
    have hne_a : w⁻¹ z ≠ a := fun heq => hzb (by
      have := congrArg w heq; simpa [hwa] using this)
    have hne_x : w⁻¹ z ≠ x := fun heq => hzr (w⁻¹.injective (heq.trans (w.symm_apply_apply x).symm))
    have hne_c : w⁻¹ z ≠ c := fun heq => hzx (w⁻¹.injective heq)
    rw [h4 (w⁻¹ z) hne_a hne_x hne_c, perm_apply_inv]
  exact ⟨h1, h2, h3, h4, hi1, hi2, hi3, hi4⟩

private lemma hopFwd_isDF {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) (h : isDR w x) :
    isDF (hopFwd w x h) x := by
  obtain ⟨hk2, hr_lt, hmid⟩ := firstLtK_spec w x h
  obtain ⟨_, h2, _, _, _, _, hi3, _⟩ := hopFwd_apply_eq w x h
  exact ⟨h2 ▸ hr_lt, hi3 ▸ hmid (firstLtK w x h - 1) (by omega) (by omega)⟩

private lemma hopBwd_isDR {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) (h : isDF w x) :
    isDR (hopBwd w x h) x := by
  have hinv : w⁻¹⁻¹ x < x ∧ x < w⁻¹ x := ⟨by simpa using h.1, h.2⟩
  obtain ⟨hk2, ha_lt, hmid⟩ := firstLtK_spec w⁻¹ x hinv
  obtain ⟨_, h2, _, _, hi1, _, _, _⟩ := hopBwd_apply_eq w x h
  exact ⟨hi1 ▸ ha_lt, h2 ▸ hmid (firstLtK w⁻¹ x hinv - 1) (by omega) (by omega)⟩

private lemma hopBwd_hopFwd {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) (h : isDR w x) :
    hopBwd (hopFwd w x h) x (hopFwd_isDF w x h) = w := by
  obtain ⟨hk2, hr_lt, hmid⟩ := firstLtK_spec w x h
  set k := firstLtK w x h
  set w' := hopFwd w x h
  have hDF' := hopFwd_isDF w x h
  have hinv' : w'⁻¹⁻¹ x < x ∧ x < w'⁻¹ x := ⟨by simpa using hDF'.1, hDF'.2⟩
  obtain ⟨h1, h2, h3, _, hi1, hi2, hi3, hi4⟩ := hopFwd_apply_eq w x h
  have hpow : ∀ j, 1 ≤ j → j < k → (w'⁻¹ ^ j) x = (w ^ (k - j)) x := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0; simpa using hi3
      · have hprev := ih (by omega) (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, hprev]
        set z := (w ^ (k - j)) x
        have hz_gt : x < z := hmid (k - j) (by omega) (by omega)
        have hz_ne_x : z ≠ x := ne_of_gt hz_gt
        have hz_ne_r : z ≠ (w ^ k) x := ne_of_gt (lt_trans hr_lt hz_gt)
        have hz_ne_b : z ≠ w x := by
          intro heq
          have hsub : (w ^ (k - j - 1)) x = x := by
            apply w.injective
            change (w * w ^ (k - j - 1)) x = w x
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            exact heq
          have hlt := hmid (k - j - 1) (by omega) (by omega)
          rw [hsub] at hlt
          exact lt_irrefl x hlt
        rw [hi4 z hz_ne_b hz_ne_r hz_ne_x]
        apply w.injective
        rw [perm_apply_inv]
        change z = (w * w ^ (k - (j + 1))) x
        rw [← pow_succ', show k - (j + 1) + 1 = k - j by omega]
  have hpow_k : (w'⁻¹ ^ k) x = w⁻¹ x := by
    rw [show k = (k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      hpow (k - 1) (by omega) (by omega), Nat.sub_sub_self (by omega), pow_one]
    exact hi1
  have hk_eq : firstLtK w'⁻¹ x hinv' = k := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨by omega, hpow_k ▸ h.1⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨hge2, hlt_x, _⟩ := firstLtK_spec w'⁻¹ x hinv'
      have hgt := hmid (k - firstLtK w'⁻¹ x hinv') (by omega) (by omega)
      rw [hpow (firstLtK w'⁻¹ x hinv') (by omega) hlt] at hlt_x
      exact not_lt.mpr (le_of_lt hgt) hlt_x
  unfold hopBwd
  dsimp only
  rw [hk_eq, hpow (k - 1) (by omega) (by omega), Nat.sub_sub_self (by omega), pow_one, h2]
  change Equiv.swap x (w x) * Equiv.swap x ((w ^ k) x) *
    (Equiv.swap x ((w ^ k) x) * Equiv.swap x (w x) * w) = w
  simp [mul_assoc]

private lemma hopFwd_hopBwd {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) (h : isDF w x) :
    hopFwd (hopBwd w x h) x (hopBwd_isDR w x h) = w := by
  have hinv : w⁻¹⁻¹ x < x ∧ x < w⁻¹ x := ⟨by simpa using h.1, h.2⟩
  obtain ⟨hk2, ha_lt, hmid⟩ := firstLtK_spec w⁻¹ x hinv
  set k := firstLtK w⁻¹ x hinv
  set w' := hopBwd w x h
  have hDR' := hopBwd_isDR w x h
  obtain ⟨h1, h2, h3, h4, _, _, _, _⟩ := hopBwd_apply_eq w x h
  have hpow : ∀ j, 1 ≤ j → j < k → (w' ^ j) x = (w⁻¹ ^ (k - j)) x := by
    intro j hj1 hjk
    induction j with
    | zero => omega
    | succ j ih =>
      by_cases hj0 : j = 0
      · subst hj0; simpa using h2
      · have hprev := ih (by omega) (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, hprev]
        set z := (w⁻¹ ^ (k - j)) x
        have hz_gt : x < z := hmid (k - j) (by omega) (by omega)
        have hz_ne_x : z ≠ x := ne_of_gt hz_gt
        have hz_ne_a : z ≠ (w⁻¹ ^ k) x := ne_of_gt (lt_trans ha_lt hz_gt)
        have hz_ne_c : z ≠ w⁻¹ x := by
          intro heq
          have hsub : (w⁻¹ ^ (k - j - 1)) x = x := by
            apply w⁻¹.injective
            change (w⁻¹ * w⁻¹ ^ (k - j - 1)) x = w⁻¹ x
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
            exact heq
          have hlt := hmid (k - j - 1) (by omega) (by omega)
          rw [hsub] at hlt
          exact lt_irrefl x hlt
        rw [h4 z hz_ne_a hz_ne_x hz_ne_c]
        apply w⁻¹.injective
        rw [perm_inv_apply]
        change z = (w⁻¹ * w⁻¹ ^ (k - (j + 1))) x
        rw [← pow_succ', show k - (j + 1) + 1 = k - j by omega]
  have hpow_k : (w' ^ k) x = w x := by
    rw [show k = (k - 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      hpow (k - 1) (by omega) (by omega), Nat.sub_sub_self (by omega), pow_one]
    exact h3
  have hk_eq : firstLtK w' x hDR' = k := by
    apply le_antisymm
    · exact Nat.find_min' _ ⟨by omega, hpow_k ▸ h.1⟩
    · by_contra hlt
      push Not at hlt
      obtain ⟨hge2, hlt_x, _⟩ := firstLtK_spec w' x hDR'
      have hgt := hmid (k - firstLtK w' x hDR') (by omega) (by omega)
      rw [hpow (firstLtK w' x hDR') (by omega) hlt] at hlt_x
      exact not_lt.mpr (le_of_lt hgt) hlt_x
  unfold hopFwd
  dsimp only
  rw [hk_eq, hpow_k, h2]
  change Equiv.swap x (w x) * Equiv.swap x ((w⁻¹ ^ (k - 1)) x) *
    (Equiv.swap x ((w⁻¹ ^ (k - 1)) x) * Equiv.swap x (w x) * w) = w
  simp [mul_assoc]

private lemma hop_involutive {n : ℕ} (x : Fin n) (w : Equiv.Perm (Fin n)) :
    hop x (hop x w) = w := by
  by_cases h1 : isDR w x
  · have h1' : hop x w = hopFwd w x h1 := by unfold hop; simp only [h1, ↓reduceDIte]
    rw [h1']
    have hDF : isDF (hopFwd w x h1) x := hopFwd_isDF w x h1
    have hnotDR : ¬ isDR (hopFwd w x h1) x := fun h => not_lt.mpr (le_of_lt hDF.1) h.2
    unfold hop; simp only [hnotDR, hDF, ↓reduceDIte]
    exact hopBwd_hopFwd w x h1
  · by_cases h2 : isDF w x
    · have h2' : hop x w = hopBwd w x h2 := by unfold hop; simp only [h1, h2, ↓reduceDIte]
      rw [h2']
      have hDR : isDR (hopBwd w x h2) x := hopBwd_isDR w x h2
      unfold hop; simp only [hDR, ↓reduceDIte]
      exact hopFwd_hopBwd w x h2
    · have h3' : hop x w = w := by unfold hop; simp only [h1, h2, ↓reduceDIte]
      rw [h3', h3']

private lemma sameCycle_of_step {n : ℕ} {w₁ w₂ : Equiv.Perm (Fin n)}
    (h12 : ∀ u, w₂.SameCycle u (w₁ u)) :
    ∀ u v, w₁.SameCycle u v → w₂.SameCycle u v := by
  intro u v ⟨m, hm⟩
  subst hm
  induction m using Int.induction_on with
  | zero => exact Equiv.Perm.SameCycle.refl w₂ u
  | succ m ih =>
    rw [add_comm (m : ℤ) 1, zpow_one_add, Equiv.Perm.mul_apply]
    exact ih.trans (h12 _)
  | pred m ih =>
    have hstep : w₂.SameCycle ((w₁ ^ (-(m : ℤ) - 1)) u) ((w₁ ^ (-(m : ℤ))) u) := by
      have := h12 ((w₁ ^ (-(m : ℤ) - 1)) u)
      rwa [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel] at this
    exact ih.trans hstep.symm

private lemma hopFwd_sameCycle {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) (h : isDR w x)
    (u v : Fin n) : (hopFwd w x h).SameCycle u v ↔ w.SameCycle u v := by
  obtain ⟨hk2, _, hmid⟩ := firstLtK_spec w x h
  set k := firstLtK w x h
  set w' := hopFwd w x h
  obtain ⟨h1, h2, h3, h4, _, _, _, _⟩ := hopFwd_apply_eq w x h
  have h12 : ∀ z, w.SameCycle z (w' z) := by
    intro z
    by_cases hza : z = w⁻¹ x
    · subst z; rw [h1]; exact ⟨2, by simp [pow_two]⟩
    · by_cases hzx : z = x
      · subst z; rw [h2]; exact ⟨k, by rfl⟩
      · by_cases hzc : z = (w ^ (k - 1)) x
        · subst z; rw [h3]
          exact ⟨-((k - 1 : ℕ) : ℤ), by
            rw [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add, neg_add_cancel, zpow_zero,
              Equiv.Perm.one_apply]⟩
        · rw [h4 z hza hzx hzc]; exact ⟨1, by simp⟩
  have hstep_bwd : ∀ j, j ≤ k - 2 → w'.SameCycle ((w ^ (k - 1 - j)) x) x := by
    intro j hj
    induction j with
    | zero =>
      rw [Nat.sub_zero]
      exact ⟨1, by simpa using h3⟩
    | succ j ih =>
      have hprev := ih (by omega)
      have hne_a : (w ^ (k - 1 - (j + 1))) x ≠ w⁻¹ x := by
        have hgt := hmid (k - 1 - (j + 1)) (by omega) (by omega)
        exact ne_of_gt (lt_trans h.1 hgt)
      have hne_x : (w ^ (k - 1 - (j + 1))) x ≠ x :=
        ne_of_gt (hmid (k - 1 - (j + 1)) (by omega) (by omega))
      have hne_c : (w ^ (k - 1 - (j + 1))) x ≠ (w ^ (k - 1)) x := by
        intro heq
        have : (w ^ (j + 1)) x = x := by
          have hmul := congrArg (w ^ (-(k - 1 - (j + 1) : ℤ))) heq
          simp only [← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add] at hmul
          have e1 : (-(k - 1 - (j + 1) : ℤ) + ((k - 1 - (j + 1) : ℕ) : ℤ)) = 0 := by omega
          have e2 : (-(k - 1 - (j + 1) : ℤ) + ((k - 1 : ℕ) : ℤ)) = ((j + 1 : ℕ) : ℤ) := by omega
          rw [e1, e2, zpow_zero, Equiv.Perm.one_apply, zpow_natCast] at hmul
          exact hmul.symm
        have hgt := hmid (j + 1) (by omega) (by omega)
        rw [this] at hgt
        exact lt_irrefl x hgt
      have hw'eq : w' ((w ^ (k - 1 - (j + 1))) x) = (w ^ (k - 1 - j)) x := by
        rw [h4 _ hne_a hne_x hne_c]
        change (w * w ^ (k - 1 - (j + 1))) x = (w ^ (k - 1 - j)) x
        rw [← pow_succ', show k - 1 - (j + 1) + 1 = k - 1 - j by omega]
      exact Equiv.Perm.SameCycle.trans ⟨1, by simpa using hw'eq⟩ hprev
  have hbx : w'.SameCycle (w x) x := by
    have := hstep_bwd (k - 2) le_rfl
    rw [show k - 1 - (k - 2) = 1 by omega, pow_one] at this
    exact this
  have h21 : ∀ z, w'.SameCycle z (w z) := by
    intro z
    by_cases hza : z = w⁻¹ x
    · subst z
      rw [perm_apply_inv]
      exact Equiv.Perm.SameCycle.trans ⟨1, by simpa using h1⟩ hbx
    · by_cases hzx : z = x
      · subst z
        exact hbx.symm
      · by_cases hzc : z = (w ^ (k - 1)) x
        · subst z
          have hwc : w ((w ^ (k - 1)) x) = (w ^ k) x := by
            change (w * w ^ (k - 1)) x = (w ^ k) x
            rw [← pow_succ', Nat.sub_add_cancel (by omega)]
          rw [hwc]
          exact ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, h3, h2]⟩
        · exact ⟨1, by simpa using h4 z hza hzx hzc⟩
  exact ⟨sameCycle_of_step h12 u v, sameCycle_of_step h21 u v⟩

private lemma hop_sameCycle {n : ℕ} (x : Fin n) (w : Equiv.Perm (Fin n)) (u v : Fin n) :
    (hop x w).SameCycle u v ↔ w.SameCycle u v := by
  unfold hop
  split_ifs with h1 h2
  · exact hopFwd_sameCycle w x h1 u v
  · have hback := hopFwd_sameCycle (hopBwd w x h2) x (hopBwd_isDR w x h2) u v
    rw [hopFwd_hopBwd w x h2] at hback
    exact hback.symm
  · rfl

private lemma hop_cyc {n : ℕ} (x : Fin n) (w : Equiv.Perm (Fin n)) :
    cycleQuotientCount (hop x w) = cycleQuotientCount w := by
  unfold cycleQuotientCount
  congr 1
  exact congrArg Quotient (Setoid.ext (hop_sameCycle x w))

private lemma hopFwd_preserve_cmp {n : ℕ} (w : Equiv.Perm (Fin n)) (x : Fin n) (h : isDR w x)
    (u : Fin n) (hux : u ≠ x) :
    (u < hopFwd w x h u ↔ u < w u) ∧ (u < (hopFwd w x h)⁻¹ u ↔ u < w⁻¹ u) ∧
    (hopFwd w x h u = u ↔ w u = u) := by
  obtain ⟨hk2, hr_lt, hmid⟩ := firstLtK_spec w x h
  set k := firstLtK w x h
  set a := w⁻¹ x
  set b := w x
  set c := (w ^ (k - 1)) x
  set r := (w ^ k) x
  set w' := hopFwd w x h
  have hc_gt : x < c := hmid (k - 1) (by omega) (by omega)
  obtain ⟨h1, _, h3, h4, hi1, hi2, _, hi4⟩ := hopFwd_apply_eq w x h
  have hwa : w a = x := w.apply_symm_apply x
  have hwc : w c = r := by
    change w ((w ^ (k - 1)) x) = (w ^ k) x
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel (by omega)]
  have hwi_b : w⁻¹ b = x := w.symm_apply_apply x
  have hwi_r : w⁻¹ r = c := w.symm_apply_eq.mpr hwc.symm
  have h_fwd : u < w' u ↔ u < w u := by
    by_cases hua : u = a
    · subst hua; rw [h1, hwa]; exact iff_of_true (lt_trans h.1 h.2) h.1
    · by_cases huc : u = c
      · subst huc; rw [h3, hwc]
        exact iff_of_false (not_lt.mpr (le_of_lt hc_gt))
          (not_lt.mpr (le_of_lt (lt_trans hr_lt hc_gt)))
      · rw [h4 u hua hux huc]
  have h_bwd : u < w'⁻¹ u ↔ u < w⁻¹ u := by
    by_cases hub : u = b
    · subst hub; rw [hi1, hwi_b]
      exact iff_of_false (not_lt.mpr (le_of_lt (lt_trans h.1 h.2))) (not_lt.mpr (le_of_lt h.2))
    · by_cases hur : u = r
      · subst hur; rw [hi2, hwi_r]
        exact iff_of_true hr_lt (lt_trans hr_lt hc_gt)
      · rw [hi4 u hub hur hux]
  have h_fix : w' u = u ↔ w u = u := by
    by_cases hua : u = a
    · subst hua; rw [h1, hwa]
      exact iff_of_false (ne_of_gt (lt_trans h.1 h.2)) (ne_of_gt h.1)
    · by_cases huc : u = c
      · subst huc; rw [h3, hwc]
        exact iff_of_false (ne_of_lt hc_gt) (ne_of_lt (lt_trans hr_lt hc_gt))
      · rw [h4 u hua hux huc]
  exact ⟨h_fwd, h_bwd, h_fix⟩

private lemma hop_preserve_cmp {n : ℕ} (x : Fin n) (w : Equiv.Perm (Fin n)) (u : Fin n)
    (hux : u ≠ x) :
    (u < hop x w u ↔ u < w u) ∧ (u < (hop x w)⁻¹ u ↔ u < w⁻¹ u) ∧
    (hop x w u = u ↔ w u = u) := by
  unfold hop
  split_ifs with h1 h2
  · exact hopFwd_preserve_cmp w x h1 u hux
  · have hback := hopFwd_preserve_cmp (hopBwd w x h2) x (hopBwd_isDR w x h2) u hux
    rw [hopFwd_hopBwd w x h2] at hback
    exact ⟨hback.1.symm, hback.2.1.symm, hback.2.2.symm⟩
  · exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

private lemma hop_preserve_lt {n : ℕ} (x : Fin n) (w : Equiv.Perm (Fin n)) (u : Fin n)
    (hux : u ≠ x) :
    (hop x w u < u ↔ w u < u) ∧ ((hop x w)⁻¹ u < u ↔ w⁻¹ u < u) := by
  obtain ⟨h1, h2, h3⟩ := hop_preserve_cmp x w u hux
  constructor
  · constructor <;> intro hlt
    · exact lt_of_le_of_ne (not_lt.mp (fun h => not_lt.mpr (le_of_lt hlt) (h1.mpr h)))
        (fun heq => ne_of_lt hlt (h3.mpr heq))
    · exact lt_of_le_of_ne (not_lt.mp (fun h => not_lt.mpr (le_of_lt hlt) (h1.mp h)))
        (fun heq => ne_of_lt hlt (h3.mp heq))
  · have h3' : (hop x w)⁻¹ u = u ↔ w⁻¹ u = u := by
      rw [fix_iff_inv, fix_iff_inv]; exact h3
    constructor <;> intro hlt
    · exact lt_of_le_of_ne (not_lt.mp (fun h => not_lt.mpr (le_of_lt hlt) (h2.mpr h)))
        (fun heq => ne_of_lt hlt (h3'.mpr heq))
    · exact lt_of_le_of_ne (not_lt.mp (fun h => not_lt.mpr (le_of_lt hlt) (h2.mp h)))
        (fun heq => ne_of_lt hlt (h3'.mp heq))

private lemma hop_fix_card {n : ℕ} (x : Fin n) (w : Equiv.Perm (Fin n)) :
    Fintype.card (Function.fixedPoints (hop x w)) = Fintype.card (Function.fixedPoints w) := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.mem_fixedPoints_iff]
  by_cases hux : u = x
  · subst hux
    unfold hop
    split_ifs with h1 h2
    · exact iff_of_false (ne_of_lt (hopFwd_isDF w u h1).1) (ne_of_gt h1.2)
    · exact iff_of_false (ne_of_gt (hopBwd_isDR w u h2).2) (ne_of_lt h2.1)
    · rfl
  · exact (hop_preserve_cmp x w u hux).2.2

private lemma hop_cvalCount {n : ℕ} (x : Fin n) (w : Equiv.Perm (Fin n)) :
    cvalCount (hop x w) = cvalCount w := by
  unfold cvalCount
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, isCVal]
  by_cases hux : u = x
  · subst hux
    unfold hop
    split_ifs with h1 h2
    · exact iff_of_false (fun h => not_lt.mpr (le_of_lt (hopFwd_isDF w u h1).1) h.1)
        (fun h => not_lt.mpr (le_of_lt h1.1) h.2)
    · exact iff_of_false (fun h => not_lt.mpr (le_of_lt (hopBwd_isDR w u h2).1) h.2)
        (fun h => not_lt.mpr (le_of_lt h2.1) h.1)
    · rfl
  · obtain ⟨h1, h2, _⟩ := hop_preserve_cmp x w u hux
    exact and_congr h1 h2

private lemma hop_preserve_types_ne {n : ℕ} (x : Fin n) (w : Equiv.Perm (Fin n)) (u : Fin n)
    (hux : u ≠ x) :
    (isDR (hop x w) u ↔ isDR w u) ∧ (isDF (hop x w) u ↔ isDF w u) := by
  obtain ⟨hgt1, hgt2, _⟩ := hop_preserve_cmp x w u hux
  obtain ⟨hlt1, hlt2⟩ := hop_preserve_lt x w u hux
  exact ⟨and_congr hlt2 hgt1, and_congr hlt1 hgt2⟩

/-! ### Induction on `m = 0, ..., n` eliminating double excedances one by one -/

private noncomputable def partialWeight {n : ℕ} (q t x y : ℚ) (m : ℕ)
    (w : Equiv.Perm (Fin n)) : ℚ :=
  q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w) *
    (x * y) ^ cvalCount w *
    (x + y) ^ (Fintype.card (Function.fixedPoints w) + dfLt m w) *
    x ^ drGe m w * y ^ dfGe m w

private def noDRBelow (n m : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun w => ∀ i : Fin n, i.val < m → ¬ isDR w i

private lemma sum_step (n : ℕ) (q t x y : ℚ) (m : ℕ) (hm : m < n) :
    ∑ w ∈ noDRBelow n m, partialWeight q t x y m w =
      ∑ w ∈ noDRBelow n (m + 1), partialWeight q t x y (m + 1) w := by
  let p : Fin n := ⟨m, hm⟩
  let S_fix := (noDRBelow n m).filter fun w => ¬ isDR w p ∧ ¬ isDF w p
  let S_df := (noDRBelow n m).filter fun w => isDF w p
  let S_dr := (noDRBelow n m).filter fun w => isDR w p
  have hdisj_f_df : Disjoint S_fix S_df := by
    rw [Finset.disjoint_filter]; intro w _ h1 h2; exact h1.2 h2
  have hdisj_fdf_dr : Disjoint (S_fix ∪ S_df) S_dr := by
    rw [Finset.disjoint_left]; intro w h1 h2
    simp only [S_fix, S_df, S_dr, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h1, _⟩ | ⟨_, h1⟩
    · exact h1 h2.2
    · exact not_lt.mpr (le_of_lt h1.1) h2.2.2
  have hunion_m : S_fix ∪ S_df ∪ S_dr = noDRBelow n m := by
    ext w
    simp only [S_fix, S_df, S_dr, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
    · intro hw
      by_cases h1 : isDR w p
      · exact Or.inr ⟨hw, h1⟩
      · by_cases h2 : isDF w p
        · exact Or.inl (Or.inr ⟨hw, h2⟩)
        · exact Or.inl (Or.inl ⟨hw, h1, h2⟩)
  have hunion_m1 : S_fix ∪ S_df = noDRBelow n (m + 1) := by
    ext w
    simp only [S_fix, S_df, noDRBelow, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (⟨hw, hnp, _⟩ | ⟨hw, hdf⟩) i hi
      · by_cases him : i.val < m
        · exact hw i him
        · have hip : i = p := Fin.ext (by dsimp [p]; omega)
          subst hip; exact hnp
      · by_cases him : i.val < m
        · exact hw i him
        · have hip : i = p := Fin.ext (by dsimp [p]; omega)
          subst hip
          exact fun hdr => not_lt.mpr (le_of_lt hdf.1) hdr.2
    · intro hw
      have hwm : ∀ i : Fin n, i.val < m → ¬ isDR w i := fun i hi => hw i (by omega)
      have hnp : ¬ isDR w p := hw p (by simp [p])
      by_cases hdf : isDF w p
      · exact Or.inr ⟨hwm, hdf⟩
      · exact Or.inl ⟨hwm, hnp, hdf⟩
  -- Rewrite LHS into S_fix + S_df + S_dr
  rw [← hunion_m, Finset.sum_union hdisj_fdf_dr, Finset.sum_union hdisj_f_df]
  -- Rewrite RHS into S_fix + S_df
  rw [← hunion_m1, Finset.sum_union hdisj_f_df]
  -- S_fix terms are identical!
  have hfix_eq : ∑ w ∈ S_fix, partialWeight q t x y m w =
      ∑ w ∈ S_fix, partialWeight q t x y (m + 1) w := by
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [S_fix, Finset.mem_filter] at hw
    have hdfLt : dfLt (m + 1) w = dfLt m w := by
      unfold dfLt; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hdf⟩
        refine ⟨?_, hdf⟩
        by_contra hge
        have hip : i = p := Fin.ext (by dsimp [p]; omega)
        exact hw.2.2 (hip ▸ hdf)
      · rintro ⟨hi, hdf⟩; exact ⟨by omega, hdf⟩
    have hdrGe : drGe (m + 1) w = drGe m w := by
      unfold drGe; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hdr⟩; exact ⟨by omega, hdr⟩
      · rintro ⟨hi, hdr⟩
        refine ⟨?_, hdr⟩
        by_contra hlt
        have hip : i = p := Fin.ext (by dsimp [p]; omega)
        exact hw.2.1 (hip ▸ hdr)
    have hdfGe : dfGe (m + 1) w = dfGe m w := by
      unfold dfGe; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hdf⟩; exact ⟨by omega, hdf⟩
      · rintro ⟨hi, hdf⟩
        refine ⟨?_, hdf⟩
        by_contra hlt
        have hip : i = p := Fin.ext (by dsimp [p]; omega)
        exact hw.2.2 (hip ▸ hdf)
    simp only [partialWeight, hdfLt, hdrGe, hdfGe]
  -- Biject S_dr with S_df via hop p!
  have hbij : ∑ w ∈ S_dr, partialWeight q t x y m w =
      ∑ w ∈ S_df, partialWeight q t x y m (hop p w) := by
    refine Finset.sum_bij (fun w _ => hop p w) ?_ ?_ ?_ ?_
    · intro w hw
      simp only [S_dr, S_df, noDRBelow, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨fun i hi => ?_, ?_⟩
      · have hip : i ≠ p := fun h => by subst h; simp [p] at hi
        exact ((hop_preserve_types_ne p w i hip).1.not).mpr (hw.1 i hi)
      · unfold hop; simp only [hw.2, ↓reduceDIte]; exact hopFwd_isDF w p hw.2
    · intro w₁ _ w₂ _ heq
      have := congrArg (hop p) heq
      rwa [hop_involutive, hop_involutive] at this
    · intro w hw
      refine ⟨hop p w, ?_, hop_involutive p w⟩
      simp only [S_dr, S_df, noDRBelow, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨fun i hi => ?_, ?_⟩
      · have hip : i ≠ p := fun h => by subst h; simp [p] at hi
        exact ((hop_preserve_types_ne p w i hip).1.not).mpr (hw.1 i hi)
      · unfold hop
        have hnotDR : ¬ isDR w p := fun h => not_lt.mpr (le_of_lt hw.2.1) h.2
        simp only [hnotDR, hw.2, ↓reduceDIte]
        exact hopBwd_isDR w p hw.2
    · intro w _
      rw [hop_involutive]
  -- Pair each w ∈ S_df with hop p w!
  have hpair : ∑ w ∈ S_df, partialWeight q t x y m w +
      ∑ w ∈ S_df, partialWeight q t x y m (hop p w) =
      ∑ w ∈ S_df, partialWeight q t x y (m + 1) w := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [S_df, Finset.mem_filter] at hw
    have hnotDR : ¬ isDR w p := fun h => not_lt.mpr (le_of_lt hw.2.1) h.2
    have hDR_hop : isDR (hop p w) p := by
      unfold hop; simp only [hnotDR, hw.2, ↓reduceDIte]; exact hopBwd_isDR w p hw.2
    have hnotDF_hop : ¬ isDF (hop p w) p := fun h => not_lt.mpr (le_of_lt h.1) hDR_hop.2
    have h_dfLt_hop : dfLt m (hop p w) = dfLt m w := by
      unfold dfLt; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hi => (hop_preserve_types_ne p w i ?_).2
      intro heq; subst heq; simp [p] at hi
    have h_dfLt_succ : dfLt (m + 1) w = dfLt m w + 1 := by
      unfold dfLt
      have hins : Finset.univ.filter (fun i : Fin n => i.val < m + 1 ∧ isDF w i) =
          insert p (Finset.univ.filter fun i : Fin n => i.val < m ∧ isDF w i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hi, hdf⟩
          by_cases him : i.val < m
          · exact Or.inr ⟨him, hdf⟩
          · exact Or.inl (Fin.ext (by dsimp [p]; omega))
        · rintro (rfl | ⟨hi, hdf⟩)
          · exact ⟨by simp [p], hw.2⟩
          · exact ⟨by omega, hdf⟩
      rw [hins, Finset.card_insert_of_notMem]
      simp [p]
    have h_drGe_w : drGe m w = drGe (m + 1) w := by
      unfold drGe; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hdr⟩
        refine ⟨?_, hdr⟩
        by_contra hlt
        have hip : i = p := Fin.ext (by dsimp [p]; omega)
        exact hnotDR (hip ▸ hdr)
      · rintro ⟨hi, hdr⟩; exact ⟨by omega, hdr⟩
    have h_dfGe_w : dfGe m w = dfGe (m + 1) w + 1 := by
      unfold dfGe
      have hins : Finset.univ.filter (fun i : Fin n => m ≤ i.val ∧ isDF w i) =
          insert p (Finset.univ.filter fun i : Fin n => m + 1 ≤ i.val ∧ isDF w i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hi, hdf⟩
          by_cases him : m + 1 ≤ i.val
          · exact Or.inr ⟨him, hdf⟩
          · exact Or.inl (Fin.ext (by dsimp [p]; omega))
        · rintro (rfl | ⟨hi, hdf⟩)
          · exact ⟨by simp [p], hw.2⟩
          · exact ⟨by omega, hdf⟩
      rw [hins, Finset.card_insert_of_notMem]
      simp [p]
    have h_drGe_hop : drGe m (hop p w) = drGe (m + 1) w + 1 := by
      unfold drGe
      have hins : Finset.univ.filter (fun i : Fin n => m ≤ i.val ∧ isDR (hop p w) i) =
          insert p (Finset.univ.filter fun i : Fin n => m + 1 ≤ i.val ∧ isDR w i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hi, hdr⟩
          by_cases him : m + 1 ≤ i.val
          · have hip : i ≠ p := fun h => by subst h; simp [p] at him
            exact Or.inr ⟨him, (hop_preserve_types_ne p w i hip).1.mp hdr⟩
          · exact Or.inl (Fin.ext (by dsimp [p]; omega))
        · rintro (rfl | ⟨hi, hdr⟩)
          · exact ⟨by simp [p], hDR_hop⟩
          · have hip : i ≠ p := fun h => by subst h; simp [p] at hi
            exact ⟨by omega, (hop_preserve_types_ne p w i hip).1.mpr hdr⟩
      rw [hins, Finset.card_insert_of_notMem]
      simp [p]
    have h_dfGe_hop : dfGe m (hop p w) = dfGe (m + 1) w := by
      unfold dfGe; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hi, hdf⟩
        by_cases him : m + 1 ≤ i.val
        · have hip : i ≠ p := fun h => by subst h; simp [p] at him
          exact ⟨him, (hop_preserve_types_ne p w i hip).2.mp hdf⟩
        · have hip : i = p := Fin.ext (by dsimp [p]; omega)
          exact absurd (hip ▸ hdf) hnotDF_hop
      · rintro ⟨hi, hdf⟩
        have hip : i ≠ p := fun h => by subst h; simp [p] at hi
        exact ⟨by omega, (hop_preserve_types_ne p w i hip).2.mpr hdf⟩
    simp only [partialWeight, hop_cyc, hop_fix_card, hop_cvalCount,
      h_dfLt_hop, h_dfLt_succ, h_drGe_w, h_dfGe_w, h_drGe_hop, h_dfGe_hop,
      ← Nat.add_assoc, pow_succ]
    ring
  rw [add_assoc, hfix_eq, hbij, hpair]

private lemma sum_eq_final (n : ℕ) (q t x y : ℚ) (hxy : x ≠ y) :
    generalizedEulerianP q t x y n =
      ∑ w ∈ noDRBelow n n, partialWeight q t x y n w := by
  have hind : ∀ m ≤ n,
      ∑ w ∈ noDRBelow n 0, partialWeight q t x y 0 w =
        ∑ w ∈ noDRBelow n m, partialWeight q t x y m w := by
    intro m hm
    induction m with
    | zero => rfl
    | succ m ih => exact (ih (by omega)).trans (sum_step n q t x y m (by omega))
  rw [generalizedEulerianP_eq_sum_perm q t x y hxy n, ← hind n le_rfl]
  have h0 : noDRBelow n 0 = Finset.univ := by
    ext w; simp [noDRBelow]
  rw [h0]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hdfLt0 : dfLt 0 w = 0 := by simp [dfLt]
  have hdrGe0 : drGe 0 w = doubleExcedanceCount w := by
    simp [drGe, doubleExcedanceCount, isDR]
  have hdfGe0 : dfGe 0 w = dfCount w := by simp [dfGe, dfCount]
  rw [partialWeight, hdfLt0, hdrGe0, hdfGe0, add_zero,
    excedanceCount_eq_cval_add_dr, excedanceCount_inv_eq_cval_add_df,
    pow_add, pow_add, mul_pow]
  ring

private lemma cycleQuotientCount_le {n : ℕ} (w : Equiv.Perm (Fin n)) :
    cycleQuotientCount w ≤ n := by
  unfold cycleQuotientCount
  have hle := Nat.card_le_card_of_surjective
    (Quotient.mk (Equiv.Perm.SameCycle.setoid w)) Quotient.mk_surjective
  simpa [Nat.card_eq_fintype_card] using hle

end generalizedEulerianP_gamma_eq

/-- **The gamma coefficients of the generalized Eulerian polynomials count permutations.** Fix
$n \ge 0$ and let $P_n(q, t; x, y)$ be the generalized Eulerian polynomial. For a permutation $w$
of $\{0, 1, \dots, n-1\}$ write $\mathrm{cyc}(w)$ for its number of cycles (fixed points counted
as cycles), $\mathrm{fix}(w)$ for its number of fixed points, $\mathrm{exc}(w)$ for its number of
excedances (points $i$ with $w(i) > i$) and $\mathrm{dexc}(w)$ for its number of double
excedances. For $k \ge 0$ and rational $q, t$ let $\gamma_{n,k}(q, t)$ be the sum of
$q^{\mathrm{cyc}(w)} t^{\mathrm{fix}(w)}$ over the permutations $w$ of $\{0, 1, \dots, n-1\}$
with $\mathrm{exc}(w) = k$ and $\mathrm{dexc}(w) = 0$. Then for all rational $q, t, x, y$ with
$x \ne y$,
$$
P_n(q, t; x, y) = \sum_{k=0}^{\lfloor n/2 \rfloor} \gamma_{n,k}(q, t) x^k y^k (x + y)^{n - 2k},
$$
and for every $k \ge 0$ and all rational $q, t$,
$\gamma_{n,k}(q, t) = \sum_{i=0}^{n} \sum_{j=0}^{n} \gamma_{n,k,i,j} q^i t^j$, where
$\gamma_{n,k,i,j}$ is the number of permutations $w$ of $\{0, 1, \dots, n-1\}$ with
$\mathrm{exc}(w) = k$, $\mathrm{dexc}(w) = 0$, $\mathrm{cyc}(w) = i$ and $\mathrm{fix}(w) = j$.

Source: Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5, Theorem 7
(`jis-2024-24.1.5-thm-7`). -/
public theorem generalizedEulerianP_gamma_eq (n : ℕ) :
    (∀ q t x y : ℚ, x ≠ y →
      generalizedEulerianP q t x y n =
        ∑ k ∈ Finset.range (n / 2 + 1),
          (∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
              excedanceCount n w = k ∧ doubleExcedanceCount w = 0),
            q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w)) *
          x ^ k * y ^ k * (x + y) ^ (n - 2 * k)) ∧
    ∀ (k : ℕ) (q t : ℚ),
      ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
          excedanceCount n w = k ∧ doubleExcedanceCount w = 0),
        q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w) =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        ((Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ excedanceCount n w = k ∧
            doubleExcedanceCount w = 0 ∧
              cycleQuotientCount w = i ∧ Fintype.card (Function.fixedPoints w) = j)).card : ℚ) *
          q ^ i * t ^ j := by
  open generalizedEulerianP_gamma_eq in
  constructor
  · intro q t x y hxy
    rw [sum_eq_final n q t x y hxy]
    have hset : noDRBelow n n =
        Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ doubleExcedanceCount w = 0) := by
      ext w
      rw [noDRBelow, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, doubleExcedanceCount,
        Finset.card_eq_zero, Finset.filter_eq_empty_iff, true_implies, isDR]
      exact ⟨fun h i => h i i.isLt, fun h i _ => @h i⟩
    rw [hset]
    have hmaps : ∀ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
        doubleExcedanceCount w = 0), excedanceCount n w ∈ Finset.range (n / 2 + 1) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp only [Finset.mem_range]
      have h1 := excedanceCount_eq_cval_add_dr w
      have h2 := card_partition w
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfilt : (Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
        doubleExcedanceCount w = 0)).filter (fun w => excedanceCount n w = k) =
        Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
          excedanceCount n w = k ∧ doubleExcedanceCount w = 0) := by
      ext w; simp [and_comm]
    rw [hfilt, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w hw => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hcval : cvalCount w = k := by
      have := excedanceCount_eq_cval_add_dr w; omega
    have hdr_n : drGe n w = 0 := by
      simp only [drGe, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact fun h => absurd h.1 (not_le.mpr i.isLt)
    have hdf_n : dfGe n w = 0 := by
      simp only [dfGe, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _; exact fun h => absurd h.1 (not_le.mpr i.isLt)
    have hdfLt_n : dfLt n w = dfCount w := by
      unfold dfLt dfCount; congr 1; ext i; simp
    have hlin : Fintype.card (Function.fixedPoints w) + dfCount w = n - 2 * k := by
      have := card_partition w; omega
    simp only [partialWeight, hcval, hdr_n, hdf_n, hdfLt_n, hlin, pow_zero, mul_one, mul_pow]
    ring
  · intro k q t
    let S := Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦
      excedanceCount n w = k ∧ doubleExcedanceCount w = 0)
    let idx := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
    have hmaps : ∀ w ∈ S,
        (cycleQuotientCount w, Fintype.card (Function.fixedPoints w)) ∈ idx := by
      intro w _
      simp only [idx, Finset.mem_product, Finset.mem_range]
      have hfix_le : Fintype.card (Function.fixedPoints w) ≤ n := by
        rw [Fintype.card_subtype]
        exact (Finset.card_le_univ _).trans (by simp)
      exact ⟨Nat.lt_succ_of_le (cycleQuotientCount_le w), Nat.lt_succ_of_le hfix_le⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hfilt : S.filter (fun w =>
        (cycleQuotientCount w, Fintype.card (Function.fixedPoints w)) = (i, j)) =
        Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ excedanceCount n w = k ∧
          doubleExcedanceCount w = 0 ∧
            cycleQuotientCount w = i ∧ Fintype.card (Function.fixedPoints w) = j) := by
      ext w
      simp [S, Prod.mk.injEq, and_assoc]
    rw [hfilt]
    have hcongr : ∑ w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ excedanceCount n w = k ∧
        doubleExcedanceCount w = 0 ∧
          cycleQuotientCount w = i ∧ Fintype.card (Function.fixedPoints w) = j),
        q ^ cycleQuotientCount w * t ^ Fintype.card (Function.fixedPoints w) =
      ∑ _w ∈ Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ excedanceCount n w = k ∧
        doubleExcedanceCount w = 0 ∧
          cycleQuotientCount w = i ∧ Fintype.card (Function.fixedPoints w) = j),
        q ^ i * t ^ j := by
      refine Finset.sum_congr rfl fun w hw => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hw.2.2.1, hw.2.2.2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc]

end

end MetaMathlibExt
