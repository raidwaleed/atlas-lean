/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesPaddedPaths
public import MathlibExt.Combinatorics.FineNumber
import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Tactic

/-!
# Counting ascending 1-Naples parking functions

A nonempty Dyck word satisfying the 1-Naples recovery condition splits at its first return into an
arbitrary nested Dyck word and a hill-free suffix. The hill-free words obey the Fine-number
recurrence, so this split gives the Catalan–Fine convolution.
-/

open scoped BigOperators
open DyckStep

namespace MetaMathlibExt

private lemma choose_down (m i : ℕ) (hi : i < m) :
    (Nat.choose (2 * m) (m - (i + 1)) : ℚ) * (m + i + 1) =
      (Nat.choose (2 * m) (m - i) : ℚ) * ((m : ℚ) - i) := by
  have h := Nat.choose_succ_right_eq (2 * m) (m - (i + 1))
  rw [show m - (i + 1) + 1 = m - i by omega,
    show 2 * m - (m - (i + 1)) = m + i + 1 by omega] at h
  have hq := congrArg (fun k : ℕ => (k : ℚ)) h
  push_cast at hq
  rw [Nat.cast_sub hi.le] at hq
  exact hq.symm
private lemma choose_up_two (m i : ℕ) (hi : i ≤ m) :
    (Nat.choose (2 * (m + 1)) (m - i) : ℚ) =
      (Nat.choose (2 * m) (m - i) : ℚ) * (2 * m + 1) * (2 * m + 2) /
        (((m : ℚ) + i + 1) * (m + i + 2)) := by
  have h₁ := Nat.choose_mul_succ_eq (2 * m) (m - i)
  have h₂ := Nat.choose_mul_succ_eq (2 * m + 1) (m - i)
  rw [show 2 * m + 1 - (m - i) = m + i + 1 by omega] at h₁
  rw [show 2 * m + 1 + 1 - (m - i) = m + i + 2 by omega,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega] at h₂
  have hq₁ := congrArg (fun k : ℕ => (k : ℚ)) h₁
  have hq₂ := congrArg (fun k : ℕ => (k : ℚ)) h₂
  push_cast at hq₁ hq₂
  have hne₁ : (m : ℚ) + i + 1 ≠ 0 := by positivity
  have hne₂ : (m : ℚ) + i + 2 ≠ 0 := by positivity
  apply (eq_div_iff (mul_ne_zero hne₁ hne₂)).2
  calc
    _ = ((Nat.choose (2 * (m + 1)) (m - i) : ℚ) * (m + i + 2)) *
        (m + i + 1) := by ring
    _ = ((Nat.choose (2 * m + 1) (m - i) : ℚ) * (2 * m + 2)) *
        (m + i + 1) := by rw [← hq₂]; ring
    _ = ((Nat.choose (2 * m + 1) (m - i) : ℚ) * (m + i + 1)) *
        (2 * m + 2) := by ring
    _ = _ := by rw [← hq₁]
private def fineAntidifference (m i : ℕ) : ℚ :=
  (-2 : ℚ) ^ i * (Nat.choose (2 * m) (m - i) : ℚ) *
    ((i : ℚ) ^ 2 + (3 * m + 1) * i + m) / ((m : ℚ) * (m + i + 1))
private lemma fine_difference (m i : ℕ) (hm : 0 < m) (hi : i < m) :
    2 / ((m : ℚ) + 1) * ((-2 : ℚ) ^ i * (i + 1) *
      (Nat.choose (2 * (m + 1)) (m - i) : ℚ)) +
      1 / (m : ℚ) * ((-2 : ℚ) ^ i * (i + 1) *
        (Nat.choose (2 * m) (m - 1 - i) : ℚ)) =
      fineAntidifference m i - fineAntidifference m (i + 1) := by
  rw [show m - 1 - i = m - (i + 1) by omega, choose_up_two m i hi.le]
  have hdown := choose_down m i hi
  have hne : (m : ℚ) + i + 1 ≠ 0 := by positivity
  have hchoose : (Nat.choose (2 * m) (m - (i + 1)) : ℚ) =
      (Nat.choose (2 * m) (m - i) : ℚ) * ((m : ℚ) - i) / (m + i + 1) :=
    (eq_div_iff hne).2 hdown
  simp only [fineAntidifference, Nat.cast_add, Nat.cast_one, pow_succ, hchoose]
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  have hm2 : (m : ℚ) + i + 1 + 1 ≠ 0 := by positivity
  field_simp [hm0, hm1, hne, hm2]
  ring
private lemma fine_recurrence (m : ℕ) (hm : 0 < m) :
    2 * fineNumber m + fineNumber (m - 1) = (catalan m : ℚ) := by
  have htel := Finset.sum_range_sub' (fun i => fineAntidifference m i) m
  have hsumdiff := Finset.sum_congr (s₁ := Finset.range m) rfl
    (fun i hi => fine_difference m i hm (Finset.mem_range.mp hi))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsumdiff
  rw [htel] at hsumdiff
  have hbase : fineAntidifference m 0 =
      (Nat.choose (2 * m) m : ℚ) / ((m : ℚ) + 1) := by
    simp only [fineAntidifference, pow_zero, Nat.cast_zero, mul_zero, add_zero,
      Nat.sub_zero, one_mul]
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm0]
    ring
  have hend : fineAntidifference m m = 2 * (-2 : ℚ) ^ m := by
    simp only [fineAntidifference, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    have hne : (m : ℚ) + m + 1 ≠ 0 := by positivity
    field_simp [hm0, hne]
    ring
  rw [hbase, hend] at hsumdiff
  have hcat : (catalan m : ℚ) = (Nat.choose (2 * m) m : ℚ) / ((m : ℚ) + 1) := by
    apply (eq_div_iff (by positivity : (m : ℚ) + 1 ≠ 0)).2
    have h := congrArg (fun k : ℕ => (k : ℚ)) (succ_mul_catalan_eq_centralBinom m)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.centralBinom, mul_comm] using h
  rw [fineNumber, fineNumber, show m - 1 + 1 = m by omega,
    Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, sub_add_cancel, hcat]
  calc
    _ = (2 / ((m : ℚ) + 1) * ∑ i ∈ Finset.range m,
          (-2 : ℚ) ^ i * (i + 1) * (Nat.choose (2 * (m + 1)) (m - i) : ℚ)) +
        (1 / (m : ℚ) * ∑ i ∈ Finset.range m,
          (-2 : ℚ) ^ i * (i + 1) * (Nat.choose (2 * m) (m - 1 - i) : ℚ)) +
        2 * (-2 : ℚ) ^ m := by
      have hne : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    _ = _ := by rw [hsumdiff]; ring
private def HillFree (p : DyckWord) : Prop :=
  if _h : p = 0 then True else p.insidePart ≠ 0 ∧ HillFree p.outsidePart
termination_by p.semilength
decreasing_by exact p.semilength_outsidePart_lt _h

private def hillFreeDecidable (p : DyckWord) : Decidable (HillFree p) := by
  rw [HillFree]
  split
  · exact isTrue trivial
  · exact @instDecidableAnd _ _ (inferInstance) (hillFreeDecidable p.outsidePart)
termination_by p.semilength
decreasing_by exact p.semilength_outsidePart_lt ‹_›

private instance (p : DyckWord) : Decidable (HillFree p) := hillFreeDecidable p

/-- A Dyck word has positive semilength exactly when it is nonempty. -/
private theorem semilength_pos_iff {p : DyckWord} : 0 < p.semilength ↔ p ≠ 0 := by
  rw [← DyckWord.toList_ne_nil, ← List.length_pos_iff, ← p.two_mul_semilength_eq_length]
  omega

private theorem hillFree_zero : HillFree 0 := by
  rw [HillFree]
  simp

private theorem hillFree_iff {p : DyckWord} (h : p ≠ 0) :
    HillFree p ↔ p.insidePart ≠ 0 ∧ HillFree p.outsidePart := by
  rw [HillFree]
  simp [h]

private abbrev DyckN (n : ℕ) := {p : DyckWord // p.semilength = n}
private abbrev HillFreeN (n : ℕ) := {p : DyckN n // HillFree p.val}

/-- A Dyck word of semilength `n + 1` is nonempty. -/
private theorem dyckN_succ_ne_zero {n : ℕ} (p : DyckN (n + 1)) : p.val ≠ 0 :=
  semilength_pos_iff.mp (by rw [p.property]; omega)

/-- Suppose `P` holds for a Dyck word of semilength `n + 1` exactly when its inside part
has semilength at least `k` and its outside part is hill-free. Splitting at the first return
then indexes the pairs of parts by the excess `i` of the inside semilength over `k`. -/
private noncomputable def hillFreeOutsideEquivSigma (n k : ℕ) (P : DyckN (n + 1) → Prop)
    (hP : ∀ p, P p ↔ k ≤ p.val.insidePart.semilength ∧ HillFree p.val.outsidePart) :
    {p // P p} ≃ Σ i : Fin (n + 1 - k), DyckN (i.val + k) × HillFreeN (n - (i.val + k)) := by
  let join : (Σ i : Fin (n + 1 - k), DyckN (i.val + k) × HillFreeN (n - (i.val + k))) →
      {p // P p} := fun ⟨i, a, q⟩ => by
    let p : DyckN (n + 1) := ⟨a.val.nest + q.val.val, by
      rw [DyckWord.semilength_add, DyckWord.semilength_nest, a.property, q.val.property]
      omega⟩
    exact ⟨p, (hP p).mpr (by simp [p, a.property, q.property])⟩
  refine (Equiv.ofBijective join ⟨?_, ?_⟩).symm
  · rintro ⟨i, a, q⟩ ⟨j, b, r⟩ h
    have he : a.val.nest + q.val.val = b.val.nest + r.val.val :=
      congrArg (fun p => p.val.val) h
    have hab : a.val = b.val := by simpa using congrArg DyckWord.insidePart he
    have hqr : q.val.val = r.val.val := by simpa using congrArg DyckWord.outsidePart he
    have hij : i = j := by
      have hs := congrArg DyckWord.semilength hab
      rw [a.property, b.property] at hs
      exact Fin.ext (Nat.add_right_cancel hs)
    subst j
    rw [show a = b from Subtype.ext hab, show q = r from Subtype.ext (Subtype.ext hqr)]
  · intro x
    have hp := dyckN_succ_ne_zero x.val
    obtain ⟨hi, hfree⟩ := (hP x.val).mp x.property
    have hsum := x.val.val.semilength_insidePart_add_semilength_outsidePart_add_one hp
    rw [x.val.property] at hsum
    let i : Fin (n + 1 - k) := ⟨x.val.val.insidePart.semilength - k, by omega⟩
    refine ⟨⟨i, ⟨x.val.val.insidePart, (Nat.sub_add_cancel hi).symm⟩,
      ⟨⟨x.val.val.outsidePart, by dsimp [i]; omega⟩, hfree⟩⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (x.val.val.nest_insidePart_add_outsidePart hp))

private noncomputable def hillFreeSuccEquiv (n : ℕ) :
    HillFreeN (n + 1) ≃ Σ i : Fin n, DyckN (i.val + 1) × HillFreeN (n - (i.val + 1)) :=
  hillFreeOutsideEquivSigma n 1 (fun p => HillFree p.val) fun p => by
    rw [hillFree_iff (dyckN_succ_ne_zero p), ← semilength_pos_iff, Nat.lt_iff_add_one_le]

private def fineCatalanTail (n : ℕ) : ℚ :=
  ∑ i : Fin n, (catalan (i.val + 1) : ℚ) * fineNumber (n - (i.val + 1))

private theorem fineCatalanTail_recurrence (n : ℕ) :
    2 * fineCatalanTail (n + 1) + fineCatalanTail n = (catalan (n + 2) : ℚ) := by
  have hterm (i : Fin n) :
      2 * ((catalan (i.val + 1) : ℚ) * fineNumber (n + 1 - (i.val + 1))) +
          (catalan (i.val + 1) : ℚ) * fineNumber (n - (i.val + 1)) =
        (catalan (i.val + 1) : ℚ) * (catalan (n + 1 - (i.val + 1)) : ℚ) := by
    let m := n + 1 - (i.val + 1)
    have hm : 0 < m := by dsimp [m]; omega
    have h := fine_recurrence m hm
    have hsub : m - 1 = n - (i.val + 1) := by dsimp [m]; omega
    rw [hsub] at h
    dsimp [m] at h
    linear_combination (catalan (i.val + 1) : ℚ) * h
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hterm i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hsub (i : Fin n) : n + 1 - (i.val + 1) = n - i.val := by omega
  simp_rw [hsub] at hsum
  have hcat := catalan_succ (n + 1)
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc] at hcat
  simp only [Fin.val_zero, catalan_zero, one_mul, Fin.val_succ, Fin.val_castSucc,
    Fin.val_last, Nat.sub_self, mul_one] at hcat
  have hcatq := congrArg (fun k : ℕ => (k : ℚ)) hcat
  push_cast at hcatq
  rw [show n + 1 + 1 = n + 2 by omega] at hcatq
  have hf0 : fineNumber 0 = 1 := by
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  unfold fineCatalanTail
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last]
  rw [show n + 1 - (n + 1) = 0 by omega, hf0]
  simp_rw [hsub]
  linear_combination hsum - hcatq

private theorem fineNumber_eq_fineCatalanTail (n : ℕ) :
    fineNumber (n + 1) = fineCatalanTail n := by
  induction n with
  | zero => norm_num [fineCatalanTail, fineNumber, Finset.sum_range_succ, Nat.choose]
  | succ n ih =>
      have hf := fine_recurrence (n + 2) (by omega)
      rw [show n + 2 - 1 = n + 1 by omega] at hf
      have ht := fineCatalanTail_recurrence n
      linear_combination (hf - ht - ih) / 2

private theorem dyckStepHeight_nonneg (p : DyckWord) (j : ℕ) :
    0 ≤ dyckStepHeight p.toList j := by
  rw [dyckStepHeight_eq]
  have h := p.count_D_le_count_U j
  omega

private theorem dyckStepHeight_full (p : DyckWord) :
    dyckStepHeight p.toList p.toList.length = 0 := by
  rw [dyckStepHeight_full_eq, p.count_U_eq_count_D]
  simp

private theorem nested_height_pos (p : DyckWord) {j : ℕ} (hj : 0 < j)
    (hjl : j < p.nest.toList.length) : 0 < dyckStepHeight p.nest.toList j := by
  rw [dyckStepHeight_eq]
  have hn : p.nest.IsNested := DyckWord.IsNested.nest
  have h := hn.2 hj hjl
  omega

private def RecoversOne (p : DyckWord) : Prop :=
  ∀ i, i + 2 < p.toList.length → p.toList[i]? = some D →
    dyckStepHeight p.toList (i + 1) < 1 →
      ∃ j, i + 1 < j ∧ j ≤ i + 1 + 2 ∧ j ≤ p.toList.length ∧
        (1 : ℤ) < dyckStepHeight p.toList j

private theorem nonzero_length_two {p : DyckWord} (h : p ≠ 0) : 2 ≤ p.toList.length := by
  rw [← p.two_mul_semilength_eq_length]
  have := semilength_pos_iff.mpr h
  omega

/-- A nonempty Dyck word starts with an up step. -/
private theorem nonzero_has_prefix_U {p : DyckWord} (hp : p ≠ 0) : [U] <+: p.toList := by
  have he := List.cons_head_tail (DyckWord.toList_ne_nil.mpr hp)
  rw [p.head_eq_U] at he
  exact ⟨p.toList.tail, he⟩

/-- The steps of a nonempty Dyck word split at the first return. -/
private theorem toList_firstReturn {p : DyckWord} (hp : p ≠ 0) :
    p.toList = U :: p.insidePart.toList ++ [D] ++ p.outsidePart.toList :=
  congrArg DyckWord.toList (p.nest_insidePart_add_outsidePart hp).symm

private theorem heights_of_insidePart_eq_zero {p : DyckWord} (hp : p ≠ 0)
    (hi : p.insidePart = 0) :
    dyckStepHeight p.toList 1 = 1 ∧ dyckStepHeight p.toList 2 = 0 := by
  rw [toList_firstReturn hp, hi]
  exact ⟨rfl, rfl⟩

private theorem heights_of_insidePart_ne_zero {p : DyckWord} (hp : p ≠ 0)
    (hi : p.insidePart ≠ 0) :
    dyckStepHeight p.toList 1 = 1 ∧ dyckStepHeight p.toList 2 = 2 := by
  obtain ⟨t, ht⟩ := nonzero_has_prefix_U hi
  rw [toList_firstReturn hp, ← ht]
  exact ⟨rfl, rfl⟩

private theorem dyckStepHeight_eq_zero_of_length_le (p : DyckWord) {j : ℕ}
    (h : p.toList.length ≤ j) : dyckStepHeight p.toList j = 0 := by
  rw [dyckStepHeight_eq, List.take_of_length_le h, p.count_U_eq_count_D]
  simp

private theorem recoversOne_tail (a q : DyckWord) (h : RecoversOne (a.nest + q)) :
    RecoversOne q := by
  intro i hi hd hneg
  let L := a.nest.toList.length
  have hd' : (a.nest.toList ++ q.toList)[L + i]? = some D := by
    rw [List.getElem?_append_right (by omega), show L + i - L = i by omega]
    exact hd
  have hneg' : dyckStepHeight (a.nest.toList ++ q.toList) (L + i + 1) < 1 := by
    rw [dyckStepHeight_append,
      dyckStepHeight_eq_zero_of_length_le a.nest (by dsimp [L]; omega),
      show L + i + 1 - L = i + 1 by omega, zero_add]
    exact hneg
  obtain ⟨j, hj, htime, hend, hpos⟩ := h (L + i) (by
    change L + i + 2 < (a.nest.toList ++ q.toList).length
    rw [List.length_append]
    dsimp [L]
    omega) hd' hneg'
  refine ⟨j - L, by omega, by omega, ?_, ?_⟩
  · change j ≤ (a.nest.toList ++ q.toList).length at hend
    rw [List.length_append] at hend
    dsimp [L] at *
    omega
  · change 1 < dyckStepHeight (a.nest.toList ++ q.toList) j at hpos
    rw [dyckStepHeight_append,
      dyckStepHeight_eq_zero_of_length_le a.nest (by omega), zero_add] at hpos
    exact hpos

private theorem recoversOne_insidePart_ne_zero (a q : DyckWord) (hq : q ≠ 0)
    (h : RecoversOne (a.nest + q)) : q.insidePart ≠ 0 := by
  intro hinside
  let L := a.nest.toList.length
  have hL : 2 ≤ L := nonzero_length_two DyckWord.nest_ne_zero
  have hqL := nonzero_length_two hq
  have hlast : a.nest.toList[L - 1]? = some D := by
    rw [← List.getLast?_eq_getElem?, List.getLast?_eq_some_iff]
    exact ⟨U :: a.toList, rfl⟩
  have hget : (a.nest.toList ++ q.toList)[L - 1]? = some D := by
    rw [List.getElem?_append_left (by omega)]
    exact hlast
  have hheight : dyckStepHeight (a.nest.toList ++ q.toList) (L - 1 + 1) < 1 := by
    rw [show L - 1 + 1 = L by omega, dyckStepHeight_append,
      dyckStepHeight_full a.nest, Nat.sub_self, dyckStepHeight_zero]
    omega
  obtain ⟨j, hj, htime, _, hpos⟩ := h (L - 1) (by
    change L - 1 + 2 < (a.nest.toList ++ q.toList).length
    rw [List.length_append]
    omega) hget hheight
  have hz := heights_of_insidePart_eq_zero hq hinside
  change 1 < dyckStepHeight (a.nest.toList ++ q.toList) j at hpos
  rw [dyckStepHeight_append,
    dyckStepHeight_eq_zero_of_length_le a.nest (by omega), zero_add] at hpos
  rcases (show j = L + 1 ∨ j = L + 2 by omega) with rfl | rfl
  · rw [show L + 1 - L = 1 by omega, hz.1] at hpos
    omega
  · rw [show L + 2 - L = 2 by omega, hz.2] at hpos
    omega

private theorem recoversOne_nest (a : DyckWord) : RecoversOne a.nest := by
  intro i hi _ hneg
  have hpos := nested_height_pos a (j := i + 1) (by omega) (by omega)
  omega

private theorem recoversOne_append (a q : DyckWord) (hq : q ≠ 0)
    (hinside : q.insidePart ≠ 0) (hrec : RecoversOne q) : RecoversOne (a.nest + q) := by
  intro i hi hd hneg
  let L := a.nest.toList.length
  have hL : 2 ≤ L := nonzero_length_two DyckWord.nest_ne_zero
  change i + 2 < (a.nest.toList ++ q.toList).length at hi
  change (a.nest.toList ++ q.toList)[i]? = some D at hd
  change dyckStepHeight (a.nest.toList ++ q.toList) (i + 1) < 1 at hneg
  by_cases hbefore : i + 1 < L
  · rw [dyckStepHeight_append, Nat.sub_eq_zero_of_le hbefore.le,
      dyckStepHeight_zero, add_zero] at hneg
    have hpos := nested_height_pos a (j := i + 1) (by omega) hbefore
    omega
  by_cases hboundary : i + 1 = L
  · have hqL := nonzero_length_two hq
    have hh := (heights_of_insidePart_ne_zero hq hinside).2
    refine ⟨L + 2, by omega, by omega, ?_, ?_⟩
    · change L + 2 ≤ (a.nest.toList ++ q.toList).length
      rw [List.length_append]
      omega
    · change 1 < dyckStepHeight (a.nest.toList ++ q.toList) (L + 2)
      rw [dyckStepHeight_append,
        dyckStepHeight_eq_zero_of_length_le a.nest (by omega),
        show L + 2 - a.nest.toList.length = 2 by dsimp [L]; omega, zero_add, hh]
      omega
  · have hLi : L ≤ i := by omega
    let t := i - L
    have ht : t + 2 < q.toList.length := by
      rw [List.length_append] at hi
      dsimp [t, L]
      omega
    have hdq : q.toList[t]? = some D := by
      rw [List.getElem?_append_right hLi, show i - a.nest.toList.length = t by rfl] at hd
      exact hd
    have hnegq : dyckStepHeight q.toList (t + 1) < 1 := by
      rw [dyckStepHeight_append,
        dyckStepHeight_eq_zero_of_length_le a.nest (by omega), zero_add,
        show i + 1 - a.nest.toList.length = t + 1 by dsimp [t, L]; omega] at hneg
      exact hneg
    obtain ⟨j, hj, htime, hend, hpos⟩ := hrec t ht hdq hnegq
    refine ⟨L + j, by dsimp [t] at hj; omega, by dsimp [t] at htime; omega, ?_, ?_⟩
    · change L + j ≤ (a.nest.toList ++ q.toList).length
      rw [List.length_append]
      dsimp [L]
      omega
    · change 1 < dyckStepHeight (a.nest.toList ++ q.toList) (L + j)
      rw [dyckStepHeight_append,
        dyckStepHeight_eq_zero_of_length_le a.nest (by omega),
        show L + j - a.nest.toList.length = j by dsimp [L]; omega, zero_add]
      exact hpos

private theorem recoversOne_decomp (a q : DyckWord) :
    RecoversOne (a.nest + q) ↔ q = 0 ∨ (q.insidePart ≠ 0 ∧ RecoversOne q) := by
  constructor
  · intro h
    by_cases hq : q = 0
    · exact Or.inl hq
    · exact Or.inr ⟨recoversOne_insidePart_ne_zero a q hq h, recoversOne_tail a q h⟩
  · rintro (rfl | ⟨hinside, hrec⟩)
    · simpa using recoversOne_nest a
    · exact recoversOne_append a q (fun h => hinside (h ▸ DyckWord.insidePart_zero))
        hinside hrec

/-- A nonempty Dyck word satisfies the 1-Naples recovery condition iff its outside part
is hill-free. -/
private theorem recoversOne_iff_hillFree_outside {p : DyckWord} (hp : p ≠ 0) :
    RecoversOne p ↔ HillFree p.outsidePart := by
  conv_lhs => rw [← p.nest_insidePart_add_outsidePart hp, recoversOne_decomp]
  by_cases ho : p.outsidePart = 0
  · simp [ho, hillFree_zero]
  · rw [hillFree_iff ho, recoversOne_iff_hillFree_outside ho]
    simp [ho]
termination_by p.semilength
decreasing_by exact p.semilength_outsidePart_lt hp

/-- A Dyck word of semilength at least two with hill-free outside part ends in two down steps. -/
private theorem suffix_DD_of_hillFree_outside (p : DyckWord) (hlen : 2 ≤ p.semilength)
    (hfree : HillFree p.outsidePart) : [D, D] <:+ p.toList := by
  have hp : p ≠ 0 := semilength_pos_iff.mp (by omega)
  rw [← p.nest_insidePart_add_outsidePart hp]
  by_cases ho : p.outsidePart = 0
  · have hsum := p.semilength_insidePart_add_semilength_outsidePart_add_one hp
    rw [ho, DyckWord.semilength_zero] at hsum
    have hi : p.insidePart ≠ 0 := semilength_pos_iff.mp (by omega)
    have he := List.dropLast_append_getLast (DyckWord.toList_ne_nil.mpr hi)
    rw [p.insidePart.getLast_eq_D] at he
    rw [ho, add_zero]
    refine ⟨U :: p.insidePart.toList.dropLast, ?_⟩
    simpa [DyckWord.nest, List.append_assoc] using congrArg (fun l => U :: (l ++ [D])) he
  · obtain ⟨hi, hf⟩ := (hillFree_iff ho).mp hfree
    have hlen' : 2 ≤ p.outsidePart.semilength := by
      have := semilength_pos_iff.mpr hi
      have := p.outsidePart.semilength_insidePart_add_semilength_outsidePart_add_one ho
      omega
    exact List.suffix_append_of_suffix (suffix_DD_of_hillFree_outside p.outsidePart hlen' hf)
termination_by p.semilength
decreasing_by exact p.semilength_outsidePart_lt hp

private def EligibleOne (n : ℕ) (p : DyckN (n + 1)) : Prop :=
  [U] <+: p.val.toList ∧ [D, D] <:+ p.val.toList ∧
    ∀ i, i + 2 < 2 * (n + 1) → p.val.toList[i]? = some D →
      dyckStepHeight p.val.toList (i + 1) < 1 →
        ∃ j, i + 1 < j ∧ j ≤ i + 1 + 2 ∧ j ≤ 2 * (n + 1) ∧
          (1 : ℤ) < dyckStepHeight p.val.toList j

private theorem eligibleOne_iff_hillFree_outside {n : ℕ} (hn : 1 ≤ n) (p : DyckN (n + 1)) :
    EligibleOne n p ↔ HillFree p.val.outsidePart := by
  have hp := dyckN_succ_ne_zero p
  have hlength : p.val.toList.length = 2 * (n + 1) := by
    rw [← p.val.two_mul_semilength_eq_length, p.property]
  have hrec := recoversOne_iff_hillFree_outside hp
  rw [EligibleOne, ← hlength]
  refine ⟨fun h => hrec.mp h.2.2, fun h => ⟨nonzero_has_prefix_U hp, ?_, hrec.mpr h⟩⟩
  exact suffix_DD_of_hillFree_outside p.val (by rw [p.property]; omega) h

private abbrev EligibleN (n : ℕ) := {p : DyckN (n + 1) // EligibleOne n p}

private noncomputable def eligibleEquivSigma {n : ℕ} (hn : 1 ≤ n) :
    EligibleN n ≃ Σ i : Fin (n + 1), DyckN i.val × HillFreeN (n - i.val) :=
  hillFreeOutsideEquivSigma n 0 (EligibleOne n) fun p => by
    simpa using eligibleOne_iff_hillFree_outside hn p

private def hillFreeCount (n : ℕ) : ℕ := Fintype.card (HillFreeN n)

private theorem hillFreeCount_zero : hillFreeCount 0 = 1 := by
  decide +kernel

private theorem hillFreeCount_succ (n : ℕ) :
    hillFreeCount (n + 1) =
      ∑ i : Fin n, catalan (i.val + 1) * hillFreeCount (n - (i.val + 1)) := by
  rw [hillFreeCount, Fintype.card_congr (hillFreeSuccEquiv n), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan]
  rfl

private theorem hillFreeCount_eq_fineNumber (n : ℕ) :
    (hillFreeCount n : ℚ) = fineNumber n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          rw [hillFreeCount_zero]
          norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
      | succ n =>
          have hc := congrArg (fun k : ℕ => (k : ℚ)) (hillFreeCount_succ n)
          push_cast at hc
          have hs :
              (∑ i : Fin n, (catalan (i.val + 1) : ℚ) *
                (hillFreeCount (n - (i.val + 1)) : ℚ)) = fineCatalanTail n := by
            unfold fineCatalanTail
            apply Finset.sum_congr rfl
            intro i _
            rw [ih (n - (i.val + 1)) (by omega)]
          rw [hc, hs]
          exact (fineNumber_eq_fineCatalanTail n).symm

/-- **Counting ascending $1$-Naples parking functions.** For every natural number $n$, let
$I_{n,1}$ be the number of weakly increasing $1$-Naples parking functions of length $n$. Then
$$I_{n,1} = \sum_{i=0}^{n} C_i \, F(n - i),$$
where $C_i$ is the $i$-th Catalan number and $F$ is the sequence of Fine numbers, indexed so that
$F(0) = 1$ and $F(1) = 0$. This is the convolution of the Catalan and Fine numbers (OEIS A000958).

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 5. -/
public theorem ascendingNaplesCount_one_eq_sum (n : ℕ) :
    (ascendingNaplesCount n 1 : ℚ) =
      ∑ i ∈ Finset.range (n + 1), (catalan i : ℚ) * fineNumber (n - i) := by
  cases n with
  | zero => decide +kernel
  | succ n =>
      classical
      have hn : 1 ≤ n + 1 := by omega
      let s := (Finset.univ : Finset (DyckN (n + 1 + 1))).filter (EligibleOne (n + 1))
      have mem (p : DyckN (n + 1 + 1)) : p ∈ s ↔ EligibleOne (n + 1) p := by
        simp [s]
      let _ : Fintype (EligibleN (n + 1)) := Fintype.subtype s mem
      have hpath := ascendingNaplesCount_eq_card_dyckPath (n := n + 1) (k := 1) hn
      have hpath' : ascendingNaplesCount (n + 1) 1 = s.card := by
        rw [hpath]
        congr 1
        ext p
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, EligibleOne,
          List.replicate_succ, List.replicate_zero, Nat.cast_one]
      have hcard : ascendingNaplesCount (n + 1) 1 = Fintype.card (EligibleN (n + 1)) :=
        hpath'.trans (Fintype.card_of_subtype s mem).symm
      have hnat : ascendingNaplesCount (n + 1) 1 =
          ∑ i : Fin (n + 1 + 1), catalan i.val * hillFreeCount (n + 1 - i.val) := by
        rw [hcard, Fintype.card_congr (eligibleEquivSigma hn), Fintype.card_sigma]
        apply Finset.sum_congr rfl
        intro i _
        rw [Fintype.card_prod, DyckWord.card_dyckWord_semilength_eq_catalan]
        rfl
      calc
        (ascendingNaplesCount (n + 1) 1 : ℚ) =
            ∑ i : Fin (n + 1 + 1),
              (catalan i.val : ℚ) * (hillFreeCount (n + 1 - i.val) : ℚ) := by
                exact_mod_cast hnat
        _ = ∑ i : Fin (n + 1 + 1),
              (catalan i.val : ℚ) * fineNumber (n + 1 - i.val) := by
                apply Finset.sum_congr rfl
                intro i _
                rw [hillFreeCount_eq_fineNumber]
        _ = ∑ i ∈ Finset.range (n + 1 + 1),
              (catalan i : ℚ) * fineNumber (n + 1 - i) := by
                simpa using (Fin.sum_univ_eq_sum_range
                  (fun i => (catalan i : ℚ) * fineNumber (n + 1 - i)) (n + 1 + 1))

end MetaMathlibExt
