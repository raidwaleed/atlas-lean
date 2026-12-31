/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TimetableDesignThreePeriodsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TIMETABLE DESIGN with three work periods belongs to NP

A certificate is a matrix. Each cell gives the single period in which the craftsman works on the
task, or a number at least three for no work. The verifier is a Boolean check on the decoded
instance and matrix, so that `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` applies. It
checks the requirements and availability cell by cell and compares the period with the other
entries in the same row and column. Missing entries default to zero, so even a ragged matrix
specifies a total candidate timetable.

The loops over craftsmen and tasks run over the positions of the two availability lists rather
than up to a possibly enormous binary number on malformed inputs. On well-formed inputs these lists
have one entry for each craftsman and one for each task.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods

open MetaMathlibExt BitstringEncoding
open TimetableDesign
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Table := List (List ℕ)

/-- The entry in row `c`, column `t`, with zero as the default. -/
private def entry (W : Table) (c t : ℕ) : ℕ := (W.getD c []).getD t 0

/-- A working cell requires one period, available to the craftsman and not used elsewhere
in the same row or column. Tasks are always available on a restricted instance. -/
private def Valid (i : TimetableDesignInstance) (W : Table) : Prop :=
  ∀ c < i.2.1, ∀ t < i.2.2.1,
    if entry W c t < 3 then
      entry i.2.2.2.2.2 c t = 1 ∧ entry W c t ∈ i.2.2.2.1.getD c [] ∧
      (∀ u < i.2.2.1, entry W c t = entry W c u → t = u) ∧
      (∀ d < i.2.1, entry W c t = entry W d t → c = d)
    else entry i.2.2.2.2.2 c t = 0

private theorem sound {i : TimetableDesignInstance} {W : Table}
    (hw : RestrictedWellFormed i) (hv : Valid i W) : TimetableDesignFeasible i := by
  obtain ⟨⟨_, _, hT, _⟩, hH, ht, _⟩ := hw
  have work (c : Fin i.2.1) (t : Fin i.2.2.1) (h : Fin i.1) (e : entry W c t = h) :=
    (ite_eq_left (show entry W c t < 3 by rw [e, ← hH]; exact h.isLt)).mp
      (hv c c.isLt t t.isLt)
  refine ⟨fun c t h => decide (entry W c t = h.val), ?_, ?_, ?_, ?_⟩
  · intro c t h he
    have e := of_decide_eq_true he
    have hlt : t.val < i.2.2.2.2.1.length := hT.symm ▸ t.isLt
    rw [List.getD_eq_getElem _ _ hlt]
    exact ⟨e ▸ (work c t h e).2.1, ht _ (List.getElem_mem hlt) h h.isLt⟩
  · intro h c t u ht' hu
    have e := of_decide_eq_true ht'
    exact Fin.ext ((work c t h e).2.2.1 u u.isLt (e.trans (of_decide_eq_true hu).symm))
  · intro h t c d hc hd
    have e := of_decide_eq_true hc
    exact Fin.ext ((work c t h e).2.2.2 d d.isLt (e.trans (of_decide_eq_true hd).symm))
  · intro c t
    have hv' := hv c c.isLt t t.isLt
    change _ = entry _ _ _
    split at hv' <;> rename_i h
    · rw [hv'.1, Finset.card_eq_one]
      refine ⟨⟨entry W c t, lt_of_lt_of_eq h hH.symm⟩, ?_⟩
      ext k
      simp [Fin.ext_iff, eq_comm]
    · rw [hv', Finset.card_eq_zero]
      ext k
      have hne : entry W c t ≠ k.val := by have := k.isLt; omega
      simp [hne]

/-- Write a matrix of periods in row order. -/
private def matrix {m n : ℕ} (g : Fin m → Fin n → ℕ) : Table :=
  List.ofFn fun c => List.ofFn (g c)

private theorem entry_matrix {m n : ℕ} (g : Fin m → Fin n → ℕ) (c : Fin m) (t : Fin n) :
    entry (matrix g) c t = g c t := by
  simp [entry, matrix, c.isLt, t.isLt]

private theorem complete {i : TimetableDesignInstance} (hw : RestrictedWellFormed i)
    (hf : TimetableDesignFeasible i) :
    ∃ g : Fin i.2.1 → Fin i.2.2.1 → ℕ, (∀ c t, g c t ≤ 3) ∧ Valid i (matrix g) := by
  classical
  obtain ⟨⟨_, _, _, _, hR, hr⟩, hH, _, h01⟩ := hw
  obtain ⟨f, ha, ht, hc, hcard⟩ := hf
  let S := fun c t => Finset.univ.filter fun h => f c t h = true
  have hcell (c : Fin i.2.1) (t : Fin i.2.2.1) :
      ∃ k ≤ 3, (if k < 3 then entry i.2.2.2.2.2 c t = 1 else entry i.2.2.2.2.2 c t = 0) ∧
        ∀ h : Fin i.1, k = h.val → f c t h = true := by
    have hcl : c.val < i.2.2.2.2.2.length := by rw [hR]; exact c.isLt
    have hm := List.getElem_mem (l := i.2.2.2.2.2) hcl
    have htl : t.val < i.2.2.2.2.2[c.val].length := by rw [hr _ hm]; exact t.isLt
    have hle : entry i.2.2.2.2.2 c t ≤ 1 := by
      rw [entry, List.getD_eq_getElem _ _ hcl, List.getD_eq_getElem _ _ htl]
      exact h01 _ hm _ (List.getElem_mem htl)
    have he : (S c t).card = entry i.2.2.2.2.2 c t := hcard c t
    rcases Nat.eq_zero_or_pos (entry i.2.2.2.2.2 c t) with hz | hp
    · exact ⟨3, le_rfl, by simpa using hz, fun h e => by have := h.isLt; omega⟩
    · obtain ⟨k, hk⟩ := Finset.card_pos.mp (he.symm ▸ hp : 0 < (S c t).card)
      have hlt : k.val < 3 := k.isLt.trans_eq hH
      refine ⟨k, hlt.le, by rw [ite_eq_left hlt]; omega, fun h e => ?_⟩
      rw [← Fin.ext e]
      exact (Finset.mem_filter.mp hk).2
  choose g hg hspec using hcell
  refine ⟨g, hg, ?_⟩
  intro c hcl t htl
  let a : Fin i.2.1 := ⟨c, hcl⟩
  let b : Fin i.2.2.1 := ⟨t, htl⟩
  rw [show entry (matrix g) c t = g a b from entry_matrix g a b]
  have hs := (hspec a b).1
  split <;> rename_i h
  · let k : Fin i.1 := ⟨g a b, h.trans_eq hH.symm⟩
    have hk := (hspec a b).2 k rfl
    refine ⟨(ite_eq_left h).mp hs, (ha a b k hk).1, ?_, ?_⟩
    · intro u hu e
      let d : Fin i.2.2.1 := ⟨u, hu⟩
      have he : g a d = k.val := (entry_matrix g a d).symm.trans e.symm
      exact congrArg Fin.val (ht k a b d hk ((hspec a d).2 k he))
    · intro d hd e
      let u : Fin i.2.1 := ⟨d, hd⟩
      have he : g u b = k.val := (entry_matrix g u b).symm.trans e.symm
      exact congrArg Fin.val (hc k b a u hk ((hspec u b).2 k he))
  · exact (ite_eq_right h).mp hs

/-! ### The check on decoded instances -/

/-- The test that every entry of every row is below `h`. -/
private def below (h : ℕ) (L : Table) : Bool := L.all fun row => row.all fun k => decide (k < h)

/-- The test that an instance satisfies `RestrictedWellFormed`. -/
private def shape (i : TimetableDesignInstance) : Bool :=
  decide (i.1 = 3) && decide (i.2.2.2.1.length = i.2.1) && below 3 i.2.2.2.1 &&
    decide (i.2.2.2.2.1.length = i.2.2.1) && below 3 i.2.2.2.2.1 &&
    decide (i.2.2.2.2.2.length = i.2.1) &&
    (i.2.2.2.2.2.all fun row => decide (row.length = i.2.2.1)) &&
    (i.2.2.2.2.1.all fun b => (List.range 3).all fun h => decide (h ∈ b)) &&
    below 2 i.2.2.2.2.2

/-- The verifier: the test that the instance satisfies `RestrictedWellFormed` and that the cells of
the matrix, at the positions of the two availability lists, pass the test of `Valid`. -/
private def check (z : TimetableDesignInstance × Table) : Bool :=
  shape z.1 && (List.range z.1.2.2.2.1.length).all fun c =>
    (List.range z.1.2.2.2.2.1.length).all fun t =>
      if entry z.2 c t < 3 then
        decide (entry z.1.2.2.2.2.2 c t = 1) && decide (entry z.2 c t ∈ z.1.2.2.2.1.getD c []) &&
        ((List.range z.1.2.2.2.2.1.length).all fun u =>
          !decide (entry z.2 c t = entry z.2 c u) || decide (t = u)) &&
        (List.range z.1.2.2.2.1.length).all fun d =>
          !decide (entry z.2 c t = entry z.2 d t) || decide (c = d)
      else decide (entry z.1.2.2.2.2.2 c t = 0)

private theorem shape_iff (i : TimetableDesignInstance) :
    shape i = true ↔ RestrictedWellFormed i := by
  obtain ⟨h, m, n, a, b, r⟩ := i
  by_cases e : h = 3 <;>
    simp [shape, below, RestrictedWellFormed, WellFormed, e, and_assoc, Nat.lt_succ_iff]

private theorem check_iff (i : TimetableDesignInstance) (W : Table) :
    check (i, W) = true ↔ RestrictedWellFormed i ∧ Valid i W := by
  rw [check, Bool.and_eq_true, shape_iff]
  refine and_congr_right fun hw => ?_
  rw [hw.1.1, hw.1.2.2.1]
  simp only [Valid, List.all_eq_true, List.mem_range]
  refine forall₂_congr fun c _ => forall₂_congr fun t _ => ?_
  split <;> simp [and_assoc, or_iff_not_imp_left]

private theorem polyRaw_check : PolyRaw check := by
  unfold check shape below entry
  fun_prop

/-! ### Certificate length and membership -/

/-- If an instance satisfies `RestrictedWellFormed`, a matrix of entries at most three with one row
for each craftsman and one column for each task has an encoding of at most `n (10 n + 1)` bits,
where `n` is the length of the canonical encoding of the instance. -/
private theorem length_matrix_le {i : TimetableDesignInstance} (hw : RestrictedWellFormed i)
    {g : Fin i.2.1 → Fin i.2.2.1 → ℕ} (hg : ∀ c t, g c t ≤ 3) :
    (bitEncode (matrix g)).length ≤
      (bitEncode i).length * (10 * (bitEncode i).length + 1) := by
  obtain ⟨h, m, n, A, B, R⟩ := i
  obtain ⟨⟨ha, -, hb, -⟩, -⟩ := hw
  dsimp only at ha hb g
  have hA := PolyRaw.length_le_encode_list A
  have hB := PolyRaw.length_le_encode_list B
  set N := (bitEncode (h, m, n, A, B, R)).length with hN
  simp only [PolyRaw.length_encode_prod] at hN
  refine (PolyRaw.length_encode_list_le _ (N * 5) fun row hrow => ?_).trans
    (Nat.mul_le_mul (by simp [matrix]; omega) (by omega))
  obtain ⟨c, rfl⟩ := List.mem_ofFn.mp hrow
  refine (PolyRaw.length_encode_list_le _ 2 fun k hk => ?_).trans
    (Nat.mul_le_mul_right 5 (by simp; omega))
  obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hk
  exact PolyRaw.length_encode_nat_mono (hg c t)

/-- **TIMETABLE DESIGN belongs to NP with `|H| = 3`, `A(t) = H` for every task, and `R(c, t) ∈ {0,
1}`.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem timetableDesignThreePeriods_mem_NP :
    timetableDesignThreePeriodsDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  refine mem_NP_of_polyRaw (P := fun i => RestrictedWellFormed i ∧ TimetableDesignFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod hc (polyCanonical_prod hc hc)))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hd (polyDecodable_prod hd hd)))))
    hc hd (fun x => ?_) polyRaw_check (fun i W h => ?_) (.X * (10 * .X + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases hx : bitDecode (α := TimetableDesignInstance) x <;>
      simp [timetableDesignThreePeriodsDec, hx]
  · obtain ⟨hw, hv⟩ := (check_iff i W).mp h
    exact ⟨hw, sound hw hv⟩
  · obtain ⟨g, hg, hv⟩ := complete hw hf
    exact ⟨matrix g, (check_iff i _).mpr ⟨hw, hv⟩, by simpa using length_matrix_le hw hg⟩

end MetaMathlibExt.Complexity.NPComplete.TimetableDesignThreePeriods
