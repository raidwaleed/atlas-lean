/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DVectorCoveringDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ProductComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Tactic.Linarith

/-!
# D-VECTOR COVERING belongs to NP

Number the covered bins first. A certificate supplies a bin label for each vector, a common
positive denominator `D`, and a table indexed by the first `K` bins and the `d` coordinates.
Each cell lists one contribution per vector, zero outside the bin. Cross multiplication checks
that a contribution is at most `D` times the component. The cell must sum to at least `D`.

The product of all denominators has polynomial bit length and allows exact contributions.
The table carries its own indices: the verifier checks for zero and successive indices rather
than looping up to an unchecked binary bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DVectorCovering

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := DVectorCoveringInstance
private abbrev Table (α : Type) := List (ℕ × α)
private abbrev Cert := ℕ × List ℕ × Table (Table (List ℕ))

private def Indexed {α : Type} (n : ℕ) (xs : Table α) : Prop :=
  (∃ r ∈ xs, r.1 = 0) ∧ ∀ r ∈ xs, r.1 + 1 = n ∨ ∃ u ∈ xs, u.1 = r.1 + 1

private theorem Indexed.get {α : Type} {n : ℕ} {xs : Table α} (h : Indexed n xs)
    {k : ℕ} (hk : k < n) : ∃ a, (k, a) ∈ xs := by
  induction k with
  | zero =>
    obtain ⟨⟨j, a⟩, ha, hj⟩ := h.1
    exact ⟨a, hj ▸ ha⟩
  | succ k ih =>
    obtain ⟨a, ha⟩ := ih (by omega)
    obtain ⟨⟨j, b⟩, hb, hj⟩ := (h.2 _ ha).resolve_left (ne_of_lt hk)
    exact ⟨b, hj ▸ hb⟩

private def table {α : Type} (n : ℕ) (f : ℕ → α) : Table α :=
  (List.range n).map fun k => (k, f k)

private theorem indexed_table {α : Type} {n : ℕ} (hn : 0 < n) (f : ℕ → α) :
    Indexed n (table n f) := by
  simp only [Indexed, table, List.mem_map, List.mem_range, exists_exists_and_eq_and,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact ⟨⟨0, hn, rfl⟩, fun j hj => or_iff_not_imp_left.mpr fun h => ⟨j + 1, by omega, rfl⟩⟩

private def Cell (i : Inst) (D : ℕ) (labels : List ℕ) (s t : ℕ) (ws : List ℕ) : Prop :=
  D ≤ ws.sum ∧ List.Forall₂ (fun l w => l = s ∨ w = 0) labels ws ∧
    List.Forall₂ (fun x w => w * (x.getD t (0, 1)).2 ≤ D * (x.getD t (0, 1)).1) i.2.1 ws

private def Valid (i : Inst) (c : Cert) : Prop :=
  WellFormed i ∧ 0 < c.1 ∧ Indexed i.2.2 c.2.2 ∧
    ∀ r ∈ c.2.2, Indexed i.1 r.2 ∧ ∀ u ∈ r.2, Cell i c.1 c.2.1 r.1 u.1 u.2

private theorem part_mem {i : Inst} (hw : WellFormed i) (j : Fin i.2.1.length)
    {t : ℕ} (ht : t < i.1) : (i.2.1.get j).getD t (0, 1) ∈ i.2.1.get j := by
  have hl := (hw.2.1 _ (List.get_mem i.2.1 j)).1
  rw [List.getD_eq_getElem _ _ (hl.symm ▸ ht)]
  exact List.getElem_mem _

/-! ### A passing table covers the first `K` bins -/

private theorem cell_sound {i : Inst} (hw : WellFormed i) {D : ℕ} (hd : 0 < D)
    {ls : List ℕ} {s t : ℕ} {ws : List ℕ} (ht : t < i.1) (h : Cell i D ls s t ws) :
    1 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin i.2.1.length => ls.getD j.val 0 = s),
      component i j t := by
  obtain ⟨hs, hl, hx⟩ := h
  have len := hx.length_eq
  let w := fun j : Fin i.2.1.length => ws[j.val]'(len ▸ j.isLt)
  have he : List.ofFn w = ws := by
    apply List.ext_getElem (by simp [len])
    intro k hk hk'
    simp [w]
  have hsum : (D : ℚ) ≤ ∑ j, (w j : ℚ) := by
    rw [← Nat.cast_sum, ← List.sum_ofFn, he]
    exact_mod_cast hs
  apply (mul_le_mul_iff_right₀ (show (0 : ℚ) < D by exact_mod_cast hd)).mp
  rw [mul_one, Finset.sum_filter, Finset.mul_sum]
  refine hsum.trans (Finset.sum_le_sum fun j _ => ?_)
  have hj : j.val < ws.length := len ▸ j.isLt
  have hj' : j.val < ls.length := hl.length_eq.symm ▸ hj
  rw [List.getD_eq_getElem _ _ hj']
  split
  · have hp := ((hw.2.1 _ (List.get_mem _ j)).2 _ (part_mem hw j ht)).1
    unfold component toRat
    rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hp)]
    exact_mod_cast hx.get j.isLt hj
  · rename_i hne
    have hz : w j = 0 := (hl.get hj' hj).resolve_left hne
    simp [hz]

private theorem sound {i : Inst} {c : Cert} (h : Valid i c) :
    WellFormed i ∧ DVectorCoveringFeasible i := by
  classical
  obtain ⟨hw, hd, hi, hr⟩ := h
  -- Pool labels outside the first `K` bins in one extra bin.
  let f (j : Fin i.2.1.length) : Fin (i.2.2 + 1) :=
    ⟨min (c.2.1.getD j.val 0) i.2.2, Nat.lt_succ_of_le (min_le_right _ _)⟩
  refine ⟨hw, i.2.2 + 1, f, ?_⟩
  let e := fun s : Fin i.2.2 => s.castSucc
  have hcard : (Finset.univ.image e).card = i.2.2 := by
    rw [Finset.card_image_of_injective _ (Fin.castSucc_injective _), Finset.card_univ,
      Fintype.card_fin]
  apply hcard.ge.trans
  apply Finset.card_le_card
  intro b hb
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hb
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t ht => ?_⟩
  obtain ⟨row, hrow⟩ := hi.get s.isLt
  obtain ⟨htab, hc⟩ := hr _ hrow
  obtain ⟨ws, hws⟩ := htab.get ht
  have hf : ∀ j, f j = e s ↔ c.2.1.getD j.val 0 = s.val := by
    intro j
    rw [Fin.ext_iff]
    change min _ i.2.2 = s.val ↔ _
    omega
  simp only [hf]
  exact cell_sound hw hd ht (hc _ hws)

/-! ### Compressing arbitrary partitions -/

private theorem number_bins {i : Inst} (hw : WellFormed i) (hf : DVectorCoveringFeasible i) :
    i.2.2 ≤ i.2.1.length ∧ ∃ f : Fin i.2.1.length → ℕ, (∀ j, f j ≤ i.2.1.length) ∧
      ∀ s < i.2.2, IsUnitCover i (Finset.univ.filter fun j => f j = s) := by
  classical
  obtain ⟨m, g, hk⟩ := hf
  let good := Finset.univ.filter fun b : Fin m =>
    IsUnitCover i (Finset.univ.filter fun j => g j = b)
  have hsub : good ⊆ Finset.univ.image g := by
    intro b hb
    by_contra h
    have he : (Finset.univ.filter fun j => g j = b) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      exact fun hj => h (Finset.mem_image.mpr ⟨j, hj⟩)
    have := (Finset.mem_filter.mp hb).2 0 hw.1
    rw [he, Finset.sum_empty] at this
    exact not_le_of_gt zero_lt_one this
  have hcard : good.card ≤ i.2.1.length :=
    (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  let e : good ≃ Fin good.card := good.equivFin
  let f := fun j => if h : g j ∈ good then (e ⟨g j, h⟩).val else good.card
  refine ⟨hk.trans hcard, f, fun j => ?_, fun s hs => ?_⟩
  · unfold f
    split
    · exact (Fin.isLt _).le.trans hcard
    · exact hcard
  · let b := e.symm ⟨s, hs.trans_le hk⟩
    have he : (Finset.univ.filter fun j => f j = s) =
        (Finset.univ.filter fun j => g j = b.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      split
      · rename_i h
        change (e ⟨g j, h⟩).val = (⟨s, hs.trans_le hk⟩ : Fin good.card).val ↔ _
        rw [← Fin.ext_iff, ← Equiv.eq_symm_apply, Subtype.ext_iff]
      · rename_i h
        exact iff_of_false (ne_of_gt (hs.trans_le hk)) (fun hj => h (hj.symm ▸ b.property))
    rw [he]
    exact (Finset.mem_filter.mp b.property).2

/-! ### Clearing denominators with a linear number of bits -/

private theorem prod_bound (qs : List (ℕ × ℕ)) :
    (qs.map Prod.snd).prod ≤ 2 ^ (qs.map fun q => q.2.size).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, pow_add]
    exact Nat.mul_le_mul (Nat.size_le.mp le_rfl).le ih

private theorem denominator {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) : ∃ D : ℕ, 0 < D ∧ D.size ≤ x.length + 1 ∧
      ∀ v ∈ i.2.1, ∀ q ∈ v, ∃ w ≤ D, w * q.2 = D * q.1 := by
  let qs := i.2.1.flatten
  let D := (qs.map Prod.snd).prod
  have hq : ∀ q ∈ qs, 0 < q.2 := by
    intro q h
    obtain ⟨v, hv, hq⟩ := List.mem_flatten.mp h
    exact ((hw.2.1 v hv).2 q hq).1
  have hpos : 0 < D := List.prod_pos fun n hn => by
    obtain ⟨q, h, rfl⟩ := List.mem_map.mp hn
    exact hq q h
  refine ⟨D, hpos, ?_, fun v hv q h => ?_⟩
  · let width := fun q : ℕ × ℕ => q.2.size
    have hwidth : ∀ b q, bitDecode b = some q → width q ≤ b.length := by
      rintro b ⟨a, c⟩ h
      obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts h
      have hm := Cslib.Complexity.FramedCNF.length_normalizeNat_le r
      rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        BinaryNatEncoding.length_encodeNat, Option.some.inj hr] at hm
      simp only [width, List.length_append, length_delimit]
      omega
    have hv := (decode_pair_fields (decode_pair_fields hx).2).1
    have h := sum_le_of_decode (fun v => (v.map width).sum)
      (fun _ _ h => sum_le_of_decode width hwidth h) hv
    have he : (qs.map width).sum ≤ x.length := by
      rw [show qs = i.2.1.flatten from rfl, List.map_flatten, List.sum_flatten, List.map_map]
      exact h.trans ((show (firstFrame (afterFrame x)).length ≤ (afterFrame x).length by
        have := length_frames (afterFrame x); omega).trans (length_afterFrame_le x))
    have hd : D ≤ 2 ^ x.length := (prod_bound qs).trans (Nat.pow_le_pow_right (by decide) he)
    exact (Nat.size_le_size hd).trans (Nat.size_pow.le)
  · have hm : q.2 ∈ qs.map Prod.snd :=
      List.mem_map_of_mem (f := Prod.snd) (List.mem_flatten.mpr ⟨v, hv, h⟩)
    obtain ⟨a, ha⟩ := List.dvd_prod hm
    have he : D = q.2 * a := ha
    refine ⟨q.1 * a, he ▸ ?_, ?_⟩
    · exact Nat.mul_le_mul_right _ ((hw.2.1 v hv).2 q h).2
    · rw [he]; ac_rfl

private theorem cell_complete {i : Inst} (hw : WellFormed i) {D : ℕ}
    (hd : ∀ v ∈ i.2.1, ∀ q ∈ v, ∃ w ≤ D, w * q.2 = D * q.1)
    (f : Fin i.2.1.length → ℕ) {s t : ℕ} (ht : t < i.1)
    (hs : IsUnitCover i (Finset.univ.filter fun j => f j = s)) :
    ∃ ws : List ℕ, Cell i D (List.ofFn f) s t ws ∧ ws.length = i.2.1.length ∧
      ∀ w ∈ ws, w ≤ D := by
  let q := fun j : Fin i.2.1.length => (i.2.1.get j).getD t (0, 1)
  choose a ha he using fun j => hd _ (List.get_mem i.2.1 j) (q j) (part_mem hw j ht)
  let w := fun j => if f j = s then a j else 0
  refine ⟨List.ofFn w, ⟨?_, ?_, ?_⟩, List.length_ofFn, ?_⟩
  · have h := mul_le_mul_of_nonneg_left (hs t ht) (Nat.cast_nonneg (α := ℚ) D)
    rw [mul_one, Finset.sum_filter, Finset.mul_sum] at h
    rw [List.sum_ofFn]
    suffices (D : ℚ) ≤ ∑ j, (w j : ℚ) by exact_mod_cast this
    refine h.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
    by_cases hj : f j = s
    · have hp : 0 < (q j).2 := ((hw.2.1 _ (List.get_mem _ j)).2 _ (part_mem hw j ht)).1
      simp only [hj, ↓reduceIte, w]
      change (D : ℚ) * ((q j).1 / ((q j).2 : ℚ)) = a j
      rw [← mul_div_assoc, div_eq_iff (by exact_mod_cast hp.ne')]
      exact_mod_cast (he j).symm
    · simp [hj, w]
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun k hk hk' => ?_⟩
    rw [List.get_ofFn, List.get_ofFn]
    unfold w
    split
    · exact Or.inl (by assumption)
    · exact Or.inr rfl
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun k hk hk' => ?_⟩
    rw [List.get_ofFn]
    unfold w
    split
    · exact (he ⟨k, hk⟩).le
    · simp
  · intro b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
    unfold w
    split
    · exact ha j
    · exact Nat.zero_le _

/-! ### The size of the canonical table -/

private theorem table_length {α : Type} [BitstringEncoding α] {n N B : ℕ} (f : ℕ → α)
    (hn : n ≤ N) (hb : ∀ k < n, (bitEncode (f k)).length ≤ B) :
    (bitEncode (table n f)).length ≤ N * (2 * (2 * N + 1 + B) + 1) := by
  have aux (l : List ℕ) (h : ∀ k ∈ l, k < n) :
      (bitEncode (l.map fun k => (k, f k))).length ≤ l.length * (2 * (2 * N + 1 + B) + 1) := by
    induction l with
    | nil => rw [List.length_nil, zero_mul]; exact le_rfl
    | cons k l ih =>
      obtain ⟨hk, hl⟩ := List.forall_mem_cons.mp h
      have hs : k.size ≤ N := Nat.size_le.mpr ((hk.trans_le hn).trans Nat.lt_two_pow_self)
      have := hb k hk
      have ht := ih hl
      change (delimit (delimit (bitEncode k) ++ bitEncode (f k)) ++
        bitEncode (l.map fun k => (k, f k))).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        List.length_cons, Nat.succ_mul l.length]
      omega
  exact (aux (List.range n) fun _ h => List.mem_range.mp h).trans
    (Nat.mul_le_mul_right _ (by simpa))

private theorem complete {i : Inst} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : DVectorCoveringFeasible i) :
    ∃ c : Cert, Valid i c ∧ (bitEncode c).length ≤ 60 * (x.length + 1) ^ 4 := by
  obtain ⟨hk, f, hf, hs⟩ := number_bins hw hf
  obtain ⟨D, hd, hsize, hscale⟩ := denominator hx hw
  let N := x.length + 1
  have hn : i.2.1.length < N := Nat.lt_succ_of_le (decoded_middle_list_length_le hx)
  have hdim : i.1 ≤ N := by
    let j : Fin i.2.1.length := ⟨0, hw.2.2.trans_le hk⟩
    have hv := (decode_pair_fields (decode_pair_fields hx).2).1
    have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h) hv
    have hl := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) (List.get_mem i.2.1 j))
    rw [← (hw.2.1 _ (List.get_mem i.2.1 j)).1]
    refine hl.trans (h.trans ?_)
    have := length_frames (afterFrame x)
    have := length_afterFrame_le x
    unfold N
    omega
  have hex (s t : ℕ) : ∃ ws : List ℕ, s < i.2.2 → t < i.1 →
      Cell i D (List.ofFn f) s t ws ∧ (bitEncode ws).length ≤ N * (2 * N + 1) := by
    by_cases h : s < i.2.2 ∧ t < i.1
    · obtain ⟨ws, hc, hl, hb⟩ := cell_complete hw hscale f h.2 (hs s h.1)
      refine ⟨ws, fun _ _ => ⟨hc, ?_⟩⟩
      exact (list_nat_encode_length_le ws N fun w hw =>
        (Nat.size_le_size (hb w hw)).trans hsize).trans (Nat.mul_le_mul_right _ (hl.trans_le hn.le))
    · exact ⟨[], fun hs ht => (h ⟨hs, ht⟩).elim⟩
  choose cells hc using hex
  let rows := fun s => table i.1 (cells s)
  refine ⟨(D, List.ofFn f, table i.2.2 rows),
    ⟨hw, hd, indexed_table hw.2.2 rows, ?_⟩, ?_⟩
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    refine ⟨indexed_table hw.1 (cells s), fun u hu => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hu
    exact (hc s t (List.mem_range.mp hs) (List.mem_range.mp ht)).1
  · have hl := bounded_nat_list_encode_length_le (List.ofFn f) N
      (by simpa using hn.le) (fun l h => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
        exact (hf j).trans_lt hn)
    have ht := table_length rows (hk.trans hn.le) (fun s hs =>
      table_length (cells s) hdim (fun t ht => (hc s t hs ht).2))
    change (delimit (bitEncode D) ++ (delimit (bitEncode (List.ofFn f)) ++
      bitEncode (table i.2.2 rows))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    unfold N at hl ht
    linarith only [ht, hl, hsize, Nat.zero_le x.length, Nat.zero_le (x.length ^ 2),
      Nat.zero_le (x.length ^ 3), Nat.zero_le (x.length ^ 4)]

/-! ### Checking the table indices on raw strings -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Bits := List Bool

private theorem all_iff {α : Type} [BitstringEncoding α] {b c : Bits} {xs : List α}
    {P : Bits → Bits → Bool} {Q : α → Prop} (hx : bitDecode b = some xs)
    (h : ∀ y a, bitDecode y = some a → (P c y = true ↔ Q a)) :
    allF P c b = true ↔ ∀ a ∈ xs, Q a := by
  classical
  rw [allF_decode (Q := fun a => decide (Q a)) hx (fun y a hy =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h y a hy))]
  simp

private theorem both_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {b d c : Bits} {xs : List α} {ys : List β}
    {P : Bits → Bits → Bits → Bool} {Q : α → β → Prop}
    (hx : bitDecode b = some xs) (hy : bitDecode d = some ys)
    (h : ∀ x y a b, bitDecode x = some a → bitDecode y = some b → (P c x y = true ↔ Q a b)) :
    all2 P c b d = true ↔ List.Forall₂ Q xs ys := by
  classical
  rw [all2_decode (Q := fun a b => decide (Q a b)) hx hy (fun x y a b ha hb =>
    Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h x y a b ha hb))]
  simp [List.forall₂_iff_zip, Prod.forall]

private def hasIndex (k xs : Bits) : Bool :=
  anyF (fun j r => decide (decodeNat (firstFrame r) = decodeNat j)) k xs

private def successor (x : Bits) := encodeNat (decodeNat x + 1)

private def nextOK (c r : Bits) : Bool :=
  let j := successor (firstFrame r)
  decide (decodeNat j = decodeNat (firstFrame c)) || hasIndex j (afterFrame c)

private def indices (n xs : Bits) : Bool := hasIndex [] xs && allF nextOK (delimit n ++ xs) xs

private theorem hasIndex_iff {α : Type} [BitstringEncoding α] {b : Bits} {xs : Table α}
    (hx : bitDecode b = some xs) (k : Bits) :
    hasIndex k b = true ↔ ∃ r ∈ xs, r.1 = decodeNat k := by
  unfold hasIndex
  rw [anyF_decode (Q := fun r => decide (r.1 = decodeNat k)) hx (fun _ _ h => by
    rw [Option.some.inj (decode_pair_fields h).1])]
  simp

private theorem indices_iff {α : Type} [BitstringEncoding α] {b : Bits} {xs : Table α}
    (hx : bitDecode b = some xs) (n : Bits) : indices n b = true ↔ Indexed (decodeNat n) xs := by
  rw [indices, Bool.and_eq_true, hasIndex_iff hx, Indexed]
  refine and_congr Iff.rfl (all_iff hx ?_)
  intro y a ha
  simp only [nextOK, firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, hasIndex_iff hx,
    decide_eq_true_eq, successor, decode_encodeNat, Option.some.inj (decode_pair_fields ha).1]

private theorem polyHasIndex {k xs : Bits → Bits} (hk : IsPolyTime k) (hx : IsPolyTime xs) :
    IsPolyTime fun s => hasIndex (k s) (xs s) :=
  polyAnyF (P := fun j r => decide (decodeNat (firstFrame r) = decodeNat j))
    (polyNatEq (polyAfterFrame.comp polyFirstFrame) polyFirstFrame) hk hx

private theorem polyIndices {n xs : Bits → Bits} (hn : IsPolyTime n) (hx : IsPolyTime xs) :
    IsPolyTime fun s => indices (n s) (xs s) := by
  have hj : IsPolyTime fun s => successor (firstFrame (afterFrame s)) :=
    polyEncodeAdd (polyAfterFrame.comp polyFirstFrame) (polyConst [true])
  have hnext : IsPolyTime fun s => nextOK (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq hj (polyFirstFrame.comp polyFirstFrame))
      (polyHasIndex hj (polyFirstFrame.comp polyAfterFrame))
  exact combine Bool.and (polyHasIndex (polyConst []) hx) (polyAllF hnext (polyPack hn hx) hx)

/-! ### Testing the entries and their totals -/

private def validPair (_ q : Bits) : Bool :=
  decide (0 < decodeNat (afterFrame q)) &&
    !decide (decodeNat (afterFrame q) < decodeNat (firstFrame q))

private def validVector (d v : Bits) : Bool := frameCountEq d v && allF validPair [] v

private def marked (s l w : Bits) : Bool :=
  decide (decodeNat l = decodeNat s) || decide (decodeNat w = 0)

private def entry (t v : Bits) : Bits :=
  if frameLt t v then frameAt t v else bitEncode ((0, 1) : ℕ × ℕ)

private def within (c v w : Bits) : Bool :=
  let q := entry (afterFrame c) v
  decide (decodeNat w * decodeNat (afterFrame q) ≤
    decodeNat (firstFrame c) * decodeNat (firstFrame q))

-- The PARTITION reduction puts the sum of the input list in its first frame.
private def total (ws : Bits) := firstFrame (Partition.reduceToSubsetSum ws)

private def checkCell (D labels vs s u : Bits) : Bool :=
  let ws := afterFrame u
  !decide (decodeNat (total ws) < decodeNat D) &&
    (all2 marked s labels ws && all2 within (delimit D ++ firstFrame u) vs ws)

private theorem vectors_iff {vs : Bits} {V : List (List (ℕ × ℕ))} (hv : bitDecode vs = some V)
    (d : Bits) : allF validVector d vs = true ↔
      ∀ v ∈ V, v.length = decodeNat d ∧ ∀ q ∈ v, 0 < q.2 ∧ q.1 ≤ q.2 := by
  refine all_iff hv fun b v h => ?_
  rw [validVector, Bool.and_eq_true, frameCountEq_decode h, decide_eq_true_eq]
  refine and_congr Iff.rfl (all_iff h ?_)
  intro p q hq
  obtain ⟨h₁, h₂⟩ := decode_pair_fields hq
  simp [validPair, Option.some.inj h₁, Option.some.inj h₂]

private theorem entry_decode {v : Bits} {V : List (ℕ × ℕ)} (hv : bitDecode v = some V)
    (t : Bits) : bitDecode (entry t v) = some (V.getD (decodeNat t) (0, 1)) := by
  simp only [entry, frameLt_decode hv, decide_eq_true_eq]
  split
  · rename_i ht
    rw [List.getD_eq_getElem _ _ ht]
    exact frameAt_decode hv ht
  · rename_i ht
    simp [List.getD, List.getElem?_eq_none (not_lt.mp ht), bitDecode_bitEncode]

private theorem cell_iff {i : Inst} {ls : List ℕ} {vs labels u : Bits} {p : ℕ × List ℕ}
    (hv : bitDecode vs = some i.2.1) (hl : bitDecode labels = some ls)
    (hu : bitDecode u = some p) (D s : Bits) :
    checkCell D labels vs s u = true ↔ Cell i (decodeNat D) ls (decodeNat s) p.1 p.2 := by
  obtain ⟨ht, hw⟩ := decode_pair_fields hu
  have hsum : decodeNat (total (afterFrame u)) = p.2.sum := by
    simp only [total, Partition.reduceToSubsetSum, hw, Cslib.Complexity.Karp.encodeSS,
      firstFrame_delimit, decode_encodeNat]
  simp only [checkCell, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    not_lt, hsum, Cell]
  refine and_congr Iff.rfl (and_congr (both_iff hl hw ?_) (both_iff hv hw ?_))
  · intro l w a b ha hb
    simp [marked, Option.some.inj ha, Option.some.inj hb]
  · intro x w v b hx hb
    obtain ⟨hn, hd⟩ := decode_pair_fields (entry_decode hx (firstFrame u))
    simp only [within, afterFrame_delimit, firstFrame_delimit, decide_eq_true_eq,
      Option.some.inj hb, Option.some.inj hn, Option.some.inj hd, Option.some.inj ht]
    rfl

-- Row contexts start with the dimension; column contexts start with the bin label.
-- Both have the same suffix: the denominator, the labels and the vectors.
private def columnOK (c u : Bits) : Bool :=
  checkCell (firstFrame (afterFrame c)) (firstFrame (afterFrame (afterFrame c)))
    (afterFrame (afterFrame (afterFrame c))) (firstFrame c) u

private def rowOK (c r : Bits) : Bool :=
  indices (firstFrame c) (afterFrame r) &&
    allF columnOK (delimit (firstFrame r) ++ afterFrame c) (afterFrame r)

private def verify (p : Bits × Bits) : Bool :=
  let d := firstFrame p.1
  let vs := firstFrame (afterFrame p.1)
  let k := afterFrame (afterFrame p.1)
  let D := firstFrame p.2
  let ls := firstFrame (afterFrame p.2)
  let rows := afterFrame (afterFrame p.2)
  (bitDecode (α := Inst) p.1).isSome && (bitDecode (α := Cert) p.2).isSome &&
    ((decide (0 < decodeNat d) && (allF validVector d vs && decide (0 < decodeNat k))) &&
      (decide (0 < decodeNat D) && (indices k rows &&
        allF rowOK (delimit d ++ (delimit D ++ (delimit ls ++ vs))) rows)))

private theorem verify_iff {x w : Bits} {i : Inst} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ Valid i c := by
  obtain ⟨hd, hi⟩ := decode_pair_fields hx
  obtain ⟨hv, hk⟩ := decode_pair_fields hi
  obtain ⟨hD, hc⟩ := decode_pair_fields hw
  obtain ⟨hl, hr⟩ := decode_pair_fields hc
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and, decide_eq_true_eq,
    vectors_iff hv, indices_iff hr, Option.some.inj hd, Option.some.inj hk, Option.some.inj hD,
    Valid, WellFormed]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (all_iff hr ?_)))
  intro b r h
  obtain ⟨hs, ht⟩ := decode_pair_fields h
  simp only [rowOK, firstFrame_delimit, afterFrame_delimit, Bool.and_eq_true,
    indices_iff ht, Option.some.inj hd]
  refine and_congr Iff.rfl (all_iff ht ?_)
  intro y u hu
  simp only [columnOK, firstFrame_delimit, afterFrame_delimit, cell_iff (i := i) hv hl hu,
    Option.some.inj hD, Option.some.inj hs]

private theorem polyVector : IsPolyTime fun s => validVector (firstFrame s) (afterFrame s) := by
  have hn := polyAfterFrame.comp polyFirstFrame
  have hd := polyAfterFrame.comp polyAfterFrame
  have hp : IsPolyTime fun s => validPair (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (polyConst []) hd) (polyNotB (polyNatLt hd hn))
  exact combine Bool.and (polyFrameCountEq polyFirstFrame polyAfterFrame)
    (polyAllF hp (polyConst []) polyAfterFrame)

private theorem polyColumn : IsPolyTime fun s => columnOK (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hm : IsPolyTime fun s => marked (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatEq (A.comp F) F) (polyNatEq (A.comp A) (polyConst []))
  have ht := F.comp A
  have hv := A.comp F
  have hq := polyIte (polyFrameLt ht hv) (polyFrameAt ht hv)
    (polyConst (bitEncode ((0, 1) : ℕ × ℕ)))
  have hp : IsPolyTime fun s => within (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatMulLe (A.comp A) (hq.comp A) (F.comp F) (hq.comp F)
  have hD := ht.comp F
  have hdata := ht.comp A
  have hw := A.comp A
  have hsum : IsPolyTime total := Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp F
  exact combine Bool.and (polyNotB (polyNatLt (hw.comp hsum) hD))
    (combine Bool.and (polyAll2 hm (F.comp F) (hdata.comp F) hw)
      (polyAll2 hp (polyPack hD hv) (hdata.comp A) hw))

private theorem polyVerify : IsPolyTime verify := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hrow : IsPolyTime fun s => rowOK (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyIndices (F.comp F) (A.comp A))
      (polyAllF polyColumn (polyPack (A.comp F) (F.comp A)) (A.comp A))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := F.comp hu
  have hw := A.comp hu
  have hnat := polyDecodable_nat
  have htable {α : Type} [BitstringEncoding α] (h : PolyDecodable α) :=
    polyDecodable_list (polyDecodable_prod hnat h)
  have hi := polyDecodable_prod hnat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod hnat hnat))) hnat)
  have hc := polyDecodable_prod hnat (polyDecodable_prod (polyDecodable_list hnat)
    (htable (htable (polyDecodable_list hnat))))
  have hd := hx.comp F
  have hv := (hx.comp A).comp F
  have hk := (hx.comp A).comp A
  have hD := hw.comp F
  have hl := (hw.comp A).comp F
  have hr := (hw.comp A).comp A
  have zero := polyConst []
  have hwf := combine Bool.and (polyNatLt zero hd)
    (combine Bool.and (polyAllF polyVector hd hv) (polyNatLt zero hk))
  have hrows := polyAllF hrow (polyPack hd (polyPack hD (polyPack hl hv))) hr
  have hcert := combine Bool.and (polyNatLt zero hD) (combine Bool.and (polyIndices hk hr) hrows)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (combine Bool.and hwf hcert)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]
  rfl

/-- **D-VECTOR COVERING (list of vectors) belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem dVectorCovering_mem_NP :
    dVectorCoveringDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 60 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [dVectorCoveringDec, hx, verify]
  | some i =>
    simp only [dVectorCoveringDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, h⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at h
      | some c => exact sound ((verify_iff hx hw).mp h)

end MetaMathlibExt.Complexity.NPComplete.DVectorCovering
