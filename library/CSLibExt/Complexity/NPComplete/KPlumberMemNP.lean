/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KPlumberDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# KPLUMBER belongs to NP

The certificate lists the **rotated tiles**, grouped by row. A lockstep scan compares the
flattened certificate with the input, trying the four possible turns independently at each
position. Two shifted scans compare facing sides. Padding with blank tiles makes the boundary
conditions part of the same comparisons. The vertical padding is generated from the first row,
not from a possibly very large binary dimension.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KPlumber

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Grid := List (List Tile)
private def blank : Tile := (false, false, false, false)

private def Fits (a b : Tile) : Prop := ∃ k, ∀ s, tileSide b s = rotatedSide a k s

private def Horizontal (row : List Tile) : Prop :=
  List.Forall₂ (fun a b => a.2.1 = b.2.2.2) (blank :: row) (row ++ [blank])

private def Vertical (g : Grid) (pad : List Tile) : Prop :=
  List.Forall₂ (List.Forall₂ fun a b : Tile => a.2.2.1 = b.1) (pad :: g) (g ++ [pad])

private def Valid (i : KPlumberInstance) (g : Grid) : Prop :=
  0 < i.1 ∧ 0 < i.2.1 ∧ g.length = i.1 ∧
  (∀ row ∈ g, row.length = i.2.1 ∧ Horizontal row) ∧
  Vertical g (List.replicate i.2.1 blank) ∧ List.Forall₂ Fits i.2.2 g.flatten

private lemma paired {α : Type} {R : α → α → Prop} {l r : List α} (z : α) {n : ℕ}
    (hl : l.length = n) (hr : r.length = n) :
    List.Forall₂ R l r ↔ ∀ j < n, R (l.getD j z) (r.getD j z) := by
  constructor
  · intro h j hj
    have ha : j < l.length := by omega
    have hb : j < r.length := by omega
    rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb]
    exact h.get ha hb
  · intro h
    refine List.forall₂_of_length_eq_of_get (hl.trans hr.symm) fun j ha hb => ?_
    simpa only [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb, List.get_eq_getElem]
      using h j (by omega)

-- An edge is tested at its right endpoint; edge zero and edge n are on the boundary.
private lemma padded {α : Type} (xs : List α) (z : α) (prev next : α → Bool)
    (hp : prev z = false) (hn : next z = false) {n : ℕ} (hl : xs.length = n)
    (p q : ℕ → Bool) (h : ∀ j < n, prev (xs.getD j z) = p j ∧ next (xs.getD j z) = q j) :
    List.Forall₂ (fun a b => next a = prev b) (z :: xs) (xs ++ [z]) ↔
      ∀ j < n, (p j → 0 < j ∧ q (j - 1)) ∧ (q j → j + 1 < n ∧ p (j + 1)) := by
  rw [paired z (n := n + 1) (by simp [hl]) (by simp [hl])]
  have edge (j : ℕ) (hj : j < n + 1) :
      next ((z :: xs).getD j z) = (if 0 < j then q (j - 1) else false) ∧
      prev ((xs ++ [z]).getD j z) = (if j < n then p j else false) := by
    constructor
    · cases j with
      | zero => exact hn
      | succ j => exact (h j (by omega)).2
    · by_cases hj' : j < n
      · rw [List.getD_append _ _ _ _ (by omega), ite_eq_left hj']
        exact (h j hj').1
      · rw [List.getD_append_right _ _ _ _ (by omega), ite_eq_right hj',
          show j - xs.length = 0 by omega]
        exact hp
  have heq : (∀ j < n + 1, next ((z :: xs).getD j z) = prev ((xs ++ [z]).getD j z)) ↔
      ∀ j < n + 1, (0 < j ∧ q (j - 1)) ↔ (j < n ∧ p j) := by
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [(edge j hj).1, (edge j hj).2, Bool.eq_iff_iff]
    split <;> split <;> simp_all only [false_and, true_and, Bool.false_eq_true, iff_self]
  rw [heq]
  constructor
  · intro he j hj
    exact ⟨fun hp' => (he j (by omega)).mpr ⟨hj, hp'⟩,
      fun hq => (he (j + 1) (by omega)).mp ⟨by omega, hq⟩⟩
  · intro hs j hj
    constructor
    · rintro ⟨hpos, ht⟩
      cases j with
      | zero => omega
      | succ j => exact (hs j (by omega)).2 ht
    · rintro ⟨hj', ht⟩
      exact (hs j hj').1 ht

private lemma vertical_iff {g : Grid} {n : ℕ} (hw : ∀ row ∈ g, row.length = n) :
    Vertical g (List.replicate n blank) ↔ ∀ c < n,
      List.Forall₂ (fun a b : List Tile => (a.getD c blank).2.2.1 = (b.getD c blank).1)
        (List.replicate n blank :: g) (g ++ [List.replicate n blank]) := by
  let z := List.replicate n blank
  have hlen : (z :: g).length = (g ++ [z]).length := by simp
  rw [Vertical, List.forall₂_iff_zip]
  constructor
  · rintro ⟨-, h⟩ c hc
    refine List.forall₂_iff_zip.mpr ⟨hlen, fun {a b} hab => ?_⟩
    have ha := (List.of_mem_zip hab).1
    have ha' : a.length = n := by
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · exact hw _ ha
    exact (paired blank ha' ((h hab).length_eq.symm.trans ha')).mp (h hab) c hc
  · intro h
    refine ⟨hlen, fun {a b} hab => ?_⟩
    obtain ⟨ha, hb⟩ := List.of_mem_zip hab
    have ha' : a.length = n := by
      rcases List.mem_cons.mp ha with rfl | ha
      · simp
      · exact hw _ ha
    have hb' : b.length = n := by
      rcases List.mem_append.mp hb with hb | hb
      · exact hw _ hb
      · rw [List.mem_singleton.mp hb, List.length_replicate]
    exact (paired blank ha' hb').mpr fun c hc => List.forall₂_zip (h c hc) hab

private lemma closed_iff {i : KPlumberInstance} {g : Grid} {rot : ℕ → ℕ → Fin 4}
    (hl : g.length = i.1) (hw : ∀ row ∈ g, row.length = i.2.1)
    (ht : ∀ r < i.1, ∀ c < i.2.1, ∀ s, tileSide ((g.getD r []).getD c blank) s =
      rotatedSide (tileAt i r c) (rot r c) s) :
    (∀ row ∈ g, Horizontal row) ∧ Vertical g (List.replicate i.2.1 blank) ↔ Solves i rot := by
  let f r c := rotatedSide (tileAt i r c) (rot r c)
  have hh (r : ℕ) (hr : r < i.1) :=
    padded (g.getD r []) blank (·.2.2.2) (·.2.1) rfl rfl
      (hw _ (by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _))
      (fun c => f r c 3) (fun c => f r c 1) (fun c hc => ⟨ht r hr c hc 3, ht r hr c hc 1⟩)
  have hv (c : ℕ) (hc : c < i.2.1) :=
    padded g (List.replicate i.2.1 blank) (fun a => (a.getD c blank).1)
      (fun a => (a.getD c blank).2.2.1) (by rw [List.getD_replicate _ hc]; rfl)
      (by rw [List.getD_replicate _ hc]; rfl) hl (fun r => f r c 0) (fun r => f r c 2)
      (by
        intro r hr
        have he : g.getD r (List.replicate i.2.1 blank) = g.getD r [] := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        rw [he]
        exact ⟨ht r hr c hc 0, ht r hr c hc 2⟩)
  rw [vertical_iff hw]
  constructor
  · rintro ⟨h, v⟩ r hr c hc
    have a := (hh r hr).mp (h _ (by rw [List.getD_eq_getElem _ _ (by omega)]
                                    exact List.getElem_mem _)) c hc
    have b := (hv c hc).mp (v c hc) r hr
    exact ⟨b.1, a.2, b.2, a.1⟩
  · intro hs
    constructor
    · intro row hrow
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hrow
      rw [← List.getD_eq_getElem _ [] hr]
      refine (hh r (by omega)).mpr fun c hc => ?_
      have a := hs r (by omega) c hc
      exact ⟨a.2.2.2, a.2.1⟩
    · intro c hc
      refine (hv c hc).mpr fun r hr => ?_
      have a := hs r hr c hc
      exact ⟨a.1, a.2.2.1⟩

private lemma row_major {g : Grid} {n : ℕ} (hw : ∀ row ∈ g, row.length = n) :
    g.flatten.length = g.length * n ∧ ∀ r c, c < n →
      g.flatten.getD (r * n + c) blank = (g.getD r []).getD c blank := by
  induction g with
  | nil => simp
  | cons x g ih =>
    have hx := hw x (by simp)
    obtain ⟨hl, hi⟩ := ih fun row h => hw row (List.mem_cons_of_mem _ h)
    rw [List.flatten_cons]
    constructor
    · simp only [List.length_append, hx, hl, List.length_cons, Nat.succ_mul, Nat.add_comm]
    · intro r c hc
      cases r with
      | zero => rw [Nat.zero_mul, Nat.zero_add, List.getD_append _ _ _ _ (by omega)]; rfl
      | succ r =>
        rw [Nat.succ_mul, List.getD_append_right _ _ _ _ (by omega),
          show r * n + n + c - x.length = r * n + c by omega, hi r c hc]
        rfl

private lemma valid_sound {i : KPlumberInstance} {g : Grid} (h : Valid i g) :
    WellFormed i ∧ KPlumberFeasible i := by
  obtain ⟨hm, hn, hl, hw, hv, ht⟩ := h
  have width := fun row hrow => (hw row hrow).1
  obtain ⟨hlen, he⟩ := row_major width
  rw [hl] at hlen
  have hfit : ∀ r < i.1, ∀ c < i.2.1, Fits (tileAt i r c) ((g.getD r []).getD c blank) := by
    intro r hr c hc
    have hj : r * i.2.1 + c < i.1 * i.2.1 := calc
      _ < (r + 1) * i.2.1 := by rw [Nat.succ_mul]; omega
      _ ≤ _ := Nat.mul_le_mul_right _ hr
    rw [← he r c hc]
    exact (paired blank (ht.length_eq.trans hlen) hlen).mp ht _ hj
  unfold Fits at hfit
  choose! rot hrot using hfit
  exact ⟨⟨hm, hn, ht.length_eq.trans hlen⟩, rot,
    (closed_iff hl width hrot).mp ⟨fun row hr => (hw row hr).2, hv⟩⟩

private lemma valid_complete {i : KPlumberInstance} (hw : WellFormed i) (hf : KPlumberFeasible i) :
    ∃ g, Valid i g := by
  obtain ⟨hm, hn, hlen⟩ := hw
  obtain ⟨rot, hs⟩ := hf
  let f r c := rotatedSide (tileAt i r c) (rot r c)
  let g : Grid := List.ofFn fun r : Fin i.1 => List.ofFn fun c : Fin i.2.1 =>
    (f r c 0, f r c 1, f r c 2, f r c 3)
  have hl : g.length = i.1 := List.length_ofFn
  have width : ∀ row ∈ g, row.length = i.2.1 := by simp [g]
  have ht : ∀ r < i.1, ∀ c < i.2.1, ∀ s, tileSide ((g.getD r []).getD c blank) s = f r c s := by
    intro r hr c hc s
    rw [List.getD_eq_getElem g _ (by omega), List.getD_eq_getElem _ _ (by simpa [g] using hc)]
    simp only [g, List.getElem_ofFn]
    fin_cases s <;> rfl
  obtain ⟨hh, hv⟩ := (closed_iff hl width ht).mpr hs
  refine ⟨g, hm, hn, hl, fun row hr => ⟨width row hr, hh row hr⟩, hv, ?_⟩
  obtain ⟨hg, he⟩ := row_major width
  rw [hl] at hg
  refine (paired blank hlen hg).mpr fun j hj => ?_
  have hr : j / i.2.1 < i.1 := (Nat.div_lt_iff_lt_mul hn).mpr hj
  have hc := Nat.mod_lt j hn
  have hj' : j / i.2.1 * i.2.1 + j % i.2.1 = j := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [← hj', he _ _ hc]
  exact ⟨rot _ _, ht _ hr _ hc⟩

/-! ### Checking the decoded grid -/

private def fitsB (a b : Tile) : Bool :=
  (List.finRange 4).any fun k => (List.finRange 4).all fun s =>
    decide (tileSide b s = rotatedSide a k s)

-- Check lengths as well as corresponding entries: `zip` alone discards unmatched entries.
private def pairedB {α : Type} (p : α → α → Bool) (l r : List α) : Bool :=
  decide (l.length = r.length) && (l.zip r).all fun t => p t.1 t.2

private def check (i : KPlumberInstance) (g : Grid) : Bool :=
  let pad := (g.headD []).map fun _ => blank
  decide (0 < i.1) && decide (0 < i.2.1) && decide (g.length = i.1) &&
    (g.all fun row => decide (row.length = i.2.1) &&
      pairedB (fun a b => decide (a.2.1 = b.2.2.2)) (blank :: row) (row ++ [blank])) &&
    pairedB (pairedB fun a b : Tile => decide (a.2.2.1 = b.1)) (pad :: g) (g ++ [pad]) &&
    pairedB fitsB i.2.2 g.flatten

private lemma check_iff (i : KPlumberInstance) (g : Grid) : check i g ↔ Valid i g := by
  have fit (a b : Tile) : fitsB a b ↔ Fits a b := by simp [fitsB, Fits]
  simp only [check, pairedB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Prod.forall, fit, and_assoc, Valid, Horizontal, Vertical, List.forall₂_iff_zip]
  refine and_congr_right fun hm => and_congr_right fun _ => and_congr_right fun hl =>
    and_congr_right fun hw => ?_
  have h : (g.headD []).length = i.2.1 := by
    cases g with
    | nil => simp at hl; omega
    | cons row g => exact (hw row List.mem_cons_self).1
  rw [List.map_const', h]

@[local fun_prop]
private lemma polySide {α : Type} [BitstringEncoding α] {t : α → Tile} (ht : PolyRaw t)
    (s : Fin 4) : PolyRaw fun a => tileSide (t a) s := by
  fin_cases s
  · exact ht.fst_comp
  · exact ht.snd_comp.fst_comp
  · exact ht.snd_comp.snd_comp.fst_comp
  · exact ht.snd_comp.snd_comp.snd_comp

@[local fun_prop]
private lemma polyFits {α : Type} [BitstringEncoding α] {a b : α → Tile} (ha : PolyRaw a)
    (hb : PolyRaw b) : PolyRaw fun x => fitsB (a x) (b x) := by
  simp only [fitsB, rotatedSide, show List.finRange 4 = [0, 1, 2, 3] from rfl,
    List.any_cons, List.any_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.or_false]
  fun_prop

attribute [local fun_prop] PolyRaw.zip in
private lemma polyCheck : PolyRaw fun z : KPlumberInstance × Grid => check z.1 z.2 := by
  unfold check pairedB
  fun_prop

-- In the grid from `valid_complete`, each tile uses 10 bits, or 21 in a list. Framing
-- each nonempty row doubles that cost and adds one bit per row, so 43 bits per tile suffice.
private lemma short {i : KPlumberInstance} {g : Grid} (h : Valid i g) :
    (bitEncode g).length ≤ (bitEncode i).length * 43 := by
  obtain ⟨-, hn, -, hw, -, ht⟩ := h
  have hlen := (PolyRaw.length_le_encode_list i.2.2).trans
    ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
  rw [ht.length_eq, (row_major fun row hr => (hw row hr).1).1] at hlen
  calc
    _ ≤ g.length * (2 * (i.2.1 * 21) + 1) := by
      refine PolyRaw.length_encode_list_le g _ fun row hr => ?_
      rw [← (hw row hr).1]
      exact PolyRaw.length_encode_list_le row 10 fun _ _ => le_rfl
    _ ≤ g.length * (i.2.1 * 43) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hlen

/-- **KPLUMBER belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem kPlumber_mem_NP :
    kPlumberDec ∈ Cslib.Complexity.NP := by
  have hc : PolyCanonical Tile := polyCanonical_prod polyCanonical_bool
    (polyCanonical_prod polyCanonical_bool
      (polyCanonical_prod polyCanonical_bool polyCanonical_bool))
  have hd : PolyDecodable Tile := polyDecodable_prod polyDecodable_bool
    (polyDecodable_prod polyDecodable_bool
      (polyDecodable_prod polyDecodable_bool polyDecodable_bool))
  have rc := polyCanonical_list hc
  have rd := polyDecodable_list hd
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ KPlumberFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat rc))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat rd))
    (polyCanonical_list rc) (polyDecodable_list rd) ?_ polyCheck
    (fun i g h => valid_sound ((check_iff i g).mp h)) (Polynomial.X * Polynomial.C 43) ?_
  · intro x
    cases hx : bitDecode (α := KPlumberInstance) x <;> simp [kPlumberDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨g, hg⟩ := valid_complete hw hf
    exact ⟨g, (check_iff i g).mpr hg, by simpa using short hg⟩

end MetaMathlibExt.Complexity.NPComplete.KPlumber
