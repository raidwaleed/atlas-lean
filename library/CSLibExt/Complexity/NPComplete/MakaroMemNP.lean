/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MakaroDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# MAKARO belongs to NP

The certificate gives two tables: the filling and depths in the rooms. The verifier enumerates
cells using the number of rows and the length of the first row of the board.

Within each room the verifier checks that numbers are positive and distinct. Each white cell
not numbered one must have both a predecessor number in its room and a neighbour in its room
of smaller depth. The first condition rules out gaps in the numbering. Following decreasing
depths leads to the unique cell numbered one in that room, certifying connectivity. The two
witnesses need not be the same cell.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Makaro

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod size_le_self)
open DosunFuwari (rows cols label grid roomGraph)

/-! ### The certificate check -/

private abbrev Coord := ℕ × ℕ
private abbrev Table := List (List ℕ)

private def lookup (t : Table) (p : Coord) := (t.getD p.1 []).getD p.2 0

private def positions (i : MakaroInstance) : List Coord :=
  (List.range (rows i.1)).product (List.range (cols i.1))

private abbrev neighbours (p q : Coord) : Prop :=
  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) ∨
  ((p.2 + 1 = q.2 ∨ q.2 + 1 = p.2) ∧ p.1 = q.1)

private abbrev points (d : ℕ) (p q : Coord) : Prop :=
  (d = 0 ∧ q.2 = p.2 ∧ q.1 + 1 = p.1) ∨ (d = 1 ∧ q.1 = p.1 ∧ p.2 + 1 = q.2) ∨
  (d = 2 ∧ q.2 = p.2 ∧ p.1 + 1 = q.1) ∨ (d = 3 ∧ q.1 = p.1 ∧ q.2 + 1 = p.2)

private abbrev shape (i : MakaroInstance) : Prop :=
  0 < rows i.1 ∧ 0 < cols i.1 ∧ (∀ r ∈ i.1, r.length = cols i.1) ∧
  i.2.length = rows i.1 ∧ (∀ r ∈ i.2, r.length = cols i.1) ∧ ∀ r ∈ i.2, ∀ t ∈ r, t < 4

private def check (i : MakaroInstance) (c : Table × Table) : Bool :=
  let L := positions i
  let a := lookup i.1
  let b := lookup i.2
  let f := lookup c.1
  let d := lookup c.2
  decide (shape i) &&
  decide (∀ p ∈ L, a p ≠ 0 → b p = 0) &&
  decide (∀ p ∈ L, a p ≠ 0 → 0 < f p ∧ (f p = 1 ∨
    (∃ q ∈ L, a q = a p ∧ f q + 1 = f p) ∧
    (∃ q ∈ L, a q = a p ∧ neighbours p q ∧ d q < d p))) &&
  decide (∀ p ∈ L, ∀ q ∈ L, a p ≠ 0 → a q = a p → p ≠ q → f p ≠ f q) &&
  decide (∀ p ∈ L, a p = 0 → ∃ q ∈ L, points (b p) p q ∧ a q ≠ 0 ∧
    ∀ r ∈ L, neighbours p r → r ≠ q → a r ≠ 0 → f r < f q) &&
  decide (∀ p ∈ L, ∀ q ∈ L, neighbours p q → a p ≠ 0 → a q ≠ 0 → a p ≠ a q → f p ≠ f q)

private theorem polyCheck : PolyRaw fun z : MakaroInstance × Table × Table => check z.1 z.2 := by
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by
    simp [imp_iff_not_or]
  simp only [check, lookup, positions, List.product, rows, cols, ↓List.decide_forall_mem,
    ↓List.decide_exists_mem, ↓Bool.decide_and, ↓Bool.decide_or, ↓imp]
  fun_prop

/-! ### Passing from coordinates to cells -/

private def coord {h w : ℕ} (p : Fin h × Fin w) : Coord := (p.1, p.2)

private def localRules (i : MakaroInstance) (f d : Cell i → ℕ) : Prop :=
  (∀ p : Cell i, label i.1 p ≠ 0 → arrow i p = 0) ∧
  (∀ p, label i.1 p ≠ 0 → 0 < f p ∧ (f p = 1 ∨
    (∃ q, label i.1 q = label i.1 p ∧ f q + 1 = f p) ∧
    (∃ q, label i.1 q = label i.1 p ∧ (grid _ _).Adj p q ∧ d q < d p))) ∧
  (∀ p q, label i.1 p ≠ 0 → label i.1 q = label i.1 p → p ≠ q → f p ≠ f q) ∧
  (∀ p, label i.1 p = 0 → ∃ q, PointsAt (arrow i p) p q ∧ label i.1 q ≠ 0 ∧
    ∀ r, (grid _ _).Adj p r → r ≠ q → label i.1 r ≠ 0 → f r < f q) ∧
  ∀ p q, (grid _ _).Adj p q → label i.1 p ≠ 0 → label i.1 q ≠ 0 →
    label i.1 p ≠ label i.1 q → f p ≠ f q

private theorem check_iff {i : MakaroInstance} {c : Table × Table} :
    check i c = true ↔ shape i ∧
      localRules i (fun p => lookup c.1 (coord p)) (fun p => lookup c.2 (coord p)) := by
  have hl (p : Coord) : p ∈ positions i ↔ p.1 < rows i.1 ∧ p.2 < cols i.1 := by
    cases p
    simp [positions]
  have hall (P : Coord → Prop) : (∀ p ∈ positions i, P p) ↔ ∀ p : Cell i, P (coord p) := by
    refine ⟨fun h p => h _ ((hl _).2 ⟨p.1.isLt, p.2.isLt⟩), fun h p hp => ?_⟩
    exact h (⟨p.1, ((hl p).1 hp).1⟩, ⟨p.2, ((hl p).1 hp).2⟩)
  have hex (P : Coord → Prop) : (∃ p ∈ positions i, P p) ↔ ∃ p : Cell i, P (coord p) := by
    simpa using not_congr (hall fun p => ¬ P p)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc, hall, hex, localRules,
    neighbours, points, coord, lookup, label, arrow, PointsAt, grid, SimpleGraph.boxProd_adj,
    SimpleGraph.pathGraph_adj, ne_eq, Prod.ext_iff, Fin.ext_iff]

/-! ### Soundness -/

private theorem soundLocal {i : MakaroInstance} {f d : Cell i → ℕ} (h : localRules i f d) :
    (∀ p q, label i.1 p ≠ 0 → label i.1 p = label i.1 q → (roomGraph i.1).Reachable p q) ∧
    Solves i f := by
  obtain ⟨-, hstep, hinj, harr, hadj⟩ := h
  -- Following decreasing depths ends at a cell numbered one.
  have root (p : Cell i) (hp : label i.1 p ≠ 0) :
      ∃ r, label i.1 r = label i.1 p ∧ f r = 1 ∧ (roomGraph i.1).Reachable p r := by
    induction p using WellFounded.induction (measure d).wf with
    | h p ih =>
      rcases (hstep p hp).2 with e | ⟨-, q, he, ha, hd⟩
      · exact ⟨p, rfl, e, .rfl⟩
      obtain ⟨r, hr, hf, hq⟩ := ih q hd (he ▸ hp : label i.1 q ≠ 0)
      have edge : (roomGraph i.1).Adj p q := by
        rw [roomGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj]
        exact ⟨ha, ha.ne, Or.inr he⟩
      exact ⟨r, hr.trans he, hf, edge.reachable.trans hq⟩
  refine ⟨?_, ?_, hinj, harr, hadj⟩
  · intro p q hp he
    obtain ⟨r, hr, hfr, hpr⟩ := root p hp
    obtain ⟨s, hs, hfs, hqs⟩ := root q (he ▸ hp)
    have ers : r = s := by
      by_contra ne
      exact hinj r s (hr ▸ hp) (hs.trans (he.symm.trans hr.symm)) ne (hfr.trans hfs.symm)
    subst s
    exact hpr.trans hqs.symm
  · intro p hp
    refine ⟨(hstep p hp).1, ?_⟩
    -- Every number from one through `f p` is represented in the room of `p`.
    let S := Finset.univ.filter fun q => label i.1 q = label i.1 p
    have sub : Finset.Icc 1 (f p) ⊆ S.image f := by
      intro k hk
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
      have down (n : ℕ) (hn : k ≤ n) : n ∈ S.image f → k ∈ S.image f := by
        induction n, hn using Nat.le_induction with
        | base => exact id
        | succ n hn ih =>
          intro hmem
          obtain ⟨q, hq, eq⟩ := Finset.mem_image.mp hmem
          have he := (Finset.mem_filter.mp hq).2
          rcases (hstep q (he ▸ hp)).2 with e | ⟨⟨r, hr, er⟩, -⟩
          · omega
          · exact ih (Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hr.trans he⟩, by omega⟩)
      exact down _ hkp (Finset.mem_image.mpr ⟨p, by simp [S], rfl⟩)
    simpa [Nat.card_Icc, roomSize, S] using (Finset.card_le_card sub).trans Finset.card_image_le

private theorem sound {i : MakaroInstance} {c : Table × Table} (hc : check i c = true) :
    WellFormed i ∧ MakaroFeasible i := by
  obtain ⟨⟨hh, hw, hcols, hb, hrows, hdir⟩, hlocal⟩ := check_iff.mp hc
  obtain ⟨hconn, hsol⟩ := soundLocal hlocal
  exact ⟨⟨⟨hh, hw, hcols, hconn⟩, hb, hrows, hdir, hlocal.1⟩, _, hsol⟩

/-! ### Constructing a certificate -/

-- An injective filling of a room by numbers in its interval hits the entire interval.
private theorem hits {i : MakaroInstance} {f : Cell i → ℕ} (hs : Solves i f)
    (p : Cell i) (hp : label i.1 p ≠ 0) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ roomSize i p) :
    ∃ q, label i.1 q = label i.1 p ∧ f q = k := by
  let S := Finset.univ.filter fun q => label i.1 q = label i.1 p
  have mem (q) : q ∈ S ↔ label i.1 q = label i.1 p := by simp [S]
  have inj : Set.InjOn f ↑S := by
    intro q hq r hr eq
    have hq' := (mem q).mp hq
    by_contra ne
    exact hs.2.1 q r (hq' ▸ hp) (((mem r).mp hr).trans hq'.symm) ne eq
  have e : S.image f = Finset.Icc 1 (roomSize i p) := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
      have he := (mem q).mp hq
      apply Finset.mem_Icc.mpr
      simpa only [roomSize, he] using hs.1 q (he ▸ hp)
    · rw [Finset.card_image_iff.mpr inj, Nat.card_Icc, Nat.add_sub_cancel]
      exact le_rfl
  have hm : k ∈ S.image f := e.symm ▸ Finset.mem_Icc.mpr ⟨hk, hk'⟩
  simpa only [Finset.mem_image, mem] using hm

private theorem completeLocal {i : MakaroInstance} (hw : WellFormed i) (hf : MakaroFeasible i) :
    ∃ f d : Cell i → ℕ, localRules i f d ∧
      (∀ p, f p ≤ Fintype.card (Cell i)) ∧ ∀ p, d p ≤ Fintype.card (Cell i) := by
  classical
  obtain ⟨g, hg⟩ := hf
  -- The rules impose no bound on the black cells; write zero there.
  let f (p : Cell i) := if label i.1 p = 0 then 0 else g p
  have white (p : Cell i) (h : label i.1 p ≠ 0) : f p = g p := ite_eq_right h
  have hroot (p : Cell i) : ∃ r, label i.1 p ≠ 0 → label i.1 r = label i.1 p ∧ g r = 1 := by
    by_cases hp : label i.1 p = 0
    · exact ⟨p, fun h => (h hp).elim⟩
    · obtain ⟨r, hr⟩ := hits hg p hp 1 le_rfl ((hg.1 p hp).1.trans (hg.1 p hp).2)
      exact ⟨r, fun _ => hr⟩
  choose root hr using hroot
  let G := roomGraph i.1
  let d (p : Cell i) := G.dist p (root p)
  have reach (p : Cell i) (hp : label i.1 p ≠ 0) : G.Reachable p (root p) :=
    hw.1.2.2.2 p _ hp (hr p hp).1.symm
  refine ⟨f, d, ⟨hw.2.2.2.2, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rw [white p hp]
    obtain ⟨hlo, hhi⟩ := hg.1 p hp
    refine ⟨hlo, or_iff_not_imp_left.mpr fun hne => ⟨?_, ?_⟩⟩
    · obtain ⟨q, hq, he⟩ := hits hg p hp (g p - 1) (by omega) (by omega)
      exact ⟨q, hq, by rw [white q (hq ▸ hp)]; omega⟩
    · obtain ⟨path, he⟩ := (reach p hp).exists_walk_length_eq_dist
      have pne : p ≠ root p := fun eq => hne (eq ▸ (hr p hp).2 : g p = 1)
      generalize er : root p = r at path he pne
      cases path with
      | nil => exact (pne rfl).elim
      | @cons _ q _ ha walk =>
        rw [SimpleGraph.Walk.length_cons] at he
        change (roomGraph i.1).Adj p q at ha
        rw [roomGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj] at ha
        have hq : label i.1 q = label i.1 p := ha.2.2.elim Eq.symm id
        have hqr := hr q (hq ▸ hp)
        have eq : root q = root p := by
          by_contra ne
          exact hg.2.1 _ _ ((hqr.1.trans hq) ▸ hp)
            ((hr p hp).1.trans (hqr.1.trans hq).symm) ne (hqr.2.trans (hr p hp).2.symm)
        refine ⟨q, hq, ha.1, ?_⟩
        unfold d
        rw [eq, er, ← he]
        exact Nat.lt_succ_of_le (SimpleGraph.dist_le walk)
  · intro p q hp he ne
    rw [white p hp, white q (he ▸ hp)]
    exact hg.2.1 p q hp he ne
  · intro p hp
    obtain ⟨q, hq, hwq, hmax⟩ := hg.2.2.1 p hp
    refine ⟨q, hq, hwq, fun r hadj ne hwr => ?_⟩
    rw [white r hwr, white q hwq]
    exact hmax r hadj ne hwr
  · intro p q ha hp hq ne
    rw [white p hp, white q hq]
    exact hg.2.2.2 p q ha hp hq ne
  · intro p
    unfold f
    split
    · exact Nat.zero_le _
    · rename_i hp
      exact (hg.1 p hp).2.trans (Finset.card_le_univ _)
  · intro p
    by_cases h : G.Reachable p (root p)
    · obtain ⟨path, he⟩ := h.exists_walk_length_eq_dist
      have hs := (SimpleGraph.Walk.isPath_def path).mp (path.isPath_of_length_eq_dist he)
      have hb := hs.length_le_card
      rw [SimpleGraph.Walk.length_support, he] at hb
      exact (Nat.le_succ _).trans hb
    · have hz : d p = 0 := by
        by_contra ne
        exact h (SimpleGraph.Reachable.of_dist_ne_zero ne)
      exact hz ▸ Nat.zero_le _

private def table {i : MakaroInstance} (f : Cell i → ℕ) : Table :=
  List.ofFn fun r => List.ofFn fun c => f (r, c)

private theorem readTable {i : MakaroInstance} (f : Cell i → ℕ) (p : Cell i) :
    lookup (table f) (coord p) = f p := by
  simp [lookup, table, coord, List.getD, p.1.isLt, p.2.isLt]

private theorem complete {i : MakaroInstance} {f d : Cell i → ℕ} (hw : WellFormed i)
    (h : localRules i f d) : check i (table f, table d) = true := by
  obtain ⟨⟨hh, hw, hcols, -⟩, hb, hrows, hdir, -⟩ := hw
  refine check_iff.mpr ⟨⟨hh, hw, hcols, hb, hrows, hdir⟩, ?_⟩
  simpa only [readTable] using h

/-! ### Size of the constructed certificate -/

private theorem tableBound {i : MakaroInstance} {f : Cell i → ℕ} {n : ℕ}
    (ha : Fintype.card (Cell i) ≤ n) (hh : rows i.1 ≤ n)
    (hf : ∀ p, f p ≤ Fintype.card (Cell i)) :
    (bitEncode (table f)).length ≤ 2 * n * (2 * n + 1) + n := by
  have hb (row) (hr : row ∈ table f) : (bitEncode row).length ≤ cols i.1 * (2 * n + 1) := by
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hr
    apply (list_nat_encode_length_le _ n ?_).trans
    · simp
    intro a h
    obtain ⟨c, rfl⟩ := List.mem_ofFn.mp h
    exact (size_le_self _).trans ((hf _).trans ha)
  apply (length_bitEncode_list_le hb).trans
  simp only [table, List.length_ofFn]
  simp only [Cell, Fintype.card_prod, Fintype.card_fin] at ha
  nlinarith [Nat.mul_le_mul_right (2 * n + 1) ha]

private theorem certificateBound {i : MakaroInstance} {f d : Cell i → ℕ}
    (hw : WellFormed i) (hf : ∀ p, f p ≤ Fintype.card (Cell i))
    (hd : ∀ p, d p ≤ Fintype.card (Cell i)) :
    (bitEncode (table f, table d)).length ≤ 12 * ((bitEncode i).length + 1) ^ 2 := by
  have h := sum_le_of_decode List.length (fun _ _ h => decoded_list_length_le h)
    (bitDecode_bitEncode i.1)
  have eq : i.1.map List.length = i.1.map (fun _ => cols i.1) :=
    List.map_congr_left hw.1.2.2.1
  rw [eq, List.map_const', List.sum_replicate, smul_eq_mul] at h
  have ha : Fintype.card (Cell i) ≤ (bitEncode i).length := by
    simp only [Cell, Fintype.card_prod, Fintype.card_fin, rows, length_bitEncode_prod]
    omega
  have hh : rows i.1 ≤ (bitEncode i).length := decoded_fst_list_length_le (bitDecode_bitEncode i)
  have hF := tableBound ha hh hf
  have hD := tableBound ha hh hd
  rw [length_bitEncode_prod]
  nlinarith

/-- **MAKARO belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem makaro_mem_NP : makaroDec ∈ Cslib.Complexity.NP := by
  classical
  have ht := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have ht' := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hi := polyCanonical_prod ht ht
  have hi' := polyDecodable_prod ht' ht'
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MakaroFeasible i)
    hi hi' hi hi' (fun x => ?_) polyCheck (fun _ _ h => sound h)
    (Polynomial.C 12 * (Polynomial.X + 1) ^ 2) (fun i h => ?_)
  · cases hx : bitDecode (α := MakaroInstance) x <;> simp [makaroDec, hx]
  · obtain ⟨f, d, hl, hf, hd⟩ := completeLocal h.1 h.2
    exact ⟨(table f, table d), complete h.1 hl, by simpa using certificateBound h.1 hf hd⟩

end MetaMathlibExt.Complexity.NPComplete.Makaro
