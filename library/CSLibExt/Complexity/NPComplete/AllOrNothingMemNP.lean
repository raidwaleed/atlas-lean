/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AllOrNothingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Data.Fintype.Prod

/-!
# All or Nothing belongs to NP

A certificate consists of a table of natural numbers, looked up by cell with missing entries read
as zero, and a list of pairs of natural numbers. The verifier is a Boolean program on the decoded
instance and certificate, and `mem_NP_of_polyRaw` turns it into membership in NP.

The verifier uses the table to check that every region is connected: some cell of the region is its
root, and every other cell of the region has a neighbour in the region with a smaller entry. It
checks that the list is the support of a cycle, including the repeated endpoint. The pairs of
consecutive cells are the steps of the cycle, and at most one step may enter each region. The other
two rules are checked on pairs of cells.

The number of regions is given in binary. The verifier first checks that it is at most the number
of cells, so that it can run through the regions. A well-formed feasible instance whose encoding
has length $n$ has an accepted certificate of encoded length at most $22 (n + 1)^3$.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AllOrNothing

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The certificate and its checks -/

private abbrev Point := ℕ × ℕ
private abbrev Table := List (List ℕ)
private abbrev Cert := Table × List Point

private def lookup (t : Table) (x : Point) := (t.getD x.1 []).getD x.2 0

private def near (x y : Point) : Bool :=
  (decide (x.1 + 1 = y.1) || decide (y.1 + 1 = x.1)) && decide (x.2 = y.2) ||
    (decide (x.2 + 1 = y.2) || decide (y.2 + 1 = x.2)) && decide (x.1 = y.1)

private def cells (i : AllOrNothingInstance) : List Point :=
  (List.range i.2.length).flatMap fun r => (List.range (i.2.headD []).length).map fun c => (r, c)

-- When the number of regions is at most the number of cells, these are all region indices.
private def regions (i : AllOrNothingInstance) : List ℕ :=
  (List.range (cells i).length).filter fun k => decide (k < i.1)

private def shapeCheck (i : AllOrNothingInstance) : Bool :=
  decide (i.1 ≤ (cells i).length) && i.2.all fun row =>
    decide (row.length = (i.2.headD []).length) && row.all fun k => decide (k < i.1)

private def connectedCheck (i : AllOrNothingInstance) (D : Table) : Bool :=
  (regions i).all fun k => (cells i).any fun root => decide (lookup i.2 root = k) &&
    (cells i).all fun x => !decide (lookup i.2 x = k) || (decide (x = root) ||
      (cells i).any fun y =>
        decide (lookup i.2 y = k) && (near x y && decide (lookup D y < lookup D x)))

-- The pairs of consecutive entries.
private def steps {α : Type} (p : List α) : List (α × α) := p.zip (p.drop 1)

private def cycleCheck (i : AllOrNothingInstance) (p : List Point) : Bool :=
  decide (3 < p.length) && (p.all (fun x => decide (x ∈ cells i)) &&
    (decide (p.getD (p.length - 1) (0, 0) = p.getD 0 (0, 0)) &&
      (decide (p.drop 1).Nodup && (steps p).all fun s => near s.1 s.2)))

private def regionCheck (i : AllOrNothingInstance) (p : List Point) : Bool :=
  (cells i).all fun x => (cells i).all fun y =>
    (!decide (lookup i.2 x = lookup i.2 y) || (!decide (x ∈ p) || decide (y ∈ p))) &&
      (!near x y || (decide (lookup i.2 x = lookup i.2 y) || (decide (x ∈ p) || decide (y ∈ p))))

private def entryCheck (i : AllOrNothingInstance) (p : List Point) : Bool :=
  (regions i).all fun k => decide (((steps p).filter fun s =>
    decide (lookup i.2 s.2 = k) && !decide (lookup i.2 s.1 = k)).length ≤ 1)

private def check (z : AllOrNothingInstance × Cert) : Bool :=
  shapeCheck z.1 && (connectedCheck z.1 z.2.1 &&
    (cycleCheck z.1 z.2.2 && (regionCheck z.1 z.2.2 && entryCheck z.1 z.2.2)))

attribute [local fun_prop] PolyRaw.le PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  simp only [shapeCheck, connectedCheck, cycleCheck, regionCheck, entryCheck, regions, cells, near,
    lookup, steps, ← List.dedup_eq_self]
  fun_prop

/-! ### Quantification over cells and regions -/

private abbrev Cell (i : AllOrNothingInstance) := Fin (rows i) × Fin (cols i)

variable {i : AllOrNothingInstance} {D : Table} {p : List Point}

private def coord (x : Cell i) : Point := (x.1, x.2)

private theorem coord_inj {x y : Cell i} : coord x = coord y ↔ x = y := by
  simp [coord, Prod.ext_iff, Fin.ext_iff]

private theorem near_coord (x y : Cell i) : near (coord x) (coord y) = true ↔ (Grid i).Adj x y := by
  simp only [near, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  simp [coord, Grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff]

private theorem lookup_coord (x : Cell i) : lookup i.2 (coord x) = region i x := rfl

private theorem mem_cells {x : Point} : x ∈ cells i ↔ ∃ y : Cell i, coord y = x := by
  simp only [cells, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨r, hr, c, hc, rfl⟩
    exact ⟨(⟨r, hr⟩, ⟨c, hc⟩), rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, y.1.isLt, y.2, y.2.isLt, rfl⟩

private theorem length_cells : (cells i).length = Fintype.card (Cell i) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp [cells, rows, cols, List.length_flatMap, -List.headD_eq_head?_getD]

private theorem mem_regions (h : i.1 ≤ (cells i).length) {k : ℕ} : k ∈ regions i ↔ k < i.1 := by
  simp only [regions, List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

private def rooted (i : AllOrNothingInstance) (D : Table) :=
  ∀ k < i.1, ∃ r : Cell i, region i r = k ∧ ∀ x : Cell i, region i x = k → x = r ∨
    ∃ y : Cell i, region i y = k ∧ (Grid i).Adj x y ∧ lookup D (coord y) < lookup D (coord x)

private theorem connectedCheck_iff (h : i.1 ≤ (cells i).length) :
    connectedCheck i D = true ↔ rooted i D := by
  simp only [connectedCheck, List.all_eq_true, List.any_eq_true, mem_regions h, mem_cells,
    exists_exists_eq_and, forall_exists_index, forall_apply_eq_imp_iff, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
    ← imp_iff_not_or, lookup_coord, coord_inj, near_coord, rooted]

private abbrev Part (i : AllOrNothingInstance) (k : ℕ) := {x : Cell i // region i x = k}

private abbrev partGraph (i : AllOrNothingInstance) (k : ℕ) : SimpleGraph (Part i k) :=
  (Grid i).induce {x | region i x = k}

private theorem connected_of_rooted (hr : rooted i D) {k : ℕ} (hk : k < i.1) :
    (partGraph i k).Connected := by
  obtain ⟨r, hkr, ht⟩ := hr k hk
  let root : Part i k := ⟨r, hkr⟩
  have reach : ∀ x : Part i k, (partGraph i k).Reachable x root := by
    intro x
    induction hd : lookup D (coord x.val) using Nat.strong_induction_on generalizing x with
    | _ d ih =>
      rcases ht x x.property with he | ⟨y, hy, ha, hl⟩
      · rw [show x = root from Subtype.ext he]
      · have adj : (partGraph i k).Adj x ⟨y, hy⟩ := ha
        exact adj.reachable.trans (ih _ (hl.trans_eq hd) ⟨y, hy⟩ rfl)
  rw [SimpleGraph.connected_iff]
  exact ⟨fun x y => (reach x).trans (reach y).symm, ⟨root⟩⟩

private def tableOf (d : Cell i → ℕ) : Table :=
  List.ofFn fun r => List.ofFn fun c => d (r, c)

private theorem lookup_tableOf (d : Cell i → ℕ) (x : Cell i) :
    lookup (tableOf d) (coord x) = d x := by
  simp [lookup, tableOf, coord, List.getD, x.1.isLt, x.2.isLt]

private theorem exists_depth (h : WellFormed i) :
    ∃ d : Cell i → ℕ, rooted i (tableOf d) ∧ ∀ x, d x < Fintype.card (Cell i) := by
  classical
  have conn : ∀ k < i.1, (partGraph i k).Connected := h.2.2.2.2
  let root (k : ℕ) (hk : k < i.1) : Part i k := Classical.choice (conn k hk).nonempty
  let d (x : Cell i) := if hk : region i x < i.1 then
    (partGraph i (region i x)).dist (root _ hk) ⟨x, rfl⟩ else 0
  have hd (k : ℕ) (hk : k < i.1) (x : Cell i) (hx : region i x = k) :
      d x = (partGraph i k).dist (root k hk) ⟨x, hx⟩ := by
    subst k
    simp only [d, dite_eq_left hk]
  refine ⟨d, ?_, ?_⟩
  · intro k hk
    refine ⟨(root k hk).val, (root k hk).property, fun x hx => ?_⟩
    by_cases he : x = (root k hk).val
    · exact .inl he
    have hn : (⟨x, hx⟩ : Part i k) ≠ root k hk := fun e => he (congrArg Subtype.val e)
    obtain ⟨y, ha, hy⟩ := SimpleGraph.exists_parent (conn k hk) hn
    refine .inr ⟨y.val, y.property, ha, ?_⟩
    rw [lookup_tableOf, lookup_tableOf, hd k hk _ y.property, hd k hk _ hx]
    exact Nat.lt_of_succ_le hy.le
  · intro x
    by_cases hk : region i x < i.1
    · rw [hd _ hk _ rfl]
      obtain ⟨q, hq, hlen⟩ := ((conn _ hk).preconnected (root _ hk) ⟨x, rfl⟩).exists_path_of_dist
      rw [← hlen]
      exact hq.length_lt.trans_le (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    · simp only [d, dite_eq_right hk]
      exact Fintype.card_pos_iff.mpr ⟨x⟩

/-! ### Recovering the cycle -/

private theorem isChain_iff_steps {α : Type} {R : α → α → Prop} {l : List α} :
    l.IsChain R ↔ ∀ s ∈ steps l, R s.1 s.2 := by
  induction l with
  | nil => simp [steps]
  | cons a l ih => cases l <;> simp_all [steps]

private theorem chain_map {l : List (Cell i)} :
    (∀ s ∈ steps (l.map coord), near s.1 s.2 = true) ↔ l.IsChain (Grid i).Adj := by
  rw [← isChain_iff_steps (R := fun x y => near x y = true), List.isChain_map]
  simp only [near_coord]

private theorem coord_injective : Function.Injective (coord (i := i)) := fun _ _ => coord_inj.mp

private theorem cycle_of_check (h : cycleCheck i p = true) :
    ∃ u, ∃ c : (Grid i).Walk u u, c.IsCycle ∧ p = c.support.map coord := by
  simp only [cycleCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, mem_cells] at h
  obtain ⟨hlen, hb, hclose, hd, ha⟩ := h
  obtain ⟨l, rfl⟩ : ∃ l : List (Cell i), l.map coord = p := by
    rwa [← Set.mem_range, Set.range_list_map]
  rw [chain_map] at ha
  rw [← List.map_drop, List.nodup_map_iff coord_injective, List.drop_one] at hd
  rw [List.length_map] at hlen hclose
  have hn : l ≠ [] := by rintro rfl; simp at hlen
  have he : l.getLast hn = l.head hn := by
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega),
      List.getElem_map, List.getElem_map, coord_inj] at hclose
    simpa only [List.getLast_eq_getElem, List.head_eq_getElem] using hclose
  let c := (SimpleGraph.Walk.ofSupport l hn ha).copy rfl he
  have hs : c.support = l := by simp [c]
  have hc : 3 ≤ c.length := by rw [← hs, SimpleGraph.Walk.length_support] at hlen; omega
  refine ⟨_, c, SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, hc⟩, by rw [hs]⟩
  rw [SimpleGraph.Walk.isPath_def, c.support_tail_of_not_nil
    (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega)), hs]
  exact hd

variable {u : Cell i} {c : (Grid i).Walk u u}

private theorem cycle_passes (hc : c.IsCycle) : cycleCheck i (c.support.map coord) = true := by
  obtain ⟨hp, hl⟩ := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp hc
  rw [SimpleGraph.Walk.isPath_def, c.support_tail_of_not_nil
    (SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by omega))] at hp
  have hs := c.length_support
  simp only [cycleCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, mem_cells,
    chain_map, List.length_map, ← List.map_drop, List.nodup_map_iff coord_injective, List.drop_one]
  refine ⟨by omega, fun x hx => ?_, ?_, hp, c.isChain_adj_support⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, rfl⟩
  · rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simp),
      List.getElem_map, List.getElem_map, coord_inj, ← List.getLast_eq_getElem (by simp),
      ← List.head_eq_getElem (by simp)]
    simp

/-! ### The puzzle rules -/

private theorem steps_support {u v : Cell i} (c : (Grid i).Walk u v) :
    steps (c.support.map coord) = c.darts.map fun d => (coord d.fst, coord d.snd) := by
  induction c with
  | nil => rfl
  | cons h c ih => cases c <;> simp_all [steps]

private theorem rules_iff (h : i.1 ≤ (cells i).length) :
    regionCheck i (c.support.map coord) = true ∧ entryCheck i (c.support.map coord) = true ↔
      Solves i c := by
  have hv (x : Cell i) : coord x ∈ c.support.map coord ↔ x ∈ c.support := by simp [coord_inj]
  simp only [regionCheck, entryCheck, steps_support, List.all_eq_true, mem_regions h, mem_cells,
    forall_exists_index, forall_apply_eq_imp_iff, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq, hv, lookup_coord, near_coord, Solves,
    List.filter_map, List.length_map, Function.comp_def, ← decide_not, ← Bool.decide_and, ne_eq,
    or_iff_not_imp_left, not_not, forall_and]
  tauto

private theorem check_sound (h : check (i, D, p) = true) :
    WellFormed i ∧ AllOrNothingFeasible i := by
  simp only [check, shapeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hR, hs⟩, hd, hc, hr⟩ := h
  obtain ⟨u, c, hcyc, rfl⟩ := cycle_of_check hc
  exact ⟨⟨u.1.pos, u.2.pos, fun row h => (hs row h).1, fun row h => (hs row h).2,
    fun k hk => connected_of_rooted ((connectedCheck_iff hR).mp hd) hk⟩, u, c, hcyc,
    (rules_iff hR).mp hr⟩

/-! ### Size and completeness -/

private theorem regions_le (h : WellFormed i) : i.1 ≤ Fintype.card (Cell i) := by
  classical
  let r (k : Fin i.1) : Part i k.val := Classical.choice (h.2.2.2.2 k k.isLt).nonempty
  have inj : Function.Injective (fun k => (r k).val) := by
    intro a b he
    exact Fin.ext ((r a).property.symm.trans ((congrArg (region i) he).trans (r b).property))
  simpa using Fintype.card_le_of_injective _ inj

private theorem dimensions_le (h : WellFormed i) :
    rows i ≤ (bitEncode i).length ∧ cols i ≤ (bitEncode i).length := by
  have hi := PolyRaw.length_encode_snd_le i
  refine ⟨(PolyRaw.length_le_encode_list i.2).trans hi, ?_⟩
  have hm : i.2.headD [] ∈ i.2 := by
    rw [List.headD_eq_head?_getD, List.head?_eq_some_head (List.length_pos_iff.mp h.1)]
    exact List.head_mem _
  exact ((PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_mem_le hm)).trans hi

private theorem table_length {N : ℕ} {d : Cell i → ℕ} (hr : rows i ≤ N) (hc : cols i ≤ N)
    (hd : ∀ x, (d x).size ≤ 2 * N) :
    (bitEncode (tableOf d)).length ≤ N * (2 * (N * (2 * (2 * N) + 1)) + 1) := by
  refine (PolyRaw.length_encode_list_le _ _ fun row hrow => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [tableOf] using hr))
  obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hrow
  refine (PolyRaw.length_encode_list_le _ (2 * N) fun n hn => ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using hc))
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn
  rw [BinaryNatEncoding.length_bitEncode]
  exact hd _

private theorem path_length {N : ℕ} (hr : rows i ≤ N) (hc : cols i ≤ N) (l : List (Cell i)) :
    (bitEncode (l.map coord)).length ≤ l.length * (2 * (3 * N + 1) + 1) := by
  refine (PolyRaw.length_encode_list_le _ (3 * N + 1) fun a ha => ?_).trans (by simp)
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
  have h₁ := Nat.size_le.mpr ((x.1.isLt.trans_le hr).trans Nat.lt_two_pow_self)
  have h₂ := Nat.size_le.mpr ((x.2.isLt.trans_le hc).trans Nat.lt_two_pow_self)
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode, coord]
  omega

private theorem check_complete (h : WellFormed i) (hf : AllOrNothingFeasible i) :
    ∃ t : Cert, check (i, t) = true ∧
      (bitEncode t).length ≤ 22 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨u, c, hc, hs⟩ := hf
  obtain ⟨d, hd, hbd⟩ := exists_depth h
  have hR := (regions_le h).trans_eq length_cells.symm
  refine ⟨(tableOf d, c.support.map coord), ?_, ?_⟩
  · simp only [check, shapeCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨hR, fun row hr => ⟨h.2.2.1 row hr, h.2.2.2.1 row hr⟩⟩, (connectedCheck_iff hR).mpr hd,
      cycle_passes hc, (rules_iff hR).mpr hs⟩
  obtain ⟨hr, hw⟩ := dimensions_le h
  generalize (bitEncode i).length = N at *
  have hcard : Fintype.card (Cell i) ≤ N * N := by
    simpa only [Cell, Fintype.card_prod, Fintype.card_fin] using Nat.mul_le_mul hr hw
  have hD := table_length (d := d) hr hw fun x => Nat.size_le.mpr <| by
    rw [two_mul, pow_add]
    exact ((hbd x).trans_le hcard).trans_le
      (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le)
  have hl : c.support.length ≤ N * N + 1 := by
    rw [c.length_support]
    exact Nat.succ_le_succ ((hc.length_le_natCard.trans_eq Nat.card_eq_fintype_card).trans hcard)
  have hP := (path_length hr hw c.support).trans (Nat.mul_le_mul_right _ hl)
  rw [PolyRaw.length_encode_prod]
  nlinarith [Nat.zero_le (N ^ 2)]

/-- **ALL OR NOTHING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem allOrNothing_mem_NP :
    allOrNothingDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (α := AllOrNothingInstance) (β := Cert) ?_ ?_ ?_ ?_
    (P := fun i => WellFormed i ∧ AllOrNothingFeasible i) (fun x => ?_) polyRaw_check
    (fun _ _ h => check_sound h) (Polynomial.C 22 * (Polynomial.X + Polynomial.C 1) ^ 3)
    fun i h => by simpa using check_complete h.1 h.2
  · exact polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_list polyCanonical_nat))
  · exact polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_list polyDecodable_nat))
  · exact polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_nat))
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  · exact polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_nat))
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  · cases h : bitDecode (α := AllOrNothingInstance) x <;> simp [allOrNothingDec, h]

end MetaMathlibExt.Complexity.NPComplete.AllOrNothing
