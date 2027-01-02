/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TilepaintDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# TILEPAINT belongs to NP

The verifier takes a list of black tile names and a table of cell ranks. It checks the grid
shape and counts black cells directly over the row and column ranges of the input. Within each
tile it allows at most one rank-zero cell and requires every other cell to have a neighbour
of smaller rank in the same tile. For a well-formed, feasible instance, `complete` uses the
tile names at black cells and distances to one chosen cell per tile. The encoded length of
this witness is at most $4n^2 + 5n + 1$, where $n$ is the length of the canonical instance
encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Tilepaint

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The checks on numbers and lists -/

private abbrev Table := List (List ℕ)
private abbrev Cert := List ℕ × Table

private def entry (t : Table) (r c : ℕ) := (t.getD r []).getD c 0

private abbrev Beside (r c s t : ℕ) :=
  ((r + 1 = s ∨ s + 1 = r) ∧ c = t) ∨ ((c + 1 = t ∨ t + 1 = c) ∧ r = s)

private abbrev Tree (g d : Table) (rs cs : List ℕ) :=
  ∀ r ∈ rs, ∀ c ∈ cs,
    (entry d r c = 0 → ∀ s ∈ rs, ∀ t ∈ cs,
      entry g r c = entry g s t → entry d s t = 0 → r = s ∧ c = t) ∧
    (¬entry d r c = 0 → ∃ s ∈ rs, ∃ t ∈ cs,
      entry g r c = entry g s t ∧ Beside r c s t ∧ entry d s t < entry d r c)

private def tally (n : ℕ) (p : ℕ → Bool) := ((List.range n).filter p).length

private abbrev Accept (i : TilepaintInstance) (z : Cert) :=
  0 < rows i ∧ 0 < cols i ∧ (∀ row ∈ i.1, row.length = cols i) ∧
  i.2.1.length = rows i ∧ i.2.2.length = cols i ∧
  Tree i.1 z.2 (List.range (rows i)) (List.range (cols i)) ∧
  (∀ r ∈ List.range (rows i),
    tally (cols i) (fun c => decide (entry i.1 r c ∈ z.1)) = i.2.1.getD r 0) ∧
  ∀ c ∈ List.range (cols i),
    tally (rows i) (fun r => decide (entry i.1 r c ∈ z.1)) = i.2.2.getD c 0

private theorem testsAccept :
    PolyRaw (fun x : TilepaintInstance × Cert => decide (Accept x.1 x.2)) := by
  unfold Accept Tree Beside rows cols tally entry
  simp only [Bool.decide_and, List.decide_forall_mem, List.decide_exists_mem,
    decide_implies, dite_eq_ite, ite_not, Bool.decide_or]
  fun_prop

/-! ### Soundness of the local rules -/

private theorem tally_fin {n : ℕ} {p : ℕ → Bool} {b : Fin n → Bool}
    (hb : ∀ j, b j = p j) :
    (Finset.univ.filter fun j => b j = true).card = tally n p := by
  rw [tally, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    Finset.filter_map, Finset.card_map]
  simp only [hb, Function.comp_def, Fin.valEmbedding_apply]

private abbrev Cell (i : TilepaintInstance) := Fin (rows i) × Fin (cols i)

private theorem adjacent {i : TilepaintInstance} (p q : Cell i) :
    (tileGraph i).Adj p q ↔ tile i p = tile i q ∧ Beside p.1 p.2 q.1 q.2 := by
  have h : (grid (rows i) (cols i)).Adj p q ↔ Beside p.1 p.2 q.1 q.2 := by
    simp only [grid, SimpleGraph.boxProd_adj, SimpleGraph.pathGraph_adj, Fin.ext_iff, Beside]
  rw [tileGraph, SimpleGraph.inf_adj, SimpleGraph.fromRel_adj]
  exact ⟨fun ⟨e, _, he⟩ => ⟨he.elim id Eq.symm, h.mp e⟩,
    fun ⟨he, hv⟩ => ⟨h.mpr hv, (h.mpr hv).ne, Or.inl he⟩⟩

private theorem connected {i : TilepaintInstance} {d : Table}
    (ht : Tree i.1 d (List.range (rows i)) (List.range (cols i)))
    (p q : Cell i) (he : tile i p = tile i q) : (tileGraph i).Reachable p q := by
  let rank := fun p : Cell i => entry d p.1 p.2
  have root (a : Cell i) : ∃ b : Cell i,
      (tileGraph i).Reachable a b ∧ tile i a = tile i b ∧ rank b = 0 := by
    induction a using WellFounded.induction (measure rank).wf with
    | h a ih =>
      by_cases hz : rank a = 0
      · exact ⟨a, .refl _, rfl, hz⟩
      obtain ⟨s, hs, t, ht', heq, hn, hlt⟩ :=
        (ht _ (List.mem_range.mpr a.1.isLt) _ (List.mem_range.mpr a.2.isLt)).2 hz
      let b : Cell i := (⟨s, List.mem_range.mp hs⟩, ⟨t, List.mem_range.mp ht'⟩)
      obtain ⟨c, hbc, hec, hzc⟩ := ih b hlt
      exact ⟨c, ((adjacent a b).mpr ⟨heq, hn⟩).reachable.trans hbc, heq.trans hec, hzc⟩
  obtain ⟨a, ha, hpa, hza⟩ := root p
  obtain ⟨b, hb, hqb, hzb⟩ := root q
  have hu := (ht _ (List.mem_range.mpr a.1.isLt) _ (List.mem_range.mpr a.2.isLt)).1 hza
    _ (List.mem_range.mpr b.1.isLt) _ (List.mem_range.mpr b.2.isLt)
    (hpa.symm.trans (he.trans hqb)) hzb
  have hab : a = b := Prod.ext (Fin.ext hu.1) (Fin.ext hu.2)
  exact ha.trans (hab.symm ▸ hb.symm : (tileGraph i).Reachable a q)

private theorem sound {i : TilepaintInstance} {z : Cert} (ha : Accept i z) :
    WellFormed i ∧ TilepaintFeasible i := by
  obtain ⟨hr, hc, hrect, hrows, hcols, ht, hu, hv⟩ := ha
  refine ⟨⟨hr, hc, hrect, hrows, hcols, connected ht⟩,
    fun p => decide (tile i p ∈ z.1), fun p q he => by simp only [he], fun r => ?_, fun c => ?_⟩
  · exact (tally_fin (fun _ => rfl)).trans (hu _ (List.mem_range.mpr r.isLt))
  · exact (tally_fin (fun _ => rfl)).trans (hv _ (List.mem_range.mpr c.isLt))

/-! ### Constructing the rank table -/

private def tab (m n : ℕ) (f : ℕ → ℕ → ℕ) : Table :=
  (List.range m).map fun r => (List.range n).map (f r)

private theorem entry_tab {m n r c : ℕ} {f : ℕ → ℕ → ℕ} (hr : r < m) (hc : c < n) :
    entry (tab m n f) r c = f r c := by
  simp [entry, tab, List.getD, List.getElem?_range hr, List.getElem?_range hc]

-- Distances are taken only within a tile. The choice of destination depends on the name,
-- not the cell, so two rank-zero cells in the same tile must coincide.
private theorem tree_tab {i : TilepaintInstance} (hw : WellFormed i) :
    ∃ f : ℕ → ℕ → ℕ, (∀ r c, f r c ≤ rows i * cols i) ∧
      Tree i.1 (tab (rows i) (cols i) f) (List.range (rows i)) (List.range (cols i)) := by
  classical
  let _ : Nonempty (Cell i) := ⟨(⟨0, hw.1⟩, ⟨0, hw.2.1⟩)⟩
  let dest (p : Cell i) := Function.invFun (tile i) (tile i p)
  have reach (p : Cell i) : (tileGraph i).Reachable p (dest p) :=
    hw.2.2.2.2.2 p _ (Function.invFun_eq ⟨p, rfl⟩).symm
  let f (r c : ℕ) := if hr : r < rows i then if hc : c < cols i then
    let p : Cell i := (⟨r, hr⟩, ⟨c, hc⟩)
    (tileGraph i).dist p (dest p) else 0 else 0
  let d := tab (rows i) (cols i) f
  have rank (p : Cell i) : entry d p.1 p.2 = (tileGraph i).dist p (dest p) := by
    rw [entry_tab p.1.isLt p.2.isLt]
    simp [f]
  refine ⟨f, ?_, ?_⟩
  · intro r c
    unfold f
    split_ifs with hr hc
    · obtain ⟨w, hp, he⟩ := (reach (⟨r, hr⟩, ⟨c, hc⟩)).exists_path_of_dist
      simpa [Nat.card_eq_fintype_card, he] using hp.length_lt_natCard.le
    all_goals exact Nat.zero_le _
  · intro r hr c hc
    let p : Cell i := (⟨r, List.mem_range.mp hr⟩, ⟨c, List.mem_range.mp hc⟩)
    constructor
    · intro hp s hs t ht htile hq
      let q : Cell i := (⟨s, List.mem_range.mp hs⟩, ⟨t, List.mem_range.mp ht⟩)
      have ep := (reach p).dist_eq_zero_iff.mp ((rank p).symm.trans hp)
      have eq := (reach q).dist_eq_zero_iff.mp ((rank q).symm.trans hq)
      have hpq : p = q := ep.trans ((congrArg (Function.invFun (tile i)) htile).trans eq.symm)
      exact ⟨congrArg (fun a : Cell i => a.1.val) hpq, congrArg (fun a : Cell i => a.2.val) hpq⟩
    · intro hn
      have descend {a b : Cell i} (walk : (tileGraph i).Walk a b)
          (he : walk.length = (tileGraph i).dist a b) (hne : (tileGraph i).dist a b ≠ 0) :
          ∃ q, (tileGraph i).Adj a q ∧ (tileGraph i).dist q b < (tileGraph i).dist a b := by
        cases walk with
        | nil => exact (hne he.symm).elim
        | cons ha w =>
          refine ⟨_, ha, (SimpleGraph.dist_le w).trans_lt ?_⟩
          rw [← he, SimpleGraph.Walk.length_cons]
          exact Nat.lt_succ_self _
      obtain ⟨w, he⟩ := (reach p).exists_walk_length_eq_dist
      obtain ⟨q, ha, hlt⟩ := descend w he (fun h => hn ((rank p).trans h))
      obtain ⟨heq, hb⟩ := (adjacent p q).mp ha
      refine ⟨q.1, List.mem_range.mpr q.1.isLt, q.2, List.mem_range.mpr q.2.isLt, heq, hb, ?_⟩
      change entry d q.1 q.2 < entry d p.1 p.2
      have hd : dest p = dest q := congrArg (Function.invFun (tile i)) heq
      rw [rank, rank, ← hd]
      exact hlt

/-! ### Bounding the witness constructed for a well-formed, feasible instance -/

private theorem tab_bound {m n N : ℕ} {f : ℕ → ℕ → ℕ} (hm : m ≤ N) (hmn : m * n ≤ N)
    (hf : ∀ r c, f r c ≤ m * n) :
    (bitEncode (tab m n f)).length ≤ 2 * (N * (2 * N + 1)) + N := by
  refine (length_bitEncode_list_le (m := n * (2 * N + 1)) ?_).trans ?_
  · intro row hrow
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hrow
    refine (length_bitEncode_list_le (m := N) ?_).trans (by simp)
    intro a ha
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self _).trans ((hf r c).trans hmn)
  · simp only [tab, List.length_map, List.length_range]
    rw [Nat.mul_add m, Nat.mul_one, Nat.mul_left_comm m 2, ← Nat.mul_assoc m n]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hmn)) hm

private theorem complete {i : TilepaintInstance} (hw : WellFormed i) (hf : TilepaintFeasible i) :
    ∃ z, Accept i z ∧ (bitEncode z).length ≤
      let n := (bitEncode i).length
      2 * n + 1 + (2 * (n * (2 * n + 1)) + n) := by
  classical
  obtain ⟨black, ht, hr, hc⟩ := hf
  obtain ⟨d, hd, htree⟩ := tree_tab hw
  let _ : Nonempty (Cell i) := ⟨(⟨0, hw.1⟩, ⟨0, hw.2.1⟩)⟩
  let b := i.1.flatten.filter fun name => black (Function.invFun (tile i) name)
  have hb (p : Cell i) : black p = decide (tile i p ∈ b) := by
    have hrow : i.1.getD p.1 [] ∈ i.1 := by
      rw [List.getD_eq_getElem _ _ p.1.isLt]
      exact List.getElem_mem _
    have hmem : tile i p ∈ i.1.flatten := by
      refine List.mem_flatten.mpr ⟨_, hrow, ?_⟩
      rw [tile, List.getD_eq_getElem (i.1.getD p.1 []) 0 (by rw [hw.2.2.1 _ hrow]; exact p.2.isLt)]
      exact List.getElem_mem _
    rw [Bool.eq_iff_iff, decide_eq_true_eq, List.mem_filter, and_iff_right hmem,
      ht _ p (Function.invFun_eq ⟨p, rfl⟩)]
  refine ⟨(b, tab (rows i) (cols i) d), ?_, ?_⟩
  · refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, htree, fun r h => ?_, fun c h => ?_⟩
    · let j : Fin (rows i) := ⟨r, List.mem_range.mp h⟩
      exact (tally_fin (b := fun c => black (j, c)) (fun c => hb (j, c))).symm.trans (hr j)
    · let j : Fin (cols i) := ⟨c, List.mem_range.mp h⟩
      exact (tally_fin (b := fun r => black (r, j)) (fun r => hb (r, j))).symm.trans (hc j)
  · have hg : (bitEncode i.1).length ≤ (bitEncode i).length := by
      rw [length_bitEncode_prod i]; omega
    have hflat : (bitEncode i.1.flatten).length ≤ (bitEncode i).length := by
      refine le_trans ?_ hg
      induction i.1 with
      | nil => exact le_rfl
      | cons row g ih =>
        rw [List.flatten_cons, PolyRaw.encode_append, List.length_append, length_bitEncode_cons]
        omega
    have hcells : rows i * cols i ≤ (bitEncode i).length := by
      have h := (length_le_length_bitEncode _).trans hflat
      rw [List.length_flatten, List.map_eq_replicate_iff.mpr hw.2.2.1, List.sum_replicate_nat] at h
      exact h
    have hb' : (bitEncode b).length ≤ (bitEncode i).length :=
      (length_bitEncode_sublist List.filter_sublist).trans hflat
    rw [length_bitEncode_prod]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb') _)
      (tab_bound ((length_le_length_bitEncode _).trans hg) hcells hd)

/-- **TILEPAINT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem tilepaint_mem_NP :
    tilepaintDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_list polyCanonical_nat
  have d := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TilepaintFeasible i)
    (polyCanonical_prod (polyCanonical_list c) (polyCanonical_prod c c))
    (polyDecodable_prod (polyDecodable_list d) (polyDecodable_prod d d))
    (polyCanonical_prod c (polyCanonical_list c)) (polyDecodable_prod d (polyDecodable_list d))
    (fun x => ?_) testsAccept (fun _ _ h => sound (of_decide_eq_true h))
    (2 * Polynomial.X + 1 + (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + Polynomial.X))
    (fun i h => ?_)
  · cases hx : bitDecode (α := TilepaintInstance) x <;> simp [tilepaintDec, hx]
  · obtain ⟨z, hz, hlen⟩ := complete h.1 h.2
    exact ⟨z, decide_eq_true hz, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.Tilepaint
