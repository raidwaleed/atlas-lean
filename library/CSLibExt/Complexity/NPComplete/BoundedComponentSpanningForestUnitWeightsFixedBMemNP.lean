/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedBDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent

/-!
# NP membership of BOUNDED COMPONENT SPANNING FOREST with unit weights and fixed bound

A certificate gives every vertex a root and a depth, as two lists indexed by the vertices. Vertices
with the same root form one part. The verifier checks that the instance is well formed, that there
are at most `K` different roots, that the weights in each part sum to at most `B`, and that every
vertex that is not its own root has a neighbour of smaller depth with the same root. Hence each part
is connected. Conversely, choose a root in each part of a solution and use the distances to it
inside the part as depths. The explicit list of weights bounds the number of vertices even though
the vertex count is encoded in binary.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB

open MetaMathlibExt BitstringEncoding
open BoundedComponentSpanningForest (BoundedComponentSpanningForestFeasible)
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- The roots and the depths of the vertices, in vertex order.
local notation "ForestCert" => List ℕ × List ℕ

-- The verifier's test, where `v`, `u` and `w` run through the positions in the list of weights.
private def Check (B : ℕ) (i : FixedBoundInstance) (c : ForestCert) : Prop :=
  WellFormed B i ∧
    ((List.range i.2.2.1.length).map fun v => c.1.getD v 0).dedup.length ≤ i.2.2.2 ∧
    ∀ v ∈ List.range i.2.2.1.length,
      ((List.range i.2.2.1.length).map fun u =>
        if c.1.getD u 0 = c.1.getD v 0 then i.2.2.1.getD u 0 else 0).sum ≤ B ∧
      (c.1.getD v 0 = v ∨ ∃ w ∈ List.range i.2.2.1.length,
        ((v, w) ∈ i.2.1 ∨ (w, v) ∈ i.2.1) ∧ c.1.getD w 0 = c.1.getD v 0 ∧
          c.2.getD w 0 < c.2.getD v 0)

private instance instDecidableCheck (B : ℕ) (i : FixedBoundInstance) (c : ForestCert) :
    Decidable (Check B i c) := by
  unfold Check WellFormed BoundedComponentSpanningForest.WellFormed
  infer_instance

-- Suppose that `c u = c v` exactly when `L` has the same entry at `u` and `v`. Then the sum over
-- positions in `Check` is the sum over the vertices `u : Fin n` with `c u = c v`.
private theorem sum_part {n k : ℕ} (W L : List ℕ) (c : Fin n → Fin k) (v : Fin n)
    (hc : ∀ u, c u = c v ↔ L.getD u 0 = L.getD v 0) :
    ((List.range n).map fun u => if L.getD u 0 = L.getD v 0 then W.getD u 0 else 0).sum =
      ∑ u with c u = c v, W.getD u 0 := by
  rw [Finset.sum_filter]
  simp only [hc]
  exact (Fin.sum_univ_eq_sum_range
    (fun u => if L.getD u 0 = L.getD v 0 then W.getD u 0 else 0) n).symm

private theorem sound {B : ℕ} {i : FixedBoundInstance} {c : ForestCert} (h : Check B i c) :
    WellFormed B i ∧ BoundedComponentSpanningForestFeasible (withBound i B) := by
  classical
  obtain ⟨n, E, W, K⟩ := i
  obtain ⟨L, D⟩ := c
  obtain ⟨hw, hK, h⟩ := h
  obtain rfl : W.length = n := hw.1.2.1
  let S := ((List.range W.length).map fun v => L.getD v 0).toFinset
  let c (v : Fin W.length) : Fin S.card := S.equivFin ⟨L.getD v 0, List.mem_toFinset.mpr
    (List.mem_map.mpr ⟨v, List.mem_range.mpr v.isLt, rfl⟩)⟩
  have hc (u v) : c u = c v ↔ L.getD u 0 = L.getD v 0 := by simp [c]
  have cs : Function.Surjective c := fun j => by
    obtain ⟨⟨t, ht⟩, rfl⟩ := S.equivFin.surjective j
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact ⟨⟨v, List.mem_range.mp hv⟩, rfl⟩
  refine ⟨hw, S.card, (List.card_toFinset _).trans_le hK, c, cs, fun j => ?_⟩
  obtain ⟨v, rfl⟩ := cs j
  refine ⟨?_, (sum_part W L c v fun u => hc u v).symm.trans_le (h v (List.mem_range.mpr v.isLt)).1⟩
  let G := (edgeGraph W.length E).induce {u | c u = c v}
  have reaches : ∀ d, ∀ u : {u // c u = c v}, D.getD u.val 0 = d →
      ∃ r : {u // c u = c v}, r.val.val = L.getD v 0 ∧ G.Reachable u r := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro u hd
      have hu := (hc _ _).mp u.property
      rcases (h u.val (List.mem_range.mpr u.val.isLt)).2 with hr | ⟨w, hwn, he, hrw, hlt⟩
      · exact ⟨u, hr.symm.trans hu, .refl _⟩
      · let z : {u // c u = c v} := ⟨⟨w, List.mem_range.mp hwn⟩, (hc _ _).mpr (hrw.trans hu)⟩
        obtain ⟨r, hr, hzr⟩ := ih _ (hd ▸ hlt) z rfl
        have hadj : G.Adj u z := ⟨fun hz => hlt.ne' (congrArg (fun x => D.getD x.val 0) hz), he⟩
        exact ⟨r, hr, hadj.reachable.trans hzr⟩
  obtain ⟨r, hr, -⟩ := reaches _ ⟨v, rfl⟩ rfl
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.mpr ⟨r, fun u => ?_⟩
  obtain ⟨s, hs, hus⟩ := reaches _ u rfl
  obtain rfl : r = s := Subtype.ext (Fin.ext (hr.trans hs.symm))
  exact hus.symm

private theorem complete {B : ℕ} {i : FixedBoundInstance} (hw : WellFormed B i)
    (hf : BoundedComponentSpanningForestFeasible (withBound i B)) :
    ∃ c : ForestCert, Check B i c ∧
      (bitEncode c).length ≤ 3 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1 := by
  classical
  obtain ⟨n, E, W, K⟩ := i
  obtain rfl : W.length = n := hw.1.2.1
  obtain ⟨k, hk, c, hs, hf⟩ := hf
  dsimp only [withBound] at hk c hs hf
  -- A root in each part, and the distances to it inside the part.
  let r (j : Fin k) : {v // c v = j} := ⟨Function.surjInv hs j, Function.surjInv_eq hs j⟩
  let dist (j : Fin k) (u : {v // c v = j}) :=
    ((edgeGraph W.length E).induce {v | c v = j}).dist (r j) u
  let d (v : Fin W.length) := dist (c v) ⟨v, rfl⟩
  have hd : ∀ (j : Fin k) (u : {v // c v = j}), d u.val = dist j u := by
    rintro _ ⟨v, rfl⟩
    rfl
  have hdn (v : Fin W.length) : d v < W.length := by
    obtain ⟨p, hp, hl⟩ := (hf (c v)).1.exists_path_of_dist (r (c v)) ⟨v, rfl⟩
    exact (hl.ge.trans_lt hp.length_lt).trans_le
      ((Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _))
  have hrc (u v : Fin W.length) : c u = c v ↔ (r (c u)).val.val = (r (c v)).val.val :=
    ⟨fun h => by rw [h], fun h => by rw [← (r (c u)).property, Fin.ext h, (r (c v)).property]⟩
  let L := List.ofFn fun v => (r (c v)).val.val
  let D := List.ofFn d
  have hL (v : Fin W.length) : L.getD v 0 = (r (c v)).val.val := by simp [L]
  have hD (v : Fin W.length) : D.getD v 0 = d v := by simp [D]
  refine ⟨(L, D), ⟨hw, ?_, fun v hv => ?_⟩, ?_⟩
  · rw [← List.card_toFinset]
    refine ((Finset.card_le_card (t := Finset.univ.image fun j => (r j).val.val) ?_).trans
      Finset.card_image_le).trans (by simpa using hk)
    intro t ht
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
    exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, (hL ⟨v, List.mem_range.mp hv⟩).symm⟩
  · lift v to Fin W.length using List.mem_range.mp hv
    refine ⟨(sum_part W L c v fun u => by rw [hL, hL, hrc]).trans_le (hf (c v)).2, ?_⟩
    rw [hL]
    by_cases h : (⟨v, rfl⟩ : {u // c u = c v}) = r (c v)
    · exact .inl (congrArg (fun u => u.val.val) h.symm)
    · obtain ⟨w, hadj, hlt⟩ := SimpleGraph.exists_parent (hf (c v)).1 h
      refine .inr ⟨w.val, List.mem_range.mpr w.val.isLt, hadj.2, ?_, ?_⟩
      · rw [hL, w.property]
      · rw [hD, hD, hd _ w]
        exact Nat.lt_of_succ_le hlt.le
  · have len (f : Fin W.length → ℕ) (h : ∀ v, f v < W.length) := bounded_nat_list_encode_length_le
      (List.ofFn f) (bitEncode W).length (by simpa using PolyRaw.length_le_encode_list W)
      (by simpa [List.mem_ofFn] using fun v => (h v).trans_le (PolyRaw.length_le_encode_list W))
    have hLl := len _ fun v => (r (c v)).val.isLt
    have hDl := len d hdn
    simp only [PolyRaw.encode_prod, List.length_append, length_delimit, L, D] at hLl hDl ⊢
    nlinarith

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyCheck {B : ℕ} (hB : 3 ≤ B) :
    PolyRaw fun q : FixedBoundInstance × ForestCert => decide (Check B q.1 q.2) := by
  -- The bound `B` is fixed and positive, so well-formedness needs no test of `0 < B`.
  have hB₀ : 0 < B := by omega
  simp only [Check, WellFormed, BoundedComponentSpanningForest.WellFormed, hB₀, and_true,
    ← List.dedup_eq_self, ne_eq, Bool.decide_and, Bool.decide_or, decide_not,
    List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

/-- **BOUNDED COMPONENT SPANNING FOREST with unit weights belongs to NP for every fixed `B ≥ 3`.**
A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem boundedComponentSpanningForestUnitWeightsFixedB_mem_NP (B : ℕ) (hB : 3 ≤ B) :
    boundedComponentSpanningForestUnitWeightsDec B ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := FixedBoundInstance) (β := ForestCert)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn))
      (polyCanonical_prod (polyCanonical_list cn) cn)))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
      (polyDecodable_prod (polyDecodable_list dn) dn)))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (P := fun i => WellFormed B i ∧ BoundedComponentSpanningForestFeasible (withBound i B))
    (fun x => ?_) (polyCheck hB) (fun _ _ h => sound (of_decide_eq_true h))
    (3 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1) fun i h => ?_
  · cases h : bitDecode (α := FixedBoundInstance) x <;>
      simp [boundedComponentSpanningForestUnitWeightsDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.BoundedComponentSpanningForestUnitWeightsFixedB
