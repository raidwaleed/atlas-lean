/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityP4BipartiteDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNatPair
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# 3-colorability of P₄-bipartite graphs belongs to NP

The verifier checks that the edge list describes a simple graph on the given vertices. It reads
three lists of natural numbers `X`, `Y` and `Z`. Membership in `X` determines the partition.
Vertices in `Y` get color 0, those in `Z` but not `Y` get color 1, and the rest get color 2.
Each edge must join different colors, and neither part may contain an induced path on four
vertices. To find such a path, try two edges as its first and last edges, in both orientations.
Three missing chords and the middle edge then determine the path.

For a yes-instance, listing only endpoints suffices: the proof constructs an accepted certificate
of encoded length at most 20 times the length of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit
open GraphColoring (Graph)

private abbrev Edges := List (ℕ × ℕ)

/-! ### The obstruction on a pair of edges -/

private def linked (E : Edges) (a b : ℕ) : Bool := E.contains (a, b) || E.contains (b, a)

private def obstruction {α : Type} (adj : α → α → Bool) (side : α → Bool) (a b c d : α) : Bool :=
  adj b c && !adj a c && !adj b d && !adj a d &&
    (side a == side b) && (side b == side c) && (side c == side d)

private def orientations {α : Type} (p : α → α → α → α → Bool) (a b c d : α) : Bool :=
  p a b c d || p b a c d || p a b d c || p b a d c

private def conflict (E : Edges) (X : List ℕ) : Bool :=
  E.any fun e => E.any fun f =>
    orientations (obstruction (linked E) X.contains) e.1 e.2 f.1 f.2

private theorem conflict_iff (E : Edges) (X : List ℕ) : conflict E X = true ↔
    ∃ a b c d, linked E a b = true ∧ linked E c d = true ∧
      obstruction (linked E) X.contains a b c d = true := by
  simp only [conflict, List.any_eq_true, orientations, Bool.or_eq_true]
  have link {a b : ℕ} : linked E a b = true ↔ (a, b) ∈ E ∨ (b, a) ∈ E := by simp [linked]
  simp only [link]
  constructor
  · rintro ⟨⟨a, b⟩, he, ⟨c, d⟩, hf, ((h | h) | h) | h⟩
    · exact ⟨a, b, c, d, .inl he, .inl hf, h⟩
    · exact ⟨b, a, c, d, .inr he, .inl hf, h⟩
    · exact ⟨a, b, d, c, .inl he, .inr hf, h⟩
    · exact ⟨b, a, d, c, .inr he, .inr hf, h⟩
  · rintro ⟨a, b, c, d, he | he, hf | hf, h⟩
    · exact ⟨(a, b), he, (c, d), hf, .inl (.inl (.inl h))⟩
    · exact ⟨(a, b), he, (d, c), hf, .inl (.inr h)⟩
    · exact ⟨(b, a), he, (c, d), hf, .inl (.inl (.inr h))⟩
    · exact ⟨(b, a), he, (d, c), hf, .inr h⟩

private theorem ends {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    {a b : ℕ} (h : linked E a b = true) : a < n ∧ b < n ∧ a ≠ b := by
  simp only [linked, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with h | h
  · obtain ⟨ha, hb, hn, -⟩ := hw.2 (a, b) h
    exact ⟨ha, hb, hn⟩
  · obtain ⟨hb, ha, hn, -⟩ := hw.2 (b, a) h
    exact ⟨ha, hb, Ne.symm hn⟩

private theorem linked_iff {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    (a b : Fin n) : linked E a.val b.val = true ↔ (Graph (n, E, 3)).Adj a b := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  constructor
  · intro h
    exact ⟨fun he => (ends hw h).2.2 (congrArg Fin.val he), by simpa [linked] using h⟩
  · exact fun h => by simpa [linked] using h.2

-- Any embedding into a part whose vertices all have the same list membership gives a conflict.
private theorem conflict_of_path {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    {X : List ℕ} {S : Set (Fin n)} (t : Bool) (hs : ∀ v ∈ S, X.contains v.val = t)
    (hp : (SimpleGraph.pathGraph 4).IsIndContained ((Graph (n, E, 3)).induce S)) :
    conflict E X = true := by
  obtain ⟨f⟩ := hp
  let v (i : Fin 4) : ℕ := (f i).val.val
  have h (i j : Fin 4) : linked E (v i) (v j) = true ↔ (SimpleGraph.pathGraph 4).Adj i j :=
    (linked_iff hw (f i).val (f j).val).trans f.map_rel_iff
  have side (i : Fin 4) : X.contains (v i) = t := hs _ (f i).property
  refine (conflict_iff E X).mpr ⟨v 0, v 1, v 2, v 3, (h 0 1).mpr (by decide),
    (h 2 3).mpr (by decide), ?_⟩
  have neg (i j : Fin 4) (hn : ¬ (SimpleGraph.pathGraph 4).Adj i j) :
      linked E (v i) (v j) = false := Bool.eq_false_iff.mpr fun e => hn ((h i j).mp e)
  simp only [obstruction, side, (h 1 2).mpr (by decide), neg 0 2 (by decide),
    neg 1 3 (by decide), neg 0 3 (by decide), beq_self_eq_true]
  rfl

private theorem partition_of_check {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    {X : List ℕ} (hc : conflict E X = false) : IsP4Bipartite (Graph (n, E, 3)) := by
  refine ⟨{v | X.contains v.val = true}, ?_, ?_⟩
  · intro hp
    exact Bool.false_ne_true (hc.symm.trans (conflict_of_path hw true (fun _ hv => hv) hp))
  · intro hp
    exact Bool.false_ne_true (hc.symm.trans (conflict_of_path hw false
      (fun _ hv => Bool.eq_false_iff.mpr hv) hp))

-- The path has distinct adjacency rows. Thus reflecting adjacency already gives injectivity,
-- even though the scan did not explicitly test distinctness of its four entries.
private theorem path_in_part {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    {S : Set (Fin n)} (a b c d : S) (hab : linked E a.val.val b.val.val = true)
    (hbc : linked E b.val.val c.val.val = true) (hcd : linked E c.val.val d.val.val = true)
    (hac : linked E a.val.val c.val.val = false) (hbd : linked E b.val.val d.val.val = false)
    (had : linked E a.val.val d.val.val = false) :
    (SimpleGraph.pathGraph 4).IsIndContained ((Graph (n, E, 3)).induce S) := by
  let f : Fin 4 → S := ![a, b, c, d]
  have symm (x y : ℕ) : linked E x y = linked E y x := Bool.or_comm _ _
  have diag (x : ℕ) : linked E x x = false := Bool.eq_false_iff.mpr fun h => (ends hw h).2.2 rfl
  have rel (i j : Fin 4) : ((Graph (n, E, 3)).induce S).Adj (f i) (f j) ↔
      (SimpleGraph.pathGraph 4).Adj i j := by
    rw [← show linked E (f i).val.val (f j).val.val = true ↔
      ((Graph (n, E, 3)).induce S).Adj (f i) (f j) from linked_iff hw _ _]
    fin_cases i <;> fin_cases j <;>
      simp [f, SimpleGraph.pathGraph_adj, diag, hab, hbc, hcd, hac, hbd, had,
        symm b.val.val a.val.val, symm c.val.val b.val.val, symm d.val.val c.val.val,
        symm c.val.val a.val.val, symm d.val.val b.val.val, symm d.val.val a.val.val]
  refine ⟨⟨⟨f, ?_⟩, rel _ _⟩⟩
  have rows : ∀ i j : Fin 4, (∀ k, (SimpleGraph.pathGraph 4).Adj i k ↔
      (SimpleGraph.pathGraph 4).Adj j k) → i = j := by decide
  intro i j hij
  apply rows i j
  intro k
  rw [← rel, ← rel, hij]

/-! ### Representing vertex sets by lists of endpoints -/

private def endpoints (E : Edges) : List ℕ := E.map Prod.fst ++ E.map Prod.snd

private theorem listed {E : Edges} {a b : ℕ} (h : linked E a b = true) :
    a ∈ endpoints E ∧ b ∈ endpoints E := by
  simp only [linked, Bool.or_eq_true, List.contains_iff_mem] at h
  simp only [endpoints, List.mem_append]
  rcases h with h | h
  · exact ⟨.inl (List.mem_map.mpr ⟨(a, b), h, rfl⟩), .inr (List.mem_map.mpr ⟨(a, b), h, rfl⟩)⟩
  · exact ⟨.inr (List.mem_map.mpr ⟨(b, a), h, rfl⟩), .inl (List.mem_map.mpr ⟨(b, a), h, rfl⟩)⟩

private theorem short_list {n : ℕ} (E : Edges) (S : Set (Fin n)) :
    ∃ X : List ℕ, (bitEncode X).length ≤ 4 * (bitEncode E).length ∧
      ∀ v : Fin n, v.val ∈ endpoints E → (X.contains v.val = true ↔ v ∈ S) := by
  classical
  let X := (endpoints E).filter fun a => decide (∃ v : Fin n, v ∈ S ∧ v.val = a)
  refine ⟨X, (length_bitEncode_sublist List.filter_sublist).trans ?_, fun v hv => ?_⟩
  · rw [endpoints, PolyRaw.encode_append, List.length_append]
    exact ListNatPair.projection_length_le (bitDecode_bitEncode E)
  · simp only [X, List.contains_iff_mem, List.mem_filter, hv, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨w, hw, he⟩ => Fin.ext he ▸ hw, fun h => ⟨v, h, rfl⟩⟩

private theorem short_partition {n : ℕ} {E : Edges} (hw : GraphColoring.WellFormed (n, E, 3))
    (hp : IsP4Bipartite (Graph (n, E, 3))) :
    ∃ X : List ℕ, (bitEncode X).length ≤ 4 * (bitEncode E).length ∧ conflict E X = false := by
  obtain ⟨S, hS, hT⟩ := hp
  obtain ⟨X, hx, member⟩ := short_list E S
  refine ⟨X, hx, Bool.eq_false_iff.mpr ?_⟩
  intro hc
  obtain ⟨a, b, c, d, hab, hcd, h⟩ := (conflict_iff E X).mp hc
  simp only [obstruction, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hbc, hac⟩, hbd⟩, had⟩, e₁⟩, e₂⟩, e₃⟩ := h
  obtain ⟨ha, hb, -⟩ := ends hw hab
  obtain ⟨hc, hd, -⟩ := ends hw hcd
  have ma := member ⟨a, ha⟩ (listed hab).1
  have mb := member ⟨b, hb⟩ (listed hab).2
  have mc := member ⟨c, hc⟩ (listed hcd).1
  have md := member ⟨d, hd⟩ (listed hcd).2
  by_cases h : X.contains a = true
  · exact hS (path_in_part hw ⟨_, ma.mp h⟩ ⟨_, mb.mp (e₁ ▸ h)⟩
      ⟨_, mc.mp ((e₁.trans e₂) ▸ h)⟩ ⟨_, md.mp ((e₁.trans (e₂.trans e₃)) ▸ h)⟩
      hab hbc hcd hac hbd had)
  · exact hT (path_in_part hw ⟨_, mt ma.mpr h⟩ ⟨_, mt mb.mpr (e₁ ▸ h)⟩
      ⟨_, mt mc.mpr ((e₁.trans e₂) ▸ h)⟩ ⟨_, mt md.mpr ((e₁.trans (e₂.trans e₃)) ▸ h)⟩
      hab hbc hcd hac hbd had)

/-! ### Checking the partition and the coloring -/

private def color (Y Z : List ℕ) (a : ℕ) : Fin 3 :=
  if Y.contains a then 0 else if Z.contains a then 1 else 2

private def check (q : ThreeColorabilityP4BipartiteInstance × List ℕ × List ℕ × List ℕ) : Bool :=
  letI : Decidable (GraphColoring.WellFormed (withThreeColors q.1)) := by
    unfold GraphColoring.WellFormed withThreeColors
    infer_instance
  let c := color q.2.2.1 q.2.2.2
  decide (GraphColoring.WellFormed (withThreeColors q.1)) &&
    decide (∀ e ∈ q.1.2, c e.1 ≠ c e.2) && !conflict q.1.2 q.2.1

private theorem polyCheck : PolyRaw check := by
  unfold check
  simp only [GraphColoring.WellFormed, ← List.dedup_eq_self, Bool.decide_and,
    List.decide_forall_mem, ne_eq, Fin.ext_iff, decide_not, color, apply_ite Fin.val, conflict,
    orientations, obstruction, linked, List.contains_eq_mem, Bool.beq_eq_decide_eq]
  fun_prop

/-- **3-COLORABILITY OF P_4-BIPARTITE GRAPHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityP4Bipartite_mem_NP :
    threeColorabilityP4BipartiteDec ∈ Cslib.Complexity.NP := by
  have can := polyCanonical_list polyCanonical_nat
  have dec := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ ThreeColorabilityP4BipartiteFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (polyCanonical_prod can (polyCanonical_prod can can))
    (polyDecodable_prod dec (polyDecodable_prod dec dec)) ?_ polyCheck ?_
    (Polynomial.C 20 * Polynomial.X) ?_
  · intro x
    cases h : bitDecode (α := ThreeColorabilityP4BipartiteInstance) x <;>
      simp [threeColorabilityP4BipartiteDec, h]
  · rintro ⟨n, E⟩ ⟨X, Y, Z⟩ h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨hw, proper⟩, hc⟩ := h
    refine ⟨⟨hw, partition_of_check hw hc⟩,
      ⟨SimpleGraph.Coloring.mk (fun v => color Y Z v.val) fun {v w} hvw => ?_⟩⟩
    have he := (linked_iff hw v w).mpr hvw
    simp only [linked, Bool.or_eq_true, List.contains_iff_mem] at he
    exact he.elim (proper (v.val, w.val)) (fun h => (proper (w.val, v.val) h).symm)
  · rintro ⟨n, E⟩ ⟨⟨hw, hp⟩, ⟨C⟩⟩
    change GraphColoring.WellFormed (n, E, 3) at hw
    change (Graph (n, E, 3)).Coloring (Fin 3) at C
    obtain ⟨X, hx, hc⟩ := short_partition hw hp
    obtain ⟨Y, hy, my⟩ := short_list E {v : Fin n | C v = 0}
    obtain ⟨Z, hz, mz⟩ := short_list E {v : Fin n | C v = 1}
    refine ⟨(X, Y, Z), ?_, ?_⟩
    · simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      refine ⟨⟨hw, ?_⟩, hc⟩
      have agree (v : Fin n) (hv : v.val ∈ endpoints E) : color Y Z v.val = C v := by
        simp only [color, my v hv, mz v hv, Set.mem_ofPred_eq]
        exact (show ∀ t : Fin 3, (if t = 0 then 0 else if t = 1 then 1 else 2) = t by decide) _
      rintro ⟨a, b⟩ he
      have hab : linked E a b = true := by simp [linked, he]
      obtain ⟨ha, hb, -⟩ := ends hw hab
      rw [agree ⟨a, ha⟩ (listed hab).1, agree ⟨b, hb⟩ (listed hab).2]
      exact C.valid ((linked_iff hw _ _).mp hab)
    · simp only [length_bitEncode_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityP4Bipartite
