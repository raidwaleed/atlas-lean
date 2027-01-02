/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonianMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.ListBasic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Arithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Combinatorics.SimpleGraph.CubicPorts
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.ProdSigma

/-!
# SAT reduces to feedback vertex set on planar four-regular Hamiltonian graphs

The decision language tests Hamiltonicity. Expand a cubic planar graph using one port per
edge and a triangle of incidences at each vertex. The budget permits deleting every vertex,
so acceptance depends on the existence of a Hamiltonian cycle in the expansion. The reduction
does not produce a tour and does not require the output on a negative input to have one.
-/

namespace MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonian

open SimpleGraph Sum MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance HamiltonianCycleUndirectedFeasible)
open FeedbackVertexSet (FeedbackVertexSetInstance FeedbackVertexSetFeasible)
open Cslib.Complexity.PolynomialEncoding

private abbrev Edges := List (ℕ × ℕ)

-- The first m numbers name ports. The next 2m alternate the two ends of each edge.
private def index (E : Edges) (i : ℕ) := (i - E.length) / 2

private def owner (E : Edges) (i : ℕ) :=
  let e := E.getD (index E i) (0, 0)
  if (i - E.length) % 2 = 0 then e.1 else e.2

private def linked (E : Edges) (i j : ℕ) : Bool :=
  if i < E.length then
    let e := E.getD i (0, 0)
    !decide (i = index E j) && (decide (e.1 = owner E j) || decide (e.2 = owner E j))
  else decide (owner E i = owner E j)

private def keep (E : Edges) (ij : ℕ × ℕ) :=
  (decide (ij.1 < ij.2) && !decide (ij.2 < E.length)) && linked E ij.1 ij.2

private def edges (E : Edges) : Edges :=
  let labels := List.range (3 * E.length)
  (labels ×ˢ labels).filter (keep E)

private def output (I : HamiltonianCycleUndirectedInstance) : FeedbackVertexSetInstance :=
  (3 * I.2.length, edges I.2, 3 * I.2.length)

section Algorithm

variable {α : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
  {L : α → Edges} {i j : α → ℕ}

private theorem binary_eq (hi : IsPolyTime i) (hj : IsPolyTime j) :
    IsPolyTime fun x => decide (i x = j x) :=
  (isPolyTime_fun_pair hi hj).comp PolyRaw.natEq.isPolyTime

private theorem lookup (hL : IsPolyTime L) (hi : UPoly i) :
    IsPolyTime fun x => (L x).getD (i x) (0, 0) := by
  simpa using isPolyTime_getD hL hi (isPolyTime_fun_const (0, 0))

private theorem poly_index (hL : IsPolyTime L) (hi : UPoly i) :
    UPoly fun x => index (L x) (i x) := (hi.sub (upoly_length hL)).div (upoly_const 2)

private theorem poly_owner (hL : IsPolyTime L) (hi : UPoly i) :
    IsPolyTime fun x => owner (L x) (i x) := by
  have he := lookup hL (poly_index hL hi)
  have hb := isPolyTime_ueq ((hi.sub (upoly_length hL)).mod (upoly_const 2)) (upoly_const 0)
  simpa [owner] using isPolyTime_fun_ite hb (he.comp isPolyTime_prod_fst)
    (he.comp isPolyTime_prod_snd)

private theorem poly_keep (hL : IsPolyTime L) (hi : UPoly i) (hj : UPoly j) :
    IsPolyTime fun x => keep (L x) (i x, j x) := by
  have hm := upoly_length hL
  have he := lookup hL hi
  have ho := poly_owner hL hj
  have hp := isPolyTime_fun_and (isPolyTime_fun_not (isPolyTime_ueq hi (poly_index hL hj)))
    (isPolyTime_fun_combine (· || ·) (binary_eq (he.comp isPolyTime_prod_fst) ho)
      (binary_eq (he.comp isPolyTime_prod_snd) ho))
  have h := isPolyTime_fun_ite (isPolyTime_ult hi hm) hp (binary_eq (poly_owner hL hi) ho)
  apply isPolyTime_fun_and (isPolyTime_fun_and (isPolyTime_ult hi hj)
    (isPolyTime_fun_not (isPolyTime_ult hj hm)))
  simpa only [linked, decide_eq_true_eq, Function.comp_apply] using h

private theorem loop {n : α → ℕ} (hn : UPoly n) (g : α → ℕ → Edges)
    (hg : IsPolyTime fun x : α × List Unit => g x.1 x.2.length) :
    IsPolyTime fun x => (List.range (n x)).flatMap (g x) := by
  have h := isPolyTime_map (g := fun a (k : List Unit) => g a k.length)
    (isPolyTime_urange hn) hg
  refine isPolyTime_congr (h.comp PolyRaw.flatten.isPolyTime) fun x => ?_
  simp [List.flatMap_def, Function.comp_def]

private theorem poly_edges : IsPolyTime edges := by
  let emit (E : Edges) (i j : ℕ) : Edges := if keep E (i, j) then [(i, j)] else []
  have row (E : Edges) (i : ℕ) (l : List ℕ) :
      (l.map (Prod.mk i)).filter (keep E) = l.flatMap (emit E i) := by
    induction l with
    | nil => rfl
    | cons j l ih => cases e : keep E (i, j) <;> simp [e, ih, emit]
  have h : IsPolyTime fun E : Edges => (List.range (3 * E.length)).flatMap fun i =>
      (List.range (3 * E.length)).flatMap (emit E i) := by
    refine loop ((upoly_const 3).mul (upoly_length isPolyTime_fun_id)) _ ?_
    refine loop (n := fun q : Edges × List Unit => 3 * q.1.length)
      ((upoly_const 3).mul (upoly_length isPolyTime_prod_fst))
      (fun q j => emit q.1 q.2.length j) ?_
    have hl : IsPolyTime (fun x : (Edges × List Unit) × List Unit => x.1.1) :=
      isPolyTime_prod_fst.comp isPolyTime_prod_fst
    have hi : IsPolyTime (fun x : (Edges × List Unit) × List Unit => x.1.2) :=
      isPolyTime_prod_fst.comp isPolyTime_prod_snd
    have hj : IsPolyTime (fun x : (Edges × List Unit) × List Unit => x.2) := isPolyTime_prod_snd
    exact isPolyTime_fun_ite (poly_keep hl (upoly_length hi) (upoly_length hj))
      ((isPolyTime_fun_pair (Cslib.Complexity.PolyTimeKit.polyListLength hi)
        (Cslib.Complexity.PolyTimeKit.polyListLength hj)).comp isPolyTime_list_singleton)
      (isPolyTime_fun_const [])
  apply isPolyTime_congr h
  intro E
  simp only [edges, SProd.sprod, List.product, List.filter_flatMap, row]

private theorem poly_output : IsPolyTime output := by
  have hn : UPoly (fun E : Edges => 3 * E.length) :=
    (upoly_const 3).mul (upoly_length isPolyTime_fun_id)
  have hb : IsPolyTime (fun E : Edges => 3 * E.length) := by
    simpa using Cslib.Complexity.PolyTimeKit.polyListLength hn
  exact isPolyTime_prod_snd.comp (isPolyTime_fun_pair hb (isPolyTime_fun_pair poly_edges hb))

end Algorithm

section Numbering

variable {E : Edges} {n m : ℕ} (hw : HamiltonianCycleUndirected.WellFormed (n, E))

private theorem mem_edges {i j : ℕ} : (i, j) ∈ edges E ↔
    i < 3 * E.length ∧ j < 3 * E.length ∧ i < j ∧ E.length ≤ j ∧ linked E i j = true := by
  simp [edges, keep, and_assoc]

private theorem simple (E : Edges) (n : ℕ) : FeedbackVertexSet.WellFormed (output (n, E)) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, ?_⟩
  rintro ⟨i, j⟩ h
  obtain ⟨hi, hj, lt, _⟩ := mem_edges.mp h
  exact ⟨hi, hj, lt.ne, fun h => lt.asymm (mem_edges.mp h).2.2.1⟩

private def ends (hw : HamiltonianCycleUndirected.WellFormed (n, E))
    (i : Fin E.length × Bool) : Fin n :=
  let h := hw.2.2 _ (E.get_mem i.1)
  if i.2 then ⟨(E.get i.1).2, h.2.1⟩ else ⟨(E.get i.1).1, h.1⟩

include hw in
private theorem original_adj (i : Fin E.length × Bool) :
    (HamiltonianCycleUndirected.Graph (n, E)).Adj (ends hw i) (ends hw (i.1, !i.2)) := by
  obtain ⟨e, b⟩ := i
  have h := E.get_mem e
  have ne : (E.get e).1 ≠ (E.get e).2 := (hw.2.2 _ h).2.2.1
  rw [HamiltonianCycleUndirected.Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
  cases b
  · exact ⟨ne_of_apply_ne Fin.val ne, Or.inl h⟩
  · exact ⟨ne_of_apply_ne Fin.val ne.symm, Or.inr h⟩

include hw in
private theorem original_onto ⦃v w : Fin n⦄
    (h : (HamiltonianCycleUndirected.Graph (n, E)).Adj v w) :
    ∃ i, ends hw i = v ∧ ends hw (i.1, !i.2) = w := by
  rw [HamiltonianCycleUndirected.Graph, Cslib.Complexity.Karp.edgeGraph, fromRel_adj] at h
  rcases h.2 with h | h <;> obtain ⟨e, he⟩ := List.mem_iff_get.mp h
  · exact ⟨(e, false), Fin.ext (congrArg Prod.fst he), Fin.ext (congrArg Prod.snd he)⟩
  · exact ⟨(e, true), Fin.ext (congrArg Prod.snd he), Fin.ext (congrArg Prod.fst he)⟩

include hw in
private theorem original_inj ⦃i j : Fin E.length × Bool⦄ (h : ends hw i = ends hw j)
    (g : ends hw (i.1, !i.2) = ends hw (j.1, !j.2)) : i = j := by
  obtain ⟨e, b⟩ := i
  obtain ⟨f, c⟩ := j
  have eq (h₁ : (E.get e).1 = (E.get f).1) (h₂ : (E.get e).2 = (E.get f).2) : e = f :=
    List.nodup_iff_injective_get.mp hw.2.1 (Prod.ext h₁ h₂)
  have rev (h₁ : (E.get e).1 = (E.get f).2) (h₂ : (E.get e).2 = (E.get f).1) : False := by
    apply (hw.2.2 _ (E.get_mem e)).2.2.2
    rw [h₁, h₂]
    exact E.get_mem f
  have h' := congrArg Fin.val h
  have g' := congrArg Fin.val g
  cases b <;> cases c
  · rw [eq h' g']
  · exact (rev h' g').elim
  · exact (rev g' h').elim
  · rw [eq g' h']

private abbrev Vertex (m : ℕ) := Fin m ⊕ Fin m × Bool

private def label {m : ℕ} : Vertex m → Fin (3 * m)
  | inl e => ⟨e.val, by omega⟩
  | inr i => ⟨m + 2 * i.1.val + (if i.2 then 1 else 0), by split <;> omega⟩

private theorem bijective (m : ℕ) : Function.Bijective (label (m := m)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · rintro (e | ⟨e, b⟩) (f | ⟨f, c⟩) h
    · simpa [label, Fin.ext_iff] using h
    · have := congrArg Fin.val h; simp only [label] at this; split at this <;> omega
    · have := congrArg Fin.val h; simp only [label] at this; split at this <;> omega
    · cases b <;> cases c <;> simp [label, Fin.ext_iff] at h ⊢ <;> omega
  · simp [Vertex]; omega

private theorem low (e : Fin m) : (label (inl e)).val < m := e.isLt

private theorem high (i : Fin m × Bool) : m ≤ (label (inr i)).val := by
  simp only [label]; omega

private theorem read_index (i : Fin E.length × Bool) :
    index E (label (inr i)).val = i.1.val := by
  simp only [index, label]; split <;> omega

include hw in
private theorem read_owner (i : Fin E.length × Bool) :
    owner E (label (inr i)).val = (ends hw i).val := by
  unfold owner
  rw [read_index, List.getD_eq_get]
  obtain ⟨e, b⟩ := i
  cases b <;> simp [label, ends]
  omega

private theorem named_adj (E : Edges) (n : ℕ) (x y : Vertex E.length) :
    (FeedbackVertexSet.Graph (output (n, E))).Adj (label x) (label y) ↔
    x ≠ y ∧ (((label x).val < (label y).val ∧ E.length ≤ (label y).val ∧
      linked E (label x).val (label y).val = true) ∨
      ((label y).val < (label x).val ∧ E.length ≤ (label x).val ∧
      linked E (label y).val (label x).val = true)) := by
  change (Cslib.Complexity.Karp.edgeGraph (3 * E.length) (edges E)).Adj (label x) (label y) ↔ _
  rw [Cslib.Complexity.Karp.edgeGraph, fromRel_adj]
  change label x ≠ label y ∧ (((label x).val, (label y).val) ∈ edges E ∨
    ((label y).val, (label x).val) ∈ edges E) ↔ _
  simp only [mem_edges, Fin.isLt, true_and, ne_eq, (bijective E.length).injective.eq_iff]

include hw in
private theorem spoke (e : Fin E.length) (i : Fin E.length × Bool) :
    (FeedbackVertexSet.Graph (output (n, E))).Adj (label (inl e)) (label (inr i)) ↔
      (portExpansion (ends hw)).Adj (inl e) (inr i) := by
  rw [named_adj, portExpansion, fromRel_adj]
  have lt := (low e).trans_le (high i)
  simp only [lt, high, (low e).not_ge, linked, low, ↓reduceIte, read_index, read_owner hw,
    true_and, false_and, and_false, or_false, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true, decide_eq_true_eq]
  rw [show (label (inl e)).val = e.val from rfl, List.getD_eq_get]
  simp [Fin.ext_iff, ends]

private noncomputable def iso (hw : HamiltonianCycleUndirected.WellFormed (n, E)) :
    portExpansion (ends hw) ≃g FeedbackVertexSet.Graph (output (n, E)) := by
  refine ⟨Equiv.ofBijective label (bijective E.length), ?_⟩
  intro x y
  change (FeedbackVertexSet.Graph (output (n, E))).Adj (label x) (label y) ↔
    (portExpansion (ends hw)).Adj x y
  rcases x with e | i <;> rcases y with g | j
  · rw [named_adj, portExpansion, fromRel_adj]
    simp [(low e).not_ge, (low g).not_ge]
  · exact spoke hw e j
  · exact ⟨fun h => ((spoke hw g i).mp h.symm).symm, fun h => ((spoke hw g i).mpr h.symm).symm⟩
  · rw [named_adj, portExpansion, fromRel_adj]
    have hi := high i
    have hj := high j
    have ne : (label (inr i)).val = (label (inr j)).val ↔ i = j := by
      rw [← Fin.ext_iff, (bijective E.length).injective.eq_iff, inr.injEq]
    simp only [linked, hi, hj, hi.not_gt, hj.not_gt, ↓reduceIte, read_owner hw, true_and,
      decide_eq_true_eq, ne_eq, inr.injEq, ← Fin.ext_iff]
    grind

end Numbering

private theorem relabel_planar {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (h : G.IsPlanar) : H.IsPlanar := by
  rcases h with hn | ⟨f, hi, _, clear⟩
  · exact Or.inl fun hw => hn (hw.map e.symm)
  refine Or.inr ⟨f ∘ e.symm, hi.comp e.symm.injective,
    fun _ _ ha => hi.ne (e.symm.injective.ne ha.ne), ?_⟩
  intro x y z w hxy hzw ne
  apply clear (e.symm.toHom.map_adj hxy) (e.symm.toHom.map_adj hzw)
  change ({e.symm x, e.symm y} : Set V) ≠ {e.symm z, e.symm w}
  simpa only [ne_eq, Set.pair_eq_pair_iff, e.symm.injective.eq_iff] using ne

private theorem relabel_cycle {V W : Type} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (h : G.IsHamiltonian) : H.IsHamiltonian := by
  intro hn
  obtain ⟨v, w, hw⟩ := h (by rwa [Fintype.card_congr e.toEquiv])
  exact ⟨e v, w.map e.toHom, hw.map (f := e.toHom) e.toEquiv.bijective⟩

private theorem full_budget (n : ℕ) (E : Edges) : FeedbackVertexSetFeasible (n, E, n) := by
  refine ⟨Finset.univ, by simp, ?_⟩
  intro v
  exact (Finset.mem_compl.mp v.property (Finset.mem_univ _)).elim

open Classical in
private theorem agree (I : HamiltonianCycleUndirectedInstance)
    (hw : HamiltonianCycleUndirected.WellFormed I)
    (h3 : (HamiltonianCycleUndirected.Graph I).IsRegularOfDegree 3)
    (hp : (HamiltonianCycleUndirected.Graph I).IsPlanar) :
    feedbackVertexSetPlanarFourRegularHamiltonianDec (bitEncode (output I)) = true ↔
      HamiltonianCycleUndirectedFeasible I := by
  obtain ⟨n, E⟩ := I
  have size : 3 ≤ n := by
    let v : Fin n := ⟨0, hw.1⟩
    have h := (HamiltonianCycleUndirected.Graph (n, E)).degree_lt_card_verts v
    rw [h3, Fintype.card_fin] at h
    exact h.le
  obtain ⟨four, planar⟩ := PortExpansion.regular_planar (p := ends hw) h3 hp
    (original_adj hw) (original_onto hw) (original_inj hw)
  have cycle := PortExpansion.hamiltonian_iff (p := ends hw) h3 (original_adj hw)
    (original_onto hw) (original_inj hw)
  let e := iso hw
  simp only [feedbackVertexSetPlanarFourRegularHamiltonianDec, bitDecode_bitEncode,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, _, h⟩, _⟩
    exact ⟨size, cycle.mp (relabel_cycle e.symm h)⟩
  · rintro ⟨_, h⟩
    have tour := relabel_cycle e (cycle.mpr h)
    have pos := Fintype.card_pos_iff.mpr tour.nonempty
    rw [Fintype.card_fin] at pos
    refine ⟨⟨⟨simple E n, relabel_planar e planar, pos, le_rfl⟩, ?_, tour⟩, full_budget _ _⟩
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact (e.degree_eq y).trans (four y)

/-- **SAT reduces to FEEDBACK VERTEX SET on planar 4-regular Hamiltonian graphs.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Cavallaro (2019) (unrefereed bachelor thesis), Theorem
3.5. -/
public theorem satDec_polyManyOneRed_feedbackVertexSetPlanarFourRegularHamiltonian :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec feedbackVertexSetPlanarFourRegularHamiltonianDec := by
  classical
  let empty := bitEncode ((0, [], 0) : FeedbackVertexSetInstance)
  let g : List Bool → List Bool := fun x =>
    (bitDecode (α := HamiltonianCycleUndirectedInstance) x).elim empty (bitEncode ∘ output)
  have hg : IsPolyTime g := Cslib.Complexity.PolyTimeKit.polyDecodeThen
    (poly_output.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode) empty
  let D := feedbackVertexSetPlanarFourRegularHamiltonianDec ∘ g
  have run (I : HamiltonianCycleUndirectedInstance) : D (bitEncode I) =
      feedbackVertexSetPlanarFourRegularHamiltonianDec (bitEncode (output I)) := by
    simp [D, g, bitDecode_bitEncode]
  apply Cslib.Complexity.PolyManyOneRed.trans (L₂ := D)
  · apply HamiltonianCircuitCubicPlanarBipartiteBiconnected.satDec_polyManyOneRed_of_agree
    · intro I hw h3 hp _
      rw [run]
      exact agree I hw h3 hp
    · rw [run, show output (0, []) = (0, [], 0) from rfl]
      simp [feedbackVertexSetPlanarFourRegularHamiltonianDec, WellFormed,
        FeedbackVertexSetPlanar.WellFormed, bitDecode_bitEncode]
  · exact ⟨g, hg, fun _ => rfl⟩

end MetaMathlibExt.Complexity.NPComplete.FeedbackVertexSetPlanarFourRegularHamiltonian
