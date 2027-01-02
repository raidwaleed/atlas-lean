/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubicDefs
public import CSLibExt.Complexity.NPComplete.PlanarFanCheck
import CSLibExt.Algorithms.Lean.Selection.HireAssistantExpected
import CSLibExt.Complexity.NPComplete.DirectedTwoDisjointConnectingPathsMemNP
import CSLibExt.Computability.Complexity.Karp.CliqueVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Tactic.Linarith

/-!
# Partition into perfect matchings on planar cubic graphs belongs to NP

The certificate gives one label and two planarity ranks per vertex. Count distinct neighbors
by scanning indexed labels, not edge occurrences. Every vertex must have three neighbors in
total and exactly one of its own label. The latter is the matching condition on its fiber.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic

open PartitionIntoPerfectMatchings
  (PartitionIntoPerfectMatchingsInstance Graph PartitionIntoPerfectMatchingsFeasible)
open HamiltonianCircuitRegular (linked linked_iff)
open PlanarFanCheck (polyAdjacent)
open Cslib.Algorithms.Lean.TimeM (zipIdx_ofFn)
open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := PartitionIntoPerfectMatchingsInstance
private abbrev Certificate := List ℕ × List (ℕ × ℕ)

/-- The nongeometric checks: a simple edge list and a valid bound, one in-range label per
vertex, three distinct neighbors per vertex, and exactly one with the same label. -/
@[expose] public def checkLabels (i : PartitionIntoPerfectMatchingsInstance) (l : List ℕ) : Bool :=
  let es := i.2.1
  let rows := l.zipIdx
  decide (l.length = i.1) && decide (0 < i.2.2) && !decide (i.1 < i.2.2) &&
    (es.all fun e => decide (e.1 < i.1) && decide (e.2 < i.1) && !decide (e.1 = e.2) &&
      decide ((es.filter fun d => decide (d = e)).length = 1) &&
      decide ((es.filter fun d => decide (d = (e.2, e.1))).length = 0)) &&
    (rows.all fun a => decide (a.1 < i.2.2) &&
      decide ((rows.filter fun b => linked es a.2 b.2).length = 3) &&
      decide ((rows.filter fun b => linked es a.2 b.2 && decide (b.1 = a.1)).length = 1))

private def check (i : Instance) (c : Certificate) : Bool :=
  checkLabels i c.1 && PlanarFanCheck.check i.1 i.2.1 c.2

private lemma edgeCount (es : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    (es.filter fun d => decide (d = e)).length = es.count e := by
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  congr 2

private lemma simple_iff (i : Instance) :
    ((0 < i.2.2 ∧ i.2.2 ≤ i.1) ∧ ∀ e ∈ i.2.1,
      (((e.1 < i.1 ∧ e.2 < i.1) ∧ e.1 ≠ e.2) ∧ i.2.1.count e = 1) ∧
        i.2.1.count (e.2, e.1) = 0) ↔ PartitionIntoPerfectMatchings.WellFormed i := by
  constructor
  · rintro ⟨hk, he⟩
    refine ⟨⟨List.nodup_iff_count_le_one.mpr ?_, ?_⟩, hk⟩
    · intro e
      by_cases h : e ∈ i.2.1
      · exact (he e h).1.2.le
      · rw [List.count_eq_zero_of_not_mem h]; exact Nat.zero_le _
    · intro e h
      obtain ⟨⟨⟨⟨a, b⟩, c⟩, _⟩, d⟩ := he e h
      exact ⟨a, b, c, List.count_eq_zero.mp d⟩
  · rintro ⟨⟨hd, he⟩, hk⟩
    refine ⟨hk, fun e h => ?_⟩
    obtain ⟨a, b, c, d⟩ := he e h
    exact ⟨⟨⟨⟨a, b⟩, c⟩, List.count_eq_one_of_mem hd h⟩, List.count_eq_zero.mpr d⟩

private lemma countRows {n : ℕ} (f : Fin n → ℕ) (p : ℕ × ℕ → Bool) :
    ((List.ofFn fun a => (f a, a.val)).filter p).length =
      (Finset.univ.filter fun a : Fin n => p (f a, a.val)).card := by
  have h := Cslib.Complexity.Karp.KGVerify.count_ofFn (fun a => p (f a, a.val))
  rw [← h, ← List.countP_eq_length_filter]
  change _ = (List.ofFn (p ∘ (fun a => (f a, a.val)))).count true
  rw [← List.map_ofFn, List.count_eq_countP, List.countP_map]
  simp [Function.comp_def]

open Classical in
private def Valid (i : Instance) (f : Fin i.1 → ℕ) : Prop :=
  ∀ a, f a < i.2.2 ∧ (Graph i).degree a = 3 ∧ ∃! b, (Graph i).Adj a b ∧ f b = f a

private lemma ofFn_iff (i : Instance) (f : Fin i.1 → ℕ) :
    checkLabels i (List.ofFn f) = true ↔
      PartitionIntoPerfectMatchings.WellFormed i ∧ Valid i f := by
  classical
  rw [← simple_iff]
  simp only [checkLabels, zipIdx_ofFn, List.length_ofFn, decide_true, Bool.true_and,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, not_lt,
    List.all_eq_true, edgeCount, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  apply and_congr_right
  intro _
  unfold Valid
  apply forall_congr'
  intro a
  rw [countRows, countRows]
  have adj := linked_iff (i := (i.1, i.2.1))
  dsimp only [HamiltonianCycleUndirected.Graph] at adj
  have hn : (Finset.univ.filter fun b : Fin i.1 => linked i.2.1 a b) =
      (Graph i).neighborFinset a := by
    ext b
    rw [SimpleGraph.mem_neighborFinset]
    simp [adj, Graph]
  rw [hn, SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_one]
  simp only [Finset.eq_singleton_iff_unique_mem, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, adj, decide_eq_true_eq, ExistsUnique, Graph, and_assoc]

private lemma matching_iff {V : Type} (G : SimpleGraph V) {k : ℕ} (c : V → Fin k) :
    (∀ j, ((⊤ : G.Subgraph).induce {v | c v = j}).IsMatching) ↔
      ∀ a, ∃! b, G.Adj a b ∧ (c b).val = (c a).val := by
  simp only [SimpleGraph.Subgraph.IsMatching, SimpleGraph.Subgraph.induce_verts,
    SimpleGraph.Subgraph.induce_adj, SimpleGraph.Subgraph.top_adj, Set.mem_ofPred_eq,
    ← Fin.ext_iff]
  constructor
  · intro h a
    simpa only [true_and, and_comm] using h (c a) (v := a) rfl
  · intro h j a e
    subst j
    simpa only [true_and, and_comm] using h a

private lemma sound (i : Instance) (c : Certificate) (h : check i c = true) :
    WellFormed i ∧ PartitionIntoPerfectMatchingsFeasible i := by
  obtain ⟨hl, hp⟩ := Bool.and_eq_true_iff.mp h
  have hh := hl
  simp only [checkLabels, Bool.and_eq_true] at hh
  have hlen := hh.1.1.1.1
  obtain ⟨f, hf⟩ : ∃ f : Fin i.1 → ℕ, c.1 = List.ofFn f := by
    have he : c.1.length = i.1 := of_decide_eq_true hlen
    generalize i.1 = n at he ⊢
    subst n
    exact ⟨_, (List.ofFn_get _).symm⟩
  rw [hf] at hl
  obtain ⟨hw, hv⟩ := (ofFn_iff i f).mp hl
  exact ⟨⟨hw, PlanarFanCheck.sound hp, fun a => (hv a).2.1⟩,
    i.2.2, le_rfl, fun a => ⟨f a, (hv a).1⟩, (matching_iff _ _).mpr fun a => (hv a).2.2⟩

private lemma vertex_bound {i : Instance} (h : WellFormed i) : i.1 ≤ 2 * i.2.1.length := by
  classical
  let es := i.2.1
  have sub : Finset.range i.1 ⊆ (es.map Prod.fst).toFinset ∪ (es.map Prod.snd).toFinset := by
    intro x hx
    let a : Fin i.1 := ⟨x, Finset.mem_range.mp hx⟩
    have hc := h.2.2.degree_eq a
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hc
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < ((Graph i).neighborFinset a).card by omega)
    have he := (SimpleGraph.mem_neighborFinset _ _ _).mp hb
    rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at he
    simp only [Finset.mem_union, List.mem_toFinset, List.mem_map]
    exact he.2.imp (fun e => ⟨_, e, rfl⟩) (fun e => ⟨_, e, rfl⟩)
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at le
  simpa [es, two_mul] using le.trans
    (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _))

open PolyRaw in
private lemma polyLabels : PolyRaw (fun z : Instance × List ℕ => checkLabels z.1 z.2) := by
  have i : PolyRaw (fun z : Instance × List ℕ => z.1) := fst
  have l : PolyRaw (fun z : Instance × List ℕ => z.2) := snd
  have n := i.comp fst
  have k := (i.comp snd).comp snd
  have es := (i.comp snd).comp fst
  have rows := l.comp zipIdx
  unfold checkLabels
  refine boolOp Bool.and (boolOp Bool.and (boolOp Bool.and (boolOp Bool.and
    (((l.comp length).pair n).comp natEq) (((const 0).pair k).comp natLt))
    (not_comp ((n.pair k).comp natLt))) ?_) ?_
  · apply all_comp es
    have e : PolyRaw (fun z : (Instance × List ℕ) × ℕ × ℕ => z.2) := snd
    have u := e.comp fst
    have v := e.comp snd
    have N := (fst.comp n : PolyRaw (fun z : (Instance × List ℕ) × ℕ × ℕ => z.1.1.1))
    refine boolOp Bool.and (boolOp Bool.and (boolOp Bool.and (boolOp Bool.and
      ((u.pair N).comp natLt) ((v.pair N).comp natLt)) (not_comp ((u.pair v).comp natEq))) ?_) ?_
    · refine ((PolyRaw.pair ?_ (const 1)).comp natEq)
      refine PolyRaw.comp ?_ length
      apply filter_comp (fst.comp es)
      exact PolyRaw.decide_eq snd (fst.comp e)
    · refine ((PolyRaw.pair ?_ (const 0)).comp natEq)
      refine PolyRaw.comp ?_ length
      apply filter_comp (fst.comp es)
      exact PolyRaw.decide_eq snd (fst.comp (v.pair u))
  · apply all_comp rows
    have a : PolyRaw (fun z : (Instance × List ℕ) × ℕ × ℕ => z.2) := snd
    refine boolOp Bool.and (boolOp Bool.and (((a.comp fst).pair (fst.comp k)).comp natLt) ?_) ?_
    · refine ((PolyRaw.pair ?_ (const 3)).comp natEq)
      refine PolyRaw.comp ?_ length
      apply filter_comp (fst.comp rows)
      exact polyAdjacent (fst.comp (fst.comp es)) (fst.comp (a.comp snd)) (snd.comp snd)
    · refine ((PolyRaw.pair ?_ (const 1)).comp natEq)
      refine PolyRaw.comp ?_ length
      apply filter_comp (fst.comp rows)
      exact boolOp Bool.and
        (polyAdjacent (fst.comp (fst.comp es)) (fst.comp (a.comp snd)) (snd.comp snd))
        (((snd.comp fst).pair (fst.comp (a.comp fst))).comp natEq)

open PolyRaw in
private lemma polyDecoded : PolyRaw (fun z : Instance × Certificate => check z.1 z.2) := by
  have i : PolyRaw (fun z : Instance × Certificate => z.1) := fst
  have c : PolyRaw (fun z : Instance × Certificate => z.2) := snd
  exact boolOp Bool.and ((i.pair (c.comp fst)).comp polyLabels)
    (PlanarFanCheck.polyCheck (i.comp fst) ((i.comp snd).comp fst) (c.comp snd))

private lemma decI : PolyDecodable Instance :=
  polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)) polyDecodable_nat)

private lemma decC : PolyDecodable Certificate :=
  polyDecodable_prod (polyDecodable_list polyDecodable_nat)
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))

private def raw (x w : List Bool) : Bool :=
  check ((bitDecode x).elim (0, [], 0) id) ((bitDecode w).elim ([], []) id)

private lemma polyRawCheck {X W : List Bool → List Bool} (hx : IsPolyTime X) (hw : IsPolyTime W) :
    IsPolyTime fun s => raw (X s) (W s) := by
  have pe := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have pi : PolyCanonical Instance :=
    polyCanonical_prod polyCanonical_nat (polyCanonical_prod pe polyCanonical_nat)
  have pc : PolyCanonical Certificate :=
    polyCanonical_prod (polyCanonical_list polyCanonical_nat) pe
  have a := (PolyRaw.of_bits hx).comp
    (PolyRaw.of_bits (PolyRaw.decodeElim pi decI PolyRaw.id (0, [], 0)))
  have b := (PolyRaw.of_bits hw).comp
    (PolyRaw.of_bits (PolyRaw.decodeElim pc decC PolyRaw.id ([], [])))
  exact ((a.pair b).comp polyDecoded).isPolyTime

private noncomputable def bound : Polynomial ℕ :=
  let n := 2 * Polynomial.X
  2 * (n * (2 * n + 1)) + 1 + n * (6 * n + 3)

private lemma complete (x : List Bool) (i : Instance) (hx : bitDecode x = some i)
    (h : WellFormed i ∧ PartitionIntoPerfectMatchingsFeasible i) :
    ∃ c, check i c = true ∧ (bitEncode c).length ≤ bound.eval x.length := by
  classical
  obtain ⟨hw, k, hk, g, hg⟩ := h
  let f : Fin i.1 → ℕ := fun a => (g a).val
  have hf (a) : f a < i.2.2 := (g a).isLt.trans_le hk
  have hl := (ofFn_iff i f).mpr ⟨hw.1,
    fun a => ⟨hf a, hw.2.2.degree_eq a, (matching_iff _ g).mp hg a⟩⟩
  obtain ⟨p, hp, bp⟩ := PlanarFanCheck.complete (n := i.1) (es := i.2.1) hw.2.1
  refine ⟨(List.ofFn f, p), Bool.and_eq_true_iff.mpr ⟨hl, hp⟩, ?_⟩
  have bl := bounded_nat_list_encode_length_le (List.ofFn f) i.1 (by simp) (by
    intro a ha
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp ha
    exact (hf v).trans_le hw.1.2.2)
  have hm := decoded_middle_list_length_le (a := i.1) (bs := i.2.1) (c := i.2.2) hx
  have hn := (vertex_bound hw).trans (Nat.mul_le_mul_left 2 hm)
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, bound,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (bl.trans (Nat.mul_le_mul hn (by omega)))) 1) (bp.trans (Nat.mul_le_mul hn (by omega)))

/-- **PARTITION INTO PERFECT MATCHINGS belongs to NP for planar cubic graphs.** A yes-instance has
a polynomially bounded certificate checkable in polynomial time. -/
public theorem partitionIntoPerfectMatchingsPlanarCubic_mem_NP :
    partitionIntoPerfectMatchingsPlanarCubicDec ∈ Cslib.Complexity.NP := by
  refine DirectedTwoDisjointConnectingPaths.mem_NP_of_check
    (P := fun i => WellFormed i ∧ PartitionIntoPerfectMatchingsFeasible i)
    (check := check) (R := raw) ?_ ?_ decI decC polyRawCheck bound sound complete
  · intro x
    unfold partitionIntoPerfectMatchingsPlanarCubicDec
    cases bitDecode (α := Instance) x <;> simp
  · intro x w i c hx hw
    simp [raw, hx, hw]

end MetaMathlibExt.Complexity.NPComplete.PartitionIntoPerfectMatchingsPlanarCubic
