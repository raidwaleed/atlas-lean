/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPiDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import MathlibExt.Combinatorics.SimpleGraph.ConnectedParent
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π belongs to NP

Row `i` of a certificate gives the original vertex and a depth of vertex `i` of the induced graph.
The verifier looks up every ordered pair of rows in the input edge list and runs the property test
on the resulting edge list. It requires a well-formed instance, at least `K` rows naming distinct
vertices, and for every nonzero index a neighbour of smaller depth. The table need not cover the
ambient vertex set: even with a binary vertex count, a connected induced graph has at most one
vertex more than the input has edges, so a yes-instance whose canonical encoding has length `L`
has an accepted certificate of encoded length at most `L (2 L + 1)`.

Neither heredity nor nontriviality is needed for membership: the certificate supplies the
particular numbering witnessing the property, without renumbering it.
-/

namespace MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi

open MetaMathlibExt BitstringEncoding ComplexityTheory
open InducedSubgraphWithPropertyPi
open Cslib.Complexity.Karp (edgeGraph)
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

private abbrev Pairs := List (ℕ × ℕ)

private def vertex (R : Pairs) (i : ℕ) : ℕ := (R.getD i (0, 0)).1
private def depth (R : Pairs) (i : ℕ) : ℕ := (R.getD i (0, 0)).2

-- Row `i` names a vertex below `n` that no other row names. Unless `i = 0`, an edge in `E` joins
-- this vertex to that of a row of smaller depth.
private def ValidRow (n : ℕ) (E R : Pairs) (i : ℕ) : Prop :=
  vertex R i < n ∧ (i = 0 ∨ ∃ j ∈ List.range R.length, depth R j < depth R i ∧
    ((vertex R i, vertex R j) ∈ E ∨ (vertex R j, vertex R i) ∈ E)) ∧
      ∀ j ∈ List.range R.length, vertex R i = vertex R j → i = j

-- The verifier's conditions other than the property test.
private def Accepts (a : InducedSubgraphWithPropertyPiInstance) (R : Pairs) : Prop :=
  WellFormed a ∧ a.2.2 ≤ R.length ∧ ∀ i ∈ List.range R.length, ValidRow a.1 a.2.1 R i

-- The pairs of row indices whose vertices form, in this order, a pair in `E`.
private def induced (E R : Pairs) : Pairs :=
  (List.range R.length ×ˢ List.range R.length).filter fun p => (vertex R p.1, vertex R p.2) ∈ E

open Classical in
private noncomputable def verify (Φ : GraphProperty)
    (z : InducedSubgraphWithPropertyPiInstance × Pairs) : Bool :=
  decide (Accepts z.1 z.2) && propertyDec Φ (bitEncode (z.2.length, induced z.1.2.1 z.2))

variable {Φ : GraphProperty} {n k m : ℕ} {E R : Pairs}

private theorem mem_induced {i j : ℕ} : (i, j) ∈ induced E R ↔
    (i < R.length ∧ j < R.length) ∧ (vertex R i, vertex R j) ∈ E := by
  simp [induced]

private theorem graph_eq (f : Fin R.length ↪ Fin n) (h : ∀ i, (f i).val = vertex R i) :
    edgeGraph R.length (induced E R) = (edgeGraph n E).comap f := by
  ext u v
  simp [edgeGraph, SimpleGraph.fromRel_adj, mem_induced, h]

private theorem sound (h : Accepts (n, E, k) R)
    (hΦ : Φ R.length (edgeGraph R.length (induced E R))) :
    InducedConnectedSubgraphWithPropertyPiFeasible Φ (n, E, k) := by
  have hr (i : Fin R.length) := h.2.2 i (List.mem_range.mpr i.isLt)
  let f : Fin R.length ↪ Fin n := ⟨fun i => ⟨vertex R i, (hr i).1⟩, fun i j he =>
    Fin.ext ((hr i).2.2 j (List.mem_range.mpr j.isLt) (congrArg Fin.val he))⟩
  refine ⟨_, h.2.1, f, ?_, graph_eq f (fun _ => rfl) ▸ hΦ⟩
  let root : Fin R.length := ⟨0, h.1.2.1.trans_le h.2.1⟩
  have reach (i : Fin R.length) : ((edgeGraph n E).comap f).Reachable i root := by
    induction i using WellFounded.induction (measure fun i : Fin R.length => depth R i).wf with
    | h i ih =>
      rcases (hr i).2.1 with h0 | ⟨j, hj, hd, he⟩
      · rw [show i = root from Fin.ext h0]
      have hij : i ≠ ⟨j, List.mem_range.mp hj⟩ := fun e => hd.ne' (congrArg (depth R ·.val) e)
      exact (show ((edgeGraph n E).comap f).Adj i _ from ⟨f.injective.ne hij, he⟩).reachable.trans
        (ih _ hd)
  have : Nonempty (Fin R.length) := ⟨root⟩
  exact ⟨fun i j => (reach i).trans (reach j).symm⟩

private theorem vertices_le {f : Fin m ↪ Fin n} (h : ((edgeGraph n E).comap f).Connected) :
    m ≤ E.length + 1 := by
  classical
  have sub : Sym2.map (Fin.val ∘ f) '' ((edgeGraph n E).comap f).edgeSet ⊆
      (E.map fun e => s(e.1, e.2)).toFinset := by
    rintro _ ⟨⟨a, b⟩, he, rfl⟩
    rcases he.2 with he | he
    · simpa using ⟨_, _, he, Or.inl ⟨rfl, rfl⟩⟩
    · simpa using ⟨_, _, he, Or.inr ⟨rfl, rfl⟩⟩
  have hc := Set.ncard_le_ncard sub
  rw [Set.ncard_image_of_injective _ (Sym2.map.injective (Fin.val_injective.comp f.injective)),
    Set.ncard_coe_finset] at hc
  have hl := List.toFinset_card_le (E.map fun e => s(e.1, e.2))
  have hv := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at hv
  rw [List.length_map] at hl
  omega

private theorem simple_induced (hw : SimpleEdgeList n E) :
    SimpleEdgeList R.length (induced E R) := by
  refine ⟨(List.nodup_range.product List.nodup_range).filter _, fun ⟨i, j⟩ h => ?_⟩
  obtain ⟨⟨hi, hj⟩, he⟩ := mem_induced.mp h
  obtain ⟨-, -, hne, hrev⟩ := hw.2 _ he
  exact ⟨hi, hj, fun e => hne (congrArg (vertex R) e), fun h => hrev (mem_induced.mp h).2⟩

private theorem complete {a : InducedSubgraphWithPropertyPiInstance} (hw : WellFormed a)
    (hf : InducedConnectedSubgraphWithPropertyPiFeasible Φ a) :
    ∃ R, verify Φ (a, R) = true ∧
      (bitEncode R).length ≤ (bitEncode a).length * (2 * (bitEncode a).length + 1) := by
  obtain ⟨n, E, k⟩ := a
  obtain ⟨m, hkm, f, hg, hΦ⟩ := hf
  have hm := vertices_le hg
  let root : Fin m := ⟨0, hw.2.1.trans_le hkm⟩
  obtain ⟨R, rfl, hR⟩ : ∃ R : Pairs, R.length = m ∧ ∀ i : Fin m, R.getD i (0, 0) =
      ((f i).val, ((Graph (n, E, k)).comap f).dist root i) :=
    ⟨List.ofFn fun i => ((f i).val, ((Graph (n, E, k)).comap f).dist root i), by simp, by simp⟩
  have hv (i : Fin R.length) : vertex R i = (f i).val := congrArg Prod.fst (hR i)
  have hd (i : Fin R.length) : depth R i = _ := congrArg Prod.snd (hR i)
  refine ⟨R, ?_, ?_⟩
  · simp only [verify, propertyDec, bitDecode_bitEncode, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨hw, hkm, fun i hi => ?_⟩, simple_induced hw.1, ?_⟩
    · lift i to Fin R.length using List.mem_range.mp hi
      refine ⟨hv i ▸ (f i).isLt, ?_, fun j hj he => ?_⟩
      · by_cases h : i = root
        · exact .inl (congrArg Fin.val h)
        obtain ⟨j, hadj, hdist⟩ := SimpleGraph.exists_parent hg h
        refine .inr ⟨j, List.mem_range.mpr j.isLt, ?_, ?_⟩
        · rw [hd, hd]
          omega
        · rw [hv, hv]
          exact hadj.2
      · lift j to Fin R.length using List.mem_range.mp hj
        rw [hv, hv] at he
        exact congrArg Fin.val (f.injective (Fin.ext he))
    · rw [graph_eq f fun i => (hv i).symm]
      exact hΦ
  · have hE := length_le_length_bitEncode E
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hm ⊢
    refine (length_bitEncode_list_le (l := R) (m := 2 * n.size + 1 + (bitEncode E).length)
      fun r hr => ?_).trans (Nat.mul_le_mul (by omega) (by omega))
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨p, hp, hdist⟩ := hg.exists_path_of_dist root ⟨i, hi⟩
    have hlt := hp.length_lt
    rw [Fintype.card_fin, hdist] at hlt
    rw [← List.getD_eq_getElem R (0, 0) hi, hR ⟨i, hi⟩, length_bitEncode_prod]
    have h₁ : (f ⟨i, hi⟩).val.size ≤ n.size := Nat.size_le_size (f ⟨i, hi⟩).isLt.le
    have h₂ := size_le_self (((Graph (n, E, k)).comap f).dist root ⟨i, hi⟩)
    simp only [BinaryNatEncoding.length_bitEncode]
    omega

private theorem polyRaw_verify (h : propertyDec Φ ∈ P) : PolyRaw (verify Φ) := by
  classical
  have hp : PolyRaw fun g : ℕ × Pairs => propertyDec Φ (bitEncode g) :=
    ⟨_, polyBit h, fun _ => rfl⟩
  refine .and_comp ?_ (.comp (f := fun z : InducedSubgraphWithPropertyPiInstance × Pairs =>
    (z.2.length, induced z.1.2.1 z.2)) ?_ hp)
  · simp only [Accepts, WellFormed, SimpleEdgeList, ValidRow, vertex, depth, ← Nat.not_lt,
      ← List.dedup_eq_self, List.decide_forall_mem, List.decide_exists_mem, ne_eq,
      Bool.decide_and, Bool.decide_or, decide_not]
    simp only [imp_iff_not_or, Bool.decide_or, decide_not]
    fun_prop
  · simp only [induced, vertex, SProd.sprod, List.product]
    fun_prop

/-- For any graph property `Φ` whose recognition problem `propertyDec Φ` belongs to P,
INDUCED CONNECTED SUBGRAPH WITH PROPERTY `Φ` belongs to NP. The verifier checks connectivity
and the induced edge relation separately from the property test. -/
public theorem inducedConnectedSubgraphWithPropertyPi_mem_NP_of_poly (Φ : GraphProperty)
    (hPoly : propertyDec Φ ∈ MetaMathlibExt.ComplexityTheory.P) :
    inducedConnectedSubgraphWithPropertyPiDec Φ ∈ Cslib.Complexity.NP := by
  have cp := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have dp := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (α := InducedSubgraphWithPropertyPiInstance)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cp polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dp polyDecodable_nat)) cp dp
    (P := fun a => WellFormed a ∧ InducedConnectedSubgraphWithPropertyPiFeasible Φ a)
    (fun x => ?_) (polyRaw_verify hPoly) (fun a R h => ?_)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun a h => by simpa using complete h.1 h.2
  · cases h : bitDecode (α := InducedSubgraphWithPropertyPiInstance) x <;>
      simp [inducedConnectedSubgraphWithPropertyPiDec, h]
  · simp only [verify, propertyDec, bitDecode_bitEncode, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, sound h.1 h.2.2⟩

/-- **INDUCED CONNECTED SUBGRAPH WITH PROPERTY Π belongs to NP for every hereditary property `Π`
that holds for arbitrarily large connected graphs but not for all connected graphs and can be
tested in polynomial time.** A yes-instance has a polynomially bounded certificate checkable in
polynomial time. -/
public theorem inducedConnectedSubgraphWithPropertyPi_mem_NP (Φ : GraphProperty)
    (hHer : IsHereditary Φ) (hNontriv : IsConnectedNontrivial Φ)
    (hPoly : propertyDec Φ ∈ MetaMathlibExt.ComplexityTheory.P) :
    inducedConnectedSubgraphWithPropertyPiDec Φ ∈ Cslib.Complexity.NP := by
  clear hHer hNontriv
  exact inducedConnectedSubgraphWithPropertyPi_mem_NP_of_poly Φ hPoly

end MetaMathlibExt.Complexity.NPComplete.InducedConnectedSubgraphWithPropertyPi
