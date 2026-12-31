/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.AcyclicPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.Combinatorics.Digraph.FiniteDAG

/-!
# ACYCLIC PARTITION with unit weights and costs belongs to NP

The certificate lists a block label for each vertex. We use positions in a topological order
of the occupied blocks as labels, so checking that labels never decrease along an arc suffices.
Unit weights and costs reduce both budget checks to lengths of filtered lists. The weight list of a
well-formed instance bounds the vertex count even though the latter is written in binary.

`check` tests a decoded instance and a decoded list of labels. It accepts exactly when the instance
is well formed and the list is `Valid` for it (`check_iff`). `mem_NP_of_polyRaw` then gives
membership in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicPartitionUnitWeights

open MetaMathlibExt.Complexity.NPComplete.AcyclicPartition
  (AcyclicPartitionInstance AcyclicPartitionFeasible quotientArc)

@[expose] public section

/-- Well-formedness of an instance: a well-formed ACYCLIC PARTITION instance in which every
vertex weight and every arc cost is `1`. -/
def WellFormed (i : AcyclicPartitionInstance) : Prop :=
  AcyclicPartition.WellFormed i ∧ (∀ x ∈ i.2.1, x = 1) ∧ ∀ a ∈ i.2.2.1, a.2.2 = 1

open Classical in
/-- ACYCLIC PARTITION with unit weights and costs as a decision problem over bitstrings. -/
noncomputable def acyclicPartitionUnitWeightsDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := AcyclicPartitionInstance) x with
  | some i => decide (WellFormed i ∧ AcyclicPartitionFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)

private def Valid (i : AcyclicPartitionInstance) (l : List ℕ) : Prop :=
  l.length = i.1 ∧
    (∀ a ∈ i.2.2.1, l.getD a.1 0 ≤ l.getD a.2.1 0) ∧
    (∀ b ∈ l, (l.filter fun y => decide (y = b)).length ≤ i.2.2.2.1) ∧
    (i.2.2.1.filter fun a => decide (l.getD a.1 0 ≠ l.getD a.2.1 0)).length ≤ i.2.2.2.2

/-! ### Counting the vertices in each block and the arcs between blocks -/

variable {i : AcyclicPartitionInstance}

private theorem blockWeight (hw : WellFormed i) (p : ℕ → ℕ) (b : ℕ) :
    ∑ v ∈ (Finset.range i.1).filter (fun v => p v = b), i.2.1.getD v 0 =
      (((List.range i.1).map p).filter fun y => decide (y = b)).length := by
  have one (v : ℕ) (hv : v ∈ (Finset.range i.1).filter (fun v => p v = b)) :
      i.2.1.getD v 0 = 1 := by
    have h : v < i.2.1.length := hw.1.1.symm ▸ Finset.mem_range.mp (Finset.mem_filter.mp hv).1
    rw [List.getD_eq_getElem _ _ h]
    exact hw.2.1 _ (List.getElem_mem h)
  rw [Finset.sum_congr rfl one, Finset.sum_const, smul_eq_mul, mul_one,
    ← List.toFinset_range, List.filter_toFinset, List.toFinset_card_of_nodup
      (List.nodup_range.filter _), List.filter_map, List.length_map]
  rfl

private theorem cutCost (hw : WellFormed i) (p : ℕ → ℕ) :
    ((i.2.2.1.filter fun a => decide (p a.1 ≠ p a.2.1)).map fun a => a.2.2).sum =
      (i.2.2.1.filter fun a => decide (p a.1 ≠ p a.2.1)).length := by
  rw [List.map_congr_left (g := fun _ => 1) (fun a ha => hw.2.2 a (List.mem_filter.mp ha).1),
    List.map_const']
  simp

private theorem sound (hw : WellFormed i) {l : List ℕ} (h : Valid i l) :
    AcyclicPartitionFeasible i := by
  obtain ⟨hlen, ha, hb, hk⟩ := h
  let p := fun v => l.getD v 0
  refine ⟨p, ?_, ?_, by rw [cutCost hw]; exact hk⟩
  · have inc : quotientArc i p ≤ (· < ·) := by
      rintro _ _ ⟨hne, a, hm, rfl, rfl⟩
      exact lt_of_le_of_ne (ha a hm) hne
    have step := Relation.TransGen.mono inc
    rw [Relation.transGen_eq_self (r := ((· < ·) : ℕ → ℕ → Prop))] at step
    exact fun b hcycle => (lt_irrefl b) (step b b hcycle)
  · intro b
    rw [blockWeight hw, ← hlen, Cslib.Complexity.Karp.EmitClique.map_getD_range l 0]
    by_cases hm : b ∈ l
    · exact hb b hm
    · have empty : (l.filter fun y => decide (y = b)) = [] := by
        rw [List.filter_eq_nil_iff]
        exact fun y hy he => hm (of_decide_eq_true he ▸ hy)
      simp [empty]

/-! ### Renumbering the blocks in topological order -/

private theorem complete (hw : WellFormed i) (hf : AcyclicPartitionFeasible i) :
    ∃ l, Valid i l ∧ ∀ b ∈ l, b < i.1 := by
  obtain ⟨p, hac, hb, hk⟩ := hf
  let S := (Finset.range i.1).image p
  let G : Digraph S := ⟨fun u v => quotientArc i p u.val v.val⟩
  have dag : G.IsAcyclic := fun u h => hac u.val
    (Relation.TransGen.lift (r := G.Adj) (p := quotientArc i p) Subtype.val
      (fun _ _ e => e) u u h)
  obtain ⟨σ, hσ⟩ := dag.exists_isTopologicalOrder
  let block (v : ℕ) (hv : v < i.1) : S :=
    ⟨p v, Finset.mem_image_of_mem p (Finset.mem_range.mpr hv)⟩
  let q (v : ℕ) := if h : v < i.1 then (σ (block v h)).val else 0
  let l := (List.range i.1).map q
  have get (v : ℕ) (h : v < i.1) : l.getD v 0 = q v := by
    rw [List.getD_eq_getElem _ _ (by simpa [l] using h)]
    simp [l]
  have same (u v : ℕ) (hu : u < i.1) (hv : v < i.1) : q u = q v ↔ p u = p v := by
    simp only [q, hu, hv, ↓reduceDIte, Fin.val_inj, σ.injective.eq_iff]
    exact Subtype.ext_iff
  refine ⟨l, ⟨by simp [l], ?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨hu, hv, -⟩ := hw.1.2.2.2.1 a ha
    rw [get _ hu, get _ hv]
    by_cases e : p a.1 = p a.2.1
    · exact ((same _ _ hu hv).mpr e).le
    · simp only [q, hu, hv, ↓reduceDIte]
      exact (Fin.lt_def.mp (hσ (u := block _ hu) (v := block _ hv)
        ⟨e, a, ha, rfl, rfl⟩)).le
  · intro b hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    rw [← blockWeight hw q, Finset.filter_congr (q := fun u => p u = p v)
      (fun u hu => same u v (Finset.mem_range.mp hu) (List.mem_range.mp hv))]
    exact hb (p v)
  · rw [cutCost hw p] at hk
    refine le_trans (le_of_eq (congrArg List.length (List.filter_congr ?_))) hk
    intro a ha
    obtain ⟨hu, hv, -⟩ := hw.1.2.2.2.1 a ha
    simp only [get _ hu, get _ hv, ne_eq, same _ _ hu hv]
  · intro b hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have bound : Fintype.card S ≤ i.1 := by
      rw [Fintype.card_coe]
      exact Finset.card_image_le.trans (Finset.card_range _).le
    simp only [q, List.mem_range.mp hv, ↓reduceDIte]
    exact (Fin.isLt _).trans_le bound

/-! ### The check on decoded values -/

private def check (z : AcyclicPartitionInstance × List ℕ) : Bool :=
  decide (z.1.2.1.length = z.1.1) && z.1.2.1.all (fun x => decide (x = 1)) &&
    decide ((z.1.2.2.1.map fun a => (a.1, a.2.1)).dedup = z.1.2.2.1.map fun a => (a.1, a.2.1)) &&
    z.1.2.2.1.all (fun a => decide (a.1 < z.1.1) && decide (a.2.1 < z.1.1) &&
      !decide (a.1 = a.2.1) && decide (a.2.2 = 1)) &&
    decide (0 < z.1.2.2.2.1) && decide (0 < z.1.2.2.2.2) && decide (z.2.length = z.1.1) &&
    z.1.2.2.1.all (fun a => decide (z.2.getD a.1 0 ≤ z.2.getD a.2.1 0)) &&
    z.2.all (fun b => decide ((z.2.filter fun y => decide (y = b)).length ≤ z.1.2.2.2.1)) &&
    decide ((z.1.2.2.1.filter fun a => !decide (z.2.getD a.1 0 = z.2.getD a.2.1 0)).length ≤
      z.1.2.2.2.2)

attribute [local fun_prop] PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_iff {l : List ℕ} : check (i, l) = true ↔ WellFormed i ∧ Valid i l := by
  simp only [check, WellFormed, AcyclicPartition.WellFormed, Valid, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.dedup_eq_self, decide_not, ne_eq, and_assoc]
  constructor
  · rintro ⟨hl, hw, hd, ha, hb, hk, h⟩
    refine ⟨hl, fun x hx => hw x hx ▸ one_pos, hd, fun a hm => ?_, hb, hk, hw,
      fun a hm => (ha a hm).2.2.2, h⟩
    obtain ⟨hu, hv, hn, hc⟩ := ha a hm
    exact ⟨hu, hv, hn, hc ▸ one_pos⟩
  · rintro ⟨hl, -, hd, ha, hb, hk, hw, hc, h⟩
    refine ⟨hl, hw, hd, fun a hm => ?_, hb, hk, h⟩
    obtain ⟨hu, hv, hn, -⟩ := ha a hm
    exact ⟨hu, hv, hn, hc a hm⟩

/-- **ACYCLIC PARTITION with unit weights and costs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem acyclicPartitionUnitWeights_mem_NP :
    acyclicPartitionUnitWeightsDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
      (polyCanonical_prod cn cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
      (polyDecodable_prod dn dn))))
    (polyCanonical_list cn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ AcyclicPartitionFeasible i) (fun x => ?_) polyRaw_check
    (fun i l h => ⟨(check_iff.mp h).1, sound (check_iff.mp h).1 (check_iff.mp h).2⟩)
    (Polynomial.X * (2 * Polynomial.X + 1)) fun i ⟨hw, hf⟩ => ?_
  · cases h : bitDecode (α := AcyclicPartitionInstance) x <;>
      simp [acyclicPartitionUnitWeightsDec, h]
  · obtain ⟨l, hl, hsmall⟩ := complete hw hf
    have hn : i.1 ≤ (bitEncode i).length :=
      hw.1.1.symm.le.trans (decoded_middle_list_length_le (bitDecode_bitEncode i))
    refine ⟨l, check_iff.mpr ⟨hw, hl⟩, ?_⟩
    simpa using bounded_nat_list_encode_length_le l _ (hl.1.le.trans hn)
      fun b hm => (hsmall b hm).trans_le hn

end MetaMathlibExt.Complexity.NPComplete.AcyclicPartitionUnitWeights
