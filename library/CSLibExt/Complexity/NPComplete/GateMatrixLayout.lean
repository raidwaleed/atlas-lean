/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.GateMatrixLayoutDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.PathwidthBagCertificates
import
  CSLibExt.Complexity.NPComplete.PathwidthChordalGraphsSatDecPolyManyOneRedPathwidthChordalGraphs
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Mathlib.Data.Fin.Tuple.Sort
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to GATE MATRIX LAYOUT

`satDec_polyManyOneRed_gateMatrixLayout` composes the reduction from SAT to PATHWIDTH on chordal
graphs with a polynomial-time map from graphs to matrices. The matrix of a graph has one row for
each vertex that lies on an edge and one column for each edge; an entry is `1` when the vertex is
an end of the edge. The graph has pathwidth at most `K` if and only if the matrix has a layout
with at most `K + 1` entries `1` or `*` in each column:

* Given a path decomposition, choose a bag containing both ends of each edge and sort the columns
  by their bags. A row with an entry `1` or `*` in a column belongs to a vertex in the bag chosen
  for that column.
* Given a layout, the rows with an entry `1` or `*` in a column form a bag. These bags contain both
  ends of each edge, and each vertex lies in consecutive bags.

Isolated vertices get no row. The vertex count of a graph is written in binary, so a row for each
vertex could make the matrix exponentially large.

The papers named in the docstring of the theorem are credits for the hardness result. This proof
was derived here, without consulting them.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout

open PathwidthChordalGraphs (PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible)

/-! ### The incidence matrix of the edges -/

/-- The distinct ends of the listed edges. -/
private def ends (es : List (ℕ × ℕ)) : List ℕ := (es.map Prod.fst ++ es.map Prod.snd).dedup

/-- The matrix with a row for each end of an edge, a column for each edge and an entry `true` where
the vertex is an end of the edge, with the bound `K + 1`. -/
private def incidence (i : PathwidthChordalGraphsInstance) : GateMatrixLayoutInstance :=
  ((ends i.2.1).map fun v => i.2.1.map fun e => decide (v = e.1) || decide (v = e.2), i.2.2 + 1)

/-- The vertex of a row. -/
private def vertex (es : List (ℕ × ℕ)) (r : ℕ) : ℕ := (ends es).getD r 0

variable {i : PathwidthChordalGraphsInstance}

private theorem mem_ends {es : List (ℕ × ℕ)} {v : ℕ} :
    v ∈ ends es ↔ ∃ e ∈ es, v = e.1 ∨ v = e.2 := by
  simp only [ends, List.mem_dedup, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨e, he, rfl⟩)
    exacts [⟨e, he, .inl rfl⟩, ⟨e, he, .inr rfl⟩]
  · rintro ⟨e, he, rfl | rfl⟩
    exacts [.inl ⟨e, he, rfl⟩, .inr ⟨e, he, rfl⟩]

private theorem rows_incidence : rows (incidence i) = (ends i.2.1).length := by
  simp [rows, incidence]

private theorem cols_incidence : cols (incidence i) = i.2.1.length := by
  obtain ⟨n, es, K⟩ := i
  cases hv : ends es with
  | nil =>
    cases es with
    | nil => simp [cols, incidence, hv]
    | cons e es => simpa [hv] using mem_ends.mpr ⟨e, List.mem_cons_self (l := es), .inl rfl⟩
  | cons v vs => simp [cols, incidence, hv]

private theorem wellFormed_incidence : WellFormed (incidence i) := by
  refine ⟨fun row hr => ?_, Nat.succ_pos _⟩
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hr
  rw [cols_incidence, List.length_map]

private theorem entry_incidence {r c : ℕ} (hr : r < rows (incidence i)) :
    entry (incidence i) r c = true ↔
      ∃ e, i.2.1[c]? = some e ∧ (vertex i.2.1 r = e.1 ∨ vertex i.2.1 r = e.2) := by
  rw [rows_incidence] at hr
  cases he : i.2.1[c]? <;>
    simp [entry, incidence, vertex, List.getD_eq_getElem?_getD, hr, he]

private theorem vertex_injective {r s : ℕ} (hr : r < rows (incidence i))
    (hs : s < rows (incidence i)) (h : vertex i.2.1 r = vertex i.2.1 s) : r = s := by
  rw [rows_incidence] at hr hs
  rw [vertex, vertex, List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ hs] at h
  exact (List.nodup_dedup _).getElem_inj_iff.mp h

private theorem exists_row {v : ℕ} (hv : v ∈ ends i.2.1) :
    ∃ r : Fin (rows (incidence i)), vertex i.2.1 r = v := by
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hv
  exact ⟨⟨r, rows_incidence.symm ▸ hr⟩, List.getD_eq_getElem _ _ hr⟩

/-! ### Layouts and path decompositions -/

private theorem layout_of_decomposition
    (hes : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2)
    (h : PathwidthChordalGraphsFeasible i) : GateMatrixLayoutFeasible (incidence i) := by
  obtain ⟨r, X, ⟨-, edge, run⟩, size⟩ := h
  let P (t : Fin r) : Finset ℕ := (X t).map Fin.valEmbedding
  have consecutive {v : ℕ} {t₁ t₂ t₃ : Fin r} (h₁₂ : t₁ ≤ t₂) (h₂₃ : t₂ ≤ t₃) (h₁ : v ∈ P t₁)
      (h₃ : v ∈ P t₃) : v ∈ P t₂ := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp h₁
    exact Finset.mem_map_of_mem _
      (run u t₁ t₂ t₃ h₁₂ h₂₃ hu ((Finset.mem_map' Fin.valEmbedding).mp h₃))
  have bag (a : Fin (cols (incidence i))) :
      ∃ t, ∀ e, i.2.1[a.val]? = some e → e.1 ∈ P t ∧ e.2 ∈ P t := by
    have ha : a.val < i.2.1.length := cols_incidence ▸ a.isLt
    have he := List.getElem_mem ha
    obtain ⟨h₁, h₂, hne⟩ := hes _ he
    obtain ⟨t, ht₁, ht₂⟩ := edge ⟨_, h₁⟩ ⟨_, h₂⟩ ⟨fun h => hne (congrArg Fin.val h), .inl he⟩
    refine ⟨t, fun e h => ?_⟩
    rw [List.getElem?_eq_getElem ha, Option.some.injEq] at h
    subst h
    exact ⟨Finset.mem_map_of_mem Fin.valEmbedding ht₁, Finset.mem_map_of_mem Fin.valEmbedding ht₂⟩
  choose t ht using bag
  have mem {s : Fin (rows (incidence i))} {a : Fin (cols (incidence i))}
      (h : entry (incidence i) s a = true) : vertex i.2.1 s ∈ P (t a) := by
    obtain ⟨e, he, hv | hv⟩ := (entry_incidence s.isLt).mp h
    exacts [hv ▸ (ht a e he).1, hv ▸ (ht a e he).2]
  refine ⟨(Tuple.sort t).symm, fun p => ?_⟩
  have hP : (P (t (Tuple.sort t p))).card ≤ i.2.2 + 1 := by
    rw [Finset.card_map]
    exact size _
  refine (Finset.card_le_card_of_injOn
    (fun s : Fin (rows (incidence i)) => vertex i.2.1 s.val) (fun s hs => ?_)
    fun s _ s' _ h => Fin.ext (vertex_injective s.isLt s'.isLt h)).trans hP
  obtain ⟨a, b, ha, hb, hap, hpb⟩ := (Finset.mem_filter.mp hs).2
  have left : t a ≤ t (Tuple.sort t p) := by simpa using Tuple.monotone_sort t hap
  have right : t (Tuple.sort t p) ≤ t b := by simpa using Tuple.monotone_sort t hpb
  exact consecutive left right (mem ha) (mem hb)

private theorem decomposition_of_layout (h : GateMatrixLayoutFeasible (incidence i)) :
    PathwidthChordalGraphsFeasible i := by
  obtain ⟨σ, size⟩ := h
  let S (p : Fin (cols (incidence i))) := Finset.univ.filter fun s => Covers (incidence i) σ s p
  -- The bag at position `p`, with `p` as its time.
  let B (p : Fin (cols (incidence i))) : ℕ × List ℕ :=
    (p.val, (S p).toList.map fun s : Fin (rows (incidence i)) => vertex i.2.1 s.val)
  have mem {v : ℕ} {p : Fin (cols (incidence i))} :
      v ∈ (B p).2 ↔ ∃ s, Covers (incidence i) σ s p ∧ vertex i.2.1 s = v := by simp [B, S]
  apply PathwidthBagCertificates.feasible_of_bagsOK (R := (List.finRange _).map B)
  simp only [PathwidthBagCertificates.bagsOK, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, forall_exists_index,
    forall_apply_eq_imp_iff, exists_exists_eq_and]
  refine ⟨⟨fun e he => ?_, fun p => ?_⟩, fun p q u => ?_⟩
  · obtain ⟨c, hc, hce⟩ := List.getElem_of_mem he
    let a : Fin (cols (incidence i)) := ⟨c, cols_incidence.symm ▸ hc⟩
    have covered {v : ℕ} (hv : v = e.1 ∨ v = e.2) : v ∈ (B (σ a)).2 := by
      obtain ⟨s, rfl⟩ := exists_row (mem_ends.mpr ⟨e, he, hv⟩)
      have hs : entry (incidence i) s a = true :=
        (entry_incidence s.isLt).mpr ⟨e, List.getElem?_eq_some_iff.mpr ⟨hc, hce⟩, hv⟩
      exact mem.mpr ⟨s, ⟨a, a, hs, hs, le_rfl, le_rfl⟩, rfl⟩
    exact ⟨σ a, covered (.inl rfl), covered (.inr rfl)⟩
  · rw [show (B p).2.length = (S p).card by simp only [B, List.length_map, Finset.length_toList]]
    exact size p
  · by_cases h₁ : (B q).1 < (B p).1
    · exact .inl (.inl h₁)
    by_cases h₂ : (B u).1 < (B q).1
    · exact .inl (.inr h₂)
    refine .inr fun v hv => or_iff_not_imp_left.mpr fun hv' => ?_
    obtain ⟨s, ⟨a, -, ha, -, hap, -⟩, rfl⟩ := mem.mp hv
    obtain ⟨s', ⟨-, b, -, hb, -, hub⟩, hs⟩ := mem.mp (not_not.mp hv')
    obtain rfl : s' = s := Fin.ext (vertex_injective s'.isLt s.isLt hs)
    exact mem.mpr ⟨s', ⟨a, b, ha, hb, hap.trans (not_lt.mp h₁), (not_lt.mp h₂).trans hub⟩, rfl⟩

/-! ### Polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private theorem polyRaw_incidence : PolyRaw incidence := by
  unfold incidence ends
  fun_prop

/-- **SAT reduces to GATE MATRIX LAYOUT.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Kashiwabara and Fujisawa (1979); Deo, Krishnamoorthy and
Langston (1987); Govindan, Langston and Ramachandramurthi (1992). -/
public theorem satDec_polyManyOneRed_gateMatrixLayout :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec gateMatrixLayoutDec := by
  classical
  let red (x : List Bool) : GateMatrixLayoutInstance :=
    (bitDecode (α := PathwidthChordalGraphsInstance) x).elim ([], 0) incidence
  have hred : IsPolyTime red := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat))
    polyRaw_incidence _
  refine (PathwidthChordalGraphs.satDec_polyManyOneRed_of_chordal_agreement
    (L := fun x => gateMatrixLayoutDec (bitEncode (red x))) ?_ fun i hi => ?_).trans
      ⟨_, hred.comp MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun _ => rfl⟩
  · have : bitDecode (α := PathwidthChordalGraphsInstance) [] = none := rfl
    simp [red, this, gateMatrixLayoutDec, bitDecode_bitEncode, WellFormed]
  · have hes : ∀ e ∈ i.2.1, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 := fun e he =>
      ⟨(hi.1.2 e he).1, (hi.1.2 e he).2.1, (hi.1.2 e he).2.2.1⟩
    have key : GateMatrixLayoutFeasible (incidence i) ↔ PathwidthChordalGraphsFeasible i :=
      ⟨decomposition_of_layout, layout_of_decomposition hes⟩
    simp only [red, bitDecode_bitEncode, Option.elim_some, gateMatrixLayoutDec,
      PathwidthChordalGraphs.pathwidthChordalGraphsDec, hi, wellFormed_incidence, key, true_and]

end MetaMathlibExt.Complexity.NPComplete.GateMatrixLayout
