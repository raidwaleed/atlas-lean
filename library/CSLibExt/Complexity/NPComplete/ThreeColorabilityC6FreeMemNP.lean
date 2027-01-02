/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeColorabilityC6FreeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# 3-COLORABILITY OF C6-FREE GRAPHS belongs to NP

An instance `(n, E, K)` of 3-COLORABILITY OF C6-FREE GRAPHS is a yes-instance exactly when it is
a yes-instance of GRAPH COLORING, `K = 3`, and the graph has no induced cycle on six vertices. A
certificate gives the vertices colors by two lists: the vertices in the first list have color `0`,
the other vertices in the second list have color `1`, and all others have color `2`. The verifier
`Check` tests on decoded values that the instance is a well-formed instance of GRAPH COLORING, that
`K = 3`, that the graph has no induced cycle on six vertices, and that the two ends of every edge
have different colors. The number `n` is written in binary, so the certificate that `complete`
builds for a yes-instance lists only ends of edges. Checking the extra conditions on the instance
next to a certificate for the unrestricted problem follows the proof that 3-SAT WITH BOUNDED
OCCURRENCES belongs to NP (`CSLibExt.Complexity.NPComplete.BoundedOccurrenceThreeSat`) and
`fixedKColorabilityDec_mem_NP` (`CSLibExt.Complexity.NPComplete.FixedKColorability`).

The check for induced cycles, `NoCycle`, works on the edge list. Every vertex of an induced copy of
the cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` lies on one of the edges `01`, `23` and `45`, so it is enough
to run through all triples of edges of the list, each in either order, take their six endpoints as
the vertices `0, …, 5`, and test whether they are adjacent exactly as in the cycle. Six endpoints
that pass this test on a well-formed instance are distinct, because different vertices of the cycle
have different sets of neighbors.

* `decodeNat_frameAt`: the value of an entry of a raw list of numbers, which other modules use.
* `threeColorabilityC6Free_mem_NP`: 3-COLORABILITY OF C6-FREE GRAPHS belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolyTimeKit
open MetaMathlibExt.Complexity.NPComplete.GraphColoring (GraphColoringInstance Graph)

/-! ### Reading raw lists

A general helper on raw lists of numbers, kept apart so that a shared public version can replace
it. -/

/-- The value of the frame at a raw index of a raw list of numbers. -/
theorem decodeNat_frameAt {r : List Bool} {row : List ℕ} (hr : bitDecode r = some row)
    (j : List Bool) : decodeNat (frameAt j r) = row.getD (decodeNat j) 0 := by
  rw [decode_list_nat] at hr
  obtain ⟨bs, hb, rfl⟩ := Option.map_eq_some_iff.mp hr
  simp only [frameAt, hb]
  by_cases hj : decodeNat j < bs.length
  · rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by simpa using hj),
      List.getElem_map]
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simpa using hj)]
    rfl

/-! ### Induced cycles on six vertices in an edge list -/

/-- The pairs in the list `E`, each in both orders. -/
private def arcs (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E ++ E.map fun e => (e.2, e.1)

/-- No three pairs `a, b, c` in `arcs E` have endpoints `w = [a.1, a.2, b.1, b.2, c.1, c.2]` such
that, for all positions `i, j < 6`, the pair of the entries of `w` at `i` and `j` is in `arcs E`
exactly when `i` and `j` are adjacent in the cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`. -/
private def NoCycle (E : List (ℕ × ℕ)) : Prop :=
  ∀ a ∈ arcs E, ∀ b ∈ arcs E, ∀ c ∈ arcs E, ¬ ∀ i ∈ List.range 6, ∀ j ∈ List.range 6,
    (([a.1, a.2, b.1, b.2, c.1, c.2].getD i 0, [a.1, a.2, b.1, b.2, c.1, c.2].getD j 0) ∈ arcs E ↔
      (i, j) ∈ arcs [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)])

variable {n K : ℕ} {E : List (ℕ × ℕ)}

private theorem mem_arcs {u v : ℕ} : (u, v) ∈ arcs E ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp [arcs]

private theorem adj_iff (hw : GraphColoring.WellFormed (n, E, K)) {u v : Fin n} :
    (Graph (n, E, K)).Adj u v ↔ (u.val, v.val) ∈ arcs E := by
  rw [mem_arcs]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  rintro rfl
  exact h.elim (fun h => (hw.2 _ h).2.2.1 rfl) fun h => (hw.2 _ h).2.2.1 rfl

/-- On a well-formed instance of GRAPH COLORING, `NoCycle` says that the graph has no induced cycle
on six vertices. -/
private theorem noCycle_iff (hw : GraphColoring.WellFormed (n, E, K)) :
    NoCycle E ↔ ¬ (SimpleGraph.cycleGraph 6).IsIndContained (Graph (n, E, K)) := by
  have hcyc : ∀ i j : Fin 6,
      (i.val, j.val) ∈ arcs [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)] ↔
        (SimpleGraph.cycleGraph 6).Adj i j := by decide
  constructor
  · rintro h ⟨f⟩
    have hf (i j : Fin 6) : ((f i).val, (f j).val) ∈ arcs E ↔
        (SimpleGraph.cycleGraph 6).Adj i j := (adj_iff hw).symm.trans f.map_rel_iff
    refine h _ ((hf 0 1).mpr (by decide)) _ ((hf 2 3).mpr (by decide)) _
      ((hf 4 5).mpr (by decide)) fun i hi j hj => ?_
    have hw' (i : Fin 6) : [(f 0).val, (f 1).val, (f 2).val, (f 3).val, (f 4).val,
        (f 5).val].getD i.val 0 = (f i).val := by fin_cases i <;> rfl
    exact hw' ⟨i, List.mem_range.mp hi⟩ ▸ hw' ⟨j, List.mem_range.mp hj⟩ ▸
      (hf _ _).trans (hcyc _ _).symm
  · intro h a _ b _ c _ hc
    set w := [a.1, a.2, b.1, b.2, c.1, c.2]
    have hc (i j : Fin 6) : (w.getD i 0, w.getD j 0) ∈ arcs E ↔
        (SimpleGraph.cycleGraph 6).Adj i j :=
      (hc i (List.mem_range.mpr i.isLt) j (List.mem_range.mpr j.isLt)).trans (hcyc i j)
    have hlt (i : Fin 6) : w.getD i 0 < n := by
      obtain ⟨j, hj⟩ : ∃ j, (SimpleGraph.cycleGraph 6).Adj i j := by revert i; decide
      exact (mem_arcs.mp ((hc i j).mpr hj)).elim (fun h => (hw.2 _ h).1) fun h => (hw.2 _ h).2.1
    -- Different vertices of the cycle have different neighbors.
    have htwin : ∀ i j : Fin 6, (∀ k, (SimpleGraph.cycleGraph 6).Adj i k ↔
        (SimpleGraph.cycleGraph 6).Adj j k) → i = j := by decide
    let g (i : Fin 6) : Fin n := ⟨w.getD i 0, hlt i⟩
    have hg : Function.Injective g := fun i j hij => htwin i j fun k => by
      rw [← hc, ← hc, show w.getD i 0 = w.getD j 0 from congrArg Fin.val hij]
    exact h ⟨⟨g, hg⟩, (adj_iff hw).trans (hc _ _)⟩

/-! ### The check on decoded values -/

/-- The color that the certificate `c` gives to the vertex `v`: `0` for the vertices of the first
list, `1` for the other vertices of the second list, and `2` for all others. -/
private def color (c : List ℕ × List ℕ) (v : ℕ) : ℕ :=
  if v ∈ c.1 then 0 else if v ∈ c.2 then 1 else 2

/-- The verifier on decoded values: `i` is a well-formed instance of GRAPH COLORING with three
colors, its edge list satisfies `NoCycle`, and the colors that `c` gives to the two ends of an edge
always differ. -/
private def Check (i : GraphColoringInstance) (c : List ℕ × List ℕ) : Prop :=
  GraphColoring.WellFormed i ∧ i.2.2 = 3 ∧ NoCycle i.2.1 ∧
    ∀ e ∈ i.2.1, color c e.1 ≠ color c e.2

private instance instDecidableCheck (i : GraphColoringInstance) (c : List ℕ × List ℕ) :
    Decidable (Check i c) := by
  unfold Check GraphColoring.WellFormed NoCycle
  infer_instance

private theorem sound {i : GraphColoringInstance} {c : List ℕ × List ℕ} (h : Check i c) :
    WellFormed i ∧ GraphColoring.GraphColoringFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hK, hE, hc⟩ := h
  refine ⟨⟨hw, hK, (noCycle_iff hw).mp hE⟩, ?_⟩
  obtain rfl : K = 3 := hK
  have hlt (v : ℕ) : color c v < 3 := by unfold color; split_ifs <;> decide
  refine ⟨.mk (fun v => ⟨color c v, hlt v⟩) fun {u v} h he => ?_⟩
  have he : color c u = color c v := congrArg Fin.val he
  exact h.2.elim (fun h => hc _ h he) fun h => hc _ h he.symm

private theorem length_ends_le (E : List (ℕ × ℕ)) :
    (bitEncode (E.flatMap fun e => [e.1, e.2])).length ≤ (bitEncode E).length := by
  induction E with
  | nil => exact le_rfl
  | cons e E ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, length_bitEncode_cons,
      length_bitEncode_prod]
    omega

/-- A yes-instance, that is, a well-formed instance whose graph has a coloring with the given number
of colors, has a certificate that passes `Check` and whose encoding is at most three times as long
as that of the instance, plus one. -/
private theorem complete {i : GraphColoringInstance} (hi : WellFormed i)
    (hf : GraphColoring.GraphColoringFeasible i) :
    ∃ c, Check i c ∧ (bitEncode c).length ≤ 3 * (bitEncode i).length + 1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨hw, hK, hE⟩ := hi
  obtain rfl : K = 3 := hK
  obtain ⟨f⟩ : (Graph (n, E, 3)).Colorable 3 := hf
  let ends := E.flatMap fun e => [e.1, e.2]
  let A (k : Fin 3) := ends.filter fun v => ∃ h : v < n, f ⟨v, h⟩ = k
  have hA {v : ℕ} (hv : v ∈ ends) (h : v < n) (k : Fin 3) : v ∈ A k ↔ f ⟨v, h⟩ = k := by
    simp [A, hv, h]
  have hcol {v : ℕ} (hv : v ∈ ends) (h : v < n) : color (A 0, A 1) v = f ⟨v, h⟩ := by
    simp only [color, hA hv h]
    generalize f ⟨v, h⟩ = k
    revert k
    decide
  refine ⟨(A 0, A 1), ⟨hw, rfl, (noCycle_iff hw).mpr hE, fun e he => ?_⟩, ?_⟩
  · obtain ⟨h₁, h₂, h₃, -⟩ := hw.2 e he
    have hm (v : ℕ) (hv : v ∈ [e.1, e.2]) : v ∈ ends := List.mem_flatMap.mpr ⟨e, he, hv⟩
    rw [hcol (hm _ (by simp)) h₁, hcol (hm _ (by simp)) h₂]
    exact fun h => f.valid (v := ⟨e.1, h₁⟩) (w := ⟨e.2, h₂⟩)
      ⟨by simpa using h₃, .inl he⟩ (Fin.ext h)
  · have hs (k : Fin 3) : (bitEncode (A k)).length ≤ (bitEncode E).length :=
      (length_bitEncode_sublist List.filter_sublist).trans (length_ends_le E)
    have h₀ := hs 0
    have h₁ := hs 1
    simp only [length_bitEncode_prod]
    omega

/-! ### Membership in NP -/

private theorem polyCheck : PolyRaw fun q : GraphColoringInstance × (List ℕ × List ℕ) =>
    decide (Check q.1 q.2) := by
  simp only [Check, GraphColoring.WellFormed, NoCycle, arcs, color, ← List.dedup_eq_self, ne_eq,
    Bool.decide_and, decide_not, Bool.decide_iff_dist, beq_eq_decide, List.decide_forall_mem]
  fun_prop

/-- **3-COLORABILITY OF C6-FREE GRAPHS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeColorabilityC6Free_mem_NP :
    threeColorabilityC6FreeDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list cn))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list dn))
    (P := fun i => WellFormed i ∧ GraphColoring.GraphColoringFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h)) (3 * Polynomial.X + 1) fun i h => ?_
  · cases h : bitDecode (α := GraphColoringInstance) x <;> simp [threeColorabilityC6FreeDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityC6Free
