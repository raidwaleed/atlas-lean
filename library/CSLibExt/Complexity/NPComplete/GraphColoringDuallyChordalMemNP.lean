/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoringDuallyChordalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DuallyChordalRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Tactic.Linarith
import MathlibExt.Computability.TuringMachine.Composition

/-!
# GRAPH K-COLORABILITY on dually chordal graphs belongs to NP

This module proves `graphColoringDuallyChordal_mem_NP`, establishing that
`graphColoringDuallyChordalDec` belongs to `Cslib.Complexity.NP`. The verifier and proof are
derived here.

## References

- [Garey and Johnson, *Computers and Intractability* (problem GT4)][garey1979computers]
  (not read; unverified): cited for problem `[GT4]` GRAPH K-COLORABILITY.
- [A. Leitert, *3-Colourability of dually chordal graphs in linear time*][leitert2012colourability]
  (not read; unverified): cited for Theorem 1 (NP-completeness of 4-COLOURABILITY on dually
  chordal graphs).
- [A. Brandstädt, V. D. Chepoi and F. F. Dragan, *The algorithmic use of hypertree structure and
  maximum neighbourhood orderings*][brandstadt1998algorithmic] (not read; unverified): cited for
  the universal-vertex construction and linear-time recognition of dually chordal graphs.
- ISGCI, *Information System on Graph Classes and their Inclusions*, class `gc_185` (dually
  chordal), problem Colourability, note `ref_1504` (not read; unverified): cited for
  NP-completeness of colourability on dually chordal graphs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal

open MetaMathlibExt BitstringEncoding
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)
open DuallyChordalRaw (Row OrderingOK orderingRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- Certificate: `(cs, rs)`: the rows `rs` of a maximum neighbourhood ordering of the vertices on an
-- edge (`DuallyChordalRaw.OrderingOK`), and the colors `cs` of the vertices of these rows, in
-- order. Isolated vertices have no row; `colorOf` gives them the color `0`.
private abbrev Cert := List ℕ × List Row

-- The color of the vertex `v`: the entry of `cs` at the position of the first row of `v` in `rs`,
-- or `0` when there is none.
private def colorOf (c : Cert) (v : ℕ) : ℕ := c.1.getD ((c.2.map (·.2.1)).idxOf v) 0

-- The verifier on decoded data. `DuallyChordalRaw.orderingRaw` decides the ordering condition on
-- encodings.
private def check (q : GraphColoringInstance × Cert) : Bool :=
  decide (q.1.2.1.Nodup ∧ ∀ e ∈ q.1.2.1,
      e.1 < q.1.1 ∧ e.2 < q.1.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ q.1.2.1) &&
    decide (0 < q.1.2.2 ∧ q.1.2.2 ≤ q.1.1) &&
    decide ((∀ a ∈ q.2.1, a < q.1.2.2) ∧ ∀ e ∈ q.1.2.1, colorOf q.2 e.1 ≠ colorOf q.2 e.2) &&
    orderingRaw (bitEncode q.1.1) (bitEncode q.1.2.1) (bitEncode q.2.2)

private theorem check_iff {n K : ℕ} {es : List (ℕ × ℕ)} {c : Cert} :
    check ((n, es, K), c) = true ↔
      GraphColoring.WellFormed (n, es, K) ∧ (0 < K ∧ K ≤ n) ∧
        ((∀ a ∈ c.1, a < K) ∧ ∀ e ∈ es, colorOf c e.1 ≠ colorOf c e.2) ∧ OrderingOK n es c.2 := by
  have h : Computability.decodeNat (bitEncode n) = n := Option.some.inj (bitDecode_bitEncode n)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc, GraphColoring.WellFormed,
    DuallyChordalRaw.orderingRaw_iff (bitDecode_bitEncode es) (bitDecode_bitEncode c.2), h]

private theorem sound {i : GraphColoringInstance} {c : Cert} (h : check (i, c) = true) :
    WellFormed i ∧ GraphColoringFeasible i := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hw, hK, ⟨hc, hne⟩, ho⟩ := check_iff.mp h
  refine ⟨⟨hw, hK, DuallyChordalRaw.duallyChordal_of_orderingOK hw ho⟩,
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨colorOf c v, ?_⟩) fun {u v} huv => ?_⟩⟩
  · rw [colorOf, List.getD_eq_getElem?_getD]
    cases hj : c.1[(c.2.map (·.2.1)).idxOf v.val]? with
    | none => exact hK.1
    | some a => exact hc a (List.mem_of_getElem? hj)
  · rw [Ne, Fin.mk.injEq]
    exact huv.2.elim (hne _) fun h => (hne _ h).symm

-- A yes-instance has an accepted certificate of encoded length at most `9 L ^ 2 + 1`, where `L`
-- is the encoded length of the instance.
private theorem complete {i : GraphColoringInstance} (hw : WellFormed i)
    (hf : GraphColoringFeasible i) :
    ∃ c : Cert, check (i, c) = true ∧ (bitEncode c).length ≤ 9 * (bitEncode i).length ^ 2 + 1 := by
  obtain ⟨n, es, K⟩ := i
  obtain ⟨hw, hK, hdc⟩ := hw
  obtain ⟨C⟩ := hf
  obtain ⟨rs, ho, hl, hb⟩ := DuallyChordalRaw.exists_orderingOK hw hdc
  dsimp only at C hK hl hb
  let col : ℕ → ℕ := fun v => if h : v < n then C ⟨v, h⟩ else 0
  have hcol : ∀ v, col v < K := fun v => by
    dsimp only [col]
    split
    · exact (C _).isLt
    · exact hK.1
  have hget : ∀ v ∈ rs.map (·.2.1), colorOf ((rs.map (·.2.1)).map col, rs) v = col v :=
    fun v hv => by
      dsimp only [colorOf]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hv]
      rfl
  have hcs : ∀ a ∈ (rs.map (·.2.1)).map col, a < K := List.forall_mem_map.mpr fun v _ => hcol v
  refine ⟨((rs.map (·.2.1)).map col, rs), check_iff.mpr ⟨hw, hK, ⟨hcs, fun e he => ?_⟩, ho⟩, ?_⟩
  · obtain ⟨⟨r, hr, h₁⟩, s, hs, h₂⟩ := (DuallyChordalRaw.orderingOK_iff.mp ho).2.2.2.1 e he
    obtain ⟨hu, hv, hne, -⟩ := hw.2 e he
    rw [hget _ (List.mem_map.mpr ⟨r, hr, h₁⟩), hget _ (List.mem_map.mpr ⟨s, hs, h₂⟩)]
    dsimp only at hu hv
    simp only [col, hu, hv, ↓reduceDIte]
    exact fun h => C.valid (v := ⟨e.1, hu⟩) (w := ⟨e.2, hv⟩)
      ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩ (Fin.ext h)
  · have hE := PolyRaw.length_le_encode_list es
    have h₁ := PolyRaw.length_encode_list_le _ n.size fun a ha =>
      (BinaryNatEncoding.length_bitEncode a).trans_le (Nat.size_le_size ((hcs a ha).le.trans hK.2))
    have h₂ := DuallyChordalRaw.length_bitEncode_rows_le hb
    simp only [List.length_map] at h₁
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    linarith [Nat.mul_le_mul_right (2 * n.size + 1) hl, Nat.mul_le_mul_right (14 * n.size + 7) hl,
      Nat.mul_le_mul
        (show 2 * es.length ≤ 2 * n.size + 1 + (2 * (bitEncode es).length + 1 + K.size) by omega)
        (show 2 * n.size + 1 ≤ 2 * n.size + 1 + (2 * (bitEncode es).length + 1 + K.size) by omega)]

private theorem polyOrdering : PolyRaw fun q : GraphColoringInstance × Cert =>
    orderingRaw (bitEncode q.1.1) (bitEncode q.1.2.1) (bitEncode q.2.2) :=
  ⟨fun s => [orderingRaw (firstFrame (firstFrame s)) (firstFrame (afterFrame (firstFrame s)))
      (afterFrame (afterFrame s))],
    polyBit (DuallyChordalRaw.polyOrderingRaw (polyFirstFrame.comp polyFirstFrame)
      ((polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame)),
    fun q => by
      simp only [PolyRaw.encode_bool, PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit]⟩

attribute [local fun_prop] PolyRaw.le polyOrdering in
private theorem polyCheck : PolyRaw check := by
  unfold check colorOf
  simp only [← List.dedup_eq_self, ne_eq, Bool.decide_and, decide_not, List.decide_forall_mem]
  fun_prop

/-- **GRAPH K-COLORABILITY on dually chordal graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem graphColoringDuallyChordal_mem_NP :
    graphColoringDuallyChordalDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := GraphColoringInstance) (β := Cert)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn)) cn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn)) dn))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list (polyCanonical_prod cn
      (polyCanonical_prod cn (polyCanonical_prod cn cn)))))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod dn (polyDecodable_prod dn dn)))))
    (P := fun i => WellFormed i ∧ GraphColoringFeasible i) (fun x => ?_) polyCheck
    (fun _ _ => sound) (9 * Polynomial.X ^ 2 + 1) fun i h => by simpa using complete h.1 h.2
  cases h : bitDecode (α := GraphColoringInstance) x <;> simp [graphColoringDuallyChordalDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphColoringDuallyChordal
