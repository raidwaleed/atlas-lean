/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.L21LabelingDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# L(2,1)-LABELING belongs to NP

The verifier checks that the decoded instance has a positive vertex count and span bound,
with in-range endpoints, no loops and no repeated edges in either orientation. For each edge
it requires a row in each direction giving the endpoint labels and a natural number strictly
between them. The verifier checks each starting label against the span bound. On the listed
edges, comparing rows enforces consistent labels and different labels for distinct neighbors
of the same vertex. Isolated vertices need no rows.

For a well-formed instance with a feasible labeling and canonical encoding of length `N`,
we construct an accepted witness with two rows per edge and at most `N * (14 * N + 1)` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.L21Labeling

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

/-! ### The certificate on decoded data -/

-- A row `((u, v), (a, b), m)` describes the directed edge from `u` to `v`.
private abbrev Row := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

private def fits (K : ℕ) (r : Row) : Bool :=
  let (a, b) := r.2.1
  let m := r.2.2
  !decide (K < a) &&
    ((decide (a < m) && decide (m < b)) || (decide (b < m) && decide (m < a)))

private def compatible (r s : Row) : Bool :=
  (!decide (r.1.1 = s.1.1) || (decide (r.2.1.1 = s.2.1.1) &&
    (decide (r.1.2 = s.1.2) || !decide (r.2.1.2 = s.2.1.2)))) &&
  (!decide (r.1.2 = s.1.1) || decide (r.2.1.2 = s.2.1.1))

private def covers (e : ℕ × ℕ) (rs : List Row) : Bool :=
  (rs.any fun r => decide (e = r.1)) && (rs.any fun r => decide (e.swap = r.1))

private def checkRows (i : L21LabelingInstance) (rs : List Row) : Bool :=
  (i.2.1.all fun e => covers e rs) && rs.all (fits i.2.2) &&
    rs.all fun r => rs.all (compatible r)

private theorem compatible_iff (r s : Row) : compatible r s = true ↔
    (r.1.1 = s.1.1 → r.2.1.1 = s.2.1.1 ∧ (r.1.2 = s.1.2 ∨ r.2.1.2 ≠ s.2.1.2)) ∧
    (r.1.2 = s.1.1 → r.2.1.2 = s.2.1.1) := by
  simp only [compatible, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, imp_iff_not_or, ne_eq]

private theorem fits_iff (K : ℕ) (r : Row) : fits K r = true ↔
    r.2.1.1 ≤ K ∧ ((r.2.1.1 < r.2.2 ∧ r.2.2 < r.2.1.2) ∨
      (r.2.1.2 < r.2.2 ∧ r.2.2 < r.2.1.1)) := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, decide_eq_false_iff_not, not_lt]

private theorem dist_two {i : L21LabelingInstance} {x y : Fin i.1} :
    (Graph i).dist x y = 2 ↔ x ≠ y ∧ ¬(Graph i).Adj x y ∧
      ((Graph i).commonNeighbors x y).Nonempty := by
  rw [SimpleGraph.dist, ENat.toNat_eq_iff (by decide), Nat.cast_ofNat,
    SimpleGraph.edist_eq_two_iff]

private theorem feasible_of_rows {i : L21LabelingInstance} {rs : List Row}
    (h : checkRows i rs = true) : L21LabelingFeasible i := by
  simp only [checkRows, Bool.and_eq_true, List.all_eq_true, covers, List.any_eq_true,
    decide_eq_true_eq, fits_iff, compatible_iff] at h
  obtain ⟨⟨hc, hb⟩, hp⟩ := h
  have row {x y : Fin i.1} (ha : (Graph i).Adj x y) :
      ∃ r ∈ rs, (x.val, y.val) = r.1 := by
    rcases ha.2 with he | he
    · exact (hc (x.val, y.val) he).1
    · exact (hc (y.val, x.val) he).2
  -- A vertex not starting any row gets label zero.
  have assign (x : Fin i.1) : ∃ a ≤ i.2.2, ∀ r ∈ rs, r.1.1 = x.val → r.2.1.1 = a := by
    by_cases hv : ∃ s ∈ rs, s.1.1 = x.val
    · obtain ⟨s, hs, hsx⟩ := hv
      exact ⟨s.2.1.1, (hb s hs).1, fun r hr hrx =>
        ((hp r hr s hs).1 (hrx.trans hsx.symm)).1⟩
    · exact ⟨0, Nat.zero_le _, fun r hr hrx => (hv ⟨r, hr, hrx⟩).elim⟩
  choose f hf hlabel using assign
  have labeled {x y : Fin i.1} (ha : (Graph i).Adj x y) :
      ∃ r ∈ rs, r.1 = (x.val, y.val) ∧ r.2.1 = (f x, f y) := by
    obtain ⟨r, hr, he⟩ := row ha
    obtain ⟨s, hs, he'⟩ := row ha.symm
    refine ⟨r, hr, he.symm, Prod.ext (hlabel x r hr (congrArg Prod.fst he.symm)) ?_⟩
    exact ((hp r hr s hs).2 (by rw [← he, ← he'])).trans
      (hlabel y s hs (congrArg Prod.fst he'.symm))
  refine ⟨f, hf, ?_, ?_⟩
  · intro x y ha
    obtain ⟨r, hr, -, hr'⟩ := labeled ha
    have hm := (hb r hr).2
    rw [hr'] at hm
    dsimp only at hm
    rw [le_abs]
    omega
  · intro x y hd
    obtain ⟨hne, -, z, hz⟩ := dist_two.mp hd
    obtain ⟨hx, hy⟩ := (Graph i).mem_commonNeighbors.mp hz
    obtain ⟨r, hr, he, hl⟩ := labeled hx.symm
    obtain ⟨s, hs, he', hl'⟩ := labeled hy.symm
    have hxy := ((hp r hr s hs).1 (by rw [he, he'])).2
    rw [he, he', hl, hl'] at hxy
    have hn : f x ≠ f y := hxy.resolve_left (fun e => hne (Fin.ext e))
    rw [le_abs]
    omega

private def boundedRow (i : L21LabelingInstance) (r : Row) : Prop :=
  r.1.1 < i.1 ∧ r.1.2 < i.1 ∧ r.2.1.1 ≤ i.2.2 ∧ r.2.1.2 ≤ i.2.2 ∧ r.2.2 ≤ i.2.2

private theorem rows_of_feasible {i : L21LabelingInstance} (hw : WellFormed i)
    (hf : L21LabelingFeasible i) : ∃ rs : List Row, checkRows i rs = true ∧
      rs.length = 2 * i.2.1.length ∧ ∀ r ∈ rs, boundedRow i r := by
  obtain ⟨f, hb, ha, hd⟩ := hf
  let label (v : ℕ) := if h : v < i.1 then f ⟨v, h⟩ else 0
  let make (e : ℕ × ℕ) : Row := (e, (label e.1, label e.2), min (label e.1) (label e.2) + 1)
  let rs := (i.2.1 ++ i.2.1.map Prod.swap).map make
  have spec (r : Row) (hr : r ∈ rs) : ∃ x y : Fin i.1, (Graph i).Adj x y ∧
      r = ((x.val, y.val), (f x, f y), min (f x) (f y) + 1) := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    have he' : e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e ∈ i.2.1 ∨ e.swap ∈ i.2.1) := by
      rcases List.mem_append.mp he with h | h
      · obtain ⟨hu, hv, hne, -⟩ := hw.2.1.2 e h
        exact ⟨hu, hv, hne, Or.inl h⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
        obtain ⟨hu, hv, hne, -⟩ := hw.2.1.2 p hp
        exact ⟨hv, hu, hne.symm, Or.inr hp⟩
    obtain ⟨hu, hv, hne, hmem⟩ := he'
    refine ⟨⟨e.1, hu⟩, ⟨e.2, hv⟩, ⟨fun eq => hne (congrArg Fin.val eq), hmem⟩, ?_⟩
    simp only [make, label, hu, hv, ↓reduceDIte]
  refine ⟨rs, ?_, by simp [rs, two_mul], ?_⟩
  · simp only [checkRows, Bool.and_eq_true, List.all_eq_true, covers, List.any_eq_true,
      decide_eq_true_eq, fits_iff, compatible_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro e he
      exact ⟨⟨make e, List.mem_map_of_mem (List.mem_append_left _ he), rfl⟩,
        ⟨make e.swap, List.mem_map_of_mem (List.mem_append_right _ (List.mem_map_of_mem he)), rfl⟩⟩
    · intro r hr
      obtain ⟨x, y, h, rfl⟩ := spec r hr
      have := le_abs.mp (ha x y h)
      exact ⟨hb x, by dsimp only; omega⟩
    · intro r hr s hs
      obtain ⟨x, y, hxy, rfl⟩ := spec r hr
      obtain ⟨u, v, huv, rfl⟩ := spec s hs
      dsimp only
      refine ⟨fun h => ?_, fun h => congrArg f (Fin.ext h)⟩
      obtain rfl := Fin.ext h
      refine ⟨rfl, ?_⟩
      by_cases e : y = v
      · exact Or.inl (congrArg Fin.val e)
      right
      by_cases hadj : (Graph i).Adj y v
      · have := le_abs.mp (ha y v hadj)
        omega
      · have h2 := dist_two.mpr ⟨e, hadj, x, (Graph i).mem_commonNeighbors.mpr
          ⟨hxy.symm, huv.symm⟩⟩
        have := le_abs.mp (hd y v h2)
        omega
  · intro r hr
    obtain ⟨x, y, h, rfl⟩ := spec r hr
    have := le_abs.mp (ha x y h)
    have hx := hb x
    have hy := hb y
    exact ⟨x.isLt, y.isLt, hx, hy, by dsimp only; omega⟩

private def check (z : L21LabelingInstance × List Row) : Bool :=
  letI : Decidable (WellFormed z.1) := by unfold WellFormed; infer_instance
  decide (WellFormed z.1) && checkRows z.1 z.2

private theorem checkPoly : PolyRaw check := by
  unfold check checkRows fits compatible
  simp only [WellFormed, ← List.dedup_eq_self, Bool.decide_and, List.decide_forall_mem,
    ne_eq, decide_not, covers, Prod.swap]
  fun_prop

/-- **L(2,1)-LABELING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem l21Labeling_mem_NP :
    l21LabelingDec ∈ Cslib.Complexity.NP := by
  have cNat := polyCanonical_nat
  have dNat := polyDecodable_nat
  have cPair := polyCanonical_prod cNat cNat
  have dPair := polyDecodable_prod dNat dNat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ L21LabelingFeasible i)
    (polyCanonical_prod cNat (polyCanonical_prod (polyCanonical_list cPair) cNat))
    (polyDecodable_prod dNat (polyDecodable_prod (polyDecodable_list dPair) dNat))
    (polyCanonical_list (polyCanonical_prod cPair (polyCanonical_prod cPair cNat)))
    (polyDecodable_list (polyDecodable_prod dPair (polyDecodable_prod dPair dNat)))
    (fun x => ?_) checkPoly (fun i rs h => ?_)
    (Polynomial.X * (Polynomial.C 14 * Polynomial.X + 1)) (fun i h => ?_)
  · cases hx : bitDecode (α := L21LabelingInstance) x <;> simp [l21LabelingDec, hx]
  · simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, feasible_of_rows h.2⟩
  · obtain ⟨rs, hr, hl, hb⟩ := rows_of_feasible h.1 h.2
    refine ⟨rs, by simp [check, h.1, hr], ?_⟩
    have hlen : rs.length ≤ (bitEncode i).length := by
      have := length_le_length_bitEncode i.2.1
      simp only [length_bitEncode_prod]
      omega
    have hrow : ∀ r ∈ rs, (bitEncode r).length ≤ 7 * (bitEncode i).length := by
      intro r h
      obtain ⟨hu, hv, ha, hb, hm⟩ := hb r h
      have := Nat.size_le_size hu.le
      have := Nat.size_le_size hv.le
      have := Nat.size_le_size ha
      have := Nat.size_le_size hb
      have := Nat.size_le_size hm
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    exact (length_bitEncode_list_le hrow).trans (Nat.mul_le_mul hlen (by omega))

end MetaMathlibExt.Complexity.NPComplete.L21Labeling
