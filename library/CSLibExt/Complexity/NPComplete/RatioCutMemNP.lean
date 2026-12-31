/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.RatioCutDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# RATIO-CUT belongs to NP

The certificate is a list of binary vertex labels for one side of the cut. Repeated labels
are allowed. The demand across the cut must be positive and the capacity must be at most
`K` times that demand. The verifier is a Boolean check on the decoded instance and list. A
yes-instance has an accepted list that contains only endpoints of edges and commodities.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RatioCut

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded values -/

private abbrev Row := ℕ × ℕ × ℕ

-- The total weight of the rows with exactly one end in `L`.
private def cut (L : List ℕ) (rows : List Row) : ℕ :=
  ((rows.filter fun r => !decide (decide (r.1 ∈ L) = decide (r.2.1 ∈ L))).map fun r => r.2.2).sum

-- Every row joins two different vertices below `n`.
private def valid (n : ℕ) (rows : List Row) : Bool :=
  rows.all fun r => decide (r.1 < n) && decide (r.2.1 < n) && !decide (r.1 = r.2.1)

-- The instance `z.1` is well-formed, and `z.2` lists one side of a cut that meets the bound.
private def check (z : RatioCutInstance × List ℕ) : Bool :=
  decide (z.1.2.1.dedup = z.1.2.1) && valid z.1.1 z.1.2.1 &&
    z.1.2.1.all (fun e => z.1.2.1.all fun f =>
      !(decide (e.1 = f.1) && decide (e.2.1 = f.2.1) ||
        decide (e.1 = f.2.1) && decide (e.2.1 = f.1)) || decide (e = f)) &&
    valid z.1.1 z.1.2.2.1 && decide (0 < z.1.2.2.2) && z.2.all (fun v => decide (v < z.1.1)) &&
    decide (0 < cut z.2 z.1.2.2.1) && decide (cut z.2 z.1.2.1 ≤ z.1.2.2.2 * cut z.2 z.1.2.2.1)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check valid cut
  fun_prop

private theorem check_iff (i : RatioCutInstance) (L : List ℕ) :
    check (i, L) = true ↔ WellFormed i ∧ (∀ v ∈ L, v < i.1) ∧ 0 < demand i L.toFinset ∧
      capacity i L.toFinset ≤ i.2.2.2 * demand i L.toFinset := by
  simp [check, valid, cut, WellFormed, capacity, demand, and_assoc, List.dedup_eq_self,
    imp_iff_not_or]

/-! ### A sparse cut certificate -/

-- Only labels occurring in an edge or commodity can affect the two sums.
private theorem check_complete (i : RatioCutInstance) (h : WellFormed i ∧ RatioCutFeasible i) :
    ∃ L, check (i, L) = true ∧
      (bitEncode L).length ≤ 2 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨hw, V, hv, hd, hc⟩ := h
  let rows := i.2.1 ++ i.2.2.1
  let L := (rows.flatMap fun r => [r.1, r.2.1]).filter fun v => v ∈ V
  have hL (v : ℕ) (h : v ∈ L) : v < i.1 := hv v (of_decide_eq_true (List.mem_filter.mp h).2)
  have mem {r : Row} (hr : r ∈ rows) {v : ℕ} (h : v ∈ [r.1, r.2.1]) : v ∈ L ↔ v ∈ V := by
    simp only [L, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact fun _ => List.mem_flatMap.2 ⟨r, hr, h⟩
  have agree (xs : List Row) (h : xs ⊆ rows) :
      (xs.filter fun r => decide (r.1 ∈ L.toFinset) ≠ decide (r.2.1 ∈ L.toFinset)) =
      (xs.filter fun r => decide (r.1 ∈ V) ≠ decide (r.2.1 ∈ V)) :=
    List.filter_congr fun r hr => by
      simp [mem (h hr) (v := r.1) (by simp), mem (h hr) (v := r.2.1) (by simp)]
  have hD : demand i L.toFinset = demand i V := by
    unfold demand
    rw [agree _ (List.subset_append_right _ _)]
  have hC : capacity i L.toFinset = capacity i V := by
    unfold capacity
    rw [agree _ (List.subset_append_left _ _)]
  refine ⟨L, (check_iff i L).2 ⟨hw, hL, by rwa [hD], by rwa [hD, hC]⟩, ?_⟩
  have hi : (bitEncode i).length = 2 * (bitEncode i.1).length + 1 + (2 * (bitEncode i.2.1).length +
      1 + (2 * (bitEncode i.2.2.1).length + 1 + (bitEncode i.2.2.2).length)) := by
    simp only [PolyRaw.length_encode_prod]
  have he := PolyRaw.length_le_encode_list i.2.1
  have hq := PolyRaw.length_le_encode_list i.2.2.1
  have hlen : L.length ≤ 2 * (i.2.1.length + i.2.2.1.length) :=
    (List.length_filter_le _ _).trans (by simp [rows, List.length_flatMap]; omega)
  exact (PolyRaw.length_encode_list_le L _ fun v h =>
    PolyRaw.length_encode_nat_mono (hL v h).le).trans (Nat.mul_le_mul (by omega) (by omega))

/-- **RATIO-CUT belongs to NP.** A yes-instance has a polynomially bounded certificate checkable
in polynomial time. -/
public theorem ratioCut_mem_NP :
    ratioCutDec ∈ Cslib.Complexity.NP := by
  have hrows := polyCanonical_list (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hrows' := polyDecodable_list (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  refine mem_NP_of_polyRaw (α := RatioCutInstance) (β := List ℕ)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod hrows (polyCanonical_prod hrows polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod hrows' (polyDecodable_prod hrows' polyDecodable_nat)))
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    (P := fun i => WellFormed i ∧ RatioCutFeasible i) (fun x => ?_) polyRaw_check
    (fun i L h => ?_) (2 * Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := RatioCutInstance) x <;> simp [ratioCutDec, h]
  · obtain ⟨hw, hL, h⟩ := (check_iff i L).1 h
    exact ⟨hw, L.toFinset, by simpa using hL, h⟩
  · simpa using check_complete i h

end MetaMathlibExt.Complexity.NPComplete.RatioCut
