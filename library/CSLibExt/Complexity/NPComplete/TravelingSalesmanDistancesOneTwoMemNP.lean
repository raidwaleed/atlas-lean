/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm

/-!
# TRAVELING SALESMAN with distances 1 and 2 belongs to NP

The certificate gives a tour, its list of indices and a list of unary edge costs. The verifier
checks the indices against the range of the tour's length, so it never loops up to a binary
input value. It checks the distance matrix and coverage of the cities at those indices, matches
each cost to the corresponding edge (including the return edge), and compares the length of the
concatenated cost lists with the bound.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwo

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Certificate := List ℕ × List ℕ × List (List ℕ)

private theorem tour_perm {n : ℕ} {t : List ℕ} (hl : t.length = n)
    (hc : ∀ v < n, v ∈ t) : (List.range n).Perm t := by
  have hsub : List.range n ⊆ t := fun _ hv => hc _ (List.mem_range.mp hv)
  exact (List.nodup_range.subperm hsub).perm_of_length_le (by simp [hl])

/-! ### The distance matrix -/

private def distance (rows : List (List ℕ)) (a b : ℕ) := (rows.getD a []).getD b 0

private def matrixCheck (i : Tsp.TspInstance) (js : List ℕ) : Bool :=
  let rows := i.2.1
  decide (0 < i.1) && decide (rows.length = i.1) &&
    rows.all (fun row => decide (row.length = i.1)) &&
    js.all (fun a => js.all fun b => decide (distance rows a b = distance rows b a)) &&
    js.all (fun a => decide (distance rows a a = 0)) &&
    js.all (fun a => js.all fun b => decide (a = b) ||
      (decide (distance rows a b = 1) || decide (distance rows a b = 2))) &&
    decide (0 < i.2.2)

private theorem matrixCheck_iff (i : Tsp.TspInstance) :
    matrixCheck i (List.range i.1) = true ↔ WellFormed i := by
  simp only [matrixCheck, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, WellFormed, Tsp.WellFormed, and_assoc, or_iff_not_imp_left, ne_eq]
  rfl

/-! ### Checking the tour and its cost -/

private def edge (rows : List (List ℕ)) (tour : List ℕ) (j : ℕ) : ℕ :=
  distance rows (tour.getD j 0) (tour.getD ((j + 1) % tour.length) 0)

private def verify (z : Tsp.TspInstance × Certificate) : Bool :=
  let i := z.1
  let js := z.2.1
  let tour := z.2.2.1
  let ds := z.2.2.2
  decide (tour.length = i.1) && decide (js = List.range tour.length) && matrixCheck i js &&
    js.all (fun v => decide (v ∈ tour)) &&
    decide (js.map (edge i.2.1 tour) = ds.map List.length) && decide (ds.flatten.length ≤ i.2.2)

private theorem verify_iff {n B : ℕ} {rows ds : List (List ℕ)} {js tour : List ℕ} :
    verify ((n, rows, B), (js, tour, ds)) = true ↔
      tour.length = n ∧ js = List.range n ∧ WellFormed (n, rows, B) ∧ (∀ v < n, v ∈ tour) ∧
      (List.range n).map (edge rows tour) = ds.map List.length ∧ ds.flatten.length ≤ B := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  apply and_congr_right
  intro hl
  rw [hl]
  apply and_congr_right
  intro hj
  rw [hj, matrixCheck_iff]
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2

private theorem polyVerify : PolyRaw verify := by
  unfold verify matrixCheck edge distance
  fun_prop

/-! ### Size of a certificate -/

private def marksFor (d : ℕ) := List.replicate d (0 : ℕ)

private theorem short_certificate {n B : ℕ} {rows : List (List ℕ)} (hw : WellFormed (n, rows, B))
    {tour : List ℕ} (hl : tour.length = n) (hc : ∀ v < n, v ∈ tour) :
    (bitEncode (List.range n, tour, ((List.range n).map (edge rows tour)).map marksFor)).length
      ≤ 10 * ((bitEncode (n, rows, B)).length + 1) ^ 2 := by
  have hn : n ≤ (bitEncode (n, rows, B)).length :=
    hw.1.2.1.symm.le.trans (decoded_middle_list_length_le (bitDecode_bitEncode _))
  have hv : ∀ a ∈ tour, a < n := fun _ ha => List.mem_range.mp ((tour_perm hl hc).mem_iff.mpr ha)
  have hcity (j : ℕ) (hj : j < tour.length) : tour.getD j 0 < n := by
    rw [List.getD_eq_getElem _ _ hj]
    exact hv _ (List.getElem_mem hj)
  let ds := ((List.range n).map (edge rows tour)).map marksFor
  have hd : (bitEncode ds).length ≤ ds.length * (2 * 2 + 1) := by
    apply PolyRaw.length_encode_list_le
    intro d hd
    obtain ⟨cost, hcost, rfl⟩ := List.mem_map.mp hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hcost
    have ha := hcity j (by rw [hl]; exact List.mem_range.mp hj)
    have hb := hcity ((j + 1) % tour.length) (Nat.mod_lt _ (by rw [hl]; exact hw.1.1))
    unfold edge distance
    by_cases he : tour.getD j 0 = tour.getD ((j + 1) % tour.length) 0
    · rw [he, hw.1.2.2.2.2 _ hb]
      decide
    · rcases hw.2.1 _ ha _ hb he with h | h <;> rw [h] <;> decide
  have hj := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun _ h => List.mem_range.mp h)
  have ht := bounded_nat_list_encode_length_le tour n hl.le hv
  simp only [ds, List.length_map, List.length_range] at hd
  refine le_trans ?_ (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 2))
  simp only [PolyRaw.length_encode_prod]
  ring_nf at hj ht ⊢
  omega

/-- **TRAVELING SALESMAN belongs to NP with distances 1 and 2.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem travelingSalesmanDistancesOneTwo_mem_NP :
    travelingSalesmanDistancesOneTwoDec ∈ Cslib.Complexity.NP := by
  have cl := polyCanonical_list polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  have cr := polyCanonical_list cl
  have dr := polyDecodable_list dl
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ Tsp.TspFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod cr polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod dr polyDecodable_nat))
    (polyCanonical_prod cl (polyCanonical_prod cl cr))
    (polyDecodable_prod dl (polyDecodable_prod dl dr)) ?_ polyVerify ?_
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) ?_
  · intro x
    cases hx : bitDecode (α := Tsp.TspInstance) x <;> simp [travelingSalesmanDistancesOneTwoDec, hx]
  · rintro ⟨n, rows, B⟩ ⟨js, tour, ds⟩ h
    obtain ⟨hl, -, hw, hc, hedges, hbound⟩ := verify_iff.mp h
    refine ⟨hw, tour, (tour_perm hl hc).nodup_iff.mp List.nodup_range, hl, hc, ?_⟩
    change ((List.range tour.length).map (edge rows tour)).sum ≤ B
    rw [hl, hedges, ← List.length_flatten]
    exact hbound
  · rintro ⟨n, rows, B⟩ ⟨hw, tour, -, hl, hc, hcost⟩
    let ds := ((List.range n).map (edge rows tour)).map marksFor
    refine ⟨(List.range n, tour, ds), verify_iff.mpr ⟨hl, rfl, hw, hc, ?_, ?_⟩,
      by simpa [ds] using short_certificate hw hl hc⟩
    · simp [ds, List.map_map, Function.comp_def, marksFor]
    · change ((List.range tour.length).map (edge rows tour)).sum ≤ B at hcost
      rw [hl] at hcost
      simpa [ds, List.length_flatten, List.map_map, Function.comp_def, marksFor] using hcost

end MetaMathlibExt.Complexity.NPComplete.TravelingSalesmanDistancesOneTwo
