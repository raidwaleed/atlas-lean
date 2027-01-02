/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# GEOMETRIC TRAVELING SALESMAN in the L∞ metric belongs to NP

The certificate is the tour itself, a list of point indices. For an instance `(P, B)`, the
verifier checks that `P` is nonempty, that any two entries of `P` at different positions have
positive distance, that `B` is positive, that the tour has as many entries as `P` and contains
every index of a point, and that its length including the return edge is at most `B`. Having all
the indices and no more entries than `P`, an accepted tour repeats no index.

The verifier works on the decoded instance and tour. It computes the distance of two coordinates
`a₁ - a₂` and `b₁ - b₂` from the natural numbers `a₁ + b₂` and `b₁ + a₂`, and enumerates neither
coordinates nor the bound `B`. Membership in NP follows from
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinity

open MetaMathlibExt BitstringEncoding
open GeometricTravelingSalesman
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Site := (ℕ × ℕ) × (ℕ × ℕ)

private def gap (a b : ℕ × ℕ) : ℕ :=
  (a.1 + b.2 - (b.1 + a.2)) + (b.1 + a.2 - (a.1 + b.2))

-- The `L∞` distance, computed with natural numbers.
private def natDist (p q : Site) : ℕ := gap p.1 q.1 + (gap p.2 q.2 - gap p.1 q.1)

private theorem natDist_eq (p q : Site) : natDist p q = chebyshevDist (point p) (point q) := by
  simp only [natDist, gap, chebyshevDist, point, toInt]
  omega

private def check (i : GeometricTravelingSalesmanInstance) (tour : List ℕ) : Bool :=
  decide (0 < i.1.length) && decide (i.1.Pairwise fun p q => decide (0 < natDist p q) = true) &&
    decide (0 < i.2) && decide (tour.length = i.1.length) &&
    (List.range i.1.length).all (fun v => decide (v ∈ tour)) &&
    decide (Tsp.TourLength (i.1.map fun p => i.1.map fun q => natDist p q) tour ≤ i.2)

private theorem check_iff (i : GeometricTravelingSalesmanInstance) (tour : List ℕ) :
    check i tour = true ↔ WellFormed i ∧ tour.length = i.1.length ∧ (∀ v < i.1.length, v ∈ tour) ∧
      Tsp.TourLength (toTspInstance i).2.1 tour ≤ i.2 := by
  simp [check, WellFormed, List.Nodup, List.pairwise_map, natDist_eq, chebyshevDist, sub_eq_zero,
    Prod.ext_iff, or_iff_not_imp_left, toTspInstance, Function.comp_def, and_assoc]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listPairwise BinaryNatGcd.mod2

private theorem polyCheck :
    PolyRaw fun z : GeometricTravelingSalesmanInstance × List ℕ => check z.1 z.2 := by
  unfold check Tsp.TourLength natDist gap
  fun_prop

/-- **GEOMETRIC TRAVELING SALESMAN belongs to NP in the `L∞` metric.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem geometricTravelingSalesmanLInfinity_mem_NP :
    geometricTravelingSalesmanLInfinityDec ∈ Cslib.Complexity.NP := by
  have perm {n : ℕ} {tour : List ℕ} (hlen : tour.length = n) (hall : ∀ v < n, v ∈ tour) :
      (List.range n).Perm tour := by
    have hsub : List.range n ⊆ tour := fun v hv => hall v (List.mem_range.mp hv)
    exact (List.subperm_of_subset List.nodup_range hsub).perm_of_length_le (by simp [hlen])
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ GeometricTravelingSalesmanLInfinityFeasible i)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hc hc)) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hd hd)) polyDecodable_nat)
    (polyCanonical_list polyCanonical_nat) (polyDecodable_list polyDecodable_nat)
    ?_ polyCheck ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := GeometricTravelingSalesmanInstance) x <;>
      simp [geometricTravelingSalesmanLInfinityDec, hx]
  · intro i tour h
    obtain ⟨hw, hlen, hall, hB⟩ := (check_iff i tour).mp h
    exact ⟨hw, tour, (perm hlen hall).nodup_iff.mp List.nodup_range, hlen, hall, hB⟩
  · rintro i ⟨hw, tour, -, hlen, hall, hB⟩
    refine ⟨tour, (check_iff i tour).mpr ⟨hw, hlen, hall, hB⟩, ?_⟩
    have hn : i.1.length ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one]
    refine (PolyRaw.length_encode_list_le tour (bitEncode i).length ?_).trans
      (Nat.mul_le_mul_right _ (hlen.le.trans hn))
    intro v hv
    have hv' := List.mem_range.mp ((perm hlen hall).mem_iff.mpr hv)
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (hv'.le.trans hn)

end MetaMathlibExt.Complexity.NPComplete.GeometricTravelingSalesmanLInfinity
