/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwoDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Perm.Subperm

/-!
# NP membership for bottleneck traveling salesman with distances 1 and 2

The certificate is a tour, given as a list of cities. The verifier tests on decoded values that the
instance is well formed, that the tour has as many entries as there are cities and contains every
city, and that every edge of the tour, the return edge included, has length at most the bound. Its
loops over the cities and over the positions of the tour run over the row numbers of the matrix, not
over a range bounded by the value of the unchecked binary city count.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwo

open BitstringEncoding Computability
open BottleneckTravelingSalesman (BottleneckTravelingSalesmanInstance dist)
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### Reading an entry of an encoded list

The check below works on decoded values. The following lemma serves verifiers that read raw bit
strings. -/

public theorem decode_at {α : Type} [BitstringEncoding α] {d : α}
    (hd : bitDecode [] = some d) {x : List Bool} {xs : List α}
    (hx : bitDecode x = some xs) (a : List Bool) :
    bitDecode (frameAt a x) = some (xs.getD (decodeNat a) d) := by
  by_cases ha : decodeNat a < xs.length
  · rw [List.getD_eq_getElem _ _ ha]
    exact frameAt_decode hx ha
  obtain ⟨ps, hp, hm⟩ := Option.bind_eq_some_iff.mp hx
  have hl := length_eq_of_mapM_eq_some _ hm
  simp only [frameAt, hp, List.getD_eq_default _ _ (show ps.length ≤ decodeNat a by omega),
    List.getD_eq_default _ _ (not_lt.mp ha), hd]

/-! ### The check on decoded values -/

-- The check of a tour `t` against a decoded instance. Rows and columns are numbered by the rows of
-- the matrix, whose number is tested to be the number of cities.
private def check (i : BottleneckTravelingSalesmanInstance) (t : List ℕ) : Bool :=
  let r := List.range i.2.1.length
  decide (0 < i.1) && decide (0 < i.2.2) && decide (i.2.1.length = i.1) &&
    i.2.1.all (fun row => decide (row.length = i.1)) &&
    r.all (fun a => r.all fun b => decide (dist i.2.1 a b = dist i.2.1 b a) &&
      if a = b then decide (dist i.2.1 a b = 0)
      else decide (dist i.2.1 a b = 1) || decide (dist i.2.1 a b = 2)) &&
    decide (t.length = i.1) && r.all (fun a => decide (a ∈ t)) &&
    r.all fun j => decide (dist i.2.1 (t.getD j 0) (t.getD ((j + 1) % i.1) 0) ≤ i.2.2)

-- A tour passes exactly when the instance is well formed and the tour is a permutation of the
-- cities whose edges, the return edge included, have length at most the bound.
private theorem check_iff {i : BottleneckTravelingSalesmanInstance} {t : List ℕ} :
    check i t = true ↔ WellFormed i ∧ t.Perm (List.range i.1) ∧
      ∀ j < i.1, dist i.2.1 (t.getD j 0) (t.getD ((j + 1) % i.1) 0) ≤ i.2.2 := by
  have hp : t.Perm (List.range i.1) ↔ t.length = i.1 ∧ ∀ a < i.1, a ∈ t :=
    ⟨fun h => ⟨by simpa using h.length_eq, fun a ha => h.mem_iff.mpr (List.mem_range.mpr ha)⟩,
      fun h => ((List.subperm_of_subset List.nodup_range fun a ha =>
        h.2 a (List.mem_range.mp ha)).perm_of_length_le (by simp [h.1])).symm⟩
  simp only [check, WellFormed, BottleneckTravelingSalesman.WellFormed, hp, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hm, hB⟩, hd⟩, hr⟩, hc⟩, hl⟩, ht⟩, he⟩
    rw [hd] at hc ht he
    have h12 : ∀ a < i.1, ∀ b < i.1, a ≠ b → dist i.2.1 a b = 1 ∨ dist i.2.1 a b = 2 :=
      fun a ha b hb h => by simpa [h] using (hc a ha b hb).2
    refine ⟨⟨⟨hm, hd, hr, fun a ha b hb => (hc a ha b hb).1,
      fun a ha => by simpa using (hc a ha a ha).2, fun a ha b hb h => ?_, hB⟩, h12⟩, ⟨hl, ht⟩, he⟩
    have := h12 a ha b hb h
    omega
  · rintro ⟨⟨⟨hm, hd, hr, hs, hz, -, hB⟩, h12⟩, ⟨hl, ht⟩, he⟩
    rw [hd]
    refine ⟨⟨⟨⟨⟨⟨⟨hm, hB⟩, rfl⟩, hr⟩, fun a ha b hb => ⟨hs a ha b hb, ?_⟩⟩, hl⟩, ht⟩, he⟩
    split
    · next h => simpa [← h] using hz a ha
    · next h => simpa using h12 a ha b hb h

attribute [local fun_prop] BinaryNatGcd.le2 BinaryNatGcd.mod2 in
private theorem polyRaw_check :
    PolyRaw fun z : BottleneckTravelingSalesmanInstance × List ℕ => check z.1 z.2 := by
  simp only [check, BottleneckTravelingSalesman.dist]
  fun_prop

/-! ### Membership in NP -/

/-- **BOTTLENECK TRAVELING SALESMAN belongs to NP with distances 1 and 2.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem bottleneckTravelingSalesmanDistancesOneTwo_mem_NP :
    bottleneckTravelingSalesmanDistancesOneTwoDec ∈ Cslib.Complexity.NP := by
  have cl := polyCanonical_list polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (α := BottleneckTravelingSalesmanInstance)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list cl) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list dl) polyDecodable_nat)) cl dl
    (P := fun i => WellFormed i ∧ BottleneckTravelingSalesman.BottleneckTravelingSalesmanFeasible i)
    (fun x => ?_) polyRaw_check
    (fun _ t h => (check_iff.mp h).imp_right fun h => ⟨t, h⟩)
    (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) fun i ⟨hw, t, ht, he⟩ => ?_
  · cases h : bitDecode (α := BottleneckTravelingSalesmanInstance) x <;>
      simp [bottleneckTravelingSalesmanDistancesOneTwoDec, h]
  · refine ⟨t, check_iff.mpr ⟨hw, ht, he⟩, ?_⟩
    have hn : i.1 ≤ (bitEncode i).length :=
      hw.1.2.1 ▸ decoded_middle_list_length_le (bitDecode_bitEncode i)
    simpa using bounded_nat_list_encode_length_le t _ (by simpa [ht.length_eq] using hn)
      fun a ha => (List.mem_range.mp (ht.subset ha)).trans_le hn

end MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDistancesOneTwo
