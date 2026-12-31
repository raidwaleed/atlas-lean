/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BottleneckTravelingSalesmanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# BOTTLENECK TRAVELING SALESMAN belongs to NP

A certificate is a tour `T`, the list of the cities in the order of the visit. On an instance
`i = (m, d, B)`, the test `check i T` asks that:

* `m ≥ 1`, `B ≥ 1`, and the distances form a list of `m` rows of `m` entries each;
* any two cities `a` and `b` satisfy `d(a, b) = d(b, a)`, and either `a = b` and `d(a, b) = 0`, or
  `a ≠ b` and `d(a, b) > 0`;
* `T` lists `m` distinct cities below `m`;
* `d(T[j], T[(j + 1) mod m]) ≤ B` for each position `j < m`.

The loops over cities and positions run over the row indices of the distance matrix, not over the
numbers below `m`: the matrix has at most as many rows as its encoding has bits, while `m` is
written in binary.

* `check_iff`: `check i T` is true exactly when `i` is well formed and `T` is a permutation of
  `0, …, m - 1` whose edges, the return edge included, have length at most `B`.
* `polyCheck`: the test is polynomial-time on encoded instances and tours.
* `length_bitEncode_tour_le`: if the distance matrix of `i` has `m` rows, then a permutation of
  `0, …, m - 1` has an encoding of at most `2 (|i| + 1)²` bits, with `|i|` the length of the
  canonical encoding of `i`.
* `bottleneckTravelingSalesman_mem_NP`: BOTTLENECK TRAVELING SALESMAN belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesman

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-- The test of a tour `T` against an instance `(m, d, B)`: the instance is well formed, `T` lists
`m` distinct cities below `m`, and each edge of `T`, the return edge included, has length at most
`B`. Cities and positions range over the row indices of `d`. -/
private def check (i : BottleneckTravelingSalesmanInstance) (T : List ℕ) : Bool :=
  decide (0 < i.1) && decide (i.2.1.length = i.1) &&
    i.2.1.all (fun row => decide (row.length = i.1)) && decide (0 < i.2.2) &&
    (List.range i.2.1.length).all (fun a => (List.range i.2.1.length).all fun b =>
      decide (dist i.2.1 a b = dist i.2.1 b a) &&
        if a = b then decide (dist i.2.1 a b = 0) else decide (0 < dist i.2.1 a b)) &&
    decide (T.length = i.1) && T.all (fun a => decide (a < i.1)) && decide (T.dedup = T) &&
    (List.range i.2.1.length).all fun j =>
      decide (dist i.2.1 (T.getD j 0) (T.getD ((j + 1) % i.1) 0) ≤ i.2.2)

/-- The test passes exactly when the instance is well formed and `T` is a tour of its cities whose
edges, the return edge included, have length at most the bound. -/
private theorem check_iff {i : BottleneckTravelingSalesmanInstance} {T : List ℕ} :
    check i T = true ↔ WellFormed i ∧ T.Perm (List.range i.1) ∧
      ∀ j < i.1, dist i.2.1 (T.getD j 0) (T.getD ((j + 1) % i.1) 0) ≤ i.2.2 := by
  obtain ⟨m, d, B⟩ := i
  -- `m` distinct cities below `m` are a permutation of `0, …, m - 1`.
  have hp : T.Perm (List.range m) ↔ T.length = m ∧ (∀ a ∈ T, a < m) ∧ T.Nodup :=
    ⟨fun h => ⟨by simpa using h.length_eq, fun a ha => List.mem_range.1 (h.subset ha),
      h.nodup_iff.2 List.nodup_range⟩, fun ⟨hl, hlt, hnd⟩ =>
      (List.subperm_of_subset hnd fun a ha => List.mem_range.2 (hlt a ha)).perm_of_length_le
        (by simp [hl])⟩
  simp only [check, WellFormed, hp, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.dedup_eq_self]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hm, rfl⟩, hr⟩, hB⟩, hd⟩, hl⟩, hlt⟩, hnd⟩, hT⟩
    refine ⟨⟨hm, rfl, hr, fun a ha b hb => (hd a ha b hb).1, fun a ha => ?_,
      fun a ha b hb hab => ?_, hB⟩, ⟨hl, hlt, hnd⟩, hT⟩
    · simpa using (hd a ha a ha).2
    · simpa [hab] using (hd a ha b hb).2
  · rintro ⟨⟨hm, rfl, hr, hs, h0, hpos, hB⟩, ⟨hl, hlt, hnd⟩, hT⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hm, rfl⟩, hr⟩, hB⟩, fun a ha b hb => ⟨hs a ha b hb, ?_⟩⟩, hl⟩, hlt⟩, hnd⟩, hT⟩
    split_ifs with hab
    · simpa [← hab] using h0 a ha
    · simpa using hpos a ha b hb hab

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2 in
/-- The test is polynomial-time on encoded instances and tours. -/
private theorem polyCheck :
    PolyRaw fun z : BottleneckTravelingSalesmanInstance × List ℕ => check z.1 z.2 := by
  simp only [check, dist]
  fun_prop

/-- A permutation `T` of the cities of an instance `i` whose distance matrix has one row per city
has at most `2 (|i| + 1)²` bits, with `|i|` the length of the canonical encoding of `i`. -/
private theorem length_bitEncode_tour_le {i : BottleneckTravelingSalesmanInstance}
    (hd : i.2.1.length = i.1) {T : List ℕ} (hp : T.Perm (List.range i.1)) :
    (bitEncode T).length ≤ 2 * ((bitEncode i).length + 1) ^ 2 := by
  have hm : i.1 ≤ (bitEncode i).length := hd ▸ (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  have h := bounded_nat_list_encode_length_le T i.1 (by simp [hp.length_eq])
    fun a ha => List.mem_range.1 (hp.subset ha)
  nlinarith

/-- **BOTTLENECK TRAVELING SALESMAN belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem bottleneckTravelingSalesman_mem_NP :
    bottleneckTravelingSalesmanDec ∈ Cslib.Complexity.NP := by
  have cl := polyCanonical_list polyCanonical_nat
  have dl := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (α := BottleneckTravelingSalesmanInstance)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list cl) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list dl) polyDecodable_nat)) cl dl
    (P := fun i => WellFormed i ∧ BottleneckTravelingSalesmanFeasible i) (fun x => ?_) polyCheck
    (fun i T h => ⟨(check_iff.1 h).1, T, (check_iff.1 h).2⟩) (2 * (Polynomial.X + 1) ^ 2)
    fun i ⟨hw, T, hT⟩ => ⟨T, check_iff.2 ⟨hw, hT⟩, ?_⟩
  · cases h : bitDecode (α := BottleneckTravelingSalesmanInstance) x <;>
      simp [bottleneckTravelingSalesmanDec, h]
  · simpa using length_bitEncode_tour_le hw.2.1 hT.1

end MetaMathlibExt.Complexity.NPComplete.BottleneckTravelingSalesman
