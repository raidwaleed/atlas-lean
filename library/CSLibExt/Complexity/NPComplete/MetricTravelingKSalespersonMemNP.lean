/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MetricTravelingKSalespersonDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# METRIC TRAVELING K-SALESPERSON belongs to NP

For an instance `(m, d, s, k, K)` the certificate is the family of subtours itself, each subtour
listing its distinct cities from the depot `s` on, without the return to `s`. The verifier checks
that the instance is well formed, that there are at most `k` subtours, that each one starts at `s`,
lists distinct cities below `m` and has a closed route of length at most `K`, and that every city
lies on some subtour. The loops over cities run over the row indices of the distance matrix `d`, not
over the numbers below the binary number `m`, so even a malformed instance cannot force an
exponentially long loop.

Even for binary `k` a yes-instance has an accepted certificate with at most as many subtours as
cities: keep one covering subtour for each city and discard duplicates.

* `check_iff`: the check passes exactly when the instance is well formed and the certificate is a
  family of subtours as in `MetricTravelingKSalespersonFeasible`.
* `check_complete`: a well-formed feasible instance whose canonical encoding has length `X` has an
  accepted certificate of encoded length at most `X * (2 * (X * (2 * X + 1)) + 1)`.
* `metricTravelingKSalesperson_mem_NP` applies
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` to this check.

Credits for the original bit-string verifier, now replaced by `mem_NP_of_polyRaw` and the
`PolyRaw` list operations: its raw-input interface followed `KFacilityLocationMemNP`, its
adjacent-budget test adapted the shifted-list idea of `MaximumWeightConnectedSubgraphMemNP` to
closed routes with fixed endpoints, and its bound on the size of framed lists was the one used in
`MinimumEquivalentDigraphMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MetricTravelingKSalesperson

open MetaMathlibExt BitstringEncoding
open TravelingRepairman (routeLength)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-- The check of a family `ts` of subtours against an instance `(m, d, s, k, K)`: the instance is
well formed, there are at most `k` subtours, each starts at `s`, lists distinct cities below `m` and
has a closed route of length at most `K`, and each row index of `d` lies on a subtour. -/
private def check (i : MetricTravelingKSalespersonInstance) (ts : List (List ℕ)) : Bool :=
  let cities := List.range i.2.1.length
  let d := TravelingRepairman.dist (toMetric i)
  decide (i.2.1.length = i.1) && i.2.1.all (fun r => decide (r.length = i.1)) &&
    decide (i.2.2.1 < i.1) && decide (0 < i.2.2.2.1) && decide (0 < i.2.2.2.2) &&
    cities.all (fun a => decide (d a a = 0) && cities.all fun b =>
      decide (d a b = d b a) && (decide (a = b) || decide (0 < d a b)) &&
        cities.all fun c => decide (d a c ≤ d a b + d b c)) &&
    decide (ts.length ≤ i.2.2.2.1) &&
    ts.all (fun t => decide (t.take 1 = [i.2.2.1]) && decide (t.dedup = t) &&
      t.all (fun c => decide (c < i.1)) &&
      decide (routeLength (toMetric i) (t ++ [i.2.2.1]) ≤ i.2.2.2.2)) &&
    cities.all fun c => ts.any fun t => decide (c ∈ t)

/-- The check passes exactly when the instance is well formed, the certificate consists of at most
`k` subtours, each a list of distinct cities that starts at the depot and has a closed route of
length at most the bound, and every city lies on one of them. -/
private theorem check_iff {i : MetricTravelingKSalespersonInstance} {ts : List (List ℕ)} :
    check i ts = true ↔ WellFormed i ∧ ts.length ≤ i.2.2.2.1 ∧
      (∀ t ∈ ts, t.head? = some i.2.2.1 ∧ t.Nodup ∧ (∀ c ∈ t, c < i.1) ∧
        routeLength (toMetric i) (t ++ [i.2.2.1]) ≤ i.2.2.2.2) ∧
      ∀ c < i.1, ∃ t ∈ ts, c ∈ t := by
  have hh (t : List ℕ) (s : ℕ) : t.take 1 = [s] ↔ t.head? = some s := by cases t <;> simp
  by_cases h : i.2.1.length = i.1
  · simp only [check, WellFormed, TravelingRepairman.WellFormed, h, hh, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, List.mem_range,
      List.dedup_eq_self, forall_and, ← or_iff_not_imp_left]
    simp only [toMetric, h]
    tauto
  · simp [check, WellFormed, TravelingRepairman.WellFormed, toMetric, h]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.zip PolyRaw.tail in
/-- The check is a raw polynomial-time map on pairs of an instance and a family of subtours. -/
private theorem polyCheck : PolyRaw
    fun z : MetricTravelingKSalespersonInstance × List (List ℕ) => check z.1 z.2 := by
  simp only [check, routeLength, TravelingRepairman.dist, toMetric]
  fun_prop

/-- For a well-formed feasible instance whose canonical encoding has length `X`, some family of
subtours passes the check and has encoded length at most `X * (2 * (X * (2 * X + 1)) + 1)`. -/
private theorem check_complete {i : MetricTravelingKSalespersonInstance} (hw : WellFormed i)
    (hf : MetricTravelingKSalespersonFeasible i) :
    ∃ ts, check i ts = true ∧ (bitEncode ts).length ≤ (bitEncode i).length *
      (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1) := by
  obtain ⟨ls, hlen, hl, hc⟩ := hf
  -- Keep one covering subtour for each city, even if `k` is larger, and discard duplicates.
  choose f hf hcov using fun c : Fin i.1 => hc c c.isLt
  have hsub : (List.ofFn f).dedup ⊆ ls := fun t ht => by
    obtain ⟨c, rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_dedup.1 ht)
    exact hf c
  refine ⟨(List.ofFn f).dedup, check_iff.2 ⟨hw,
    ((List.subperm_of_subset (List.nodup_dedup _) hsub).length_le).trans hlen,
    fun t ht => hl t (hsub ht), fun c hc => ⟨f ⟨c, hc⟩, by simp, hcov ⟨c, hc⟩⟩⟩, ?_⟩
  have hn : i.1 ≤ (bitEncode i).length := hw.1.1 ▸ (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  refine (PolyRaw.length_encode_list_le _ _ fun t ht => ?_).trans (Nat.mul_le_mul_right _
    (((List.dedup_sublist _).length_le.trans (List.length_ofFn (f := f)).le).trans hn))
  obtain ⟨-, hnd, hlt, -⟩ := hl t (hsub ht)
  have hr := List.subperm_of_subset hnd fun c hc => List.mem_range.2 (hlt c hc)
  refine (PolyRaw.length_encode_list_le t (bitEncode i).length fun c hc => ?_).trans
    (Nat.mul_le_mul_right _ ((hr.length_le.trans List.length_range.le).trans hn))
  rw [BinaryNatEncoding.length_bitEncode]
  exact (Nat.size_le.2 Nat.lt_two_pow_self).trans ((hlt c hc).le.trans hn)

/-- **METRIC TRAVELING K-SALESPERSON belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem metricTravelingKSalesperson_mem_NP :
    metricTravelingKSalespersonDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (α := MetricTravelingKSalespersonInstance)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list hc)
      (polyCanonical_prod polyCanonical_nat (polyCanonical_prod polyCanonical_nat
        polyCanonical_nat))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hd)
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
        polyDecodable_nat))))
    (polyCanonical_list hc) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ MetricTravelingKSalespersonFeasible i) (fun x => ?_) polyCheck
    (fun i ts h => ⟨(check_iff.1 h).1, ts, (check_iff.1 h).2⟩)
    (Polynomial.X * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1))
    fun i ⟨hw, hf⟩ => by simpa using check_complete hw hf
  cases hx : bitDecode (α := MetricTravelingKSalespersonInstance) x <;>
    simp [metricTravelingKSalespersonDec, hx]

end MetaMathlibExt.Complexity.NPComplete.MetricTravelingKSalesperson
