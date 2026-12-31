/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectorsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.Ring

/-!
# Expected retrieval cost with a fixed number of sectors belongs to NP

For fixed `m ≥ 2`, the verifier checks that the decoded instance is well formed and that the
allocation given by the sector labels is surjective and costs at most the positive rational
bound. It checks occupancy separately so that zero-probability records count. When the record
denominators are positive, their product `D` lets us compute each sector's probability times
`D` and the cost times `D * D` using natural numbers.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open ExpectedRetrievalCost (toRat sectorProb retrievalCost latency)

private abbrev Records := List (ℕ × ℕ)

private def denom (rs : Records) := (rs.map Prod.snd).prod

private theorem denom_pos {rs : Records} (h : ∀ q ∈ rs, 0 < q.2) : 0 < denom rs := by
  apply List.prod_pos
  intro d hd
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hd
  exact h q hq

private def mass (rs : Records) (select : ℕ → Bool) : ℕ :=
  ((List.range rs.length).map fun i =>
    let q := rs.getD i (0, 0)
    if select i then q.1 * (denom rs / q.2) else 0).sum

private theorem mass_spec {rs : Records} (hd : ∀ q ∈ rs, 0 < q.2) (select : ℕ → Bool) :
    (mass rs select : ℚ) =
      (∑ i : Fin rs.length, if select i.val then toRat rs[i] else 0) * denom rs := by
  rw [mass, ← List.map_coe_finRange_eq_range, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn,
    Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp_apply, List.getD_eq_getElem _ _ i.isLt]
  split
  · have hi := List.getElem_mem (l := rs) i.isLt
    have hdiv : rs[i.val].2 ∣ denom rs := List.dvd_prod (List.mem_map_of_mem hi)
    rw [Nat.cast_mul, Nat.cast_div hdiv (by exact_mod_cast (hd _ hi).ne'), toRat,
      ← mul_div_assoc, div_mul_eq_mul_div]
    rfl
  · simp

variable {m : ℕ}

-- Missing and out-of-range labels default to sector zero.
private def label (m : ℕ) (w : List ℕ) (j : ℕ) : ℕ :=
  if w.getD j 0 < m then w.getD j 0 else 0

private def allocation (hm : 0 < m) (w : List ℕ) (n : ℕ) (i : Fin n) : Fin m :=
  ⟨label m w i.val, by unfold label; split <;> assumption⟩

private def cost (m : ℕ) (rs : Records) (w : List ℕ) : ℕ :=
  let a := fun i : Fin m => mass rs fun j => decide (label m w j = i.val)
  ∑ i, ∑ j, a i * a j * latency m i j

private theorem cost_le_iff (hm : 0 < m) {rs : Records} (hd : ∀ q ∈ rs, 0 < q.2)
    (w : List ℕ) (k : ℕ × ℕ) (hk : 0 < k.2) :
    cost m rs w * k.2 ≤ k.1 * (denom rs * denom rs) ↔
      retrievalCost (rs, m, 0) (allocation hm w rs.length) ≤ toRat k := by
  have he : (cost m rs w : ℚ) = retrievalCost (rs, m, 0) (allocation hm w rs.length) *
      ((denom rs : ℚ) * denom rs) := by
    simp only [cost, retrievalCost, Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [mass_spec hd, sectorProb, decide_eq_true_eq, Fin.ext_iff, allocation]
    ring
  have hd' : (0 : ℚ) < denom rs := by exact_mod_cast denom_pos hd
  have hk' : (0 : ℚ) < k.2 := by exact_mod_cast hk
  rw [← Nat.cast_le (α := ℚ), Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, he,
    mul_right_comm, mul_le_mul_iff_left₀ (mul_pos hd' hd'), toRat, le_div_iff₀ hk']

private def check (m : ℕ) (z : ExpectedRetrievalCostFixedSectorsInstance × List ℕ) : Bool :=
  let rs := z.1.1
  let k := z.1.2
  (rs.all fun q => decide (0 < q.2 ∧ q.1 ≤ q.2)) &&
    decide (mass rs (fun _ => true) = denom rs) && decide (0 < k.2 ∧ 0 < k.1) &&
    ((List.range m).all fun i => (List.range rs.length).any fun j => decide (label m z.2 j = i)) &&
    decide (cost m rs z.2 * k.2 ≤ k.1 * (denom rs * denom rs))

private theorem check_iff (hm : 0 < m) (rs : Records) (k : ℕ × ℕ) (w : List ℕ) :
    check m ((rs, k), w) = true ↔ WellFormed (rs, k) ∧
      Function.Surjective (allocation hm w rs.length) ∧
      retrievalCost (rs, m, 0) (allocation hm w rs.length) ≤ toRat k := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.mem_range,
    decide_eq_true_eq, WellFormed, Function.Surjective, Fin.forall_iff, Fin.exists_iff,
    exists_prop, Fin.ext_iff, allocation, and_assoc]
  refine and_congr_right fun h => ?_
  have hd : ∀ q ∈ rs, 0 < q.2 := fun q hq => (h q hq).1
  have ht : mass rs (fun _ => true) = denom rs ↔ (rs.map toRat).sum = 1 := by
    rw [← Nat.cast_inj (R := ℚ), mass_spec hd, ← List.ofFn_getElem_eq_map, List.sum_ofFn]
    simp only [ite_true]
    exact mul_eq_right₀ (by exact_mod_cast (denom_pos hd).ne')
  rw [ht]
  by_cases hk : 0 < k.2
  · rw [cost_le_iff hm hd w k hk]
  · simp [hk]

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listProd

private theorem polyCheck (m : ℕ) : PolyRaw (check m) := by
  have sum {f : ExpectedRetrievalCostFixedSectorsInstance × List ℕ → Fin m → ℕ}
      (hf : ∀ i, PolyRaw fun z => f z i) : PolyRaw fun z => ∑ i, f z i := by
    simp only [← List.sum_ofFn, List.ofFn_eq_map]
    exact PolyRaw.listSum (PolyRaw.map_const (List.finRange m) (f := fun i z => f z i)
      fun i _ => hf i)
  have hc : PolyRaw fun z : ExpectedRetrievalCostFixedSectorsInstance × List ℕ =>
      cost m z.1.1 z.2 := by
    simp only [cost, mass, label, denom]
    apply sum; intro i; apply sum; intro j
    fun_prop
  unfold check
  simp only [mass, label, denom]
  fun_prop

/-- **EXPECTED RETRIEVAL COST with a fixed number `m ≥ 2` of sectors belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem expectedRetrievalCostFixedSectors_mem_NP (m : ℕ) (_hm : 2 ≤ m) :
    expectedRetrievalCostFixedSectorsDec m ∈ Cslib.Complexity.NP := by
  classical
  have hm : 0 < m := by omega
  have hc := polyCanonical_prod polyCanonical_nat polyCanonical_nat
  have hd := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_list hc) hc)
    (polyDecodable_prod (polyDecodable_list hd) hd) (polyCanonical_list polyCanonical_nat)
    (polyDecodable_list polyDecodable_nat)
    (P := fun x => WellFormed x ∧ ExpectedRetrievalCostFixedSectorsFeasible m x)
    ?_ (polyCheck m) ?_ (Polynomial.X * Polynomial.C (2 * m.size + 1)) ?_
  · intro x
    cases hx : bitDecode (α := ExpectedRetrievalCostFixedSectorsInstance) x <;>
      simp [expectedRetrievalCostFixedSectorsDec, hx]
  · rintro ⟨rs, k⟩ w h
    obtain ⟨hw, hs, hk⟩ := (check_iff hm rs k w).mp h
    exact ⟨hw, allocation hm w rs.length, hs, hk⟩
  · rintro ⟨rs, k⟩ ⟨hw, f, hf, hk⟩
    change Fin rs.length → Fin m at f
    let labels := List.ofFn fun i => (f i).val
    refine ⟨labels, (check_iff hm rs k labels).mpr ?_, ?_⟩
    · have he : allocation hm labels rs.length = f := by
        funext i
        apply Fin.ext
        simp [allocation, label, labels, List.getD_eq_getElem?_getD, i.isLt, (f i).isLt]
      rw [he]
      exact ⟨hw, hf, hk⟩
    · have hl := list_nat_encode_length_le labels m.size (by
        intro j hj
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hj
        exact Nat.size_le_size (f i).isLt.le)
      have hn : labels.length ≤ (bitEncode (rs, k)).length := by
        simpa only [labels, List.length_ofFn] using
          decoded_fst_list_length_le (bitDecode_bitEncode (rs, k))
      simpa using hl.trans (Nat.mul_le_mul_right _ hn)

end MetaMathlibExt.Complexity.NPComplete.ExpectedRetrievalCostFixedSectors
