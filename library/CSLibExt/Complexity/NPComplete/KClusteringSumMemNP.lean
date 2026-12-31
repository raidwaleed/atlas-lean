/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KClusteringSumDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# K-CLUSTERING SUM belongs to NP

The shared verifier theorem handles decoding the instance and the list of labels. For a matrix
with `n` rows and a request for `k` blocks, the verifier checks well-formedness, `k ≤ n` and
exactly one label below `k` per point. Since `k ≤ n`, scanning the `n` row indices suffices to
check that every label below `k` occurs. The verifier accepts if all these checks pass and the
sum of distances over ordered pairs with equal labels is at most the budget.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KClusteringSum

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Clustering (ClusteringInstance distance)

private def metric (n : ℕ) (d : ℕ → ℕ → ℕ) : Bool :=
  (List.range n).all fun x => (List.range n).all fun y =>
    decide (d x y = d y x) && (decide (d x y = 0) == decide (x = y)) &&
      (List.range n).all fun z => !decide (d x y + d y z < d x z)

private def partition (n k : ℕ) (a : ℕ → ℕ) : Bool :=
  !decide (n < k) && ((List.range n).all fun x => decide (a x < k)) &&
    (List.range n).all fun j => !decide (j < k) ||
      (List.range n).any fun x => decide (a x = j)

private def cost (n : ℕ) (d : ℕ → ℕ → ℕ) (a : ℕ → ℕ) : ℕ :=
  ((List.range n).map fun x =>
    ((List.range n).map fun y => if a y = a x then d x y else 0).sum).sum

private def verify (q : ClusteringInstance × List ℕ) : Bool :=
  let i := q.1
  let n := i.1.length
  let a := fun x => q.2.getD x 0
  (i.1.all fun row => decide (row.length = n)) && decide (0 < i.2.1) && decide (0 < i.2.2) &&
    metric n (distance i) && decide (q.2.length = n) && partition n i.2.1 a &&
    !decide (i.2.2 < cost n (distance i) a)

attribute [local fun_prop] PolyRaw.listSum

private theorem polyVerify : PolyRaw verify := by
  unfold verify
  simp only [metric, partition, cost, distance, Bool.beq_eq_decide_eq]
  fun_prop

private theorem metric_iff (i : ClusteringInstance) :
    ((∀ row ∈ i.1, row.length = i.1.length) ∧ 0 < i.2.1 ∧ 0 < i.2.2 ∧
      metric i.1.length (distance i) = true) ↔ WellFormed i := by
  simp only [metric, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, decide_eq_decide, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  constructor
  · rintro ⟨hs, hk, hb, h⟩
    exact ⟨⟨hs, fun x hx y hy => (h x hx y hy).1.1,
      fun x hx => (h x hx x hx).1.2.mpr rfl, hk, hb⟩,
      fun x hx y hy => (h x hx y hy).1.2, fun x hx y hy => (h x hx y hy).2⟩
  · rintro ⟨⟨hs, hsym, -, hk, hb⟩, hz, ht⟩
    exact ⟨hs, hk, hb, fun x hx y hy => ⟨⟨hsym x hx y hy, hz x hx y hy⟩, ht x hx y hy⟩⟩

private theorem partition_iff (n k : ℕ) (a : ℕ → ℕ) :
    partition n k a = true ↔ k ≤ n ∧ (∀ x < n, a x < k) ∧ ∀ j < k, ∃ x < n, a x = j := by
  simp only [partition, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt,
    List.all_eq_true, List.mem_range, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
    and_assoc, and_congr_right_iff]
  intro hkn _
  exact ⟨fun h j hj => (h j (hj.trans_le hkn)).resolve_left (not_le.mpr hj),
    fun h j _ => (le_or_gt k j).imp_right (h j)⟩

private theorem verify_iff (i : ClusteringInstance) (l : List ℕ) :
    verify (i, l) = true ↔ WellFormed i ∧ l.length = i.1.length ∧ i.2.1 ≤ i.1.length ∧
      (∀ u < i.1.length, l.getD u 0 < i.2.1) ∧ (∀ j < i.2.1, ∃ u < i.1.length, l.getD u 0 = j) ∧
      cost i.1.length (distance i) (fun u => l.getD u 0) ≤ i.2.2 := by
  simp only [verify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, partition_iff, ← metric_iff, and_assoc]

-- Group the outer sum by the block of its first index. The inner sum then selects
-- exactly the points in that same block, including the first point itself.
private theorem cost_eq {n k : ℕ} (d : ℕ → ℕ → ℕ) (a : ℕ → ℕ) (c : Fin n → Fin k)
    (h : ∀ x : Fin n, a x = (c x).val) :
    cost n d a = ∑ j : Fin k, ∑ x ∈ Finset.univ.filter (fun x => c x = j),
      ∑ y ∈ Finset.univ.filter (fun y => c y = j), d x y := by
  simp only [cost, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [Finset.sum_range, ← Finset.sum_fiberwise _ c]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_range, Finset.sum_filter]
  simp only [h, Fin.val_inj, (Finset.mem_filter.mp hx).2]

/-- **K-CLUSTERING SUM belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem kClusteringSum_mem_NP :
    kClusteringSumDec ∈ Cslib.Complexity.NP := by
  classical
  have hl := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ ClusteringSumOfDistances.ClusteringSumOfDistancesFeasible i)
    (polyCanonical_prod (polyCanonical_list hl)
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
    (polyDecodable_prod (polyDecodable_list hd)
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
    hl hd ?_ polyVerify ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + 1)) ?_
  · intro x
    cases hx : bitDecode (α := ClusteringInstance) x <;> simp [kClusteringSumDec, hx]
  · intro i l hv
    obtain ⟨hi, -, -, ha, hs, hb⟩ := (verify_iff i l).mp hv
    let c : Fin i.1.length → Fin i.2.1 := fun u => ⟨l.getD u 0, ha _ u.isLt⟩
    refine ⟨hi, c, fun j => ?_, ?_⟩
    · obtain ⟨u, hu, he⟩ := hs _ j.isLt
      exact ⟨⟨u, hu⟩, Fin.ext he⟩
    · rwa [cost_eq _ _ c (fun _ => rfl)] at hb
  · rintro i ⟨hi, c, hsurj, hc⟩
    have hk : i.2.1 ≤ i.1.length := by simpa using Fintype.card_le_of_surjective c hsurj
    let l := List.ofFn fun u => (c u).val
    have hu (u : Fin i.1.length) : l.getD u.val 0 = (c u).val := by
      simp [l, List.getD_eq_getElem?_getD]
    refine ⟨l, (verify_iff i l).mpr
      ⟨hi, List.length_ofFn, hk, fun u h => ?_, fun j hj => ?_, ?_⟩, ?_⟩
    · rw [hu ⟨u, h⟩]
      exact (c _).isLt
    · obtain ⟨u, he⟩ := hsurj ⟨j, hj⟩
      exact ⟨u, u.isLt, (hu u).trans (congrArg Fin.val he)⟩
    · rwa [cost_eq _ _ c hu]
    · have hn := decoded_fst_list_length_le (as := i.1) (b := i.2) (bitDecode_bitEncode i)
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      apply bounded_nat_list_encode_length_le l _ (by simpa [l] using hn)
      intro a ha
      obtain ⟨u, rfl⟩ := List.mem_ofFn.mp ha
      exact (c u).isLt.trans_le (hk.trans hn)

end MetaMathlibExt.Complexity.NPComplete.KClusteringSum
