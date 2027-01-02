/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.Numerical3DMDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NUMERICAL 3-DIMENSIONAL MATCHING belongs to NP

For an instance `(A, B, C, t)` with `n` entries in `A`, a certificate `(R, P, Q)` proposes rows
`(p_j, q_j)` in `R` and two lists `P` and `Q` of indices. The check `check i c` asks that `B` and
`C` have `n` entries, that `R` has `n` rows with `A_j + B_{p_j} + C_{q_j} = t` for each `j < n`
(an entry past the end of `B` or `C` reads as `0`), that `P` and `Q` are the two columns of `R`,
and that each column has pairwise distinct entries below `n`.

* `check_sound`: a passing certificate gives a well-formed feasible instance.
* `check_complete`: for a well-formed instance and permutations of `0, …, n - 1` satisfying all
  the row sums, `certificateOf` constructs a passing certificate. For any bit string `x` decoding
  to this instance, the constructed certificate has encoded length at most `18 |x|² + 9 |x| + 2`
  (`length_certificateOf_le`).
* `polyCheck` proves that the check on decoded instances and certificates is raw polynomial-time.
  `mem_NP_of_polyRaw` handles decoding and yields `numerical3DM_mem_NP`.

The original bit-string proof used the following declarations:

Reused: `Cslib.Complexity.PolynomialEncoding.FrameLoop.frameAt`,
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyFrameAt`,
`Cslib.Complexity.PolynomialEncoding.FrameLoop.polyEncodeAdd`,
`MetaMathlibExt.Complexity.NPComplete.BanksWinner.nodupRaw`,
`MetaMathlibExt.Complexity.NPComplete.BanksWinner.nodupRaw_nat`,
`MetaMathlibExt.Complexity.NPComplete.BanksWinner.polyNodupRaw`,
`MetaMathlibExt.Complexity.NPComplete.GraphColoring.Verification.witness_length_le`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.Numerical3DM

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

-- A certificate `(R, P, Q)`: the rows `(p_j, q_j)` and the values of `p` and of `q`.
local notation "Cert" => List (ℕ × ℕ) × List ℕ × List ℕ

/-! ### The check on decoded instances -/

/-- The entries of `vs` are below `n` and pairwise distinct. -/
private def distinctBelow (n : ℕ) (vs : List ℕ) : Bool :=
  vs.all (fun v => decide (v < n)) && decide vs.Nodup

/-- The check of a certificate `(R, P, Q)` against an instance `(A, B, C, t)`. -/
private def check (i : Numerical3DMInstance) (c : Cert) : Bool :=
  decide (i.2.1.length = i.1.length) && decide (i.2.2.1.length = i.1.length) &&
    (decide (i.1.length = c.1.length) && (i.1.zip c.1).all fun z =>
      decide (z.1 + i.2.1.getD z.2.1 0 + i.2.2.1.getD z.2.2 0 = i.2.2.2)) &&
    (decide (c.1.length = c.2.1.length) && (c.1.zip c.2.1).all fun z => decide (z.1.1 = z.2)) &&
    (decide (c.1.length = c.2.2.length) && (c.1.zip c.2.2).all fun z => decide (z.1.2 = z.2)) &&
    distinctBelow i.1.length c.2.1 && distinctBelow i.1.length c.2.2

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : Numerical3DMInstance} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ Numerical3DMFeasible i := by
  obtain ⟨A, B, C, t⟩ := i
  obtain ⟨R, P, Q⟩ := c
  simp only [check, distinctBelow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hB, hC⟩, hR, hsum⟩, hRP, hP⟩, hRQ, hQ⟩, hPb, hPn⟩, hQb, hQn⟩ := h
  have hPl : P.length = A.length := by omega
  have hQl : Q.length = A.length := by omega
  -- `n` distinct numbers below `n` are a permutation of `0, …, n - 1` (`List.subperm_of_subset`,
  -- `List.Subperm.perm_of_length_le`).
  refine ⟨⟨hB, hC⟩, P,
    (List.subperm_of_subset hPn fun v hv => List.mem_range.2 (hPb v hv)).perm_of_length_le
      (by simp [hPl]), Q,
    (List.subperm_of_subset hQn fun v hv => List.mem_range.2 (hQb v hv)).perm_of_length_le
      (by simp [hQl]), fun j hj => ?_⟩
  have hj' : j < A.length := hj
  have hs := hsum _ (List.getElem_mem (l := A.zip R) (n := j) (by rw [List.length_zip]; omega))
  have hp := hP _ (List.getElem_mem (l := R.zip P) (n := j) (by rw [List.length_zip]; omega))
  have hq := hQ _ (List.getElem_mem (l := R.zip Q) (n := j) (by rw [List.length_zip]; omega))
  simp only [List.getElem_zip] at hs hp hq
  change A.getD j 0 + B.getD (P.getD j 0) 0 + C.getD (Q.getD j 0) 0 = t
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ (by omega : j < P.length),
    List.getD_eq_getElem _ _ (by omega : j < Q.length), ← hp, ← hq]
  exact hs

/-- The certificate of permutations `p` and `q` of `0, …, n - 1`. -/
private def certificateOf (n : ℕ) (p q : List ℕ) : Cert :=
  ((List.range n).map fun j => (p.getD j 0, q.getD j 0), p, q)

/-- **Completeness.** For a well-formed instance, the certificate of a feasible instance passes. -/
private theorem check_complete {i : Numerical3DMInstance} (hW : WellFormed i) {p q : List ℕ}
    (hp : p.Perm (List.range i.1.length)) (hq : q.Perm (List.range i.1.length))
    (hs : ∀ j < i.1.length,
      i.1.getD j 0 + i.2.1.getD (p.getD j 0) 0 + i.2.2.1.getD (q.getD j 0) 0 = i.2.2.2) :
    check i (certificateOf i.1.length p q) = true := by
  obtain ⟨hB, hC⟩ := hW
  have hpl : p.length = i.1.length := by simpa using hp.length_eq
  have hql : q.length = i.1.length := by simpa using hq.length_eq
  have hdist {vs : List ℕ} (hv : vs.Perm (List.range i.1.length)) :
      distinctBelow i.1.length vs = true := by
    simp only [distinctBelow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun v h => List.mem_range.1 (hv.subset h), hv.nodup_iff.2 List.nodup_range⟩
  simp only [check, certificateOf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.length_map, List.length_range, hB, hC, hpl, hql, hdist hp, hdist hq, and_true,
    true_and]
  refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, fun z hz => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, List.length_map, List.length_range, min_self] at hk
    have hk' := hs k hk
    rw [List.getD_eq_getElem _ _ hk] at hk'
    simpa only [List.getElem_zip, List.getElem_map, List.getElem_range] using hk'
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, List.length_map, List.length_range, hpl, min_self] at hk
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ (by omega)
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hz
    simp only [List.length_zip, List.length_map, List.length_range, hql, min_self] at hk
    simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ (by omega)

attribute [local fun_prop] PolyRaw.zip in
private theorem polyCheck : PolyRaw (fun z : Numerical3DMInstance × Cert => check z.1 z.2) := by
  simp only [check, distinctBelow, ← List.dedup_eq_self]
  fun_prop

/-! ### A short certificate -/

/-- On an encoding `x` of the instance, the certificate of permutations `p` and `q` of
`0, …, n - 1` has at most `18 |x|² + 9 |x| + 2` bits. -/
private theorem length_certificateOf_le {x : List Bool} {i : Numerical3DMInstance}
    (hx : bitDecode x = some i) {p q : List ℕ} (hp : p.Perm (List.range i.1.length))
    (hq : q.Perm (List.range i.1.length)) :
    (bitEncode (certificateOf i.1.length p q)).length ≤
      18 * x.length ^ 2 + 9 * x.length + 2 := by
  have hn : i.1.length ≤ x.length := decoded_fst_list_length_le hx
  have hvals {vs : List ℕ} (hv : vs.Perm (List.range i.1.length)) :
      (bitEncode vs).length ≤ x.length * (2 * x.length + 1) :=
    bounded_nat_list_encode_length_le vs x.length (by simpa [hv.length_eq] using hn)
      fun v hm => (List.mem_range.1 (hv.subset hm)).trans_le hn
  -- A row takes at most `3 |x| + 1` bits before delimiting it in the list.
  have hentry {vs : List ℕ} (hv : vs.Perm (List.range i.1.length)) {j : ℕ}
      (hj : j < i.1.length) : (bitEncode (vs.getD j 0)).length ≤ x.length := by
    have hl : vs.length = i.1.length := by simpa using hv.length_eq
    rw [List.getD_eq_getElem _ _ (hl ▸ hj), BinaryNatEncoding.length_bitEncode]
    exact (size_le_self _).trans ((List.mem_range.1 (hv.subset (List.getElem_mem _))).le.trans hn)
  have hrows : (bitEncode ((List.range i.1.length).map fun j => (p.getD j 0, q.getD j 0))).length ≤
      x.length * (2 * (3 * x.length + 1) + 1) := by
    refine (length_bitEncode_list_le (m := 3 * x.length + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by simpa using hn))
    intro r hr
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hr
    simp only [length_bitEncode_prod]
    have := hentry hp (List.mem_range.1 hj)
    have := hentry hq (List.mem_range.1 hj)
    omega
  simp only [certificateOf, length_bitEncode_prod]
  linarith only [hrows, hvals hp, hvals hq]

/-- **NUMERICAL 3-DIMENSIONAL MATCHING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem numerical3DM_mem_NP :
    numerical3DMDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  open Polynomial in
    refine mem_NP_of_polyRaw
      (P := fun i : Numerical3DMInstance => WellFormed i ∧ Numerical3DMFeasible i)
      (polyCanonical_prod cl (polyCanonical_prod cl (polyCanonical_prod cl cn)))
      (polyDecodable_prod dl (polyDecodable_prod dl (polyDecodable_prod dl dn)))
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn cn))
        (polyCanonical_prod cl cl))
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn dn))
        (polyDecodable_prod dl dl))
      ?_ polyCheck (fun _ _ => check_sound) (C 18 * X ^ 2 + C 9 * X + C 2) ?_
  · intro x
    cases hx : bitDecode (α := Numerical3DMInstance) x <;> simp [numerical3DMDec, hx]
  · rintro i ⟨hW, p, hp, q, hq, hs⟩
    exact ⟨certificateOf i.1.length p q, check_complete hW hp hq hs,
      by simpa using length_certificateOf_le (bitDecode_bitEncode i) hp hq⟩

end MetaMathlibExt.Complexity.NPComplete.Numerical3DM
