/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionFixedDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# PARTIAL ORDER DIMENSION with a fixed bound belongs to NP

An instance is a list `M` of Boolean rows, read as the adjacency matrix of a digraph on the
vertices `0, …, n - 1`, where `n` is the number of rows. A certificate is a list `R` of rank
tables. The test `check` accepts exactly when `K ≤ n²`, the matrix is square, `R` has between `1`
and `K` tables, each with `n` entries, each table gives the vertices distinct ranks below `n`, and
the entry of `M` at `(u, v)` is `true` exactly when `u` has a smaller rank than `v` in every table
(`check_iff`). An accepted instance is well formed and has dimension at most `K` (`sound`).
Conversely, if `K > 0`, the rank tables of at most `K` linear orders realizing a well-formed
instance are accepted (`complete`). The test is a list program on decoded values, and membership
in NP follows from `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open PartialOrderDimension (Arc PartialOrderDimensionFeasible)

/-! ### Rank tables -/

private def matchesPair (M : List (List Bool)) (R : List (List ℕ)) (u v : Fin M.length) : Prop :=
  (∀ r ∈ R, r.getD u 0 < M.length ∧ (r.getD u 0 = r.getD v 0 → u = v)) ∧
    ((M.getD u []).getD v false = true ↔ ∀ r ∈ R, r.getD u 0 < r.getD v 0)

private def realizes (K : ℕ) (M : List (List Bool)) (R : List (List ℕ)) : Prop :=
  K ≤ M.length ^ 2 ∧ (∀ row ∈ M, row.length = M.length) ∧
    0 < R.length ∧ R.length ≤ K ∧ (∀ r ∈ R, r.length = M.length) ∧
    ∀ u v : Fin M.length, matchesPair M R u v

private theorem sound {K : ℕ} {M : List (List Bool)} {R : List (List ℕ)}
    (h : realizes K M R) : WellFormed K M ∧ PartialOrderDimensionFeasible (M, K) := by
  obtain ⟨hsq, hM, hpos, hK, -, hp⟩ := h
  let f (j : Fin R.length) (u : Fin M.length) : Fin M.length :=
    ⟨(R.get j).getD u 0, ((hp u u).1 _ (R.get_mem j)).1⟩
  have hinj (j : Fin R.length) : Function.Injective (f j) := fun u v huv =>
    ((hp u v).1 _ (R.get_mem j)).2 (congrArg Fin.val huv)
  let σ (j : Fin R.length) : Equiv.Perm (Fin M.length) :=
    Equiv.ofBijective (f j) ⟨hinj j, Finite.surjective_of_injective (hinj j)⟩
  have he (u v : Fin M.length) : Arc (M, K) u v ↔ ∀ j, σ j u < σ j v :=
    (hp u v).2.trans List.forall_mem_iff_get
  have ht (u v w : Fin M.length) (a : Arc (M, K) u v) (b : Arc (M, K) v w) : Arc (M, K) u w :=
    (he u w).2 fun j => lt_trans ((he u v).1 a j) ((he v w).1 b j)
  have path {u v : Fin M.length} (p : Relation.TransGen (Arc (M, K)) u v) : Arc (M, K) u v := by
    induction p with
    | single a => exact a
    | tail _ b ih => exact ht _ _ _ ih b
  exact ⟨⟨hM, fun v p => lt_irrefl _ ((he v v).1 (path p) ⟨0, hpos⟩), ht,
    hpos.trans_le hK, hsq⟩, R.length, hK, σ, he⟩

private def tables {n k : ℕ} (σ : Fin k → Equiv.Perm (Fin n)) : List (List ℕ) :=
  List.ofFn fun j => List.ofFn fun u => (σ j u).val

private theorem complete {K : ℕ} (hK : 0 < K) {M : List (List Bool)} (hw : WellFormed K M)
    {k : ℕ} (hk : k ≤ K) (σ : Fin k → Equiv.Perm (Fin M.length))
    (he : ∀ u v, Arc (M, K) u v ↔ ∀ j, σ j u < σ j v) : realizes K M (tables σ) := by
  obtain ⟨hM, hac, -, -, hsq⟩ := hw
  change K ≤ M.length ^ 2 at hsq
  have hn : 0 < M.length := Nat.pos_of_ne_zero fun h => by simp [h] at hsq; omega
  -- Zero orders would make every diagonal entry true, contradicting acyclicity.
  have hkpos : 0 < k := by
    by_contra! hz
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hz
    let v : Fin M.length := ⟨0, hn⟩
    exact hac v (.single ((he v v).2 fun j => j.elim0))
  have get (j : Fin k) (u : Fin M.length) :
      (List.ofFn fun v => (σ j v).val).getD u 0 = (σ j u).val := by
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp only [realizes, tables, List.length_ofFn, List.forall_mem_ofFn_iff]
  refine ⟨hsq, hM, hkpos, hk, fun _ => trivial, fun u v => ?_⟩
  simp only [matchesPair, List.forall_mem_ofFn_iff, get]
  exact ⟨fun j => ⟨(σ j u).isLt, fun h => (σ j).injective (Fin.ext h)⟩, he u v⟩

/-! ### The check on decoded values -/

private def pairOk (M : List (List Bool)) (R : List (List ℕ)) (u v : ℕ) : Bool :=
  R.all (fun r => decide (r.getD u 0 < M.length) &&
      (!decide (r.getD u 0 = r.getD v 0) || decide (u = v))) &&
    ((M.getD u []).getD v false == R.all fun r => decide (r.getD u 0 < r.getD v 0))

private def check (K : ℕ) (M : List (List Bool)) (R : List (List ℕ)) : Bool :=
  decide (K ≤ M.length ^ 2) && M.all (fun row => decide (row.length = M.length)) &&
    decide (0 < R.length) && decide (R.length ≤ K) &&
    R.all (fun r => decide (r.length = M.length)) &&
    (List.range M.length).all fun u => (List.range M.length).all fun v => pairOk M R u v

private theorem check_iff {K : ℕ} {M : List (List Bool)} {R : List (List ℕ)} :
    check K M R = true ↔ realizes K M R := by
  have beq (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
    rw [beq_iff_eq, Bool.eq_iff_iff]
  simp only [check, pairOk, realizes, matchesPair, Fin.forall_iff, Fin.ext_iff, beq,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, imp_iff_not_or, and_assoc]

/-! ### Size and membership -/

private theorem tables_size {n k K m : ℕ} (hn : n ≤ m) (hk : k ≤ K)
    (σ : Fin k → Equiv.Perm (Fin n)) :
    (bitEncode (tables σ)).length ≤ K * (2 * (m * (2 * m + 1)) + 1) := by
  refine (PolyRaw.length_encode_list_le (tables σ) (m * (2 * m + 1)) ?_).trans ?_
  · simp only [tables, List.forall_mem_ofFn_iff]
    exact fun j => bounded_nat_list_encode_length_le _ m (by simpa using hn)
      (List.forall_mem_ofFn_iff.mpr fun u => (σ j u).isLt.trans_le hn)
  · simpa only [tables, List.length_ofFn] using Nat.mul_le_mul_right _ hk

attribute [local fun_prop] PolyRaw.le

open Polynomial (C X)

/-- **PARTIAL ORDER DIMENSION (fixed K >= 3) belongs to NP.** For every fixed `K ≥ 3`, the question
is whether a partial order has dimension at most `K`. A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partialOrderDimensionFixed_mem_NP (K : ℕ) (_hK : 3 ≤ K) :
    partialOrderDimensionFixedDec K ∈ Cslib.Complexity.NP := by
  have hV : PolyRaw fun z : List (List Bool) × List (List ℕ) => check K z.1 z.2 := by
    simp only [check, pairOk, sq, Bool.beq_eq_decide_eq]
    fun_prop
  refine mem_NP_of_polyRaw (polyCanonical_list (polyCanonical_list polyCanonical_bool))
    (polyDecodable_list (polyDecodable_list polyDecodable_bool))
    (polyCanonical_list (polyCanonical_list polyCanonical_nat))
    (polyDecodable_list (polyDecodable_list polyDecodable_nat))
    (P := fun M => WellFormed K M ∧ PartialOrderDimensionFeasible (M, K)) (fun x => ?_) hV
    (fun _ _ h => sound (check_iff.mp h)) (C K * (2 * (X * (2 * X + 1)) + 1)) ?_
  · cases hx : bitDecode (α := List (List Bool)) x <;> simp [partialOrderDimensionFixedDec, hx]
  · rintro M ⟨hw, k, hk, σ, he⟩
    refine ⟨tables σ, check_iff.mpr (complete (by omega) hw hk σ he), ?_⟩
    simpa using tables_size (PolyRaw.length_le_encode_list M) hk σ

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimensionFixed
