/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TensorRankPrimeFieldDefs
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Nat.Prime.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.ZMod.Basic

/-!
# TENSOR RANK over a prime field belongs to NP

With the prime fixed, a coefficient can be given by the length of a bit string.
The verifier tabulates unary products, concatenates them and counts modulo the prime
with a finite-state scan. Every string describes a decomposition: missing coordinates
have length zero. For completeness we use the least nonnegative representatives and
at most one term per pair of indices in the first two directions.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop FrameMap
open Cslib.Complexity.Algebraic.MatrixMultiplicationExponent

private abbrev Instance := TensorRankPrimeFieldInstance
private abbrev Term (p : ℕ) (i : Instance) :=
  RankOneTrilinearTerm (ZMod p) (Fin (dim₁ i)) (Fin (dim₂ i)) (Fin (dim₃ i))

/-! ### Counting and indexing frames -/

private abbrev Bits := List Bool
private def count (x : Bits) := (frameMarks x).length
private def frames (xs : List Bits) := (xs.map delimit).flatten
private def indices (x : Bits) := frames ((List.range (count x)).map encodeNat)

/-! ### Checking the shape and the entries -/

private def rowOK (p : ℕ) (d row : Bits) :=
  frameCountEq d row && allF (fun _ b => decide (decodeNat b < p)) [] row

private def sliceOK (p : ℕ) (ctx s : Bits) :=
  frameCountEq (firstFrame ctx) s && allF (rowOK p) (afterFrame ctx) s

private def shape (p : ℕ) (m : Bits) :=
  let s := frameAt [] m
  allF (sliceOK p) (delimit (encodeNat (count s)) ++ encodeNat (count (frameAt [] s))) m

/-! ### Evaluation of the certificate -/

private def product (a b c t : Bits) : ℕ :=
  (frameAt a (firstFrame t)).length * (frameAt b (firstFrame (afterFrame t))).length *
    (frameAt c (afterFrame (afterFrame t))).length

private def total (a b c w : Bits) : ℕ :=
  ((List.range (count w)).map fun j => product a b c (frameAt (encodeNat j) w)).sum

/-! ### Traversing all cells -/

-- At the innermost loop the context holds b, a, the tensor and the certificate.
private def cell (p : ℕ) (ctx c : Bits) : Bool :=
  let b := firstFrame ctx
  let a := firstFrame (afterFrame ctx)
  let rest := afterFrame (afterFrame ctx)
  let x := frameAt c (frameAt b (frameAt a (firstFrame rest)))
  decide (decodeNat x = (total a b c (afterFrame rest) : ZMod p).val)

private def row (p : ℕ) (ctx b : Bits) :=
  let m := firstFrame (afterFrame ctx)
  allF (cell p) (delimit b ++ ctx) (indices (frameAt [] (frameAt [] m)))

private def slice (p : ℕ) (ctx a : Bits) :=
  allF (row p) (delimit a ++ ctx) (indices (frameAt [] (firstFrame ctx)))

/-! ### The verifier

The input consists of an instance and a certificate of framed triples of vectors.
Each vector is a list of frames whose payload lengths give the coefficients modulo `p`.
The term count is the number of closing markers in the certificate; failed lookups
return empty payloads. The tests use `verify` directly on raw certificates.
-/

public def verify (p : ℕ) (q : List Bool × List Bool) : Bool :=
  let m := firstFrame q.1
  (bitDecode (α := TensorRankPrimeFieldInstance) q.1).isSome && shape p m &&
    !decide (decodeNat (afterFrame q.1) < count q.2) &&
    allF (slice p) (delimit m ++ q.2) (indices m)

-- For the NP proof, work on decoded triples of coefficient lists instead of unary frames.
-- Missing coordinates still contribute zero. Compare the two sides modulo p at each cell.
private abbrev Factors := List ℕ × List ℕ × List ℕ

private def check (p : ℕ) (i : Instance) (w : List Factors) : Bool :=
  (i.1.all fun s => decide (s.length = dim₂ i) && s.all fun r =>
    decide (r.length = dim₃ i) && r.all fun x => decide (x < p)) &&
  (decide (w.length ≤ i.2) &&
    (List.range (dim₁ i)).all fun a =>
      (List.range (dim₂ i)).all fun b =>
        (List.range (dim₃ i)).all fun c =>
          decide (entry i a b c % p = (w.map fun t =>
            t.1.getD a 0 * t.2.1.getD b 0 * t.2.2.getD c 0).sum % p))

attribute [local fun_prop] PolyRaw.le BinaryNatGcd.mod2 PolyRaw.listSum

private theorem polyCheck (p : ℕ) :
    PolyRaw (fun z : Instance × List Factors => check p z.1 z.2) := by
  simp only [check, dim₁_eq, dim₂_eq, dim₃_eq, entry_eq]
  fun_prop

private def readTerm (p : ℕ) (i : Instance) (t : Factors) : Term p i where
  left a := t.1.getD a 0
  middle b := t.2.1.getD b 0
  right c := t.2.2.getD c 0

private theorem check_iff (p : ℕ) (i : Instance) (w : List Factors) :
    check p i w = true ↔ WellFormed p i ∧ w.length ≤ i.2 ∧
      ∀ a b c, tensor p i a b c = ((w.map (readTerm p i)).map fun t => t.eval a b c).sum := by
  simp only [check, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    wellFormed_iff, Fin.forall_iff, tensor_apply, ← ZMod.natCast_eq_natCast_iff',
    Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul, RankOneTrilinearTerm.eval,
    readTerm]

/-! ### A short certificate -/

-- Fix the first two coordinates and put the entire remaining line in the third factor.
private theorem capped (p : ℕ) (i : Instance) (h : TensorRankPrimeFieldFeasible p i) :
    HasTrilinearRankAtMost (tensor p i) (min i.2 (dim₁ i * dim₂ i)) := by
  by_cases hr : i.2 ≤ dim₁ i * dim₂ i
  · rw [min_eq_left hr]
    exact (feasible_iff p i).mp h
  rw [min_eq_right (le_of_not_ge hr)]
  let line (j : Fin (dim₁ i) × Fin (dim₂ i)) : Term p i :=
    ⟨fun a => if a = j.1 then 1 else 0, fun b => if b = j.2 then 1 else 0, tensor p i j.1 j.2⟩
  refine ⟨Finset.univ.toList.map line, by simp, fun a b c => ?_⟩
  simp only [List.map_map, Finset.sum_map_toList, Function.comp_apply, line,
    RankOneTrilinearTerm.eval]
  rw [Finset.sum_eq_single (a, b)]
  · simp
  · rintro ⟨u, v⟩ _ hne
    by_cases hu : a = u
    · have hv : b ≠ v := fun hv => hne (Prod.ext hu.symm hv.symm)
      simp [hv]
    · simp [hu]
  · simp

private def vector {p n : ℕ} (v : Fin n → ZMod p) := List.ofFn fun j => (v j).val

private def pack {p : ℕ} {i : Instance} (t : Term p i) : Factors :=
  (vector t.left, vector t.middle, vector t.right)

private theorem read_pack {p : ℕ} [NeZero p] {i : Instance} (t : Term p i) :
    readTerm p i (pack t) = t := by
  cases t
  simp [readTerm, pack, vector, List.getD_eq_getElem?_getD]

open PolyRaw in
private theorem vector_bound {p n : ℕ} [NeZero p] (v : Fin n → ZMod p) :
    (bitEncode (vector v)).length ≤ n * (2 * (bitEncode p).length + 1) := by
  refine (length_encode_list_le (vector v) (bitEncode p).length ?_).trans_eq (by simp [vector])
  rw [vector, List.forall_mem_ofFn_iff]
  exact fun j => length_encode_nat_mono (v j).val_lt.le

open PolyRaw in
private theorem certificate_bound {p : ℕ} [NeZero p] {i : Instance} (ts : List (Term p i))
    (ht : ts.length ≤ dim₁ i * dim₂ i) :
    (bitEncode (ts.map pack)).length ≤ (bitEncode i).length ^ 2 *
      (10 * ((bitEncode i).length * (2 * (bitEncode p).length + 1)) + 5) := by
  have head_le {α : Type} [BitstringEncoding α] (xs : List (List α)) :
      (bitEncode (xs.headD [])).length ≤ (bitEncode xs).length := by
    cases xs with
    | nil => exact le_rfl
    | cons x xs => exact length_encode_mem_le List.mem_cons_self
  have hm := length_encode_fst_le i
  have hs := (head_le _).trans hm
  have h₁ := (dim₁_eq i).trans_le ((length_le_encode_list _).trans hm)
  have h₂ := (dim₂_eq i).trans_le ((length_le_encode_list _).trans hs)
  have h₃ := (dim₃_eq i).trans_le ((length_le_encode_list _).trans ((head_le _).trans hs))
  let B := (bitEncode i).length * (2 * (bitEncode p).length + 1)
  refine (length_encode_list_le (ts.map pack) (5 * B + 2) ?_).trans ?_
  · rw [List.forall_mem_map]
    intro t _
    have ha : (bitEncode (vector t.left)).length ≤ B :=
      (vector_bound _).trans (Nat.mul_le_mul_right _ h₁)
    have hb : (bitEncode (vector t.middle)).length ≤ B :=
      (vector_bound _).trans (Nat.mul_le_mul_right _ h₂)
    have hc : (bitEncode (vector t.right)).length ≤ B :=
      (vector_bound _).trans (Nat.mul_le_mul_right _ h₃)
    simp only [pack, length_encode_prod]
    omega
  · rw [List.length_map, sq]
    exact Nat.mul_le_mul (ht.trans (Nat.mul_le_mul h₁ h₂)) (by omega)

/-- **TENSOR RANK over the prime field `ZMod p` belongs to NP, for every prime `p`.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem tensorRankPrimeField_mem_NP (p : ℕ) (hp : p.Prime) :
    tensorRankPrimeFieldDec p ∈ Cslib.Complexity.NP := by
  let : NeZero p := ⟨hp.ne_zero⟩
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list hc)) polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list hd)) polyDecodable_nat)
    (polyCanonical_list (polyCanonical_prod hc (polyCanonical_prod hc hc)))
    (polyDecodable_list (polyDecodable_prod hd (polyDecodable_prod hd hd)))
    (P := fun i => WellFormed p i ∧ TensorRankPrimeFieldFeasible p i) (dec_iff p) (polyCheck p) ?_
    (Polynomial.X ^ 2 * (10 * (Polynomial.X * Polynomial.C (2 * (bitEncode p).length + 1)) + 5)) ?_
  · intro i w hw
    obtain ⟨hi, hk, he⟩ := (check_iff p i w).mp hw
    exact ⟨hi, (feasible_iff p i).mpr ⟨w.map (readTerm p i), by simpa using hk, he⟩⟩
  · rintro i ⟨hi, hf⟩
    obtain ⟨ts, ht, he⟩ := capped p i hf
    obtain ⟨hr, hl⟩ := le_min_iff.mp ht
    refine ⟨ts.map pack, (check_iff p i _).mpr ⟨hi, by simpa using hr, ?_⟩, ?_⟩
    · simpa only [List.map_map, Function.comp_def, read_pack] using he
    · simpa using certificate_bound ts hl

end MetaMathlibExt.Complexity.NPComplete.TensorRankPrimeField
