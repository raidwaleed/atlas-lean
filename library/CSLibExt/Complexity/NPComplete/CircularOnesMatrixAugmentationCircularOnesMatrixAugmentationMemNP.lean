/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

public import CSLibExt.Complexity.NPComplete.CircularOnesSubmatrixMemNP
public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn

/-!
# CIRCULAR ONES MATRIX AUGMENTATION belongs to NP

The theorem `circularOnesMatrixAugmentation_mem_NP` proves membership in NP. A certificate is a list
of columns in a new order and a list of cells to change to `1`. The verifier checks that every row
has the stated width and that the budget is positive. If the matrix has a row, it also checks that
the column list is a permutation of the columns, that the cell list is no longer than the budget,
and that every row of the changed matrix has consecutive ones or consecutive zeros in the new order.
Its loops run over positions of lists, not over the values of binary integers.

A yes-instance has an accepted certificate of encoded length at most `6 (L + 1) ^ 3`, where `L` is
the encoded length of the instance. With no rows the number of columns need not be bounded by `L`;
the verifier then ignores the certificate, and two empty lists suffice.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation

open MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

/-- A matrix `B` with rows `Fin m` and columns `Fin n` has the circular ones property: some
permutation `σ` of the columns makes, in every row of the permuted matrix, the `1`'s
consecutive or the `0`'s consecutive. -/
def HasCircularOnes {m n : ℕ} (B : Fin m → Fin n → Bool) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ r : Fin m,
    CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B r)) σ true ∨
      CircularOnesSubmatrix.EntriesConsecutive (List.ofFn (B r)) σ false

/-- Some matrix `A'` (`B`) that agrees with `A` except at `K` or fewer entries where `A` has a
`0` and `A'` has a `1` has the circular ones property. -/
def CircularOnesMatrixAugmentationFeasible
    (i : ConsecutiveOnesMatrixAugmentationInstance) : Prop :=
  ∃ B : Fin i.2.1.length → Fin i.1 → Bool,
    (∀ r c, entry i r c = true → B r c = true) ∧
      (Finset.univ.filter fun p : Fin i.2.1.length × Fin i.1 =>
        entry i p.1 p.2 = false ∧ B p.1 p.2 = true).card ≤ i.2.2 ∧
      HasCircularOnes B

open Classical in
/-- CIRCULAR ONES MATRIX AUGMENTATION as a decision problem over bitstrings. -/
noncomputable def circularOnesMatrixAugmentationDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := ConsecutiveOnesMatrixAugmentationInstance) x with
  | some i => decide (ConsecutiveOnesMatrixAugmentation.WellFormed i ∧
      CircularOnesMatrixAugmentationFeasible i)
  | none => false

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod length_bitEncode_list_le
  length_bitEncode_le_of_mem length_le_length_bitEncode size_le_self)

/-- The entry of the matrix in row `r` and column `c` (`0` outside the matrix) after every cell
listed in `d` is set to `1`. -/
private def augmented (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ))
    (r c : ℕ) : Bool :=
  (i.2.1.getD r []).getD c false || decide ((r, c) ∈ d)

/-- The test that, for the column order `v.1` and the changed cells `v.2`, the entries equal to `b`
in row `r` are consecutive. -/
private def rowCheck (i : ConsecutiveOnesMatrixAugmentationInstance) (v : List ℕ × List (ℕ × ℕ))
    (r : ℕ) (b : Bool) : Bool :=
  (List.range v.1.length).all fun x => (List.range v.1.length).all fun y =>
    (List.range v.1.length).all fun z => decide (y < x) || decide (z < y) ||
      !decide (augmented i v.2 r (v.1.getD x 0) = b) ||
      !decide (augmented i v.2 r (v.1.getD z 0) = b) ||
      decide (augmented i v.2 r (v.1.getD y 0) = b)

/-- The check of a certificate, a column order and a list of changed cells, against an instance. The
certificate is ignored when the matrix has no rows. -/
private def check
    (q : ConsecutiveOnesMatrixAugmentationInstance × (List ℕ × List (ℕ × ℕ))) : Bool :=
  q.1.2.1.all (fun row => decide (row.length = q.1.1)) && decide (0 < q.1.2.2) &&
    (decide (q.1.2.1.length = 0) || (decide (q.2.1.length = q.1.1) &&
      q.2.1.all (fun c => decide (c < q.1.1)) && decide (q.2.1.dedup = q.2.1) &&
      !decide (q.1.2.2 < q.2.2.length) &&
      (List.range q.1.2.1.length).all fun r =>
        rowCheck q.1 q.2 r true || rowCheck q.1 q.2 r false))

/-- The check is a polynomial-time test on encoded pairs of an instance and a certificate. -/
private theorem polyCheck : PolyRaw check := by
  unfold check rowCheck augmented
  fun_prop

/-- Inside the matrix, a changed entry is `1` exactly when it was `1` or its cell is listed. -/
private theorem augmented_eq (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ))
    (r : Fin i.2.1.length) (c : Fin i.1) :
    augmented i d r c = (entry i r c || decide ((r.val, c.val) ∈ d)) := by
  simp only [augmented, entry, List.getD_eq_getElem _ _ r.isLt, List.get_eq_getElem]

/-- For the values of a permutation `σ` of the columns, the row test says that the entries equal to
`b` in row `r` of the matrix changed at the cells `d` are consecutive in the order `σ`. -/
private theorem rowCheck_iff {i : ConsecutiveOnesMatrixAugmentationInstance}
    {d : List (ℕ × ℕ)} (σ : Equiv.Perm (Fin i.1)) {r : ℕ} {b : Bool} :
    rowCheck i (List.ofFn fun j => (σ j).val, d) r b = true ↔
      CircularOnesSubmatrix.EntriesConsecutive
        (List.ofFn fun c : Fin i.1 => augmented i d r c) σ b := by
  simp +contextual [rowCheck, CircularOnesSubmatrix.EntriesConsecutive, Fin.forall_iff,
    imp_iff_not_or, or_assoc]

/-- An instance that passes the check with some certificate is well formed and feasible. -/
private theorem sound {i : ConsecutiveOnesMatrixAugmentationInstance}
    {v : List ℕ × List (ℕ × ℕ)} (h : check (i, v) = true) :
    WellFormed i ∧ CircularOnesMatrixAugmentationFeasible i := by
  obtain ⟨u, d⟩ := v
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.dedup_eq_self, List.mem_range] at h
  obtain ⟨hw, hz | ⟨⟨⟨⟨hl, hlt⟩, hnd⟩, hd⟩, hr⟩⟩ := h
  · exact ⟨hw, entry i, fun _ _ => id, by simp, Equiv.refl _, fun r => by have := r.isLt; omega⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin i.1), u = List.ofFn fun j => (σ j).val := by
    obtain ⟨n, rows, k⟩ := i
    subst hl
    exact ⟨Equiv.ofBijective (fun j => ⟨u.get j, hlt _ (u.get_mem j)⟩)
      (Finite.injective_iff_bijective.mp fun a b hab =>
        hnd.injective_get (congrArg Fin.val hab)), (List.ofFn_get u).symm⟩
  refine ⟨hw, fun r c => augmented i d r c, fun r c he => by simp [augmented_eq, he], ?_, σ,
    fun r => (hr r r.isLt).imp (rowCheck_iff σ).mp (rowCheck_iff σ).mp⟩
  refine le_trans (Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2.val)) (fun p hp => ?_)
    fun p _ q _ he => ?_) ((List.toFinset_card_le d).trans hd)
  · obtain ⟨_, hzero, hone⟩ := Finset.mem_filter.mp hp
    simpa [augmented_eq, hzero] using hone
  · exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

/-- A well-formed feasible instance passes the check with the values of some permutation of its
columns and the list of some set of cells of its matrix. -/
private theorem complete {i : ConsecutiveOnesMatrixAugmentationInstance} (hw : WellFormed i)
    (hf : CircularOnesMatrixAugmentationFeasible i) :
    ∃ (σ : Equiv.Perm (Fin i.1)) (s : Finset (Fin i.2.1.length × Fin i.1)),
      check (i, List.ofFn fun j => (σ j).val, s.toList.map fun p => (p.1.val, p.2.val)) = true := by
  obtain ⟨B, hkeep, hcost, σ, hσ⟩ := hf
  let s := Finset.univ.filter fun p : Fin i.2.1.length × Fin i.1 =>
    entry i p.1 p.2 = false ∧ B p.1 p.2 = true
  have he (r : Fin i.2.1.length) : (fun c : Fin i.1 =>
      augmented i (s.toList.map fun p => (p.1.val, p.2.val)) r c) = B r := by
    funext c
    have := hkeep r c
    cases h : entry i r c <;> simp_all [augmented_eq, s, Fin.val_inj]
  refine ⟨σ, s, ?_⟩
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, List.dedup_eq_self, List.mem_range]
  refine ⟨hw, .inr ⟨⟨⟨⟨by simp, by simp [List.mem_ofFn]⟩, List.nodup_ofFn.mpr
    (Fin.val_injective.comp σ.injective)⟩, by simpa [s] using hcost⟩, fun r hr => ?_⟩⟩
  simpa only [rowCheck_iff, he ⟨r, hr⟩] using hσ ⟨r, hr⟩

/-- For a well-formed instance with at least one row, the certificate that lists the values of a
permutation of the columns and the elements of a set of cells once each has an encoding of at most
`6 (L + 1) ^ 3` bits, where `L` is the length of the encoding of the instance. -/
private theorem length_certificate_le {i : ConsecutiveOnesMatrixAugmentationInstance}
    (hw : WellFormed i) (hm : i.2.1.length ≠ 0) (σ : Equiv.Perm (Fin i.1))
    (s : Finset (Fin i.2.1.length × Fin i.1)) :
    (bitEncode (List.ofFn fun j => (σ j).val, s.toList.map fun p => (p.1.val, p.2.val))).length ≤
      6 * ((bitEncode i).length + 1) ^ 3 := by
  have h₁ := length_bitEncode_prod i
  have h₂ := length_bitEncode_prod i.2
  have hr := length_le_length_bitEncode i.2.1
  obtain ⟨row, hrow⟩ := List.exists_mem_of_ne_nil i.2.1 (by simpa using hm)
  have hn := hw.1 row hrow ▸ length_le_length_bitEncode row
  have h₃ := length_bitEncode_le_of_mem hrow
  have hU := bounded_nat_list_encode_length_le (List.ofFn fun j => (σ j).val) (bitEncode i).length
    (by simp only [List.length_ofFn]; omega) (by
      simp only [List.forall_mem_ofFn_iff]
      exact fun j => (σ j).isLt.trans_le (by omega))
  have hD := length_bitEncode_list_le (l := s.toList.map fun p => (p.1.val, p.2.val))
    (m := 3 * (bitEncode i).length + 1) (by
      simp only [List.forall_mem_map]
      intro p _
      have := size_le_self p.1.val
      have := size_le_self p.2.val
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega)
  have hs : s.card ≤ (bitEncode i).length * (bitEncode i).length :=
    (show s.card ≤ i.2.1.length * i.1 by simpa using s.card_le_univ).trans
      (Nat.mul_le_mul (by omega) (by omega))
  rw [List.length_map, Finset.length_toList] at hD
  have hD := hD.trans (Nat.mul_le_mul_right _ hs)
  rw [length_bitEncode_prod]
  ring_nf at hU hD ⊢
  omega

/-- **CIRCULAR ONES MATRIX AUGMENTATION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem circularOnesMatrixAugmentation_mem_NP :
    circularOnesMatrixAugmentationDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ CircularOnesMatrixAugmentationFeasible i)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list polyCanonical_bool)) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)) polyDecodable_nat))
    (polyCanonical_prod (polyCanonical_list polyCanonical_nat)
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    (fun x => ?_) polyCheck (fun _ _ => sound) (6 * (Polynomial.X + 1) ^ 3) fun i ⟨hw, hf⟩ => ?_
  · unfold circularOnesMatrixAugmentationDec
    cases bitDecode (α := ConsecutiveOnesMatrixAugmentationInstance) x <;> simp
  · by_cases hm : i.2.1.length = 0
    · refine ⟨([], []), by simpa [check, hm, WellFormed] using hw, ?_⟩
      change 1 ≤ _
      simp [Nat.one_le_iff_ne_zero]
    · obtain ⟨σ, s, hs⟩ := complete hw hf
      exact ⟨_, hs, by simpa using length_certificate_le hw hm σ s⟩

end MetaMathlibExt.Complexity.NPComplete.CircularOnesMatrixAugmentation
