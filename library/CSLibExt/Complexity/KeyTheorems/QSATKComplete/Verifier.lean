/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.QSATKComplete.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryAddresses
import CSLibExt.Computability.Complexity.PolyTimeKit.ListSlices
import CSLibExt.Computability.Complexity.PolyTimeKit.NatBasic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter
import Mathlib.Data.List.Perm.Subperm

/-!
# Checking and evaluating decoded QBF circuits

Decoded labels and references are binary numbers of unbounded value. Comparisons and
lookups use the binary indices directly rather than expanding them into unary.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.DenseSAT

variable {α β : Type} [BitstringEncoding α] [Inhabited α] [PolyDecode α]
  [BitstringEncoding β] [Inhabited β] [PolyDecode β]

open Cslib.Complexity.PolyTimeKit (Decodable polyLtNat polyEqNat polyListGetD polyListAny)

-- Re-encoding the decoded default provides the canonicalizer needed for binary operations.
local instance : Decodable α where
  nonempty := inferInstance
  isSome := PolyDecode.isPolyTime_isSome
  canon := ⟨_, (PolyDecode.isPolyTime_decodeD (α := α)).comp PHCollapse.polyEncode,
    fun x a h => by simp [decodeD, h]⟩

omit [Inhabited β] [PolyDecode β] in
private theorem poly_get {l : α → List β} {i : α → ℕ} (hl : IsPolyTime l) (hi : IsPolyTime i)
    (b : β) : IsPolyTime fun a => (l a).getD (i a) b :=
  polyListGetD hl hi (isPolyTime_fun_const b)

private theorem poly_any {l : α → List β} {p : α → β → Bool} (hl : IsPolyTime l)
    (hp : IsPolyTime fun q : α × β => p q.1 q.2) : IsPolyTime fun a => (l a).any (p a) :=
  polyListAny (g := fun q => p q.1 q.2) isPolyTime_fun_id hl hp

private def coverage (p : List (Bool × ℕ)) :=
  (List.range p.length).all fun i => p.any fun y => decide (y.2 = i)

private theorem coverage_iff (p : List (Bool × ℕ)) :
    coverage p ↔ (p.map Prod.snd).Perm (List.range p.length) := by
  have h : coverage p ↔ List.range p.length ⊆ p.map Prod.snd := by
    simp [coverage, List.subset_def]
  rw [h]
  exact ⟨fun hs => ((List.nodup_range.subperm hs).perm_of_length_le (by simp)).symm,
    fun hp => hp.symm.subset⟩

private theorem poly_coverage : IsPolyTime coverage := by
  unfold coverage
  refine isPolyTime_all PolyRaw.rangeLength.isPolyTime ?_
  refine poly_any (p := fun (q : List (Bool × ℕ) × ℕ) (y : Bool × ℕ) => decide (y.2 = q.2))
    isPolyTime_prod_fst ?_
  exact polyEqNat (isPolyTime_prod_snd.comp isPolyTime_prod_snd)
    (isPolyTime_prod_fst.comp isPolyTime_prod_snd)

private def variableOK (n : ℕ) (g : QBFMatrixGate) : Bool :=
  if decide (g.1 = 0) && decide (g.2.length = 1) then decide (g.2.getD 0 0 < n) else true

private theorem vars_iff (n : ℕ) (A : List QBFMatrixGate) :
    A.all (variableOK n) ↔ ∀ v ∈ qbfCircuitVars A, v < n := by
  have h (g : QBFMatrixGate) : variableOK n g ↔
      ∀ v ∈ (match g with | (0, [v]) => [v] | _ => []), v < n := by
    rcases g with ⟨_ | t, _ | ⟨v, _ | ⟨u, l⟩⟩⟩ <;> simp [variableOK, List.getD]
  simp only [List.all_eq_true, h, qbfCircuitVars, List.mem_flatMap]
  constructor
  · rintro hf v ⟨g, hg, hv⟩
    exact hf g hg v hv
  · exact fun hf g hg v hv => hf v ⟨g, hg, hv⟩

private theorem poly_variableOK {n : α → ℕ} {g : α → QBFMatrixGate}
    (hn : IsPolyTime n) (hg : IsPolyTime g) : IsPolyTime fun a => variableOK (n a) (g a) := by
  have ht := hg.comp isPolyTime_prod_fst
  have hr := hg.comp isPolyTime_prod_snd
  exact isPolyTime_fun_ite (isPolyTime_fun_and (polyEqNat ht (isPolyTime_fun_const 0))
    (isPolyTime_ueq (upoly_length hr) (upoly_const 1)))
      (polyLtNat (poly_get hr (isPolyTime_fun_const 0) 0) hn) (isPolyTime_fun_const true)

private def before (j : ℕ) (g : QBFMatrixGate) : Bool :=
  if decide (1 < g.1) && decide (g.1 < 5) then g.2.all fun i => decide (i < j) else true

private def ordered (A : List QBFMatrixGate) :=
  (List.range A.length).all fun j => before j (A.getD j (0, []))

private theorem ordered_iff (A : List QBFMatrixGate) : ordered A ↔ qbfCircuitWellFormed A := by
  have h (j : ℕ) (g : QBFMatrixGate) : before j g ↔
      ∀ i ∈ g.2, g.1 = 2 ∨ g.1 = 3 ∨ g.1 = 4 → i < j := by
    unfold before
    split
    · rename_i ht
      simp only [List.all_eq_true, decide_eq_true_eq, Bool.and_eq_true] at ht ⊢
      exact ⟨fun ha i hi _ => ha i hi, fun ha i hi => ha i hi (by omega)⟩
    · rename_i ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      exact iff_of_true rfl fun i _ => by omega
  simp only [ordered, List.all_eq_true, List.mem_range, qbfCircuitWellFormed]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, h]

private theorem poly_ordered : IsPolyTime ordered := by
  unfold ordered
  refine isPolyTime_all PolyRaw.rangeLength.isPolyTime ?_
  have hg : IsPolyTime fun q : List QBFMatrixGate × ℕ => q.1.getD q.2 (0, []) :=
    poly_get isPolyTime_prod_fst isPolyTime_prod_snd _
  have ht := hg.comp isPolyTime_prod_fst
  refine isPolyTime_fun_ite (isPolyTime_fun_and (polyLtNat (isPolyTime_fun_const 1) ht)
    (polyLtNat ht (isPolyTime_fun_const 5))) ?_ (isPolyTime_fun_const true)
  exact isPolyTime_all (p := fun q i => decide (i < q.2)) (hg.comp isPolyTime_prod_snd)
    (polyLtNat isPolyTime_prod_snd (isPolyTime_prod_fst.comp isPolyTime_prod_snd))

/-- Check the label permutation, variable scope and order of all referenced gates. -/
public def validMatrix (p : List (Bool × ℕ)) (A : List QBFMatrixGate) : Bool :=
  coverage p && (A.all (variableOK p.length) && ordered A)

/-- The matrix check imposes exactly the three conditions on labels and references in QSAT. -/
public theorem validMatrix_iff (p : List (Bool × ℕ)) (A : List QBFMatrixGate) :
    validMatrix p A ↔ (p.map Prod.snd).Perm (List.range p.length) ∧
      (∀ v ∈ qbfCircuitVars A, v < p.length) ∧ qbfCircuitWellFormed A := by
  simp only [validMatrix, Bool.and_eq_true, coverage_iff, vars_iff, ordered_iff]

/-- Checking the label permutation, variable scope and gate references takes polynomial time
on the decoded pair, even when labels and references exceed the lengths of both lists. -/
public theorem poly_validMatrix :
    IsPolyTime fun q : List (Bool × ℕ) × List QBFMatrixGate => validMatrix q.1 q.2 := by
  refine isPolyTime_fun_and (isPolyTime_prod_fst.comp poly_coverage) (isPolyTime_fun_and
    (isPolyTime_all (p := fun q : List (Bool × ℕ) × List QBFMatrixGate => variableOK q.1.length)
      isPolyTime_prod_snd ?_)
    (isPolyTime_prod_snd.comp poly_ordered))
  exact poly_variableOK (upoly_length (isPolyTime_prod_fst.comp isPolyTime_prod_fst)).binaryOutput
    isPolyTime_prod_snd

private theorem poly_step {a : α → ℕ → Bool}
    (ha : IsPolyTime fun q : α × ℕ => a q.1 q.2) :
    IsPolyTime fun q : α × List Bool × QBFMatrixGate => qbfGateEval q.2.1 (a q.1) q.2.2 := by
  let Q := α × List Bool × QBFMatrixGate
  have hv : IsPolyTime fun q : Q => q.2.1 := isPolyTime_prod_snd.comp isPolyTime_prod_fst
  have hg : IsPolyTime fun q : Q => q.2.2 := isPolyTime_prod_snd.comp isPolyTime_prod_snd
  have ht := hg.comp isPolyTime_prod_fst
  have hr := hg.comp isPolyTime_prod_snd
  have hi := poly_get hr (isPolyTime_fun_const 0) 0
  have href : IsPolyTime fun q : Q × ℕ => q.1.2.1.getD q.2 false :=
    poly_get (isPolyTime_prod_fst.comp hv) isPolyTime_prod_snd false
  have ht' (t : ℕ) := polyEqNat ht (isPolyTime_fun_const t)
  let read := fun (q : Q) (j : ℕ) => q.2.1.getD j false
  have h := isPolyTime_fun_ite (ht' 3) (isPolyTime_all (p := read) hr href)
    (isPolyTime_fun_ite (ht' 4) (poly_any (p := read) hr href)
      (isPolyTime_fun_and (isPolyTime_ueq (upoly_length hr) (upoly_const 1))
        (isPolyTime_fun_ite (ht' 0) ((isPolyTime_fun_pair isPolyTime_prod_fst hi).comp ha)
          (isPolyTime_fun_ite (ht' 1) (polyEqNat hi (isPolyTime_fun_const 1))
            (isPolyTime_fun_and (ht' 2) (isPolyTime_fun_not (poly_get hv hi false)))))))
  refine isPolyTime_congr h ?_
  rintro ⟨x, vs, t, l⟩
  match t, l with
  | 0, [] | 0, [_] | 0, _ :: _ :: _ | 1, [] | 1, [_] | 1, _ :: _ :: _
  | 2, [] | 2, [_] | 2, _ :: _ :: _ | 3, _ | 4, _ | _ + 5, _ =>
    simp [read, qbfGateEval, List.getD]

private theorem circuit_length (l : List QBFMatrixGate) (a : ℕ → Bool) (vs : List Bool) :
    (l.foldl (fun bs g => bs ++ [qbfGateEval bs a g]) vs).length = vs.length + l.length := by
  induction l generalizing vs with
  | nil => rfl
  | cons g l ih =>
    rw [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_cons]
    simp only [List.length_nil]
    omega

/-- Suppose the input type `α` has a bitstring encoding, a default element and polynomial-time
recognition and decoding with that default. If the circuit list is polynomial-time in the input
and variable lookup is polynomial-time jointly in the input and the binary label, testing whether
the last gate is true takes polynomial time. An empty circuit fails the test, and malformed gates
use the QSAT evaluator's defaults. -/
public theorem poly_last {A : α → List QBFMatrixGate} {a : α → ℕ → Bool} (hA : IsPolyTime A)
    (ha : IsPolyTime fun q : α × ℕ => a q.1 q.2) :
    IsPolyTime fun x => decide ((qbfCircuitEval (A x) (a x)).getLast? = some true) := by
  obtain ⟨q, hq⟩ := (upoly_length hA).length_bound
  have h : IsPolyTime fun x => qbfCircuitEval (A x) (a x) := by
    refine isPolyTime_foldl (step := fun x vs g => vs ++ [qbfGateEval vs (a x) g]) hA
      (isPolyTime_fun_const []) ((isPolyTime_fun_pair (isPolyTime_prod_snd.comp
        isPolyTime_prod_fst) (poly_step ha)).comp isPolyTime_list_concat)
      (Polynomial.C 3 * q) ?_
    intro x k
    rw [Converter.length_bitEncode_list, circuit_length, List.length_take, List.length_nil,
      zero_add, Polynomial.eval_mul, Polynomial.eval_C]
    exact Nat.mul_le_mul_left _ ((min_le_right _ _).trans (hq x))
  refine isPolyTime_congr (poly_get h ((upoly_length h).sub (upoly_const 1)).binaryOutput false)
    fun x => ?_
  rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
  cases (qbfCircuitEval (A x) (a x))[(qbfCircuitEval (A x) (a x)).length - 1]? with
  | none => rfl
  | some b => cases b <;> rfl

end MetaMathlibExt.Complexity.KeyTheorems.QSATKComplete
