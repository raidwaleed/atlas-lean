/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS belongs to NP

For a well-formed instance with a feasible schedule, the certificate lists the two processing
intervals of each job, in input order, and the end of the compulsory wait after its first
operation. All five times are at most the deadline. The same binary addition and comparison
test checks processing and waiting intervals.

The verifier checks the jobs and entries in lockstep, then checks both machines for conflicts
at every pair of distinct positions, even when the entries at those positions agree.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays

open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance)
open TwoMachineOpenShopTwoDelayValues (TwoMachineOpenShopTwoDelayValuesFeasible)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

private abbrev Job := ℕ × ℕ × ℕ
private abbrev Entry := (ℕ × ℕ) × (ℕ × ℕ) × ℕ

/-! ### The certificate on decoded instances -/

private def fits (s p f k : ℕ) : Bool := decide (s + p = f) && !decide (k < f)

private def jobOK (t k : ℕ) (j : Job) (e : Entry) : Bool :=
  decide (j.2.2 = t) && fits e.1.1 j.1 e.1.2 k && fits e.2.1.1 j.2.1 e.2.1.2 k &&
    (fits e.1.2 t e.2.2 e.2.1.1 || fits e.2.1.2 t e.2.2 e.1.1)

private def apart (a b : ℕ × ℕ) : Bool := !decide (b.1 < a.2) || !decide (a.1 < b.2)

private def separate (a b : Entry) : Bool := apart a.1 b.1 && apart a.2.1 b.2.1

private abbrev Valid (i : TwoMachineFlowShopTwoDelayValuesInstance) (C : List Entry) : Prop :=
  i.1 = i.2.1 ∧ i.2.2.1.length = C.length ∧
    ((i.2.2.1.zip C).all fun p => jobOK i.1 i.2.2.2 p.1 p.2) = true ∧
    C.Pairwise (fun a b => separate a b = true)

private def atJob (C : List Entry) (j : ℕ) := C.getD j ((0, 0), (0, 0), 0)

private theorem Valid.job {i C} (h : Valid i C) (j : ℕ) (hj : j < i.2.2.1.length) :
    jobOK i.1 i.2.2.2 (i.2.2.1.getD j (0, 0, 0)) (atJob C j) = true := by
  have hc : j < C.length := h.2.1 ▸ hj
  have hz : j < (i.2.2.1.zip C).length := by simp [hj, hc]
  have hp := List.all_eq_true.mp h.2.2.1 _ (List.getElem_mem hz)
  rw [List.getElem_zip] at hp
  rw [atJob, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hj]
  exact hp

private theorem Valid.sound {i C} (h : Valid i C) :
    WellFormed i ∧ TwoMachineOpenShopTwoDelayValuesFeasible i := by
  have hj := h.job
  simp only [jobOK, fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hj
  have hm (j k : ℕ) (hj' : j < i.2.2.1.length) (hk : k < i.2.2.1.length) (hne : j ≠ k) :
      separate (atJob C j) (atJob C k) = true := by
    have hjc : j < C.length := h.2.1 ▸ hj'
    have hkc : k < C.length := h.2.1 ▸ hk
    rw [atJob, atJob, List.getD_eq_getElem _ _ hjc, List.getD_eq_getElem _ _ hkc]
    have hp := List.pairwise_iff_getElem.mp h.2.2.2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hp j k hjc hkc hlt
    · simpa only [separate, apart, Bool.or_comm] using hp k j hkc hjc hlt
  simp only [separate, apart, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Nat.not_lt] at hm
  refine ⟨⟨h.1, ?_⟩, fun j => (atJob C j).1.1, fun j => (atJob C j).2.1.1, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem ha
    left
    simpa only [List.getD_eq_getElem _ _ hj'] using (hj j hj').1.1.1
  · intro j h₁
    specialize hj j h₁
    dsimp only
    omega
  · intro j h₁ k h₂ hne
    have ha := (hj j h₁).1.1.2.1
    have hb := (hj k h₂).1.1.2.1
    rw [ha, hb]
    exact (hm j k h₁ h₂ hne).1
  · intro j h₁ k h₂ hne
    rw [(hj j h₁).1.2.1, (hj k h₂).1.2.1]
    exact (hm j k h₁ h₂ hne).2
  · intro j h₁
    specialize hj j h₁
    dsimp only
    omega

private def record (j : Job) (a b : ℕ) : Entry :=
  ((a, a + j.1), (b, b + j.2.1),
    if a + j.1 + j.2.2 ≤ b then a + j.1 + j.2.2 else b + j.2.1 + j.2.2)

private theorem complete {i} (hw : WellFormed i) (hf : TwoMachineOpenShopTwoDelayValuesFeasible i) :
    ∃ C, Valid i C := by
  obtain ⟨a, b, hK, ha, hb, hd⟩ := hf
  let C := List.ofFn fun j : Fin i.2.2.1.length => record i.2.2.1[j.val] (a j) (b j)
  refine ⟨C, hw.1, by simp [C], List.all_eq_true.mpr ?_, List.pairwise_iff_getElem.mpr ?_⟩
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < i.2.2.1.length := by simpa [C] using hj
    have ht := hw.2 _ (List.getElem_mem hj')
    have he := hw.1
    specialize hK j hj'
    specialize hd j hj'
    rw [List.getD_eq_getElem _ _ hj'] at hK hd
    simp only [List.getElem_zip, C, List.getElem_ofFn, record, jobOK, fits, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    have hdelay : i.2.2.1[j].2.2 = i.1 := ht.elim id (fun h => h.trans he.symm)
    rw [← hdelay]
    split <;> simp only [true_and, Nat.not_lt] <;> omega
  · intro j k hj hk hlt
    have hj' : j < i.2.2.1.length := by simpa [C] using hj
    have hk' : k < i.2.2.1.length := by simpa [C] using hk
    specialize ha j hj' k hk' hlt.ne
    specialize hb j hj' k hk' hlt.ne
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk'] at ha hb
    simpa only [C, List.getElem_ofFn, record, separate, apart, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] using And.intro ha hb

/-! ### Certificate size -/

private theorem Valid.small {i C} (h : Valid i C) :
    (bitEncode C).length ≤ (bitEncode i).length * (26 * (bitEncode i).length + 13) := by
  have hsize : C.length + i.2.2.2.size ≤ (bitEncode i).length := by
    rw [← h.2.1]
    have := PolyRaw.length_le_encode_list i.2.2.1
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  -- Nested pairs weight the five bit lengths by 4, 2, 4, 2, 1 and add six delimiter bits.
  refine (PolyRaw.length_encode_list_le C (13 * i.2.2.2.size + 6) ?_).trans
    (Nat.mul_le_mul (by omega) (by omega))
  intro e hem
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hem
  have hjob := h.job j (h.2.1.symm ▸ hj)
  simp only [jobOK, atJob, List.getD_eq_getElem _ _ hj, fits, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hjob
  have h₁ := Nat.size_le_size (show C[j].1.1 ≤ i.2.2.2 by omega)
  have h₂ := Nat.size_le_size (show C[j].1.2 ≤ i.2.2.2 by omega)
  have h₃ := Nat.size_le_size (show C[j].2.1.1 ≤ i.2.2.2 by omega)
  have h₄ := Nat.size_le_size (show C[j].2.1.2 ≤ i.2.2.2 by omega)
  have h₅ := Nat.size_le_size (show C[j].2.2 ≤ i.2.2.2 by omega)
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-! ### Polynomial time -/

attribute [local fun_prop] PolyRaw.zip PolyRaw.listPairwise

private theorem polyVerify :
    PolyRaw (fun z : TwoMachineFlowShopTwoDelayValuesInstance × List Entry =>
      decide (Valid z.1 z.2)) := by
  unfold Valid jobOK fits separate apart
  fun_prop

/-- **TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem twoMachineOpenShopEqualDelays_mem_NP :
    twoMachineOpenShopEqualDelaysDec ∈ Cslib.Complexity.NP := by
  have nat := polyCanonical_nat
  have nat' := polyDecodable_nat
  have interval := polyCanonical_prod nat nat
  have interval' := polyDecodable_prod nat' nat'
  have jobs := polyCanonical_list (polyCanonical_prod nat interval)
  have jobs' := polyDecodable_list (polyDecodable_prod nat' interval')
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ TwoMachineOpenShopTwoDelayValuesFeasible i)
    (polyCanonical_prod nat (polyCanonical_prod nat (polyCanonical_prod jobs nat)))
    (polyDecodable_prod nat' (polyDecodable_prod nat' (polyDecodable_prod jobs' nat')))
    (polyCanonical_list (polyCanonical_prod interval (polyCanonical_prod interval nat)))
    (polyDecodable_list (polyDecodable_prod interval' (polyDecodable_prod interval' nat')))
    ?_ polyVerify (fun _ _ h => Valid.sound (of_decide_eq_true h))
    (Polynomial.X * (Polynomial.C 26 * Polynomial.X + Polynomial.C 13)) ?_
  · intro x
    cases hx : bitDecode (α := TwoMachineFlowShopTwoDelayValuesInstance) x <;>
      simp [twoMachineOpenShopEqualDelaysDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨C, h⟩ := complete hw hf
    exact ⟨C, decide_eq_true h, by simpa using h.small⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays
