/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeDimensionalAssignmentDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# 3-DIMENSIONAL ASSIGNMENT belongs to NP

The certificate lists the triples of an assignment. The verifier checks that the instance is
well formed, that each of the three projections of the list covers its axis exactly once, and
that the costs of the triples add up to at most the budget. A projection covers its axis exactly
once if it has the right length, is in range and has no duplicates.

The verifier is a test on the decoded instance and certificate, and
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` handles the decoding, so the input need
not be encoded canonically. No loop runs up to a binary dimension: on yes-instances all three
dimensions equal the number of outer rows, even when the table is empty.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Certificates on decoded instances -/

private abbrev Entry := ℕ × ℕ × ℕ

variable {i : ThreeDimensionalAssignmentInstance}

private def values (t : Triple i) : Entry := (t.1, t.2.1, t.2.2)

private def price (i : ThreeDimensionalAssignmentInstance) (e : Entry) : ℕ :=
  ((i.2.2.2.1.getD e.1 []).getD e.2.1 []).getD e.2.2 0

private def Axis (n : ℕ) (f : Entry → ℕ) (T : List Entry) : Prop :=
  T.length = n ∧ (T.map f).Nodup ∧ ∀ e ∈ T, f e < n

private def Checked (i : ThreeDimensionalAssignmentInstance) (T : List Entry) : Prop :=
  WellFormed i ∧ Axis i.1 (fun e => e.1) T ∧ Axis i.2.1 (fun e => e.2.1) T ∧
    Axis i.2.2.1 (fun e => e.2.2) T ∧ (T.map fun e => price i e).sum ≤ i.2.2.2.2

private instance instDecidableChecked (i : ThreeDimensionalAssignmentInstance) (T : List Entry) :
    Decidable (Checked i T) := by
  unfold Checked WellFormed Axis
  infer_instance

/-- For a list without repetitions, singleton fibres are equivalent to the length and
non-repetition tests on a coordinate. -/
private theorem fibres_iff {α : Type} [DecidableEq α] {n : ℕ} (f : α → Fin n)
    {L : List α} (hL : L.Nodup) :
    (∀ a, (L.toFinset.filter fun t => f t = a).card = 1) ↔
      L.length = n ∧ (L.map fun t => (f t).val).Nodup := by
  have hl := List.toFinset_card_of_nodup hL
  constructor
  · intro h
    have hc := Finset.card_eq_sum_card_fiberwise (s := L.toFinset) (t := Finset.univ)
      (f := f) fun _ _ => Finset.mem_univ _
    refine ⟨by simpa [h, hl] using hc, hL.map_on ?_⟩
    intro x hx y hy he
    have hu := Finset.card_le_one.mp (h (f y)).le
    exact hu x (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hx, Fin.ext he⟩)
      y (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hy, rfl⟩)
  · rintro ⟨hlen, hnd⟩ a
    have hinj : Set.InjOn f L.toFinset := fun _ hx _ hy he =>
      List.inj_on_of_nodup_map hnd (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
        (congrArg Fin.val he)
    have hall : L.toFinset.image f = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_image_iff.mpr hinj, hl, hlen, Fintype.card_fin])
    have ha : a ∈ L.toFinset.image f := by rw [hall]; exact Finset.mem_univ _
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp ha
    refine le_antisymm (Finset.card_le_one.mpr ?_) (Finset.card_pos.mpr ⟨x, by simp [hx, he]⟩)
    intro y hy z hz
    rw [Finset.mem_filter] at hy hz
    exact hinj hy.1 hz.1 (hy.2.trans hz.2.symm)

private theorem checked_iff {L : List (Triple i)} (hL : L.Nodup) :
    Checked i (L.map values) ↔ WellFormed i ∧
      (∀ x, (L.toFinset.filter fun t => t.1 = x).card = 1) ∧
      (∀ y, (L.toFinset.filter fun t => t.2.1 = y).card = 1) ∧
      (∀ w, (L.toFinset.filter fun t => t.2.2 = w).card = 1) ∧
      ∑ t ∈ L.toFinset, cost i t ≤ i.2.2.2.2 := by
  rw [fibres_iff Prod.fst hL, fibres_iff (fun t => t.2.1) hL, fibres_iff (fun t => t.2.2) hL,
    List.sum_toFinset _ hL]
  simp only [Checked, Axis, List.length_map, List.map_map, List.forall_mem_map]
  simp [values, price, cost, Function.comp_def]

private theorem sound {T : List Entry} (h : Checked i T) :
    WellFormed i ∧ ThreeDimensionalAssignmentFeasible i := by
  have ⟨_, ⟨_, nx, bx⟩, ⟨_, _, by'⟩, ⟨_, _, bz⟩, _⟩ := h
  obtain ⟨L, rfl⟩ : ∃ L : List (Triple i), L.map values = T :=
    ⟨T.attach.map fun e => (⟨e.1.1, bx _ e.2⟩, ⟨e.1.2.1, by' _ e.2⟩, ⟨e.1.2.2, bz _ e.2⟩), by
      rw [List.map_map]; exact T.attach_map_subtype_val⟩
  exact ((checked_iff (nx.of_map _).of_map).mp h).imp_right fun h => ⟨_, h⟩

private theorem complete (hw : WellFormed i) (hf : ThreeDimensionalAssignmentFeasible i) :
    ∃ T, Checked i T := by
  obtain ⟨A, hA⟩ := hf
  exact ⟨A.toList.map values, (checked_iff A.nodup_toList).mpr ⟨hw, by simpa using hA⟩⟩

/-! ### A bound in terms of the encoded instance length -/

private theorem short {T : List Entry} (h : Checked i T) :
    (bitEncode T).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨hw, ⟨hl, -, hx⟩, ⟨-, -, hy⟩, ⟨-, -, hz⟩, -⟩ := h
  have hr := hw.1 ▸ PolyRaw.length_le_encode_list i.2.2.2.1
  generalize hN : (bitEncode i).length = N
  simp only [PolyRaw.length_encode_prod] at hN
  refine (PolyRaw.length_encode_list_le T N fun e he => ?_).trans
    (Nat.mul_le_mul_right _ (by omega))
  have h₁ := PolyRaw.length_encode_nat_mono (hx e he).le
  have h₂ := PolyRaw.length_encode_nat_mono (hy e he).le
  have h₃ := PolyRaw.length_encode_nat_mono (hz e he).le
  simp only [PolyRaw.length_encode_prod] at h₁ h₂ h₃ ⊢
  omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyChecked : PolyRaw fun q : ThreeDimensionalAssignmentInstance × List Entry =>
    decide (Checked q.1 q.2) := by
  simp only [Checked, WellFormed, Axis, price, ← List.dedup_eq_self, Bool.decide_and,
    List.decide_forall_mem]
  fun_prop

/-- **3-DIMENSIONAL ASSIGNMENT belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem threeDimensionalAssignment_mem_NP :
    threeDimensionalAssignmentDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (α := ThreeDimensionalAssignmentInstance) (β := List Entry)
    (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list (polyCanonical_list cn))) cn))))
    (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list (polyDecodable_list dn))) dn))))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
    (P := fun i => WellFormed i ∧ ThreeDimensionalAssignmentFeasible i) (fun x => ?_) polyChecked
    (fun _ _ h => sound (of_decide_eq_true h)) (Polynomial.X * (2 * Polynomial.X + 1))
    fun i h => ?_
  · cases h : bitDecode (α := ThreeDimensionalAssignmentInstance) x <;>
      simp [threeDimensionalAssignmentDec, h]
  · obtain ⟨T, hT⟩ := complete h.1 h.2
    exact ⟨T, decide_eq_true hT, by simpa using short hT⟩

end MetaMathlibExt.Complexity.NPComplete.ThreeDimensionalAssignment
