/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MonroeApprovalDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fintype.Fin

/-!
# MONROE MULTIWINNER (approval misrepresentation) belongs to NP

* `monroeApproval_mem_NP`: MONROE MULTIWINNER (approval misrepresentation) belongs to NP.
  A certificate lists the representative of each voter; the committee is the set of its entries,
  and the size of a member's group is the number of times the member occurs. The check is a test
  on decoded values, and `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` turns it into
  membership in NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MonroeApproval

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- The check of a list `W` of natural numbers, the representatives of the voters in order, against
an instance with `m` candidates, `n` voters, committee size `k` and misrepresentation bound `R`.
The instance is well-formed. The list `W` has `n` entries, all below `m`, with exactly `k`
different values. Each entry occurs at least `⌊n/k⌋` and at most `⌈n/k⌉` times, and at most `R`
voters do not approve their entry. -/
private def Valid (i : MonroeApprovalInstance) (W : List ℕ) : Prop :=
  WellFormed i ∧ W.length = i.2.1.length ∧ (∀ c ∈ W, c < i.1) ∧ W.dedup.length = i.2.2.1 ∧
    (∀ c ∈ W, i.2.1.length / i.2.2.1 ≤ W.count c ∧
      W.count c ≤ (i.2.1.length + i.2.2.1 - 1) / i.2.2.1) ∧
    (i.2.1.zip W).countP (fun p => !p.1.getD p.2 false) ≤ i.2.2.2

/-- For an instance with `n` voters, committee size `k` and misrepresentation bound `R`, the values
of an assignment `w` pass the check exactly when the instance is well-formed, `w` takes `k`
different values, each of them on at least `⌊n/k⌋` and at most `⌈n/k⌉` voters, and the total
misrepresentation of `w` is at most `R`. -/
private theorem valid_ofFn {i : MonroeApprovalInstance} (w : Fin i.2.1.length → Fin i.1) :
    Valid i (List.ofFn fun v => (w v : ℕ)) ↔ WellFormed i ∧ (Finset.univ.image w).card = i.2.2.1 ∧
      (∀ v, i.2.1.length / i.2.2.1 ≤ (assigned i w (w v)).card ∧
        (assigned i w (w v)).card ≤ (i.2.1.length + i.2.2.1 - 1) / i.2.2.1) ∧
      misrepresentation i w ≤ i.2.2.2 := by
  have hk : (List.ofFn fun v => (w v : ℕ)).dedup.length = (Finset.univ.image w).card := by
    rw [← List.card_toFinset, ← Finset.card_map Fin.valEmbedding]
    congr 1
    ext c
    simp
  have hz : i.2.1.zip (List.ofFn fun v => (w v : ℕ)) =
      List.ofFn fun v => (i.2.1.get v, (w v : ℕ)) := List.ext_getElem (by simp) (by simp)
  simp [Valid, assigned, misrepresentation, hk, hz, Fin.val_inj]

/-- **Soundness.** A list that passes the check gives a well-formed instance with a committee and
an assignment that meet the Monroe criterion within the bound. -/
private theorem sound {i : MonroeApprovalInstance} {W : List ℕ} (h : Valid i W) :
    WellFormed i ∧ MonroeApprovalFeasible i := by
  obtain ⟨w, rfl⟩ : ∃ w : Fin i.2.1.length → Fin i.1, W = List.ofFn fun v => (w v : ℕ) :=
    ⟨fun v => ⟨W[v]'(v.2.trans_eq h.2.1.symm), h.2.2.1 _ (List.getElem_mem _)⟩,
      List.ext_getElem (by simp [h.2.1]) (by simp)⟩
  obtain ⟨hwf, hk, hs, hR⟩ := (valid_ofFn w).mp h
  exact ⟨hwf, _, hk, w, by simp, by simp, by simpa using hs, hR⟩

/-- **Completeness.** For a well-formed instance with a committee and an assignment that meet the
Monroe criterion within the bound, some list passes the check and has encoded length at most
`ℓ (2 ℓ + 1)`, where `ℓ` is the encoded length of the instance. -/
private theorem complete {i : MonroeApprovalInstance} (hwf : WellFormed i)
    (h : MonroeApprovalFeasible i) :
    ∃ W, Valid i W ∧
      (bitEncode W).length ≤ (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  obtain ⟨C, hC, w, h₁, h₂, hs, hR⟩ := h
  obtain rfl : Finset.univ.image w = C := by
    ext c
    simpa using ⟨fun ⟨v, hv⟩ => hv ▸ h₁ v, h₂ c⟩
  refine ⟨_, (valid_ofFn w).mpr ⟨hwf, hC, fun v => hs _ (h₁ v), hR⟩, ?_⟩
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun c hc => ?_).trans ?_
  · obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hc
    exact (PolyRaw.length_encode_nat_mono (w v).2.le).trans (PolyRaw.length_encode_fst_le i)
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul_right _ ((PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)))

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

/-- **MONROE MULTIWINNER (approval misrepresentation) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem monroeApproval_mem_NP :
    monroeApprovalDec ∈ Cslib.Complexity.NP := by
  classical
  have test : PolyRaw fun p : MonroeApprovalInstance × List ℕ => decide (Valid p.1 p.2) := by
    simp only [Valid, WellFormed, List.count, List.countP_eq_length_filter, beq_eq_decide,
      ↓List.decide_forall_mem, Bool.decide_and]
    fun_prop
  have q := polyCanonical_nat
  have q' := polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MonroeApprovalFeasible i)
    (polyCanonical_prod q (polyCanonical_prod (polyCanonical_list
      (polyCanonical_list polyCanonical_bool)) (polyCanonical_prod q q)))
    (polyDecodable_prod q' (polyDecodable_prod (polyDecodable_list
      (polyDecodable_list polyDecodable_bool)) (polyDecodable_prod q' q')))
    (polyCanonical_list q) (polyDecodable_list q') (fun x => ?_) test
    (fun _ _ h => sound (of_decide_eq_true h))
    (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · unfold monroeApprovalDec
    cases bitDecode (α := MonroeApprovalInstance) x <;> simp
  · rintro i ⟨hwf, h⟩
    obtain ⟨W, hW, hlen⟩ := complete hwf h
    exact ⟨W, decide_eq_true hW, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.MonroeApproval
