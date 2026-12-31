/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.ChainOfFn

/-!
# Membership in NP for the unit-time multiprocessor-task job shop on two processors

The certificate decorates each task of the input with its start time. The verifier checks
that the instance is well formed and that erasing the times recovers the input jobs, including
repeated jobs and repeated processors. Start times must lie below the makespan bound and
increase strictly within each job. Between jobs every pair of simultaneous tasks must have
disjoint processor lists. The verifier compares pairs of tasks without enumerating time slots.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan

open MetaMathlibExt BitstringEncoding
open UnitMultiPurposeJobShopMakespan (UnitMultiPurposeJobShopInstance Operation eligible
  IsMPMInstance)
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Entry := ℕ × List ℕ
private abbrev Row := List Entry
private abbrev Certificate := List Row

/-! ### Relating a decorated list of jobs to a schedule -/

private def certificate (i : UnitMultiPurposeJobShopInstance) (σ : Operation i → ℕ) : Certificate :=
  List.ofFn fun j => List.ofFn fun k => (σ ⟨j, k⟩, eligible i ⟨j, k⟩)

private theorem erase_iff (i : UnitMultiPurposeJobShopInstance) (C : Certificate) :
    C.map (List.map Prod.snd) = i.2.1 ↔ ∃ σ, C = certificate i σ := by
  constructor
  · obtain ⟨m, jobs, K⟩ := i
    change C.map (List.map Prod.snd) = jobs → _
    rintro rfl
    refine ⟨fun t => (((C.getD t.1.val []).getD t.2.val (0, [])).1), ?_⟩
    apply List.ext_getElem (by simp [certificate])
    intro j hj hj'
    simp only [certificate, List.getElem_ofFn]
    apply List.ext_getElem (by simp [List.get_eq_getElem])
    intro k hk hk'
    simp [eligible, List.get_eq_getElem, hj]
  · rintro ⟨σ, rfl⟩
    simp only [certificate, List.map_ofFn, Function.comp_def, eligible, List.ofFn_get]

private def Fits (K : ℕ) (C : Certificate) : Prop :=
  (∀ r ∈ C, (∀ e ∈ r, e.1 < K) ∧ r.Pairwise (fun a b => a.1 < b.1)) ∧
    C.Pairwise fun r s => ∀ a ∈ r, ∀ b ∈ s, ∀ M ∈ a.2, ∀ N ∈ b.2, M = N → a.1 ≠ b.1

private theorem fits_iff (i : UnitMultiPurposeJobShopInstance) (σ : Operation i → ℕ) :
    Fits i.2.2 (certificate i σ) ↔ IsUnitMPTSchedule i σ ∧
      ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
        σ ⟨j, k⟩ + 1 ≤ i.2.2 := by
  simp only [Fits, certificate, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
  constructor
  · rintro ⟨hrow, hcross⟩
    refine ⟨⟨?_, fun j k k' hk => (hrow j).2 (show k < k' by rw [Fin.lt_def, hk]; omega)⟩,
      fun j k _ => (hrow j).1 k⟩
    rintro ⟨j, k⟩ ⟨j', k'⟩ hne ⟨M, hm, hm'⟩
    rcases lt_trichotomy j j' with hj | rfl | hj
    · exact hcross hj k k' M hm M hm' rfl
    · exact fun he => hne (by rw [show k = k' from
        (show StrictMono (fun l => σ ⟨j, l⟩) from (hrow j).2).injective he])
    · exact Ne.symm (hcross hj k' k M hm' M hm rfl)
  · rintro ⟨⟨hdis, hstep⟩, hlast⟩
    constructor
    · intro j
      have hs : StrictMono (fun k => σ ⟨j, k⟩) := by
        apply List.pairwise_ofFn (R := (· < ·)) (f := fun k => σ ⟨j, k⟩) |>.mp
        rw [← List.isChain_iff_pairwise, List.isChain_ofFn]
        exact fun k hk => hstep j _ _ rfl
      refine ⟨fun k => ?_, hs⟩
      have hk := k.isLt
      let z : Fin (i.2.1.get j).length := ⟨(i.2.1.get j).length - 1, by omega⟩
      have hkz : k ≤ z := Nat.le_sub_one_of_lt hk
      exact lt_of_le_of_lt (hs.monotone hkz) (hlast j z (Nat.sub_add_cancel (by omega)))
    · intro j j' hj k k' M hm N hn he
      subst N
      exact hdis ⟨j, k⟩ ⟨j', k'⟩ (fun h => hj.ne (congrArg Sigma.fst h)) ⟨M, hm, hn⟩

/-! ### The verifier on decoded instances and certificates -/

private def check (i : UnitMultiPurposeJobShopInstance) (C : Certificate) : Bool :=
  @decide (WellFormed i ∧ C.map (List.map Prod.snd) = i.2.1 ∧ Fits i.2.2 C)
    (by unfold WellFormed IsMPMInstance Fits; infer_instance)

attribute [local fun_prop] PolyRaw.le

@[local fun_prop]
private theorem pairwise {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {R : β → β → Prop} [DecidableRel R] (hl : PolyRaw l)
    (hR : PolyRaw (fun p : (α × β) × β => decide (R p.1.2 p.2))) :
    PolyRaw (fun z => decide ((l z).Pairwise R)) := by
  simpa only [decide_eq_true_eq] using
    PolyRaw.listPairwise (R := fun _ a b => decide (R a b)) hl hR

private theorem polyCheck :
    PolyRaw (fun z : UnitMultiPurposeJobShopInstance × Certificate => check z.1 z.2) := by
  simp only [check, WellFormed, IsMPMInstance, Fits, Bool.decide_and, List.decide_forall_mem,
    ne_eq, decide_not]
  refine PolyRaw.and_comp (by fun_prop) (PolyRaw.and_comp (by fun_prop) ?_)
  refine PolyRaw.and_comp (by fun_prop) ?_
  apply pairwise (by fun_prop)
  simp only [List.decide_forall_mem, ← not_and, decide_not, Bool.decide_and]
  fun_prop

/-! ### Size of the certificate constructed from a schedule -/

open PolyRaw in
private theorem short {i : UnitMultiPurposeJobShopInstance} {σ : Operation i → ℕ}
    (h : Fits i.2.2 (certificate i σ)) :
    let n := (bitEncode i).length
    (bitEncode (certificate i σ)).length ≤ n * (2 * (n * (2 * (3 * n + 1) + 1)) + 1) := by
  intro n
  have hj : (bitEncode i.2.1).length ≤ n :=
    (length_encode_fst_le i.2).trans (length_encode_snd_le i)
  have hd : (bitEncode i.2.2).length ≤ n :=
    (length_encode_snd_le i.2).trans (length_encode_snd_le i)
  have hb := h.1
  simp only [certificate, List.forall_mem_ofFn_iff] at hb
  -- The schedule gives at most n rows of at most n tasks each. Each task uses at most
  -- 2n + 1 bits for its framed start time and at most n for its copied processor list.
  unfold certificate
  refine (length_encode_list_le _ (n * (2 * (3 * n + 1) + 1)) ?_).trans
    (Nat.mul_le_mul_right _ ?_)
  · rw [List.forall_mem_ofFn_iff]
    intro j
    have hr := (length_encode_mem_le (List.get_mem i.2.1 j)).trans hj
    refine (length_encode_list_le _ (3 * n + 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
    · rw [List.forall_mem_ofFn_iff]
      intro k
      have hμ := (length_encode_mem_le (List.get_mem (i.2.1.get j) k)).trans hr
      have ht := (length_encode_nat_mono ((hb j).1 k).le).trans hd
      rw [length_encode_prod]
      simp only [eligible]
      omega
    · rw [List.length_ofFn]
      exact (length_le_encode_list _).trans hr
  · rw [List.length_ofFn]
    exact (length_le_encode_list _).trans hj

/-- **MULTIPROCESSOR-TASK JOB SHOP `JMPT2|p_ij=1|C_max` belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem unitMultiprocessorTaskJobShopMakespan_mem_NP :
    unitMultiprocessorTaskJobShopMakespanDec ∈ Cslib.Complexity.NP := by
  have hcμ := polyCanonical_list polyCanonical_nat
  have hdμ := polyDecodable_list polyDecodable_nat
  open Polynomial in
    refine mem_NP_of_polyRaw (α := UnitMultiPurposeJobShopInstance) (β := Certificate)
      (polyCanonical_prod polyCanonical_nat
        (polyCanonical_prod (polyCanonical_list (polyCanonical_list hcμ)) polyCanonical_nat))
      (polyDecodable_prod polyDecodable_nat
        (polyDecodable_prod (polyDecodable_list (polyDecodable_list hdμ)) polyDecodable_nat))
      (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat hcμ)))
      (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat hdμ)))
      (P := fun i => WellFormed i ∧ UnitMultiprocessorTaskJobShopMakespanFeasible i)
      ?_ polyCheck ?_ (X * (C 2 * (X * (C 2 * (C 3 * X + 1) + 1)) + 1)) ?_
  · intro x
    cases hx : bitDecode (α := UnitMultiPurposeJobShopInstance) x <;>
      simp [unitMultiprocessorTaskJobShopMakespanDec, hx]
  · intro i C hc
    simp only [check, decide_eq_true_eq] at hc
    obtain ⟨hw, he, hf⟩ := hc
    obtain ⟨σ, rfl⟩ := (erase_iff i C).mp he
    exact ⟨hw, σ, (fits_iff i σ).mp hf⟩
  · rintro i ⟨hw, σ, hs⟩
    have hf := (fits_iff i σ).mpr hs
    refine ⟨certificate i σ, ?_, by simpa using short hf⟩
    simp only [check, decide_eq_true_eq]
    exact ⟨hw, (erase_iff i _).mpr ⟨σ, rfl⟩, hf⟩

end MetaMathlibExt.Complexity.NPComplete.UnitMultiprocessorTaskJobShopMakespan
