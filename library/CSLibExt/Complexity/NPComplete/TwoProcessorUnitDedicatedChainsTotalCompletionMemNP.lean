/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Membership in NP for two processors, dedicated unit tasks, chains and total completion time

The certificate gives binary completion times in task order. The verifier checks that there is one
positive time per task, that the times strictly increase along every arc, that distinct tasks with
equal times have no processor in common, and that the sum of the times is at most the given bound.
It also checks the conditions of a well-formed instance other than acyclicity, which the strictly
increasing times certify.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion

open TwoProcessorUnitDedicatedChainsMakespan (TwoProcessorUnitDedicatedChainsInstance WellFormed
  IsSchedule)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

-- The check of completion times `c` against an instance `((m, rows, K), arcs)`. Tasks are compared
-- by position, so tasks with equal processor sets are still told apart.
private def check (i : TwoProcessorUnitDedicatedChainsInstance) (c : List ℕ) : Bool :=
  decide (i.1.1 = 2 ∧ 0 < i.1.2.2 ∧ i.1.2.1.length = c.length ∧ c.sum ≤ i.1.2.2 ∧
    i.2.dedup = i.2) &&
  i.1.2.1.all (fun f => decide (0 < f.length ∧ f.dedup = f) && f.all fun k => decide (k < 2)) &&
  i.2.all (fun a => decide (a.1 < c.length ∧ a.2 < c.length ∧ c.getD a.1 0 < c.getD a.2 0) &&
    i.2.all fun b => !(decide (a.1 = b.1) || decide (a.2 = b.2)) || decide (a = b)) &&
  c.all (fun n => decide (0 < n)) &&
  (List.range i.1.2.1.length).all fun a => (List.range i.1.2.1.length).all fun b =>
    decide (a = b) || !decide (c.getD a 0 = c.getD b 0) ||
      (i.1.2.1.getD a []).all fun k => !decide (k ∈ i.1.2.1.getD b [])

-- The check is raw polynomial-time in the instance and the completion times.
private theorem polyCheck :
    PolyRaw fun z : TwoProcessorUnitDedicatedChainsInstance × List ℕ => check z.1 z.2 := by
  unfold check
  fun_prop

-- The completion times `s j + 1` pass the check exactly when the instance is well formed and `s` is
-- a schedule whose total completion time is at most the bound.
private theorem check_ofFn (i : TwoProcessorUnitDedicatedChainsInstance)
    (s : Fin i.1.2.1.length → ℕ) : check i (List.ofFn fun j => s j + 1) = true ↔
      WellFormed i ∧ IsSchedule i s ∧ ∑ j, (s j + 1) ≤ i.1.2.2 := by
  obtain ⟨⟨m, rows, K⟩, arcs⟩ := i
  have get (j : Fin rows.length) : (List.ofFn fun j => s j + 1).getD j 0 = s j + 1 := by simp
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
    decide_eq_false_iff_not, List.all_eq_true, List.dedup_eq_self, List.length_ofFn, List.sum_ofFn,
    List.mem_range, List.length_pos_iff, Bool.or_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨rfl, hK, -, hsum, hnd⟩, hrow⟩, harc⟩, -⟩, hc⟩
    have inc {a b : ℕ} (h : Relation.TransGen (fun i j => (i, j) ∈ arcs) a b) :
        (List.ofFn fun j => s j + 1).getD a 0 < (List.ofFn fun j => s j + 1).getD b 0 := by
      induction h with
      | single h => exact (harc _ h).1.2.2
      | tail _ h ih => exact ih.trans (harc _ h).1.2.2
    refine ⟨⟨⟨two_pos, fun f hf => ⟨(hrow f hf).1.1, (hrow f hf).1.2, (hrow f hf).2⟩, hK⟩, rfl, hnd,
      fun a ha => ⟨(harc a ha).1.1, (harc a ha).1.2.1⟩, fun a ha b hb e => ?_,
      fun a ha b hb e => ?_, fun _ h => (inc h).false⟩, ⟨?_, fun a b h => ?_⟩, hsum⟩
    · exact ((harc a ha).2 b hb).resolve_left fun h => h.1 e
    · exact ((harc a ha).2 b hb).resolve_left fun h => h.2 e
    · rintro a b hab ⟨k, hk, hk'⟩
      have := hc a a.2 b b.2
      simp only [get, List.getD_eq_get, Fin.val_inj, hab, false_or] at this
      have := this.resolve_right fun h => h k hk hk'
      omega
    · have := inc (.single h)
      rw [get, get] at this
      exact Nat.succ_le_of_lt (Nat.lt_of_succ_lt_succ this)
  · rintro ⟨⟨⟨-, hrow, hK⟩, rfl, hnd, hlt, hfst, hsnd, -⟩, ⟨hs, hprec⟩, hsum⟩
    refine ⟨⟨⟨⟨⟨rfl, hK, trivial, hsum, hnd⟩, fun f hf => ⟨⟨(hrow f hf).1, (hrow f hf).2.1⟩,
      (hrow f hf).2.2⟩⟩, fun a ha => ⟨⟨(hlt a ha).1, (hlt a ha).2, ?_⟩, fun b hb => ?_⟩⟩, ?_⟩,
      fun a ha b hb => ?_⟩
    · have := hprec ⟨a.1, (hlt a ha).1⟩ ⟨a.2, (hlt a ha).2⟩ ha
      rw [get ⟨a.1, (hlt a ha).1⟩, get ⟨a.2, (hlt a ha).2⟩]
      exact Nat.succ_lt_succ this
    · have := hfst a ha b hb
      have := hsnd a ha b hb
      tauto
    · simp
    · rw [get ⟨a, ha⟩, get ⟨b, hb⟩]
      by_contra! h
      obtain ⟨⟨hab, e⟩, k, hk, hk'⟩ := h
      have := hs ⟨a, ha⟩ ⟨b, hb⟩ (by simpa using hab)
        ⟨k, by simpa [ha] using hk, by simpa [hb] using hk'⟩
      omega

-- Every accepted list consists of positive completion times, one per task, so `check_ofFn` applies.
private theorem check_sound {i : TwoProcessorUnitDedicatedChainsInstance} {c : List ℕ}
    (h : check i c = true) :
    WellFormed i ∧ TwoProcessorUnitDedicatedChainsTotalCompletionFeasible i := by
  have h' := h
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h'
  obtain ⟨⟨⟨⟨⟨-, -, hn, -⟩, -⟩, -⟩, hp⟩, -⟩ := h'
  have hc : c = List.ofFn fun j : Fin i.1.2.1.length => c[j] - 1 + 1 :=
    List.ext_getElem (by simpa using hn.symm) fun k hk _ => by
      simpa using (Nat.sub_add_cancel (hp _ (List.getElem_mem hk))).symm
  rw [hc, check_ofFn] at h
  exact ⟨h.1, _, h.2⟩

-- If the sum of the completion times `s j + 1` is at most the bound of the instance, then the
-- encoding of their list has length at most `ℓ ^ 2`, where `ℓ` is the length of the encoding of the
-- instance.
private theorem length_certificate_le {i : TwoProcessorUnitDedicatedChainsInstance}
    {s : Fin i.1.2.1.length → ℕ} (hs : ∑ j, (s j + 1) ≤ i.1.2.2) :
    (bitEncode (List.ofFn fun j => s j + 1)).length ≤ (bitEncode i).length ^ 2 := by
  have hn := PolyRaw.length_le_encode_list i.1.2.1
  have hi : (bitEncode i).length = 2 * (2 * i.1.1.size + 1 +
      (2 * (bitEncode i.1.2.1).length + 1 + i.1.2.2.size)) + 1 + (bitEncode i.2).length := by
    simp [PolyRaw.encode_prod]
  rw [sq]
  refine (list_nat_encode_length_le _ i.1.2.2.size fun a ha => Nat.size_le_size ?_).trans
    (Nat.mul_le_mul (by simp; omega) (by omega))
  exact (List.le_sum_of_mem ha).trans (by rwa [List.sum_ofFn])

/-- **DEDICATED-PROCESSOR SCHEDULING `P2|chains;p_i=1;fix_i|ΣC_i` belongs to NP.** A yes-instance
has a polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorUnitDedicatedChainsTotalCompletion_mem_NP :
    twoProcessorUnitDedicatedChainsTotalCompletionDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod hc (polyCanonical_prod
      (polyCanonical_list (polyCanonical_list hc)) hc))
      (polyCanonical_list (polyCanonical_prod hc hc)))
    (polyDecodable_prod (polyDecodable_prod hd (polyDecodable_prod
      (polyDecodable_list (polyDecodable_list hd)) hd))
      (polyDecodable_list (polyDecodable_prod hd hd)))
    (polyCanonical_list hc) (polyDecodable_list hd)
    (P := fun i => WellFormed i ∧ TwoProcessorUnitDedicatedChainsTotalCompletionFeasible i)
    (fun x => ?_) polyCheck (fun _ _ => check_sound) (Polynomial.X ^ 2) ?_
  · unfold twoProcessorUnitDedicatedChainsTotalCompletionDec
    cases bitDecode (α := TwoProcessorUnitDedicatedChainsInstance) x <;> simp
  · rintro i ⟨hw, s, hs, hk⟩
    exact ⟨List.ofFn fun j => s j + 1, (check_ofFn i s).mpr ⟨hw, hs, hk⟩,
      by simpa using length_certificate_le hk⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorUnitDedicatedChainsTotalCompletion
