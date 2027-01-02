/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelaysDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Data.List.OfFn
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Unit open shop with symmetric transportation delays belongs to NP

The verifier reads a table of start times, taking missing entries as zero. It enumerates
machines by the rows of the delay matrix and jobs by the rows of the task matrix, so even on
malformed instances it never loops up to a binary input number. For each well-formed instance
that admits a feasible schedule, `complete` constructs a table that passes the check and has
encoded length at most $n(2n(2n+1)+1)$, where $n$ is the canonical encoding length of the instance.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le length_bitEncode_prod)
open NoWaitFlowShopScheduling (taskLength)

private abbrev Shop := UnitOpenShopSymmetricTransportationDelaysInstance
private abbrev Certificate := List (List ℕ)

private def cell (s : List (List ℕ)) (j p : ℕ) := (s.getD j []).getD p 0

private def accepts (i : Shop) (s : Certificate) : Prop :=
  let machines := List.range i.2.length
  let jobs := List.range i.1.2.1.length
  NoWaitFlowShopScheduling.WellFormed i.1 ∧ (∀ row ∈ i.1.2.1, ∀ t ∈ row, t = 1) ∧
    i.2.length = i.1.1 ∧ (∀ row ∈ i.2, row.length = i.1.1) ∧
    (∀ p ∈ machines, ∀ q ∈ machines, cell i.2 p q = cell i.2 q p) ∧
    (∀ p ∈ machines, cell i.2 p p = 0) ∧
    (∀ p ∈ machines, ∀ j ∈ jobs, ∀ k ∈ jobs, cell s j p = cell s k p → j = k) ∧
    (∀ p ∈ machines, ∀ j ∈ jobs, cell s j p + 1 ≤ i.1.2.2) ∧
    ∀ j ∈ jobs, ∀ p ∈ machines, ∀ q ∈ machines, p ≠ q → cell s j p ≤ cell s j q →
      cell s j p + 1 + cell i.2 p q ≤ cell s j q

local instance instDecidableAccepts (i : Shop) (s : Certificate) : Decidable (accepts i s) := by
  unfold accepts NoWaitFlowShopScheduling.WellFormed
  infer_instance

attribute [local fun_prop] PolyRaw.le

private theorem polyAccepts : PolyRaw (fun z : Shop × Certificate => decide (accepts z.1 z.2)) := by
  unfold instDecidableAccepts accepts NoWaitFlowShopScheduling.WellFormed cell
  simp only [Bool.decide_and, List.decide_forall_mem, ne_eq, decide_implies, dite_eq_ite, ite_not]
  fun_prop

private theorem accepts_iff {i : Shop} {s : Certificate}
    (σ : Fin i.1.1 → Fin i.1.2.1.length → ℕ) (read : ∀ p j, σ p j = cell s j p) :
    accepts i s ↔ WellFormed i ∧ (∀ p, Function.Injective (σ p)) ∧
      (∀ p j, σ p j + 1 ≤ i.1.2.2) ∧
      ∀ j p q, p ≠ q → σ p j ≤ σ q j → σ p j + 1 + delay i p q ≤ σ q j := by
  by_cases hm : i.2.length = i.1.1
  · simp only [accepts, WellFormed, hm, List.mem_range, Function.Injective, read, delay,
      cell, Fin.forall_iff, ne_eq, Fin.mk.injEq, and_assoc]
  · simp [accepts, WellFormed, hm]

private theorem task_one {i : Shop} (h : WellFormed i) (p : Fin i.1.1) (j : Fin i.1.2.1.length) :
    taskLength i.1 p j = 1 := by
  have hj := i.1.2.1.get_mem j
  have hp : p.val < (i.1.2.1.get j).length := by rw [h.1.2.1 _ hj]; exact p.isLt
  unfold taskLength
  rw [List.getD_eq_getElem _ _ hp]
  exact h.2.1 _ hj _ (List.getElem_mem hp)

private theorem sound {i : Shop} {s : Certificate} (h : accepts i s) :
    WellFormed i ∧ UnitOpenShopSymmetricTransportationDelaysFeasible i := by
  let σ := fun (p : Fin i.1.1) (j : Fin i.1.2.1.length) => cell s j p
  obtain ⟨hw, hinj, hfin, gap⟩ := (accepts_iff σ (fun _ _ => rfl)).mp h
  refine ⟨hw, σ, ⟨hinj, ?_, ?_, ?_⟩, ?_⟩
  · intro p j k hlt
    rw [task_one hw]
    exact hlt
  · intro j p q hpq
    rw [Set.Ico_disjoint_Ico, task_one hw, task_one hw]
    rcases le_total (σ p j) (σ q j) with hle | hle
    · have := gap j p q hpq hle
      omega
    · have := gap j q p hpq.symm hle
      omega
  · intro p j
    rw [task_one hw]
    exact hfin p j
  · intro j p q
    rw [task_one hw]
    exact gap j p q

private noncomputable def budget : Polynomial ℕ :=
  let n := Polynomial.X
  n * (2 * (n * (2 * n + 1)) + 1)

private theorem complete {i : Shop} (hw : WellFormed i)
    (hf : UnitOpenShopSymmetricTransportationDelaysFeasible i) :
    ∃ s, accepts i s ∧ (bitEncode s).length ≤ budget.eval (bitEncode i).length := by
  obtain ⟨σ, hs, hd⟩ := hf
  let s := List.ofFn fun j => List.ofFn fun p => σ p j
  refine ⟨s, (accepts_iff σ ?_).mpr ?_, ?_⟩
  · intro p j
    simp [cell, s, p.isLt, j.isLt]
  · have hfin := hs.2.2.2
    simp only [task_one hw] at hfin hd
    exact ⟨hw, hs.1, hfin, hd⟩
  let n := (bitEncode i).length
  obtain ⟨hm, hj, hD⟩ : i.1.1 ≤ n ∧ i.1.2.1.length ≤ n ∧ i.1.2.2.size ≤ n := by
    have hrows := PolyRaw.length_le_encode_list i.2
    rw [hw.2.2.1] at hrows
    have hjobs := PolyRaw.length_le_encode_list i.1.2.1
    simp only [n, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  simp only [budget, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  refine (length_bitEncode_list_le (l := s) (m := n * (2 * n + 1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa [s] using hj))
  intro row hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  refine (list_nat_encode_length_le _ n ?_).trans (Nat.mul_le_mul_right _ (by simpa using hm))
  intro t ht
  obtain ⟨p, rfl⟩ := List.mem_ofFn.mp ht
  exact (Nat.size_le_size (Nat.le_of_add_right_le (hs.2.2.2 p j))).trans hD

/-- **OPEN SHOP WITH TRANSPORTATION DELAYS `O|p_ij=1;t_kl=t_lk|C_max` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopSymmetricTransportationDelays_mem_NP :
    unitOpenShopSymmetricTransportationDelaysDec ∈ Cslib.Complexity.NP := by
  have rows := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have rows' := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  have hi : PolyCanonical Shop := polyCanonical_prod (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod rows polyCanonical_nat)) rows
  have hi' : PolyDecodable Shop := polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod rows' polyDecodable_nat)) rows'
  refine mem_NP_of_polyRaw hi hi' rows rows'
    (P := fun i => WellFormed i ∧ UnitOpenShopSymmetricTransportationDelaysFeasible i)
    (fun x => ?_) polyAccepts (fun _ _ h => sound (of_decide_eq_true h)) budget ?_
  · cases hx : bitDecode (α := Shop) x <;> simp [unitOpenShopSymmetricTransportationDelaysDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨s, ha, hl⟩ := complete hw hf
    exact ⟨s, decide_eq_true ha, hl⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopSymmetricTransportationDelays
