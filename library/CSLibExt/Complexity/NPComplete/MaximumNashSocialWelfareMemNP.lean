/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumNashSocialWelfareDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin

/-!
# MAXIMUM NASH SOCIAL WELFARE belongs to NP

The verifier checks that there is at least one agent, that each row has one value per good
and that the certificate names one valid owner per good. It sums each agent's values for the
goods assigned to that agent and checks that the product of the sums reaches the target.
The loops range over the rows and the owner list, not the binary count of goods.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private def welfare (rows : List (List ℕ)) (owners : List ℕ) : ℕ :=
  (rows.zipIdx.map fun (row, a) =>
    (owners.zipIdx.map fun (owner, r) => if owner = a then row.getD r 0 else 0).sum).prod

private theorem welfare_eq (i : MaximumNashSocialWelfareInstance) (f : Fin i.1 → Fin i.2.1.length) :
    welfare i.2.1 (List.ofFn fun r => (f r).val) = ∏ a, utility i f a := by
  rw [welfare, ← List.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  intro a ha ha'
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn, utility,
    Finset.sum_filter]
  rw [← List.sum_ofFn]
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  intro r hr hr'
  simp [List.getElem_zipIdx, Fin.ext_iff]

private def checkAllocation (i : MaximumNashSocialWelfareInstance) (b : List ℕ) : Bool :=
  decide (0 < i.2.1.length) && i.2.1.all (fun row => decide (row.length = i.1)) &&
    decide (b.length = i.1) && b.all (fun j => decide (j < i.2.1.length)) &&
    decide (i.2.2 ≤ welfare i.2.1 b)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listProd

private theorem polyCheck :
    PolyRaw (fun z : MaximumNashSocialWelfareInstance × List ℕ => checkAllocation z.1 z.2) := by
  unfold checkAllocation welfare
  fun_prop

private theorem checkAllocation_iff (i : MaximumNashSocialWelfareInstance) (b : List ℕ) :
    checkAllocation i b = true ↔ WellFormed i ∧ b.length = i.1 ∧ (∀ j ∈ b, j < i.2.1.length) ∧
      i.2.2 ≤ welfare i.2.1 b := by
  simp [checkAllocation, WellFormed, and_assoc]

private theorem allocation_of_list {m n : ℕ} {b : List ℕ} (hl : b.length = m)
    (hb : ∀ j ∈ b, j < n) : ∃ f : Fin m → Fin n, b = List.ofFn fun r => (f r).val := by
  subst m
  exact ⟨fun r => ⟨b.get r, hb _ (List.get_mem b r)⟩, (List.ofFn_get b).symm⟩

/-- **MAXIMUM NASH SOCIAL WELFARE with additive valuations belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem maximumNashSocialWelfare_mem_NP :
    maximumNashSocialWelfareDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list polyCanonical_nat
  have hd := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MaximumNashSocialWelfareFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list hc) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list hd) polyDecodable_nat))
    hc hd ?_ polyCheck ?_ (Polynomial.X * (2 * Polynomial.X + 1)) ?_
  · intro x
    cases h : bitDecode (α := MaximumNashSocialWelfareInstance) x <;>
      simp [maximumNashSocialWelfareDec, h]
  · intro i b hb
    obtain ⟨h, hl, hj, hp⟩ := (checkAllocation_iff i b).mp hb
    obtain ⟨f, rfl⟩ := allocation_of_list hl hj
    exact ⟨h, f, by rwa [welfare_eq] at hp⟩
  · rintro i ⟨h, f, hf⟩
    let b := List.ofFn fun r => (f r).val
    have hb : ∀ j ∈ b, j < i.2.1.length := by
      intro j hj
      obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hj
      exact (f r).isLt
    refine ⟨b, (checkAllocation_iff i b).mpr ⟨h, List.length_ofFn, hb, ?_⟩, ?_⟩
    · simpa only [b, welfare_eq] using hf
    have hm := (PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i)
    obtain ⟨row, hr⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp h.1)
    have hl : b.length ≤ (bitEncode i).length := by
      rw [List.length_ofFn, ← h.2 row hr]
      exact (PolyRaw.length_le_encode_list row).trans ((PolyRaw.length_encode_mem_le hr).trans hm)
    have hn := (PolyRaw.length_le_encode_list i.2.1).trans hm
    simpa using bounded_nat_list_encode_length_le b (bitEncode i).length hl
      (fun j hj => (hb j hj).trans_le hn)

end MetaMathlibExt.Complexity.NPComplete.MaximumNashSocialWelfare
