/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Single-server scheduling with equal processing times: NP membership for total completion time

The verifier requires a positive processing time and one machine bit and setup start time per
job in input order. It pairs these entries with the setup times, compares the sum of completion
times with the budget and checks each pair of jobs for server and machine conflicts.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SingleServerTwoMachinesEqualSetupMakespan (IsSingleServerSchedule)

private abbrev Instance := SingleServerTwoMachinesEqualProcessingTotalCompletionInstance

-- Comparing the intersection endpoints also handles an empty setup inside another setup.
private def compatible (p : ℕ) (a b : ℕ × Bool × ℕ) : Bool :=
  let u := a.2.2 + a.1
  let v := b.2.2 + b.1
  let start := max a.2.2 b.2.2
  decide (min u v ≤ start) &&
    (!decide (a.2.1 = b.2.1) || decide (min (u + p) (v + p) ≤ start))

private def verify (z : Instance × List (Bool × ℕ)) : Bool :=
  let jobs := z.1.2.1.zip z.2
  decide (0 < z.1.1) && decide (z.2.length = z.1.2.1.length) &&
    decide ((jobs.map fun a => a.2.2 + a.1 + z.1.1).sum ≤ z.1.2.2) &&
    decide (jobs.Pairwise fun a b => compatible z.1.1 a b = true)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem verify_poly : PolyRaw verify := by
  have jobs := PolyRaw.comp (f := fun z : Instance × List (Bool × ℕ) => (z.1.2.1, z.2))
    (by fun_prop) PolyRaw.zip
  unfold verify
  refine PolyRaw.and_comp (by fun_prop) ?_
  refine PolyRaw.listPairwise (R := fun z => compatible z.1.1) jobs ?_
  simp only [compatible, min_def, max_def]
  fun_prop

private theorem verify_iff (p K : ℕ) (s : List ℕ) (m : Fin s.length → Fin 2)
    (t : Fin s.length → ℕ) :
    verify ((p, s, K), List.ofFn fun j => (finTwoEquiv (m j), t j)) = true ↔
      0 < p ∧ (∑ j, (t j + s.get j + p)) ≤ K ∧ IsSingleServerSchedule s.get (fun _ => p) m t := by
  have jobs : s.zip (List.ofFn fun j => (finTwoEquiv (m j), t j)) =
      List.ofFn fun j => (s.get j, finTwoEquiv (m j), t j) := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [List.getElem_zip]
  simp only [verify, jobs, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn, and_true,
    List.map_ofFn, List.sum_ofFn, Function.comp_apply, List.pairwise_ofFn, compatible,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, finTwoEquiv.injective.eq_iff,
    or_iff_not_imp_left, not_not, and_assoc]
  simp only [← Set.Ico_disjoint_Ico, ← Finset.coe_Ico, Finset.disjoint_coe]
  refine and_congr_right' (and_congr_right' ⟨fun h => ⟨?_, ?_⟩, ?_⟩)
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (h hlt).1
    · exact (h hgt).1.symm
  · intro i j hij hm
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (h hlt).2 hm
    · exact ((h hgt).2 hm.symm).symm
  · rintro ⟨hs, hm⟩ i j hij
    exact ⟨hs i j hij.ne, hm i j hij.ne⟩

private theorem table_length {p K : ℕ} {s : List ℕ} (m : Fin s.length → Fin 2)
    (t : Fin s.length → ℕ) (hk : (∑ j, (t j + s.get j + p)) ≤ K) :
    let n := (bitEncode (p, s, K)).length
    (bitEncode (List.ofFn fun j => (finTwoEquiv (m j), t j))).length ≤ n * (2 * n + 7) := by
  intro n
  have hs : s.length ≤ n := (PolyRaw.length_le_encode_list s).trans
    ((PolyRaw.length_encode_fst_le (s, K)).trans (PolyRaw.length_encode_snd_le (p, s, K)))
  have hK : (bitEncode K).length ≤ n := (PolyRaw.length_encode_snd_le (s, K)).trans
    (PolyRaw.length_encode_snd_le (p, s, K))
  refine (PolyRaw.length_encode_list_le _ (n + 3) ?_).trans (Nat.mul_le_mul ?_ ?_)
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    have hc : t j + s.get j + p ≤ K :=
      (Finset.single_le_sum (f := fun i => t i + s.get i + p) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)).trans hk
    have ht := (PolyRaw.length_encode_nat_mono (show t j ≤ K by omega)).trans hK
    rw [PolyRaw.length_encode_prod, PolyRaw.encode_bool]
    simp only [List.length_cons, List.length_nil]
    omega
  · rwa [List.length_ofFn]
  · omega

/-- **TWO PARALLEL MACHINES WITH A SINGLE SERVER, equal processing times, total completion time
(`P2;S1|p_i=p|ΣC_i`) belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem singleServerTwoMachinesEqualProcessingTotalCompletion_mem_NP :
    singleServerTwoMachinesEqualProcessingTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  refine mem_NP_of_polyRaw (P := fun i : Instance => WellFormed i ∧
    SingleServerTwoMachinesEqualProcessingTotalCompletionFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
    (polyCanonical_list (polyCanonical_prod polyCanonical_bool polyCanonical_nat))
    (polyDecodable_list (polyDecodable_prod polyDecodable_bool polyDecodable_nat))
    ?_ verify_poly ?_ (Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 7)) ?_
  · intro x
    cases h : bitDecode (α := Instance) x <;>
      simp [singleServerTwoMachinesEqualProcessingTotalCompletionDec, h]
  · rintro ⟨p, s, K⟩ w hw
    have hl : w.length = s.length := by
      simp only [verify, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact hw.1.1.2
    let row (j : Fin s.length) := w.get (j.cast hl.symm)
    let m j := finTwoEquiv.symm (row j).1
    let t j := (row j).2
    have he : w = List.ofFn fun j => (finTwoEquiv (m j), t j) := by
      apply List.ext_getElem (by simp [hl])
      intro i hi hj
      simp [m, t, row]
    rw [he, verify_iff] at hw
    exact ⟨hw.1, m, t, hw.2.2, hw.2.1⟩
  · rintro ⟨p, s, K⟩ ⟨hp, m, t, hs, hk⟩
    exact ⟨_, (verify_iff p K s m t).mpr ⟨hp, hk, hs⟩, by simpa using table_length m t hk⟩

end MetaMathlibExt.Complexity.NPComplete.SingleServerTwoMachinesEqualProcessingTotalCompletion
