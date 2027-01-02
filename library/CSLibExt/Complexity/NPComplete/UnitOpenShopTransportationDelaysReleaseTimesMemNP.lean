/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# NP membership for the two-machine unit open shop with delays and release dates

A certificate lists, job by job, the start times of the two operations. The verifier checks that
there is one pair of start times per job, that every job respects its release date and its delay,
that the start times on each machine are distinct, and that the total completion time is at most
the bound. Every start time of a schedule meeting the bound is below it, so a yes-instance has an
accepted certificate whose encoded length is at most quadratic in that of the instance.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

open UnitFlowShopTransportationDelaysReleaseTimes
  (UnitFlowShopTransportationDelaysReleaseTimesInstance Job releaseDate delay WellFormed)
open UnitOpenShopTransportationDelays (IsUnitOpenShopScheduleWithDelays)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := UnitFlowShopTransportationDelaysReleaseTimesInstance

-- A certificate lists the start times on machines 0 and 1 of each job.
private def check (z : Instance × List (ℕ × ℕ)) : Bool :=
  decide (z.1.1.length = z.2.length) &&
    ((z.1.1.zip z.2).all fun q =>
      decide (q.1.1 ≤ q.2.1) && decide (q.1.1 ≤ q.2.2) &&
        (decide (q.2.1 + 1 + q.1.2 ≤ q.2.2) || decide (q.2.2 + 1 + q.1.2 ≤ q.2.1))) &&
    decide (z.2.map Prod.fst).Nodup && decide (z.2.map Prod.snd).Nodup &&
    decide ((z.2.map fun s => max s.1 s.2 + 1).sum ≤ z.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.zip PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  simp only [← List.dedup_eq_self, max_def]
  fun_prop

-- The check of the start times of `σ` says that `σ` is a schedule meeting the bound.
private theorem check_ofFn (i : Instance) (σ : Fin 2 → Job i → ℕ) :
    check (i, List.ofFn fun j => (σ 0 j, σ 1 j)) = true ↔
      IsUnitOpenShopScheduleWithDelays (delay i) σ ∧ (∀ m j, releaseDate i j ≤ σ m j) ∧
        ∑ j, (max (σ 0 j) (σ 1 j) + 1) ≤ i.2 := by
  have hz : i.1.zip (List.ofFn fun j => (σ 0 j, σ 1 j)) =
      List.ofFn fun j => (i.1.get j, σ 0 j, σ 1 j) :=
    List.ext_getElem (by simp) fun j _ _ => by simp [List.getElem_zip]
  simp only [check, hz, List.length_ofFn, List.map_ofFn, List.nodup_ofFn, List.sum_ofFn,
    List.all_eq_true, List.forall_mem_ofFn_iff, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, true_and, Fin.forall_fin_two, Function.comp_def]
  constructor
  · rintro ⟨⟨⟨hj, h0⟩, h1⟩, hK⟩
    refine ⟨⟨⟨Fin.forall_fin_two.mpr ⟨h0, h1⟩, fun j m m' he => ?_,
      fun _ _ hp => absurd hp List.not_mem_nil⟩, fun j => (hj j).2⟩,
      ⟨fun j => (hj j).1.1, fun j => (hj j).1.2⟩, hK⟩
    have := (hj j).2
    fin_cases m <;> fin_cases m' <;> simp at he ⊢ <;> omega
  · rintro ⟨⟨⟨hm, -⟩, hd⟩, ⟨h0, h1⟩, hK⟩
    exact ⟨⟨⟨fun j => ⟨⟨h0 j, h1 j⟩, hd j⟩, hm 0⟩, hm 1⟩, hK⟩

private theorem sound (i : Instance) (S : List (ℕ × ℕ)) (h : check (i, S) = true) :
    UnitOpenShopTransportationDelaysReleaseTimesFeasible i := by
  have hn : S.length = i.1.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.1.symm
  obtain ⟨R, rfl⟩ : ∃ R : Job i → ℕ × ℕ, S = List.ofFn R :=
    ⟨fun j => S.get (j.cast hn.symm), by rw [← List.ofFn_congr hn, List.ofFn_get]⟩
  exact ⟨fun m j => if m = 0 then (R j).1 else (R j).2, (check_ofFn i _).mp (by simpa using h)⟩

open PolyRaw Polynomial in
-- A yes-instance has an accepted certificate of encoded length at most `N (6 N + 1)`, where `N` is
-- the length of the encoding of the instance.
private theorem complete (i : Instance)
    (h : UnitOpenShopTransportationDelaysReleaseTimesFeasible i) :
    ∃ S, check (i, S) = true ∧
      (bitEncode S).length ≤ (X * (C 6 * X + 1) : ℕ[X]).eval (bitEncode i).length := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨_, (check_ofFn i σ).mpr hσ, ?_⟩
  have hN := length_encode_prod i
  have hl := length_le_encode_list i.1
  simp only [eval_add, eval_mul, eval_X, eval_C, eval_one]
  refine (length_encode_list_le _ (3 * (bitEncode i).length)
    (List.forall_mem_ofFn_iff.mpr fun j => ?_)).trans ?_
  · have hj := (Finset.single_le_sum (f := fun j => max (σ 0 j) (σ 1 j) + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hσ.2.2
    have h0 := length_encode_nat_mono (show σ 0 j ≤ i.2 by omega)
    have h1 := length_encode_nat_mono (show σ 1 j ≤ i.2 by omega)
    rw [length_encode_prod]
    dsimp only
    omega
  · rw [List.length_ofFn]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i;r_i|∑ C_i` belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem unitOpenShopTransportationDelaysReleaseTimes_mem_NP :
    unitOpenShopTransportationDelaysReleaseTimesDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)
  have hd := polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  refine mem_NP_of_polyRaw (polyCanonical_prod hc polyCanonical_nat)
    (polyDecodable_prod hd polyDecodable_nat) hc hd (fun x => ?_) polyRaw_check sound _ complete
  have hw (i : Instance) : WellFormed i := trivial
  cases h : bitDecode (α := Instance) x <;>
    simp [unitOpenShopTransportationDelaysReleaseTimesDec, h, hw]

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes
