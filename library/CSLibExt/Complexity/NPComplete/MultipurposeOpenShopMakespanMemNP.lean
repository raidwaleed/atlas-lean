/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Membership of multipurpose open shop makespan in NP

A certificate is a table of pairs (machine, start time), with rows indexed by the jobs and columns
by the stages; missing pairs count as zero. The check runs over the positions of the listed jobs
and stages. Neither the number of machines nor the makespan bound is used as a loop bound. Finish
times are computed by binary addition, and intervals, including empty ones, are compared by their
endpoints.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (completionTime StagesWellFormed)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)

/-! ### The check on decoded data -/

private abbrev Shop := MultipurposeOpenShopMakespanInstance
private abbrev Table := List (List (ℕ × ℕ))

-- The machine and the start time of stage `s` of job `j`. Even a short row gives a candidate
-- schedule, with missing pairs read as zero; all its operations still have to pass the check.
private def cell (t : Table) (j s : ℕ) : ℕ × ℕ := (t.getD j []).getD s (0, 0)

-- The start time plus the processing time.
private def finish (i : Shop) (t : Table) (j s : ℕ) : ℕ :=
  (cell t j s).2 + (i.2.2.1.getD j []).getD s 0

-- The instance is well formed, every operation runs on a machine of its stage and finishes by the
-- bound, and two different operations of one job, or on one machine, occupy disjoint intervals.
private def Check (i : Shop) (t : Table) : Prop :=
  WellFormed i ∧
    (∀ j ∈ List.range i.2.2.1.length, ∀ s ∈ List.range i.2.1.length,
      (cell t j s).1 ∈ i.2.1.getD s [] ∧ finish i t j s ≤ i.2.2.2) ∧
    ∀ j ∈ List.range i.2.2.1.length, ∀ s ∈ List.range i.2.1.length,
      ∀ k ∈ List.range i.2.2.1.length, ∀ u ∈ List.range i.2.1.length,
        ¬(j = k ∧ s = u) → j = k ∨ (cell t j s).1 = (cell t k u).1 →
          Disjoint (Finset.Ico (cell t j s).2 (finish i t j s))
            (Finset.Ico (cell t k u).2 (finish i t k u))

private instance (i : Shop) (t : Table) : Decidable (Check i t) := by
  unfold Check WellFormed StagesWellFormed
  infer_instance

/-! ### Correctness -/

-- If the table lists the machines `a` and the start times `σ` of all operations, then it passes the
-- check exactly when the instance is well formed and `σ` and `a` form a schedule in which every job
-- is completed by the bound.
private theorem check_iff {i : Shop} {t : Table} {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1} (h : ∀ j s : Fin _, cell t j s = ((a j s).val, σ j s)) :
    Check i t ↔ WellFormed i ∧ IsMPMOpenShopSchedule i.1 i.2.1 (processingTime i) σ a ∧
      ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2 := by
  have range {n : ℕ} {P : ℕ → Prop} : (∀ k ∈ List.range n, P k) ↔ ∀ k : Fin n, P k := by
    simp [Fin.forall_iff]
  simp only [Check, range, finish, h, List.getD_eq_getElem _ _ (Fin.isLt _),
    IsMPMOpenShopSchedule, completionTime, Finset.sup_le_iff, Finset.mem_univ, true_implies,
    processingTime, List.get_eq_getElem, forall_and, and_assoc, Fin.val_inj, ne_eq, Prod.mk.injEq]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [and_comm, ← and_assoc]
  refine and_congr_left fun _ => ⟨fun p => ⟨?_, ?_⟩, ?_⟩
  · exact fun j s u e => p j s j u (e ·.2) (.inl rfl)
  · exact fun j s k u e he => p j s k u e (.inr he)
  · rintro ⟨p, q⟩ j s k u e (rfl | he)
    · exact p j s u (e ⟨rfl, ·⟩)
    · exact q j s k u e he

private theorem sound {i : Shop} {t : Table} (h : Check i t) :
    WellFormed i ∧ MultipurposeOpenShopMakespanFeasible i := by
  have mem (j : Job i) (s : Stage i) : (cell t j s).1 < i.1 := by
    have := (h.2.1 j (List.mem_range.mpr j.isLt) s (List.mem_range.mpr s.isLt)).1
    rw [List.getD_eq_getElem _ _ s.isLt] at this
    exact h.1.1.2.1 _ (List.getElem_mem _) _ this
  obtain ⟨hw, hs⟩ := (check_iff (σ := fun j s => (cell t j s).2) (a := fun j s => ⟨_, mem j s⟩)
    fun _ _ => rfl).mp h
  exact ⟨hw, _, _, hs⟩

-- For a well-formed instance with a schedule that meets the bound, the certificate built here lists
-- the machine and the start time of every operation. The length bound holds because each of these
-- machines is below the number of machines and each of these start times is at most the bound.
private theorem complete {i : Shop} (hw : WellFormed i)
    (hf : MultipurposeOpenShopMakespanFeasible i) : ∃ t, Check i t ∧ (bitEncode t).length ≤
      (bitEncode i).length * (2 * ((bitEncode i).length * (2 * (bitEncode i).length + 1)) + 1) := by
  obtain ⟨σ, a, ha, hk⟩ := hf
  refine ⟨List.ofFn fun j => List.ofFn fun s => ((a j s).val, σ j s),
    (check_iff fun j s => ?_).mpr ⟨hw, ha, hk⟩, ?_⟩
  · simp [cell, List.getD_eq_getElem?_getD]
  · have hi : (bitEncode i).length = 2 * i.1.size + 1 + (2 * (bitEncode i.2.1).length + 1 +
        (2 * (bitEncode i.2.2.1).length + 1 + i.2.2.2.size)) := by
      simp [PolyRaw.length_encode_prod]
    have hr := PolyRaw.length_le_encode_list i.2.1
    have hn := PolyRaw.length_le_encode_list i.2.2.1
    refine (PolyRaw.length_encode_list_le _ _ fun row hrow => ?_).trans
      (Nat.mul_le_mul_right _ (by simp; omega))
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    refine (PolyRaw.length_encode_list_le _ _ fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ (by simp; omega))
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hc
    have hm := Nat.size_le_size (a j s).isLt.le
    have ht := Nat.size_le_size ((Nat.le_add_right _ _).trans
      (Finset.sup_le_iff.mp (hk j) s (Finset.mem_univ s)))
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le

-- Two lists describe the same machine set when each contains the entries of the other.
private theorem polyStages : PolyRaw fun i : Shop => decide ((i.2.1.map List.toFinset).Nodup) := by
  refine (PolyRaw.listPairwise (h := fun i : Shop => i.2.1)
    (R := fun _ M N => !(M.all (· ∈ N) && N.all (· ∈ M))) (by fun_prop) (by fun_prop)).congr
      fun i => ?_
  simp [List.Nodup, List.pairwise_map, Finset.ext_iff, iff_def, forall_and,
    Classical.or_iff_not_imp_left]

private theorem polyCheck : PolyRaw fun z : Shop × Table => decide (Check z.1 z.2) := by
  have disj (a b c d : ℕ) : Disjoint (Finset.Ico a b) (Finset.Ico c d) ↔
      (b ≤ a ∨ b ≤ c) ∨ d ≤ a ∨ d ≤ c := by
    rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico,
      min_le_iff, le_max_iff, le_max_iff]
  have stages := PolyRaw.comp (f := fun z : Shop × Table => z.1) (by fun_prop) polyStages
  simp only [Check, WellFormed, StagesWellFormed, cell, finish, disj, Bool.decide_and,
    List.decide_forall_mem]
  simp only [Decidable.imp_iff_not_or, not_not, Bool.decide_or, decide_not]
  fun_prop

/-- **`OMPM||C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopMakespan_mem_NP :
    multipurposeOpenShopMakespanDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list (polyCanonical_list cn)
  have dl := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (α := Shop) (β := Table)
    (polyCanonical_prod cn (polyCanonical_prod cl (polyCanonical_prod cl cn)))
    (polyDecodable_prod dn (polyDecodable_prod dl (polyDecodable_prod dl dn)))
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod cn cn)))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod dn dn)))
    (P := fun i => WellFormed i ∧ MultipurposeOpenShopMakespanFeasible i) (fun x => ?_) polyCheck
    (fun _ _ h => sound (of_decide_eq_true h))
    (.X * (2 * (.X * (2 * .X + 1)) + 1)) fun i h => ?_
  · cases h : bitDecode (α := Shop) x <;> simp [multipurposeOpenShopMakespanDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopMakespan
