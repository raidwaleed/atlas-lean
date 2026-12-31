/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Two-machine multipurpose open shop with release dates belongs to NP

The certificate gives every operation a machine and a start time. The verifier checks that the
instance is well formed and that the operations meet the machine, release-date, makespan and
disjointness conditions. Its loops run over lists of the instance, never up to a binary time bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan

open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopThreeJobs (Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultipurposeOpenShopPrecedenceMakespan (IsMPMOpenShopSchedule)

private abbrev Instance := MultipurposeOpenShopTwoMachinesReleaseMakespanInstance

-- The machines and start times of the operations, one row per job and one entry per stage.
private abbrev Certificate := List (List (ℕ × ℕ))

-- The `(machine, start time)` entry of operation `(j, s)`; a missing entry reads as `(0, 0)`.
private def slot (c : Certificate) (j s : ℕ) : ℕ × ℕ := (c.getD j []).getD s (0, 0)

/-! ### The verifier -/

/-- The test that `i` is well formed: it has two machines, one release date per job and at least one
stage; the machine sets are nonempty, list machines of `i` and differ pairwise as sets; and every
job lists one processing time per stage. -/
private def shape (i : Instance) : Bool :=
  !i.1.2.1.isEmpty && (i.1.2.1.all fun M => M.all fun k => decide (k < i.1.1)) &&
    decide (i.1.2.1.Pairwise fun M N =>
      (!((M.all fun k => decide (k ∈ N)) && N.all fun k => decide (k ∈ M))) = true) &&
    (i.1.2.1.all fun M => !M.isEmpty) &&
    (i.1.2.2.1.all fun job => decide (job.length = i.1.2.1.length)) &&
    decide (i.1.1 = 2) && decide (i.2.length = i.1.2.2.1.length)

/-- The test that `p j s` holds for every operation `(j, s)` of `i`. -/
private def ops (i : Instance) (p : ℕ → ℕ → Bool) : Bool :=
  (List.range i.1.2.2.1.length).all fun j => (List.range i.1.2.1.length).all (p j)

/-- The test that the intervals `[a, a + p)` and `[b, b + q)` are disjoint. Touching endpoints are
allowed, and an empty interval is disjoint from every interval, even one that surrounds it. -/
private def apart (a p b q : ℕ) : Bool :=
  decide (p = 0) || decide (q = 0) || decide (a + p ≤ b) || decide (b + q ≤ a)

-- The listed processing time of operation `(j, s)`; a missing entry reads as `0`.
private def time (i : Instance) (j s : ℕ) : ℕ := (i.1.2.2.1.getD j []).getD s 0

/-- The test that the machines and start times in `c`, with missing entries read as `(0, 0)`, give a
schedule of `i` that respects the release dates and meets the bound: every operation runs on a
machine of its stage, starts no earlier than the release date of its job and ends by the bound, and
two different operations of one job or on one machine occupy disjoint time intervals. -/
private def fits (i : Instance) (c : Certificate) : Bool :=
  ops i fun j s =>
    decide ((slot c j s).1 ∈ i.1.2.1.getD s []) && decide (i.2.getD j 0 ≤ (slot c j s).2) &&
    decide ((slot c j s).2 + time i j s ≤ i.1.2.2.2) &&
    ops i fun k t => decide (j = k) && decide (s = t) ||
      !(decide (j = k) || decide ((slot c j s).1 = (slot c k t).1)) ||
      apart (slot c j s).2 (time i j s) (slot c k t).2 (time i k t)

/-- The verifier: the instance `z.1` passes `shape` and the certificate `z.2` passes `fits`. -/
private def check (z : Instance × Certificate) : Bool := shape z.1 && fits z.1 z.2

attribute [local fun_prop] PolyRaw.listPairwise PolyRaw.le in
private theorem polyRaw_check : PolyRaw check := by
  unfold check shape fits ops apart time slot
  fun_prop

private theorem shape_iff {i : Instance} : shape i = true ↔ WellFormed i := by
  have hd : (i.1.2.1.map List.toFinset).Nodup ↔ i.1.2.1.Pairwise fun M N =>
      (!((M.all fun k => decide (k ∈ N)) && N.all fun k => decide (k ∈ M))) = true := by
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.iff fun M N => ?_
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    simp [List.toFinset.ext_iff, iff_iff_implies_and_implies, forall_and]
  rw [WellFormed, MultipurposeOpenShopMakespan.WellFormed, StagesWellFormed, hd]
  simp only [shape, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, and_assoc, ne_eq]

private theorem ops_iff {i : Instance} {p : ℕ → ℕ → Bool} :
    ops i p = true ↔ ∀ (j : Job i.1) (s : Stage i.1), p j s = true := by
  simp [ops, Fin.forall_iff]

private theorem apart_iff {a p b q : ℕ} : apart a p b q = true ↔
    Disjoint (Finset.Ico a (a + p)) (Finset.Ico b (b + q)) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq]
  omega

-- If `c` holds the machines `a` and the start times `σ`, then `fits i c` says that `σ` and `a` form
-- a schedule that respects the release dates and meets the bound of `i`.
private theorem fits_iff {i : Instance} {c : Certificate} {σ : Job i.1 → Stage i.1 → ℕ}
    {a : Job i.1 → Stage i.1 → Fin i.1.1}
    (h : ∀ (j : Job i.1) (s : Stage i.1), slot c j s = ((a j s : ℕ), σ j s)) :
    fits i c = true ↔ IsMPMOpenShopSchedule i.1.1 i.1.2.1 (processingTime i.1) σ a ∧
      (∀ (j : Job i.1) (s : Stage i.1), i.2.getD j 0 ≤ σ j s) ∧
      ∀ j, completionTime (processingTime i.1) σ j ≤ i.1.2.2.2 := by
  simp only [fits, time, ops_iff, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, apart_iff, decide_eq_true_eq, h, List.getD_eq_get, Fin.val_inj,
    IsMPMOpenShopSchedule, completionTime, Finset.sup_le_iff, Finset.mem_univ, true_imp_iff,
    processingTime]
  grind

/-! ### Soundness and completeness -/

private theorem sound (i : Instance) (c : Certificate) (h : check (i, c) = true) :
    WellFormed i ∧ MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible i := by
  simp only [check, Bool.and_eq_true, shape_iff] at h
  have hm (j : Job i.1) (s : Stage i.1) : (slot c j s).1 < i.1.1 := by
    have h' := h.2
    simp only [fits, ops_iff, Bool.and_eq_true, decide_eq_true_eq, List.getD_eq_get] at h'
    exact h.1.1.1.2.1 _ (List.get_mem _ s) _ (h' j s).1.1.1
  exact ⟨h.1, fun j s => (slot c j s).2, fun j s => ⟨(slot c j s).1, hm j s⟩,
    (fits_iff fun _ _ => rfl).mp h.2⟩

open PolyRaw Polynomial in
-- A yes-instance has an accepted certificate of encoded length at most `N (2 N (6 N + 3) + 1)`,
-- where `N` is the length of the encoding of the instance.
private theorem complete (i : Instance)
    (h : WellFormed i ∧ MultipurposeOpenShopTwoMachinesReleaseMakespanFeasible i) :
    ∃ c, check (i, c) = true ∧ (bitEncode c).length ≤
      (X * (C 2 * (X * (C 6 * X + C 3)) + 1) : ℕ[X]).eval (bitEncode i).length := by
  obtain ⟨hw, σ, a, hs⟩ := h
  have tab {α : Type} [BitstringEncoding α] {n N B : ℕ} (f : Fin n → α) (hn : n ≤ N)
      (hf : ∀ j, (bitEncode (f j)).length ≤ B) :
      (bitEncode (List.ofFn f)).length ≤ N * (2 * B + 1) :=
    (length_encode_list_le _ B (List.forall_mem_ofFn_iff.mpr hf)).trans
      (Nat.mul_le_mul_right _ (List.length_ofFn.trans_le hn))
  refine ⟨List.ofFn fun j => List.ofFn fun s => ((a j s : ℕ), σ j s), ?_, ?_⟩
  · rw [check, Bool.and_eq_true]
    refine ⟨shape_iff.mpr hw, (fits_iff fun j s => ?_).mpr hs⟩
    simp [slot, List.getD_eq_getElem?_getD]
  · have hN := length_encode_prod i
    have hi := length_encode_prod i.1
    have hμ := length_encode_prod i.1.2
    have hJ := length_encode_prod i.1.2.2
    have hr := length_le_encode_list i.1.2.1
    have hn := length_le_encode_list i.1.2.2.1
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_one]
    refine tab _ (by omega) fun j => (tab _ (N := (bitEncode i).length)
      (B := 3 * (bitEncode i).length + 1) (by omega) fun s => ?_).trans_eq (by ring)
    have h₁ := length_encode_nat_mono (a j s).isLt.le
    have h₂ := length_encode_nat_mono
      ((Nat.le_add_right _ _).trans (Finset.sup_le_iff.mp (hs.2.2 j) s (Finset.mem_univ s)))
    rw [length_encode_prod]
    dsimp only
    omega

/-- **`OMPM2|r_i|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeOpenShopTwoMachinesReleaseMakespan_mem_NP :
    multipurposeOpenShopTwoMachinesReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  have lc := polyCanonical_list polyCanonical_nat
  have ld := polyDecodable_list polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list lc) (polyCanonical_prod (polyCanonical_list lc) polyCanonical_nat))) lc)
    (polyDecodable_prod (polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list ld) (polyDecodable_prod (polyDecodable_list ld) polyDecodable_nat))) ld)
    (polyCanonical_list (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      polyCanonical_nat)))
    (polyDecodable_list (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      polyDecodable_nat)))
    (fun x => ?_) polyRaw_check sound _ complete
  cases h : bitDecode (α := Instance) x <;>
    simp [multipurposeOpenShopTwoMachinesReleaseMakespanDec, h]

end MetaMathlibExt.Complexity.NPComplete.MultipurposeOpenShopTwoMachinesReleaseMakespan
