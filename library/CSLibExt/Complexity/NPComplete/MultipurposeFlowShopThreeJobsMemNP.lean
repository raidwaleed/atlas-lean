/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Interval.Set.Disjoint

/-!
# Three-job multipurpose flow shop belongs to NP

The verifier checks well-formedness and reads two tables of start times and machine indices,
with missing entries read as zero. It enumerates jobs and stages from the input lists and adds
processing times to start times in binary. It need not enumerate times or machines up to their
binary bounds. For a well-formed instance with a feasible schedule meeting the deadline, the
rectangular tables built from that schedule have a joint encoding of length at most quadratic
in the length of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed IsMPMFlowShopSchedule completionTime)

private abbrev Instance := MultipurposeFlowShopThreeJobsInstance
private abbrev Table := List (List ℕ)

private def cell (m : Table) (j s : ℕ) : ℕ := (m.getD j []).getD s 0

private def check (i : Instance) (b m : Table) : Bool :=
  let jobs := List.range i.2.2.1.length
  let stages := List.range i.2.1.length
  let finish := fun j s => cell b j s + cell i.2.2.1 j s
  let different := fun (u v : List ℕ) =>
    !(u.all (fun k => decide (k ∈ v)) && v.all (fun k => decide (k ∈ u)))
  !i.2.1.isEmpty && (i.2.1.all fun row => row.all fun k => decide (k < i.1)) &&
  decide (i.2.1.Pairwise fun u v => different u v = true) &&
  decide (i.2.2.1.length = 3) && (i.2.2.1.all fun row => decide (row.length = i.2.1.length)) &&
  jobs.all fun j => stages.all fun s =>
    decide (cell m j s ∈ i.2.1.getD s []) && decide (finish j s ≤ i.2.2.2) &&
    (!decide (s + 1 < i.2.1.length) || decide (finish j s ≤ cell b j (s + 1))) &&
    jobs.all fun k => stages.all fun t =>
      !decide (cell m j s = cell m k t) || ((decide (j = k) && decide (s = t)) ||
        decide (min (finish j s) (finish k t) ≤ max (cell b j s) (cell b k t)))

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise in
private theorem polyCheck :
    PolyRaw (fun z : Instance × Table × Table => check z.1 z.2.1 z.2.2) := by
  simp only [check, cell, min_def, max_def]
  fun_prop

private theorem check_iff (i : Instance) (b m : Table) :
    check i b m = true ↔ WellFormed i ∧ ∀ (j : Job i) (s : Stage i),
      cell m j s ∈ i.2.1.get s ∧ cell b j s + processingTime i j s ≤ i.2.2.2 ∧
      (s.val + 1 < i.2.1.length → cell b j s + processingTime i j s ≤ cell b j (s.val + 1)) ∧
      ∀ (k : Job i) (t : Stage i), cell m j s = cell m k t →
        (j, s) = (k, t) ∨ Disjoint (Finset.Ico (cell b j s) (cell b j s + processingTime i j s))
          (Finset.Ico (cell b k t) (cell b k t + processingTime i k t)) := by
  have ranges (n : ℕ) (p : ℕ → Bool) :
      (List.range n).all p = true ↔ ∀ k : Fin n, p k.val = true := by simp [Fin.forall_iff]
  have μ (s : Stage i) : i.2.1.getD s.val [] = i.2.1.get s :=
    List.getD_eq_getElem _ _ s.isLt
  have p (j : Job i) (s : Stage i) : cell i.2.2.1 j s = processingTime i j s := by
    rw [cell, List.getD_eq_getElem _ _ j.isLt]; rfl
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ranges,
    decide_eq_true_eq, List.isEmpty_iff, μ, p, and_assoc,
    ← Bool.not_eq_true, ← imp_iff_not_or, List.all_eq_true, WellFormed, StagesWellFormed,
    List.Nodup, List.pairwise_map, ne_eq, le_antisymm_iff (α := Finset ℕ), Finset.subset_iff,
    List.mem_toFinset, Prod.mk.injEq, Fin.val_inj, ← Finset.disjoint_coe, Finset.coe_Ico,
    Set.Ico_disjoint_Ico]

private theorem sound {i : Instance} {b m : Table} (h : check i b m = true) :
    WellFormed i ∧ MultipurposeFlowShopThreeJobsFeasible i := by
  obtain ⟨hw, ok⟩ := (check_iff i b m).mp h
  let a (j : Job i) (s : Stage i) : Fin i.1 :=
    ⟨cell m j s, hw.1.2.1 _ (List.get_mem _ s) _ (ok j s).1⟩
  refine ⟨hw, fun j s => cell b j s, a, ⟨fun j s => (ok j s).1, ?_, ?_⟩, ?_⟩
  · exact fun j s => (ok j s).2.2.1
  · exact fun j s k t hne he => ((ok j s).2.2.2 k t (congrArg Fin.val he)).resolve_left hne
  · exact fun j => Finset.sup_le fun s _ => (ok j s).2.1

private def table {n r : ℕ} (f : Fin n → Fin r → ℕ) : Table :=
  List.ofFn fun j => List.ofFn (f j)

private theorem cell_table {n r : ℕ} (f : Fin n → Fin r → ℕ) (j : Fin n) (s : Fin r) :
    cell (table f) j s = f j s := by
  simp [cell, table, List.getD]

private theorem complete {i : Instance} (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    {a : Job i → Stage i → Fin i.1} (hs : IsMPMFlowShopSchedule i.1 i.2.1 (processingTime i) σ a)
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    check i (table σ) (table fun j s => (a j s).val) = true := by
  refine (check_iff _ _ _).mpr ⟨hw, ?_⟩
  simp only [cell_table]
  intro j s
  refine ⟨hs.1 j s, Finset.sup_le_iff.mp (hk j) s (Finset.mem_univ s), ?_, ?_⟩
  · intro ht
    rw [cell_table σ j ⟨_, ht⟩]
    exact hs.2.1 j s ht
  · exact fun k t ha => or_iff_not_imp_left.mpr fun hne => hs.2.2 j s k t hne (Fin.ext ha)

private theorem table_bound {n r y : ℕ} (f : Fin n → Fin r → ℕ) (hr : r ≤ y)
    (h : ∀ j s, (bitEncode (f j s)).length ≤ y) :
    (bitEncode (table f)).length ≤ n * (2 * (y * (2 * y + 1)) + 1) := by
  refine (PolyRaw.length_encode_list_le (table f) (y * (2 * y + 1)) ?_).trans (by simp [table])
  intro row hrow
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
  refine (PolyRaw.length_encode_list_le _ y ?_).trans (Nat.mul_le_mul_right _ (by simpa using hr))
  intro v hv
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hv
  exact h j s

/-- **`FMPM|n = 3|C_max` belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem multipurposeFlowShopThreeJobs_mem_NP :
    multipurposeFlowShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have c := polyCanonical_list (polyCanonical_list polyCanonical_nat)
  have d := polyDecodable_list (polyDecodable_list polyDecodable_nat)
  let q : Polynomial ℕ := 9 * (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + 1) + 1
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MultipurposeFlowShopThreeJobsFeasible i)
    (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod c (polyCanonical_prod c polyCanonical_nat)))
    (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod d (polyDecodable_prod d polyDecodable_nat)))
    (polyCanonical_prod c c) (polyDecodable_prod d d) (fun x => ?_) polyCheck
    (fun _ _ h => sound h) q (fun i hi => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [multipurposeFlowShopThreeJobsDec, hx]
  · obtain ⟨hw, σ, a, hs, hk⟩ := hi
    refine ⟨(table σ, table fun j s => (a j s).val), complete hw hs hk, ?_⟩
    have hr := (PolyRaw.length_le_encode_list i.2.1).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have hd := (PolyRaw.length_encode_snd_le i.2.2).trans
      ((PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have hstart (j : Job i) (s : Stage i) : σ j s ≤ i.2.2.2 :=
      (Nat.le_add_right _ (processingTime i j s)).trans
        (Finset.sup_le_iff.mp (hk j) s (Finset.mem_univ s))
    have hb := table_bound σ hr fun j s => (PolyRaw.length_encode_nat_mono (hstart j s)).trans hd
    have ha := table_bound (fun j s => (a j s).val) hr fun j s =>
      (PolyRaw.length_encode_nat_mono (a j s).isLt.le).trans (PolyRaw.length_encode_fst_le i)
    simp only [hw.2.1] at hb ha
    rw [PolyRaw.length_encode_prod]
    simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    omega

end MetaMathlibExt.Complexity.NPComplete.MultipurposeFlowShopThreeJobs
