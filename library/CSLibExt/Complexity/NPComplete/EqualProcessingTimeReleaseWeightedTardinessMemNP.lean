/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardinessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Equal processing times, release dates and weighted tardiness: NP membership

A certificate lists the start times of the jobs, in input order. The check asks for one start
time per job and compares every two of them, so it never loops up to a binary input value.
In a feasible schedule of a well-formed instance, positive weights bound every start time by the
due date of its job plus the cost bound. So a yes-instance with an encoding of `ℓ` bits has an
accepted certificate with an encoding of at most `ℓ (2 ℓ + 1)` bits.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness

open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private abbrev Inst := EqualProcessingTimeReleaseWeightedTardinessInstance

/-! ## The check on decoded values -/

-- The common processing time and the weights are positive, each job has one start time, which is
-- not before its release date, every two start times differ by at least the processing time, and
-- the total weighted tardiness is within the bound. A row `((r, d, w), s)` pairs a job with its
-- start time.
private def check (z : Inst × List ℕ) : Bool :=
  let rows := z.1.2.1.zip z.2
  decide (0 < z.1.1) && decide (z.1.2.1.length = z.2.length) &&
    rows.all (fun q => decide (0 < q.1.2.2) && decide (q.1.1 ≤ q.2)) &&
    decide (z.2.Pairwise fun a b => (decide (a + z.1.1 ≤ b) || decide (b + z.1.1 ≤ a)) = true) &&
    decide ((rows.map fun q => q.1.2.2 * (q.2 + z.1.1 - q.1.2.1)).sum ≤ z.1.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise PolyRaw.listSum PolyRaw.zip in
private theorem polyRaw_check : PolyRaw check := by
  unfold check
  fun_prop

private theorem check_ofFn (i : Inst) (s : Job i → ℕ) :
    check (i, List.ofFn s) = true ↔ WellFormed i ∧ IsOneProcessorSchedule (fun _ => i.1) s ∧
      (∀ j, release i j ≤ s j) ∧ ∑ j, weight i j * (s j + i.1 - dueDate i j) ≤ i.2.2 := by
  have hz : i.2.1.zip (List.ofFn s) = List.ofFn fun j => (i.2.1.get j, s j) :=
    List.ext_getElem (by simp) (by simp)
  have hw : (∀ x ∈ i.2.1, 0 < x.2.2) ↔ ∀ j, 0 < weight i j := List.forall_mem_iff_get
  have hs (hp : 0 < i.1) : (∀ ⦃j k⦄, j < k → s j + i.1 ≤ s k ∨ s k + i.1 ≤ s j) ↔
      IsOneProcessorSchedule (fun _ => i.1) s := by
    refine ⟨fun h => ⟨fun j k he => ?_, fun j k hlt => ?_⟩, fun h j k hjk => ?_⟩
    · rcases lt_trichotomy j k with hjk | hjk | hjk
      · have := h hjk; omega
      · exact hjk
      · have := h hjk; omega
    · change s k + i.1 ≤ s j
      rcases lt_trichotomy j k with hjk | rfl | hjk
      · have := h hjk; omega
      · omega
      · have := h hjk; omega
    · rcases lt_or_gt_of_ne (h.1.ne hjk.ne) with hlt | hlt
      · exact Or.inl (h.2 k j hlt)
      · exact Or.inr (h.2 j k hlt)
  simp only [check, hz, List.length_ofFn, List.map_ofFn, List.sum_ofFn, List.all_eq_true,
    List.forall_mem_ofFn_iff, List.pairwise_ofFn, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, WellFormed, hw]
  constructor
  · rintro ⟨⟨⟨⟨hp, -⟩, hj⟩, hd⟩, hc⟩
    exact ⟨⟨hp, fun j => (hj j).1⟩, (hs hp).mp hd, fun j => (hj j).2, hc⟩
  · rintro ⟨⟨hp, hj⟩, hd, hr, hc⟩
    exact ⟨⟨⟨⟨hp, trivial⟩, fun j => ⟨hj j, hr j⟩⟩, (hs hp).mpr hd⟩, hc⟩

private theorem sound (i : Inst) (l : List ℕ) (h : check (i, l) = true) :
    WellFormed i ∧ EqualProcessingTimeReleaseWeightedTardinessFeasible i := by
  have hl : i.2.1.length = l.length := by
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2
  have he : List.ofFn (fun j : Job i => l.get (j.cast hl)) = l :=
    List.ext_getElem (by simp [hl]) (by simp)
  rw [← he] at h
  obtain ⟨hw, hf⟩ := (check_ofFn i _).mp h
  exact ⟨hw, _, hf⟩

/-! ## Size of the constructed certificate -/

private theorem complete (i : Inst)
    (h : WellFormed i ∧ EqualProcessingTimeReleaseWeightedTardinessFeasible i) :
    ∃ l, check (i, l) = true ∧ (bitEncode l).length ≤
      (Polynomial.X * (2 * Polynomial.X + 1) : Polynomial ℕ).eval (bitEncode i).length := by
  obtain ⟨hw, s, hs⟩ := h
  refine ⟨List.ofFn s, (check_ofFn i s).mpr ⟨hw, hs⟩, ?_⟩
  have hi : (bitEncode i).length = 2 * (bitEncode i.1).length + 1 +
      (2 * (bitEncode i.2.1).length + 1 + (bitEncode i.2.2).length) := by
    rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod]
  have hn := PolyRaw.length_le_encode_list i.2.1
  refine (PolyRaw.length_encode_list_le _ (bitEncode i).length fun a ha => ?_).trans ?_
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    have hc : weight i j * (s j + i.1 - dueDate i j) ≤ i.2.2 :=
      (Finset.single_le_sum (f := fun t => weight i t * (s t + i.1 - dueDate i t))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hs.2.2
    have hl := (Nat.le_mul_of_pos_left _ (hw.2 _ (List.get_mem _ j))).trans hc
    have ha := PolyRaw.length_encode_nat_mono (show s j ≤ dueDate i j + i.2.2 by omega)
    have hd : (bitEncode (dueDate i j)).length ≤ (bitEncode i.2.1).length :=
      ((PolyRaw.length_encode_fst_le _).trans (PolyRaw.length_encode_snd_le _)).trans
        (PolyRaw.length_encode_mem_le (List.get_mem i.2.1 j))
    have := PolyRaw.length_encode_add_le (dueDate i j) i.2.2
    omega
  · simpa using show i.2.1.length ≤ (bitEncode i).length by omega

/-- **EQUAL-PROCESSING-TIME WEIGHTED TARDINESS WITH RELEASE DATES (`1|p_i=p;r_i|Σw_iT_i`) belongs
to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem equalProcessingTimeReleaseWeightedTardiness_mem_NP :
    equalProcessingTimeReleaseWeightedTardinessDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ EqualProcessingTimeReleaseWeightedTardinessFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))) cn))
    (polyDecodable_prod dn (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))) dn))
    (polyCanonical_list cn) (polyDecodable_list dn) (fun x => ?_) polyRaw_check sound _ complete
  unfold equalProcessingTimeReleaseWeightedTardinessDec
  cases bitDecode (α := Inst) x <;> simp

end MetaMathlibExt.Complexity.NPComplete.EqualProcessingTimeReleaseWeightedTardiness
