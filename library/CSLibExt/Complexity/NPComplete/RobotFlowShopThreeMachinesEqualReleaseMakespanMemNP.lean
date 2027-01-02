/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespanDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# NP membership for the three-machine robot flow shop with release dates

A certificate lists, for each job in input order, the start times of its three operations and
its two transports. The check compares endpoints, which only needs binary addition and
comparison, not a loop over the time horizon. It runs over positions in the job list, so repeated
jobs stay distinct; the test of a first transport against a second one uses all ordered pairs,
including the diagonal. Empty transports occupy no time.

Every start time of a schedule meeting the makespan bound is at most that bound, so a
yes-instance has an accepted certificate whose encoded length is at most quadratic in the length
of the canonical instance encoding.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := RobotFlowShopThreeMachinesEqualReleaseMakespanInstance

-- Start times of one job: operation, transport, operation, transport, operation.
private abbrev Row := ℕ × ℕ × ℕ × ℕ × ℕ

-- The time units `[s, s + m)` and `[t, t + n)` are disjoint.
private def apart (s m t n : ℕ) : Bool :=
  (decide (s + m ≤ s) || decide (t + n ≤ s)) || (decide (s + m ≤ t) || decide (t + n ≤ t))

private theorem apart_iff {s m t n : ℕ} : apart s m t n = true ↔
    Disjoint (Finset.Ico s (s + m)) (Finset.Ico t (t + n)) := by
  simp only [apart, Bool.or_eq_true, decide_eq_true_eq, ← Finset.disjoint_coe, Finset.coe_Ico,
    Set.Ico_disjoint_Ico, min_le_iff, le_max_iff]

-- Row `j` is for job `j`. A missing row counts as zero start times; extra rows are ignored.
private def check (z : Instance × List Row) : Bool :=
  let p := z.1.2.1
  let job j := z.1.1.getD j (0, 0, 0)
  let row j := z.2.getD j (0, 0, 0, 0, 0)
  let jobs := List.range z.1.1.length
  (!z.1.1.isEmpty && decide (0 < p)) &&
    (jobs.all fun j =>
      let (t₁, t₂, r) := job j
      let (a, b, c, e, f) := row j
      decide (a + p ≤ b) && decide (b + t₁ ≤ c) && decide (c + p ≤ e) && decide (e + t₂ ≤ f) &&
        decide (r ≤ a) && decide (f + p ≤ z.1.2.2)) &&
    jobs.all fun j => jobs.all fun k =>
      let (a, b, c, e, f) := row j
      let (a', b', c', e', f') := row k
      (decide (j = k) || (apart a p a' p && apart c p c' p && apart f p f' p &&
        apart b (job j).1 b' (job k).1 && apart e (job j).2.1 e' (job k).2.1)) &&
      apart b (job j).1 e' (job k).2.1

attribute [local fun_prop] PolyRaw.le

private theorem checkPoly : PolyRaw check := by
  unfold check
  dsimp only [apart]
  fun_prop

private theorem check_iff {i : Instance} {rs : List Row} :
    let row (j : Job i) := rs.getD j.val (0, 0, 0, 0, 0)
    check (i, rs) = true ↔ WellFormed i ∧
      IsEqualRobotSchedule i.2.1 (firstTransport i) (secondTransport i) (fun j => (row j).1)
        (fun j => (row j).2.1) (fun j => (row j).2.2.1) (fun j => (row j).2.2.2.1)
        (fun j => (row j).2.2.2.2) ∧
      (∀ j, releaseDate i j ≤ (row j).1) ∧ ∀ j, (row j).2.2.2.2 + i.2.1 ≤ i.2.2 := by
  have job (j : Job i) : i.1.getD j.val (0, 0, 0) = i.1.get j := List.getD_eq_getElem _ _ j.isLt
  simp only [check, ← List.map_coe_finRange_eq_range, List.all_map, Function.comp_def,
    List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff, job, apart_iff, WellFormed,
    IsEqualRobotSchedule, firstTransport, secondTransport, releaseDate, Fin.val_inj,
    or_iff_not_imp_left, imp_and, forall_and, and_assoc, ne_eq]
  tauto

private theorem complete {i : Instance} (wf : WellFormed i)
    (hf : RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible i) :
    ∃ rs : List Row, check (i, rs) = true ∧
      (bitEncode rs).length ≤ (bitEncode i).length * (18 * (bitEncode i).length + 9) := by
  obtain ⟨a, b, c, e, f, hs, hr, hd⟩ := hf
  refine ⟨List.ofFn fun j => (a j, b j, c j, e j, f j), check_iff.mpr ?_, ?_⟩
  · simpa [List.getD] using ⟨wf, hs, hr, hd⟩
  · have hn := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
    have hk := (PolyRaw.length_encode_snd_le i.2).trans (PolyRaw.length_encode_snd_le i)
    generalize (bitEncode i).length = n at hn hk ⊢
    refine (PolyRaw.length_encode_list_le _ (9 * n + 4) ?_).trans
      (Nat.mul_le_mul (by simpa using hn) (by omega))
    intro r h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
    have hsize (u : ℕ) (hu : u ≤ i.2.2) := (PolyRaw.length_encode_nat_mono hu).trans hk
    have hj := hs.1 j
    have hdj := hd j
    have ha := hsize (a j) (by omega)
    have hb := hsize (b j) (by omega)
    have hc := hsize (c j) (by omega)
    have he := hsize (e j) (by omega)
    have hf := hsize (f j) (by omega)
    simp only [PolyRaw.length_encode_prod]
    omega

/-- **ROBOT FLOW SHOP, EQUAL PROCESSING TIMES, MAKESPAN WITH RELEASE DATES
`F3;R1|p_ij=p;t_ik;r_i|C_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem robotFlowShopThreeMachinesEqualReleaseMakespan_mem_NP :
    robotFlowShopThreeMachinesEqualReleaseMakespanDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn)))
      (polyCanonical_prod cn cn))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
      (polyDecodable_prod dn dn))
    (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn
      (polyCanonical_prod cn cn)))))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn
      (polyDecodable_prod dn dn)))))
    (P := fun i => WellFormed i ∧ RobotFlowShopThreeMachinesEqualReleaseMakespanFeasible i)
    (fun x => ?_) checkPoly (fun i rs h => ?_)
    (Polynomial.X * (18 * Polynomial.X + 9)) (fun i ⟨wf, hf⟩ => ?_)
  · cases hx : bitDecode (α := Instance) x <;>
      simp [robotFlowShopThreeMachinesEqualReleaseMakespanDec, hx]
  · obtain ⟨wf, h⟩ := check_iff.mp h
    exact ⟨wf, _, _, _, _, _, h⟩
  · simpa using complete wf hf

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesEqualReleaseMakespan
