/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletionDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# Three-machine robot flow shop with release dates and total completion time belongs to NP

The certificate lists the jobs of the instance in input order, each with the start times of its
three operations and of its two transports. The verifier compares the listed jobs with the instance,
checks the weight, the release date and the order of the steps of each job, checks that no two jobs
start at the same time on a machine or have overlapping transports, and compares the sum of the
completion times with the bound. In a yes-instance the start times of a schedule that meets the
bound are at most the bound, so they give an accepted certificate of polynomial length.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion

open RobotFlowShopThreeMachinesWeightedTardiness
  (RobotFlowShopThreeMachinesWeightedTardinessInstance Job IsRobotSchedule)
open BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Instance := RobotFlowShopThreeMachinesWeightedTardinessInstance

-- The start times `(a, b, c, e, f)` of one job: `a`, `c`, `f` of its operations and `b`, `e` of its
-- transports.
private abbrev Times := ℕ × ℕ × ℕ × ℕ × ℕ

-- A job `(t₁, t₂, r, w)` with its start times.
private abbrev Row := (ℕ × ℕ × ℕ × ℕ) × Times

-- The job has weight `1`, starts no earlier than its release date, and its steps are in order.
private def ordered (x : Row) : Bool :=
  decide (x.1.2.2.2 = 1) && decide (x.1.2.2.1 ≤ x.2.1) && decide (x.2.1 + 1 ≤ x.2.2.1) &&
    decide (x.2.2.1 + x.1.1 ≤ x.2.2.2.1) && decide (x.2.2.2.1 + 1 ≤ x.2.2.2.2.1) &&
    decide (x.2.2.2.2.1 + x.1.2.1 ≤ x.2.2.2.2.2)

-- Transports of durations `t`, `t'` starting at `s`, `s'` share no time unit.
private def separate (s t s' t' : ℕ) : Bool :=
  decide (t = 0) || decide (t' = 0) || decide (s + t ≤ s') || decide (s' + t' ≤ s)

-- Two jobs start at different times on each machine, and no transport of one shares a time unit
-- with a transport of the other.
private def apart (x y : Row) : Bool :=
  !decide (x.2.1 = y.2.1) && !decide (x.2.2.2.1 = y.2.2.2.1) &&
    !decide (x.2.2.2.2.2 = y.2.2.2.2.2) &&
    separate x.2.2.1 x.1.1 y.2.2.1 y.1.1 && separate x.2.2.2.2.1 x.1.2.1 y.2.2.2.2.1 y.1.2.1 &&
    separate x.2.2.1 x.1.1 y.2.2.2.2.1 y.1.2.1 && separate y.2.2.1 y.1.1 x.2.2.2.2.1 x.1.2.1

-- The rows list the jobs of the instance in order, every row is in order, every two rows are apart,
-- and the completion times sum to at most the bound.
private def check (z : Instance × List Row) : Bool :=
  decide (z.2.map Prod.fst = z.1.1) && z.2.all ordered &&
    decide (z.2.Pairwise fun x y => apart x y = true) &&
    decide ((z.2.map fun x => x.2.2.2.2.2 + 1).sum ≤ z.1.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum in
private theorem polyRaw_check : PolyRaw check := by
  have h : PolyRaw fun z : Instance × List Row =>
      decide (z.2.Pairwise fun x y => apart x y = true) :=
    PolyRaw.listPairwise (R := fun _ => apart) PolyRaw.snd (by unfold apart separate; fun_prop)
  unfold check ordered
  fun_prop

private theorem separate_iff (s t s' t' : ℕ) : separate s t s' t' = true ↔
    Disjoint (Finset.Ico s (s + t)) (Finset.Ico s' (s' + t')) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  simp only [separate, Bool.or_eq_true, decide_eq_true_eq]
  omega

-- The rows of the jobs of `i` with the start times `a`, `b`, `c`, `e`, `f`.
private def rows (i : Instance) (a b c e f : Job i → ℕ) : List Row :=
  List.ofFn fun j => (i.1.get j, a j, b j, c j, e j, f j)

private theorem check_rows (i : Instance) (a b c e f : Job i → ℕ) :
    check (i, rows i a b c e f) = true ↔ WellFormed i ∧ IsRobotSchedule i a b c e f ∧
      (∀ j, releaseDate i j ≤ a j) ∧ ∑ j, (i.1.get j).2.2.2 * (f j + 1) ≤ i.2 := by
  have hw : WellFormed i ↔ ∀ j, (i.1.get j).2.2.2 = 1 := List.forall_mem_iff_get
  simp only [check, rows, List.map_ofFn, Function.comp_def, List.ofFn_get, List.all_eq_true,
    List.forall_mem_ofFn_iff, List.pairwise_ofFn, List.sum_ofFn, Bool.and_eq_true,
    decide_eq_true_eq, true_and, ordered, apart, Bool.not_eq_true', decide_eq_false_iff_not,
    separate_iff, hw, IsRobotSchedule, releaseDate, and_assoc]
  constructor
  · rintro ⟨hj, hp, hK⟩
    refine ⟨fun j => (hj j).1, fun j => (hj j).2.2, .of_lt_imp_ne fun j k h => (hp h).1,
      .of_lt_imp_ne fun j k h => (hp h).2.1, .of_lt_imp_ne fun j k h => (hp h).2.2.1,
      fun j k h => (lt_or_gt_of_ne h).elim (fun h => (hp h).2.2.2.1) fun h => (hp h).2.2.2.1.symm,
      fun j k h => (lt_or_gt_of_ne h).elim (fun h => (hp h).2.2.2.2.1) fun h =>
        (hp h).2.2.2.2.1.symm,
      fun j k => ?_, fun j => (hj j).2.1, by simpa only [(hj _).1, one_mul] using hK⟩
    rcases lt_trichotomy j k with h | rfl | h
    · exact (hp h).2.2.2.2.2.1
    · rw [← separate_iff]
      have := hj j
      simp only [separate, Bool.or_eq_true, decide_eq_true_eq]
      omega
    · exact (hp h).2.2.2.2.2.2
  · rintro ⟨hw, ho, ha, hc, hf, hb, he, hbe, hr, hK⟩
    exact ⟨fun j => ⟨hw j, hr j, ho j⟩, fun j k h => ⟨ha.ne h.ne, hc.ne h.ne, hf.ne h.ne,
      hb j k h.ne, he j k h.ne, hbe j k, hbe k j⟩, by simpa only [hw, one_mul] using hK⟩

private theorem exists_rows {i : Instance} {l : List Row} (h : l.map Prod.fst = i.1) :
    ∃ a b c e f, l = rows i a b c e f := by
  obtain ⟨jobs, K⟩ := i
  subst h
  let s (j : Job (l.map Prod.fst, K)) : Times := (l[j.1]'(by simpa using j.2)).2
  exact ⟨fun j => (s j).1, fun j => (s j).2.1, fun j => (s j).2.2.1, fun j => (s j).2.2.2.1,
    fun j => (s j).2.2.2.2, List.ext_getElem (by simp [rows]) (by simp [rows, s])⟩

-- The length bound for the certificate built from a schedule that meets the bound.
private theorem length_rows_le {i : Instance} {a b c e f : Job i → ℕ}
    (h : check (i, rows i a b c e f) = true) : (bitEncode (rows i a b c e f)).length ≤
      (bitEncode i).length * (22 * (bitEncode i).length + 11) := by
  obtain ⟨hw, ⟨ho, -⟩, -, hK⟩ := (check_rows ..).1 h
  have hN := PolyRaw.length_encode_prod i
  have hn := PolyRaw.length_le_encode_list i.1
  refine (PolyRaw.length_encode_list_le _ (11 * (bitEncode i).length + 5)
    (List.forall_mem_ofFn_iff.2 fun j => ?_)).trans
      (Nat.mul_le_mul (List.length_ofFn.trans_le (by omega)) (by omega))
  have hj := PolyRaw.length_encode_mem_le (List.get_mem i.1 j)
  have hf : f j ≤ i.2 := by
    have := (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hK
    rw [hw _ (List.get_mem _ j)] at this
    omega
  have hs {n : ℕ} (hn : n ≤ i.2) := PolyRaw.length_encode_nat_mono hn
  have := ho j
  have := hs hf
  have := @hs (a j) (by omega)
  have := @hs (b j) (by omega)
  have := @hs (c j) (by omega)
  have := @hs (e j) (by omega)
  rw [PolyRaw.length_encode_prod, PolyRaw.length_encode_prod (a j, _),
    PolyRaw.length_encode_prod (b j, _), PolyRaw.length_encode_prod (c j, _),
    PolyRaw.length_encode_prod (e j, _)]
  dsimp only
  omega

/-- **ROBOT FLOW SHOP, TOTAL COMPLETION TIME WITH RELEASE DATES `F3;R1|p_ij=1;t_ik;r_i|ΣC_i`
belongs to NP.** A yes-instance has a polynomially bounded certificate checkable in polynomial
time. -/
public theorem robotFlowShopThreeMachinesUnitReleaseCompletion_mem_NP :
    robotFlowShopThreeMachinesUnitReleaseCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cj := polyCanonical_prod cn (polyCanonical_prod cn (polyCanonical_prod cn cn))
  have dj := polyDecodable_prod dn (polyDecodable_prod dn (polyDecodable_prod dn dn))
  refine mem_NP_of_polyRaw
    (P := fun i => WellFormed i ∧ RobotFlowShopThreeMachinesUnitReleaseCompletionFeasible i)
    (polyCanonical_prod (polyCanonical_list cj) cn) (polyDecodable_prod (polyDecodable_list dj) dn)
    (polyCanonical_list (polyCanonical_prod cj (polyCanonical_prod cn cj)))
    (polyDecodable_list (polyDecodable_prod dj (polyDecodable_prod dn dj)))
    (fun x => ?_) polyRaw_check (fun i l h => ?_)
    (Polynomial.X * (Polynomial.C 22 * Polynomial.X + Polynomial.C 11)) ?_
  · unfold robotFlowShopThreeMachinesUnitReleaseCompletionDec
    cases bitDecode (α := Instance) x <;> simp
  · obtain ⟨a, b, c, e, f, rfl⟩ := exists_rows (i := i) (l := l) (by simp_all [check])
    obtain ⟨hw, hs⟩ := (check_rows ..).1 h
    exact ⟨hw, a, b, c, e, f, hs⟩
  · rintro i ⟨hw, a, b, c, e, f, hs⟩
    have h := (check_rows i a b c e f).2 ⟨hw, hs⟩
    exact ⟨_, h, by simpa using length_rows_le h⟩

end MetaMathlibExt.Complexity.NPComplete.RobotFlowShopThreeMachinesUnitReleaseCompletion
