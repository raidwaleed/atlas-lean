/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Count

/-!
# NP membership of the two-machine unit flow shop with chains and weights

A certificate lists, for every job, an upper bound on its completion time and the start time and
machine of each of its operations. The check tests every part of well-formedness except acyclicity
of the arcs, the schedule constraints, and the weighted sum of the listed bounds against the bound
of the instance. If a certificate is accepted, then its bounds increase strictly along every arc,
even at weight zero, so the arcs are acyclic. The certificate that `complete` builds for a
yes-instance uses, as start times, the numbers of distinct earlier starts of a feasible schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (IsPrecedenceSchedule StagesWellFormed completionTime)
open MPMOpenShopTwoMachinesUnitChainsWeightedCompletion
  (MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance WellFormed)

private abbrev Shop := MPMOpenShopTwoMachinesUnitChainsWeightedCompletionInstance

-- One entry per job: a bound on its completion time, and the start and machine of each operation.
private abbrev Ticket := List (ℕ × List (ℕ × ℕ))

/-! ### The check on decoded instances and certificates -/

-- The listed bound on the completion time of job `j`.
private def due (c : Ticket) (j : ℕ) : ℕ := (c.getD j (0, [])).1

-- The listed start and machine of operation `s` of job `j`.
private def cell (c : Ticket) (j s : ℕ) : ℕ × ℕ := (c.getD j (0, [])).2.getD s (0, 0)

private def check (z : Shop × Ticket) : Bool :=
  !z.1.1.isEmpty && (z.1.1.all fun m => !m.isEmpty && m.all fun k => decide (k < 2)) &&
  decide (z.1.1.Pairwise fun m m' =>
    (!((m.all fun k => decide (k ∈ m')) && m'.all fun k => decide (k ∈ m))) = true) &&
  decide (z.1.2.2.1.dedup = z.1.2.2.1) &&
  (z.1.2.2.1.all fun e => decide (e.1 < z.1.2.1.length) && decide (e.2 < z.1.2.1.length) &&
    (z.1.2.2.1.all fun e' => (!decide (e.1 = e'.1) || decide (e = e')) &&
      (!decide (e.2 = e'.2) || decide (e = e'))) &&
    (List.range z.1.1.length).all fun s => decide (due z.2 e.1 ≤ (cell z.2 e.2 s).1)) &&
  ((List.range z.1.2.1.length).all fun j => (List.range z.1.1.length).all fun s =>
    decide ((cell z.2 j s).2 ∈ z.1.1.getD s []) && decide ((cell z.2 j s).1 < due z.2 j) &&
    (!decide (s + 1 < z.1.1.length) || decide ((cell z.2 j s).1 < (cell z.2 j (s + 1)).1)) &&
    (List.range z.1.2.1.length).all fun k => (List.range z.1.1.length).all fun t =>
      !decide (cell z.2 j s = cell z.2 k t) || (decide (j = k) && decide (s = t))) &&
  decide (((List.range z.1.2.1.length).map fun j => z.1.2.1.getD j 0 * due z.2 j).sum ≤ z.1.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listPairwise PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  unfold check cell due
  fun_prop

private theorem check_iff {i : Shop} {c : Ticket} : check (i, c) = true ↔
    (StagesWellFormed 2 i.1 ∧ (∀ m ∈ i.1, m ≠ []) ∧ i.2.2.1.Nodup) ∧
    (∀ e ∈ i.2.2.1, (e.1 < i.2.1.length ∧ e.2 < i.2.1.length) ∧
      (∀ e' ∈ i.2.2.1, (e.1 = e'.1 → e = e') ∧ (e.2 = e'.2 → e = e')) ∧
      ∀ s < i.1.length, due c e.1 ≤ (cell c e.2 s).1) ∧
    (∀ j < i.2.1.length, ∀ s < i.1.length,
      (cell c j s).2 ∈ i.1.getD s [] ∧ (cell c j s).1 < due c j ∧
      (s + 1 < i.1.length → (cell c j s).1 < (cell c j (s + 1)).1) ∧
      ∀ k < i.2.1.length, ∀ t < i.1.length, cell c j s = cell c k t → j = k ∧ s = t) ∧
    ∑ j : Fin i.2.1.length, i.2.1.get j * due c j ≤ i.2.2.2 := by
  have hs : ((List.range i.2.1.length).map fun j => i.2.1.getD j 0 * due c j).sum =
      ∑ j : Fin i.2.1.length, i.2.1.get j * due c j := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_range]
    simp
  have hd : (i.1.map List.toFinset).Nodup ↔ i.1.Pairwise fun m m' =>
      ¬((∀ k ∈ m, k ∈ m') ∧ ∀ k ∈ m', k ∈ m) := by
    simp [List.Nodup, List.pairwise_map, Finset.Subset.antisymm_iff, Finset.subset_iff]
  simp only [check, hs, StagesWellFormed, hd, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.isEmpty_iff,
    List.dedup_eq_self, ← imp_iff_not_or, forall_and]
  tauto

/-! ### Soundness -/

private theorem sound {i : Shop} {c : Ticket} (h : check (i, c) = true) :
    WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i := by
  obtain ⟨⟨stages, sets, nd⟩, arcs, slot, budget⟩ := check_iff.mp h
  have pos := List.length_pos_iff_ne_nil.mpr stages.1
  have strict {x y : ℕ} (p : Relation.TransGen (fun u v => (u, v) ∈ i.2.2.1) x y) :
      due c x < due c y := by
    have step {u v : ℕ} (e : (u, v) ∈ i.2.2.1) : due c u < due c v :=
      ((arcs _ e).2.2 0 pos).trans_lt (slot v (arcs _ e).1.2 0 pos).2.1
    induction p with
    | single e => exact step e
    | tail _ e ih => exact ih.trans (step e)
  have allowed (j : Fin i.2.1.length) (s : Fin i.1.length) : (cell c j s).2 ∈ i.1.get s := by
    simpa using (slot j j.isLt s s.isLt).1
  have late (j : Fin i.2.1.length) :
      completionTime (fun _ (_ : Fin i.1.length) => 1) (fun j s => (cell c j s).1) j ≤ due c j :=
    Finset.sup_le fun s _ => (slot j j.isLt s s.isLt).2.1
  refine ⟨⟨stages, sets, nd, fun e he => (arcs e he).1,
    fun e he e' he' => ((arcs e he).2.1 e' he').1, fun e he e' he' => ((arcs e he).2.1 e' he').2,
    fun _ p => (strict p).false⟩, fun j s => (cell c j s).1,
    fun j s => ⟨(cell c j s).2, stages.2.1 _ (i.1.get_mem s) _ (allowed j s)⟩,
    ⟨⟨allowed, fun j s => (slot j j.isLt s s.isLt).2.2.1, fun j s k t ne eq => ?_⟩,
      fun j k e t => (late j).trans ((arcs _ e).2.2 t t.isLt)⟩,
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (late j)).trans budget⟩
  rw [Nat.Ico_succ_singleton, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
  intro same
  obtain ⟨e, f⟩ := (slot j j.isLt s s.isLt).2.2.2 k k.isLt t t.isLt
    (Prod.ext same (congrArg Fin.val eq))
  exact ne (Prod.ext (Fin.ext e) (Fin.ext f))

/-! ### Completeness -/

-- A feasible instance has a schedule within its bound in which every start is less than the number
-- of operations: replace each start by the number of distinct earlier starts.
private theorem compact {i : Shop}
    (h : MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i) :
    ∃ (σ : Fin i.2.1.length → Fin i.1.length → ℕ) (a : Fin i.2.1.length → Fin i.1.length → Fin 2),
      IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a ∧
      ∑ j, i.2.1.get j * completionTime (fun _ _ => 1) σ j ≤ i.2.2.2 ∧
      ∀ j s, σ j s < i.2.1.length * i.1.length := by
  obtain ⟨σ, a, ⟨⟨allowed, flow, free⟩, prec⟩, cost⟩ := h
  let times := Finset.univ.image fun p : Fin i.2.1.length × Fin i.1.length => σ p.1 p.2
  have mem (j s) : σ j s ∈ times := Finset.mem_image_of_mem _ (Finset.mem_univ (j, s))
  have strict {j s n} (e : σ j s < n) : Nat.count (· ∈ times) (σ j s) < Nat.count (· ∈ times) n :=
    Nat.count_strict_mono (mem j s) e
  refine ⟨fun j s => Nat.count (· ∈ times) (σ j s), a,
    ⟨⟨allowed, fun j s hs => strict (flow j s hs), fun j s k t ne eq => ?_⟩, fun j k e t =>
      Finset.sup_le fun s _ => strict ((Finset.le_sup (f := fun s => σ j s + 1)
        (Finset.mem_univ s)).trans (prec j k e t))⟩,
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Finset.sup_mono_fun fun s _ =>
      Nat.add_le_add_right (Nat.count_le _) 1)).trans cost, fun j s => ?_⟩
  · have hn := free j s k t ne eq
    simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at hn ⊢
    exact fun e => hn (Nat.count_injective (mem j s) (mem k t) e)
  · refine (Nat.count_lt_card times.finite_toSet (mem j s)).trans_le ?_
    simpa using Finset.card_image_le (s := Finset.univ)
      (f := fun p : Fin i.2.1.length × Fin i.1.length => σ p.1 p.2)

private theorem complete {i : Shop} (wf : WellFormed i)
    (h : MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i) :
    ∃ c : Ticket, check (i, c) = true ∧ c.length = i.2.1.length ∧
      ∀ r ∈ c, r.1 ≤ i.2.1.length * i.1.length + 1 ∧ r.2.length = i.1.length ∧
        ∀ o ∈ r.2, o.1 ≤ i.2.1.length * i.1.length + 1 ∧ o.2 ≤ i.2.1.length * i.1.length + 1 := by
  obtain ⟨σ, a, ⟨⟨allowed, flow, free⟩, prec⟩, cost, small⟩ := compact h
  let c : Ticket := List.ofFn fun j =>
    (completionTime (fun _ _ => 1) σ j, List.ofFn fun s => (σ j s, (a j s).val))
  have hc {j s : ℕ} (hj : j < i.2.1.length) (hs : s < i.1.length) :
      cell c j s = (σ ⟨j, hj⟩ ⟨s, hs⟩, (a ⟨j, hj⟩ ⟨s, hs⟩).val) := by simp [cell, c, hj, hs]
  have hd {j : ℕ} (hj : j < i.2.1.length) :
      due c j = completionTime (fun _ _ => 1) σ ⟨j, hj⟩ := by simp [due, c, hj]
  refine ⟨c, check_iff.mpr ⟨⟨wf.1, wf.2.1, wf.2.2.1⟩, fun e he => ?_, fun j hj s hs => ?_, ?_⟩,
    by simp [c], ?_⟩
  · obtain ⟨hj, hk⟩ := wf.2.2.2.1 e he
    refine ⟨⟨hj, hk⟩, fun e' he' => ⟨wf.2.2.2.2.1 e he e' he', wf.2.2.2.2.2.1 e he e' he'⟩,
      fun s hs => ?_⟩
    rw [hd hj, hc hk hs]
    exact prec ⟨_, hj⟩ ⟨_, hk⟩ he _
  · rw [hc hj hs, hd hj]
    refine ⟨by simpa [hs] using allowed ⟨j, hj⟩ ⟨s, hs⟩,
      Finset.le_sup (f := fun t => σ ⟨j, hj⟩ t + 1) (Finset.mem_univ _), fun h => ?_,
      fun k hk t ht eq => ?_⟩
    · rw [hc hj h]
      exact flow ⟨j, hj⟩ ⟨s, hs⟩ h
    · rw [hc hk ht, Prod.mk.injEq] at eq
      by_contra ne
      have clash := free ⟨j, hj⟩ ⟨s, hs⟩ ⟨k, hk⟩ ⟨t, ht⟩ (by simpa using ne) (Fin.ext eq.2)
      simp [eq.1] at clash
  · simpa only [hd (Fin.isLt _)] using cost
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    have late : completionTime (fun _ _ => 1) σ j ≤ i.2.1.length * i.1.length + 1 :=
      Finset.sup_le fun s _ => Nat.add_le_add_right (small j s).le 1
    refine ⟨late, by simp, fun o ho => ?_⟩
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ho
    have := small j s
    have := (a j s).isLt
    exact ⟨by omega, by omega⟩

/-- **MPM FLOW SHOP FMPM2|chains;p_ij=1|Σw_iC_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopTwoMachinesUnitChainsWeightedCompletion_mem_NP :
    mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have n := polyCanonical_nat
  have d := polyDecodable_nat
  obtain ⟨q, hq⟩ := PolyRaw.length_bound (f := fun i : Shop => i.2.1.length * i.1.length + 1)
    (by fun_prop)
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list n)) (polyCanonical_prod
      (polyCanonical_list n) (polyCanonical_prod (polyCanonical_list (polyCanonical_prod n n)) n)))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list d)) (polyDecodable_prod
      (polyDecodable_list d) (polyDecodable_prod (polyDecodable_list (polyDecodable_prod d d)) d)))
    (polyCanonical_list (polyCanonical_prod n (polyCanonical_list (polyCanonical_prod n n))))
    (polyDecodable_list (polyDecodable_prod d (polyDecodable_list (polyDecodable_prod d d))))
    (P := fun i => WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsWeightedCompletionFeasible i)
    (fun x => ?_) polyCheck (fun _ _ => sound)
    (.X * (2 * (2 * q + 1 + .X * (2 * (2 * q + 1 + q) + 1)) + 1)) fun i ⟨wf, h⟩ => ?_
  · cases hx : bitDecode (α := Shop) x <;>
      simp [mpmFlowShopTwoMachinesUnitChainsWeightedCompletionDec, hx]
  · obtain ⟨c, hc, hl, hb⟩ := complete wf h
    have size {k : ℕ} (hk : k ≤ i.2.1.length * i.1.length + 1) :=
      (PolyRaw.length_encode_nat_mono hk).trans (hq i)
    have jobs : i.2.1.length ≤ (bitEncode i).length := (PolyRaw.length_le_encode_list _).trans
      ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
    have stages : i.1.length ≤ (bitEncode i).length :=
      (PolyRaw.length_le_encode_list _).trans (PolyRaw.length_encode_fst_le i)
    refine ⟨c, hc, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat,
      Polynomial.eval_one]
    refine (PolyRaw.length_encode_list_le c _ fun r hr => ?_).trans
      (Nat.mul_le_mul_right _ (hl.trans_le jobs))
    obtain ⟨h₁, h₂, h₃⟩ := hb r hr
    rw [PolyRaw.length_encode_prod]
    refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (size h₁)) 1)
      ((PolyRaw.length_encode_list_le r.2 _ fun o ho => ?_).trans
        (Nat.mul_le_mul_right _ (h₂.trans_le stages)))
    rw [PolyRaw.length_encode_prod]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (size (h₃ o ho).1)) 1)
      (size (h₃ o ho).2)

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsWeightedCompletion
