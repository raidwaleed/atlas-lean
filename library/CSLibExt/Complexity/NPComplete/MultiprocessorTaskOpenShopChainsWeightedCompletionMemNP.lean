/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.GetD
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin

/-!
# NP membership for two-machine unit-time MPT open shops with chains and weights

Rank the occupied start times, preserving strict comparisons and never delaying a job.
The certificate lists, for each job, its start times and an upper bound on its completion time.
The verifier charges these bounds to the budget, with binary arithmetic. It uses the
same completion bounds for precedence, so strict increase along arcs rules out cycles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MultipurposeFlowShopPrecedenceMakespan (completionTime)
open MultiprocessorTaskOpenShopPrecedenceMakespan
  (IsMPTOpenShopSchedule IsMPTOpenShopPrecedenceSchedule)

private abbrev Instance :=
  MultiprocessorTaskOpenShopChainsTardiness.MultiprocessorTaskOpenShopChainsTardinessInstance

-- For each job, its start times by stage and an upper bound on its completion time.
-- Missing entries denote zero; all checks use the same total lookups.
private abbrev Sheet := List (List ℕ × ℕ)

private abbrev slot (w : Sheet) (j s : ℕ) := (w.getD j ([], 0)).1.getD s 0

private abbrev finish (w : Sheet) (j : ℕ) := (w.getD j ([], 0)).2

-- Every condition of well-formedness except that the arcs form no cycle.
private abbrev Layout (i : Instance) :=
  i.1 = 2 ∧ (i.2.1 ≠ [] ∧ (∀ M ∈ i.2.1, ∀ k ∈ M, k < i.1) ∧ (i.2.1.map List.toFinset).Nodup) ∧
  (∀ job ∈ i.2.2.1.map Prod.fst, job.length = i.2.1.length ∧ ∀ p ∈ job, p = 1) ∧
  0 < i.2.2.1.length ∧ i.2.2.2.1.Nodup ∧
  (∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length) ∧
  (∀ a ∈ i.2.2.2.1, ∀ b ∈ i.2.2.2.1, a.1 = b.1 → a = b) ∧
  ∀ a ∈ i.2.2.2.1, ∀ b ∈ i.2.2.2.1, a.2 = b.2 → a = b

private abbrev Conflicts (i : Instance) (w : Sheet) :=
  ∀ j ∈ List.range i.2.2.1.length, ∀ s ∈ List.range i.2.1.length,
  ∀ k ∈ List.range i.2.2.1.length, ∀ t ∈ List.range i.2.1.length,
    slot w j s = slot w k t →
      (j = k ∨ ∃ m ∈ i.2.1.getD s [], m ∈ i.2.1.getD t []) → j = k ∧ s = t

private abbrev Ledger (i : Instance) (w : Sheet) :=
  (∀ j ∈ List.range i.2.2.1.length, ∀ s ∈ List.range i.2.1.length, slot w j s < finish w j) ∧
  (∀ e ∈ i.2.2.2.1, ∀ s ∈ List.range i.2.1.length, finish w e.1 ≤ slot w e.2 s) ∧
  ((List.range i.2.2.1.length).map fun j => (i.2.2.1.getD j ([], 0)).2 * finish w j).sum ≤
    i.2.2.2.2

private abbrev Valid (i : Instance) (w : Sheet) := Layout i ∧ Conflicts i w ∧ Ledger i w

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum PolyRaw.listPairwise in
private theorem polyValid : PolyRaw fun q : Instance × Sheet => decide (Valid q.1 q.2) := by
  have distinct (l : List (List ℕ)) : (l.map List.toFinset).Nodup ↔
      l.Pairwise fun a b => (!(a.all (decide <| · ∈ b) && b.all (decide <| · ∈ a))) = true := by
    simp only [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine List.Pairwise.iff fun a b => ?_
    simp only [ne_eq, Finset.ext_iff, List.mem_toFinset]
    grind
  simp only [distinct, ← List.dedup_eq_self, imp_iff_not_or, ne_eq, Bool.decide_and,
    Bool.decide_or, decide_not, List.decide_forall_mem, List.decide_exists_mem]
  fun_prop

private abbrev Job (i : Instance) := Fin i.2.2.1.length
private abbrev Stage (i : Instance) := Fin i.2.1.length

private theorem conflicts_iff {i : Instance} {w : Sheet} :
    Conflicts i w ↔ IsMPTOpenShopSchedule i.2.1 (fun _ _ => 1)
      fun (j : Job i) (s : Stage i) => slot w j s := by
  simp only [Conflicts, List.mem_range, IsMPTOpenShopSchedule, Nat.Ico_succ_singleton,
    Finset.disjoint_singleton]
  constructor
  · intro h
    exact ⟨fun j s t ne e => ne (Fin.ext (h j j.2 s s.2 j j.2 t t.2 e (.inl rfl)).2),
      fun j s k t ne m e => ne (by
        have := h j j.2 s s.2 k k.2 t t.2 e (.inr (by simpa only [List.getD_eq_get] using m))
        exact Prod.ext (Fin.ext this.1) (Fin.ext this.2))⟩
  · rintro ⟨a, b⟩ j hj s hs k hk t ht e (rfl | m)
    · by_contra ne
      exact a ⟨j, hj⟩ ⟨s, hs⟩ ⟨t, ht⟩ (by simpa using ne) e
    · by_contra ne
      exact b ⟨j, hj⟩ ⟨s, hs⟩ ⟨k, hk⟩ ⟨t, ht⟩ (by simpa using ne)
        (by simpa only [← List.getD_eq_get _ []] using m) e

private theorem charge_eq (i : Instance) (w : Sheet) :
    ((List.range i.2.2.1.length).map fun j => (i.2.2.1.getD j ([], 0)).2 * finish w j).sum =
      ∑ j : Job i, weight i j * finish w j := by
  refine (Finset.sum_range fun j => (i.2.2.1.getD j ([], 0)).2 * finish w j).trans ?_
  simp only [weight, List.getD_eq_get]

private theorem sound {i : Instance} {w : Sheet} (h : Valid i w) :
    WellFormed i ∧ MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible i := by
  obtain ⟨⟨hm, hst, hunit, hn, hd, he, hf, ht⟩, conflict, hrow, hprec, hend⟩ := h
  simp only [List.mem_range] at hrow hprec
  have upper (j : Job i) :
      completionTime (fun _ _ => 1) (fun (j : Job i) (s : Stage i) => slot w j s) j ≤
        finish w j :=
    Finset.sup_le_iff.mpr fun s _ => hrow j j.2 s s.2
  have path {j k : ℕ} (p : Relation.TransGen (fun a b => (a, b) ∈ i.2.2.2.1) j k) :
      finish w j < finish w k := by
    have strict {j k : ℕ} (e : (j, k) ∈ i.2.2.2.1) : finish w j < finish w k :=
      have hs := List.length_pos_iff.mpr hst.1
      (hprec _ e 0 hs).trans_lt (hrow k (he _ e).2 0 hs)
    induction p with
    | single e => exact strict e
    | tail _ e ih => exact ih.trans (strict e)
  exact ⟨⟨⟨hm, hst, hunit, hd, he, hf, ht, fun j p => lt_irrefl _ (path p)⟩, hn⟩, _,
    ⟨conflicts_iff.mp conflict, fun j k e s => (upper j).trans (hprec _ e s s.2)⟩,
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (upper j)).trans (charge_eq i w ▸ hend)⟩

-- Compress *all* starts, even those of weight-zero jobs and of empty machine sets.
private theorem ranked {i : Instance}
    (h : MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible i) :
    ∃ σ : Job i → Stage i → ℕ, IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ ∧
      (∑ j, weight i j * completionTime (fun _ _ => 1) σ j) ≤ i.2.2.2.2 ∧
      ∀ j s, σ j s ≤ i.2.2.1.length * i.2.1.length := by
  obtain ⟨σ, ⟨⟨job, shared⟩, prec⟩, cost⟩ := h
  let times := Finset.univ.image fun q : Job i × Stage i => σ q.1 q.2
  let rank (t : ℕ) := (times ∩ Finset.range t).card
  have earlier (t : ℕ) : rank t ≤ t :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (Finset.card_range _)
  have order (j : Job i) (s : Stage i) {u : ℕ} (hu : σ j s < u) : rank (σ j s) < rank u := by
    apply Finset.card_lt_card
    refine ⟨Finset.inter_subset_inter (Finset.Subset.refl _) (Finset.range_mono hu.le), ?_⟩
    have ht : σ j s ∈ times := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
    intro sub
    have := sub (Finset.mem_inter.mpr ⟨ht, Finset.mem_range.mpr hu⟩)
    simpa using (Finset.mem_inter.mp this).2
  let τ (j : Job i) (s : Stage i) := rank (σ j s)
  have sep (j : Job i) (s : Stage i) (k : Job i) (t : Stage i) (h : σ j s ≠ σ k t) :
      τ j s ≠ τ k t := by
    rcases lt_or_gt_of_ne h with hl | hg
    · exact (order j s hl).ne
    · exact (order k t hg).ne'
  simp only [Nat.Ico_succ_singleton, Finset.disjoint_singleton] at job shared
  refine ⟨τ, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [IsMPTOpenShopSchedule, Nat.Ico_succ_singleton, Finset.disjoint_singleton]
    exact ⟨fun j s t e => sep _ _ _ _ (job j s t e),
      fun j s k t e m => sep _ _ _ _ (shared j s k t e m)⟩
  · intro j k e t
    exact Finset.sup_le_iff.mpr fun s hs => order j s (Finset.sup_le_iff.mp (prec j k e t) s hs)
  · refine le_trans (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ ?_) cost
    exact Finset.sup_le_iff.mpr fun s hs =>
      (Nat.add_le_add_right (earlier (σ j s)) 1).trans (Finset.le_sup (f := fun t => σ j t + 1) hs)
  · intro j s
    apply le_trans (Finset.card_le_card Finset.inter_subset_left)
    exact Finset.card_image_le.trans (by simp [Job, Stage])

private theorem complete {i : Instance} (hw : WellFormed i)
    (h : MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible i) :
    ∃ w, Valid i w ∧ (bitEncode w).length ≤ 16 * ((bitEncode i).length + 1) ^ 3 := by
  obtain ⟨σ, hσ, cost, small⟩ := ranked h
  let C := completionTime (fun _ _ => 1) σ
  let w : Sheet := List.ofFn fun j => (List.ofFn (σ j), C j)
  have row (j : Job i) : w.getD j ([], 0) = (List.ofFn (σ j), C j) := by
    rw [List.getD_eq_getElem _ _ (by simp [w]), List.getElem_ofFn]
  have start (j : Job i) (s : Stage i) : slot w j s = σ j s := by
    rw [slot, row, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have done (j : Job i) : finish w j = C j := by rw [finish, row]
  obtain ⟨⟨hm, hst, hu, hd, he, hf, ht, _⟩, hn⟩ := hw
  refine ⟨w, ⟨⟨hm, hst, hu, hn, hd, he, hf, ht⟩, conflicts_iff.mpr ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [start] using hσ.1
  · intro j hj s hs
    rw [List.mem_range] at hj hs
    rw [start ⟨j, hj⟩ ⟨s, hs⟩, done ⟨j, hj⟩]
    exact Finset.le_sup (f := fun t => σ ⟨j, hj⟩ t + 1) (Finset.mem_univ _)
  · intro e he' s hs
    rw [List.mem_range] at hs
    rw [start ⟨e.2, (he e he').2⟩ ⟨s, hs⟩, done ⟨e.1, (he e he').1⟩]
    exact hσ.2 ⟨e.1, (he e he').1⟩ ⟨e.2, (he e he').2⟩ he' _
  · simpa only [charge_eq, done] using cost
  · obtain ⟨L, hL⟩ : ∃ L, L = (bitEncode i).length := ⟨_, rfl⟩
    have hs := PolyRaw.length_le_encode_list i.2.1
    have hj := PolyRaw.length_le_encode_list i.2.2.1
    rw [← hL]
    simp only [PolyRaw.length_encode_prod] at hL
    have size {a : ℕ} (ha : a ≤ i.2.2.1.length * i.2.1.length + 1) : a.size ≤ 2 * L + 1 := by
      rw [Nat.size_le, pow_succ, two_mul, pow_add]
      have := Nat.mul_le_mul (by omega : i.2.2.1.length ≤ L) (by omega : i.2.1.length ≤ L)
      have := Nat.mul_lt_mul'' (Nat.lt_two_pow_self (n := L)) (Nat.lt_two_pow_self (n := L))
      omega
    have entry : ∀ x ∈ w, (bitEncode x).length ≤ 2 * (L * (4 * L + 3)) + 2 * L + 2 := by
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have hr := list_nat_encode_length_le (List.ofFn (σ j)) (2 * L + 1) fun a ha => by
        obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
        exact size ((small j s).trans (Nat.le_succ _))
      have hc : (C j).size ≤ 2 * L + 1 :=
        size (Finset.sup_le_iff.mpr fun s _ => Nat.succ_le_succ (small j s))
      rw [List.length_ofFn] at hr
      have := hr.trans (Nat.mul_le_mul_right _ (by omega : i.2.1.length ≤ L))
      rw [show 2 * (2 * L + 1) + 1 = 4 * L + 3 by ring] at this
      simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    refine (PolyRaw.length_encode_list_le w _ entry).trans ?_
    rw [List.length_ofFn]
    refine (Nat.mul_le_mul_right _ (by omega : i.2.2.1.length ≤ L)).trans ?_
    nlinarith

/-- **`OMPT2|chains; p_ij = 1|Σw_iC_i` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopChainsWeightedCompletion_mem_NP :
    multiprocessorTaskOpenShopChainsWeightedCompletionDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cl := polyCanonical_list cn
  have dl := polyDecodable_list dn
  refine mem_NP_of_polyRaw (α := Instance) (β := Sheet)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl) (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod cl cn)) (polyCanonical_prod
        (polyCanonical_list (polyCanonical_prod cn cn)) cn))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl) (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod dl dn)) (polyDecodable_prod
        (polyDecodable_list (polyDecodable_prod dn dn)) dn))))
    (polyCanonical_list (polyCanonical_prod cl cn)) (polyDecodable_list (polyDecodable_prod dl dn))
    (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopChainsWeightedCompletionFeasible i)
    (fun x => ?_) polyValid (fun _ _ h => sound (of_decide_eq_true h))
    (16 * (Polynomial.X + 1) ^ 3) fun i h => ?_
  · cases h : bitDecode (α := Instance) x <;>
      simp [multiprocessorTaskOpenShopChainsWeightedCompletionDec, h]
  · obtain ⟨w, valid, short⟩ := complete h.1 h.2
    exact ⟨w, decide_eq_true valid, by simpa using short⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopChainsWeightedCompletion
