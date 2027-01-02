/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i belongs to NP

Source:
P. Brucker, *Scheduling Algorithms*, 5th ed., Springer (2007), doi:10.1007/978-3-540-69516-5,
Chapter 10 (the MPM flow-shop model).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardinessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.SuccPred.Archimedean

/-!
# MPM flow shop with chains, unit operations and a bound on total tardiness

This module proves `mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP`: the problem
`FMPM2|chains;p_ij=1|ΣT_i` belongs to NP.

For a well-formed, feasible instance with `n` jobs and `r` stages, ranking the occupied
start times gives a feasible schedule with start times at most `n * r`. The witness built
from this schedule records just the start time and machine of each operation. The verifier
checks stage order and computes each job's tardiness from its last stage and due date.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness

open MPMOpenShopTwoMachinesUnitChainsLateJobs
  (MPMOpenShopTwoMachinesUnitChainsLateJobsInstance WellFormed)
open MultipurposeFlowShopPrecedenceMakespan (IsPrecedenceSchedule completionTime StagesWellFormed)
open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop
open Cslib.Complexity.PolyTimeKit

section Helpers

private abbrev Inst := MPMOpenShopTwoMachinesUnitChainsLateJobsInstance
private abbrev Table := List (List (ℕ × ℕ))
private abbrev J (i : Inst) := Fin i.2.1.length
private abbrev S (i : Inst) := Fin i.1.length

private abbrev stageCheck (i : Inst) : Prop :=
  0 < i.1.length ∧
  (∀ m ∈ i.1, 0 < m.length ∧ ∀ k ∈ m, k < 2) ∧
  ∀ s ∈ List.range i.1.length, ∀ t ∈ List.range i.1.length,
    (∀ k ∈ i.1.getD s [], k ∈ i.1.getD t []) →
    (∀ k ∈ i.1.getD t [], k ∈ i.1.getD s []) → s = t

private abbrev arcCheck (es : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  es.Nodup ∧ (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧
  (∀ a ∈ es, ∀ b ∈ es, a.1 = b.1 → a = b) ∧
  (∀ a ∈ es, ∀ b ∈ es, a.2 = b.2 → a = b)

private def op (w : Table) (j s : ℕ) := (w.getD j []).getD s (0, 0)

private def total (i : Inst) (w : Table) : ℕ :=
  ((List.range i.2.1.length).map fun j =>
    (op w j (i.1.length - 1)).1 + 1 - i.2.1.getD j 0).sum

private def check (z : Inst × Table) : Bool :=
  let i := z.1
  let w := z.2
  decide (stageCheck i ∧ arcCheck i.2.2.1 i.2.1.length ∧
    (∀ j ∈ List.range i.2.1.length, ∀ s ∈ List.range i.1.length,
      (op w j s).2 ∈ i.1.getD s [] ∧
      (s + 1 < i.1.length → (op w j s).1 < (op w j (s + 1)).1)) ∧
    (∀ j ∈ List.range i.2.1.length, ∀ s ∈ List.range i.1.length,
      ∀ k ∈ List.range i.2.1.length, ∀ t ∈ List.range i.1.length,
        op w j s = op w k t → j = k ∧ s = t) ∧
    (∀ e ∈ i.2.2.1, ∀ s ∈ List.range i.1.length, ∀ t ∈ List.range i.1.length,
      (op w e.1 s).1 < (op w e.2 t).1) ∧
    total i w ≤ i.2.2.2)

attribute [local fun_prop] PolyRaw.le PolyRaw.listSum

private theorem polyCheck : PolyRaw check := by
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by
    simp [imp_iff_not_or]
  unfold check stageCheck arcCheck total op
  simp only [← List.dedup_eq_self, ↓List.decide_forall_mem, Bool.decide_and, imp]
  fun_prop

private theorem getD_fin {X : Type} (l : List X) (j : Fin l.length) (d : X) :
    l.getD j.val d = l.get j := List.getD_eq_getElem _ _ j.isLt

private theorem stage_iff {i : Inst} :
    stageCheck i ↔ StagesWellFormed 2 i.1 ∧ ∀ m ∈ i.1, m ≠ [] := by
  simp only [stageCheck, ← List.map_coe_finRange_eq_range, List.forall_mem_map,
    List.mem_finRange, forall_const, getD_fin, StagesWellFormed, List.length_pos_iff,
    List.nodup_iff_injective_get]
  constructor
  · rintro ⟨h, hm, hu⟩
    refine ⟨⟨h, fun m h' => (hm m h').2, ?_⟩, fun m h' => (hm m h').1⟩
    intro s t he
    simp only [List.get_eq_getElem, List.getElem_map] at he
    exact Fin.ext (hu ⟨s.val, by simpa using s.isLt⟩ ⟨t.val, by simpa using t.isLt⟩
      (fun k hk => List.mem_toFinset.mp (he ▸ List.mem_toFinset.mpr hk))
      (fun k hk => List.mem_toFinset.mp (he.symm ▸ List.mem_toFinset.mpr hk)))
  · rintro ⟨⟨h, hb, hu⟩, hn⟩
    refine ⟨h, fun m hm => ⟨hn m hm, hb m hm⟩, fun s t hst hts => ?_⟩
    have he : (i.1.get s).toFinset = (i.1.get t).toFinset := by
      ext k
      simp only [List.mem_toFinset]
      exact ⟨hst k, hts k⟩
    have heq := hu (a₁ := ⟨s.val, by simp⟩) (a₂ := ⟨t.val, by simp⟩)
      (by simpa using he)
    simpa using congrArg Fin.val heq

private theorem unit_disjoint (s t : ℕ) :
    Disjoint (Finset.Ico s (s + 1)) (Finset.Ico t (t + 1)) ↔ s ≠ t := by
  simp [Nat.Ico_succ_singleton]

private theorem total_eq (i : Inst) (w : Table) :
    total i w = ∑ j : J i, ((op w j.val (i.1.length - 1)).1 + 1 - i.2.1.get j) := by
  rw [total, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
    ← Fin.sum_univ_eq_sum_range]
  simp only [getD_fin]

private theorem sound {i : Inst} {w : Table} (hc : check (i, w) = true) :
    WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i := by
  simp only [check, decide_eq_true_eq, ← List.map_coe_finRange_eq_range, List.forall_mem_map,
    List.mem_finRange, forall_const, getD_fin, total_eq] at hc
  obtain ⟨hs, ha, hm, hf, ho, hk⟩ := hc
  obtain ⟨hs, hn⟩ := stage_iff.mp hs
  have hpos := List.length_pos_iff.mpr hs.1
  have ac : ∀ j, ¬ Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j j := by
    let s : S i := ⟨0, hpos⟩
    let f := fun j => (op w j s).1
    have inc {j k : ℕ} (p : Relation.TransGen (fun j k => (j, k) ∈ i.2.2.1) j k) :
        f j < f k := by
      induction p with
      | single h => exact ho _ h s s
      | tail _ h ih => exact ih.trans (ho _ h s s)
    exact fun _ h => lt_irrefl _ (inc h)
  refine ⟨⟨hs, hn, ha.1, ha.2.1, ha.2.2.1, ha.2.2.2, ac⟩, ?_⟩
  let σ : J i → S i → ℕ := fun j s => (op w j s).1
  let a : J i → S i → Fin 2 := fun j s =>
    ⟨(op w j s).2, hs.2.1 _ (List.get_mem _ _) _ (hm j s).1⟩
  refine ⟨σ, a, ⟨⟨fun j s => (hm j s).1, fun j s => (hm j s).2, ?_⟩, ?_⟩, ?_⟩
  · intro j s k t h he
    apply (unit_disjoint _ _).mpr
    intro e
    obtain ⟨h₁, h₂⟩ := hf j s k t (Prod.ext e (congrArg Fin.val he))
    exact h (Prod.ext (Fin.ext h₁) (Fin.ext h₂))
  · intro j k h t
    exact Finset.sup_le fun s _ => ho (j.val, k.val) h s t
  · refine le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right ?_ _) hk
    have mono : MonotoneOn (fun s => (op w j s).1) (Set.Iio i.1.length) :=
      monotoneOn_of_le_succ Set.ordConnected_Iio fun s _ hs ht => ((hm j ⟨s, hs⟩).2 ht).le
    exact Finset.sup_le fun s _ => Nat.add_le_add_right
      (mono s.isLt (Nat.sub_lt hpos Nat.one_pos) (Nat.le_sub_one_of_lt s.isLt)) 1

/-! ## Compressing the time axis -/

private theorem compact {i : Inst}
    (h : MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i) :
    ∃ (σ : J i → S i → ℕ) (a : J i → S i → Fin 2),
      IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a ∧
      (∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j)) ≤ i.2.2.2 ∧
      ∀ j s, σ j s ≤ i.2.1.length * i.1.length := by
  obtain ⟨σ, a, ⟨⟨hm, hst, hd⟩, hp⟩, hl⟩ := h
  let slots := Finset.univ.image (fun p : J i × S i => σ p.1 p.2)
  let rank := fun t => (slots.filter (· < t)).card
  have mono {j k : J i} {s t : S i} (h : σ j s < σ k t) :
      rank (σ j s) < rank (σ k t) := by
    apply Finset.card_lt_card
    refine ⟨fun _ hu => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2.trans h⟩, ?_⟩
    intro he
    have hmem : σ j s ∈ slots := Finset.mem_image.mpr ⟨(j, s), Finset.mem_univ _, rfl⟩
    exact lt_irrefl _ (Finset.mem_filter.mp (he (Finset.mem_filter.mpr ⟨hmem, h⟩))).2
  have inj {j k : J i} {s t : S i} (h : rank (σ j s) = rank (σ k t)) :
      σ j s = σ k t := le_antisymm (not_lt.mp fun e => (mono e).ne h.symm)
        (not_lt.mp fun e => (mono e).ne h)
  have hrank (t : ℕ) : rank t ≤ t := le_trans
    (Finset.card_le_card fun u hu => Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
    (Finset.card_range t).le
  refine ⟨fun j s => rank (σ j s), a, ⟨⟨hm, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact fun j s hs => mono (hst j s hs)
  · exact fun j s k t h he => (unit_disjoint _ _).mpr fun e =>
      (unit_disjoint _ _).mp (hd j s k t h he) (inj e)
  · intro j k h t
    apply Finset.sup_le
    intro s hs
    apply mono
    exact Nat.succ_le_iff.mp ((Finset.le_sup (f := fun u => σ j u + 1) hs).trans (hp j k h t))
  · refine le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right ?_ _) hl
    exact Finset.sup_le fun s _ => (Nat.add_le_add_right (hrank _) 1).trans
      (Finset.le_sup (f := fun u => σ j u + 1) (Finset.mem_univ s))
  · intro j s
    exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp [J, S]))

private def table {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2) : Table :=
  List.ofFn fun j => List.ofFn fun s => (σ j s, (a j s).val)

private theorem op_table {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2)
    (j : J i) (s : S i) : op (table σ a) j.val s.val = (σ j s, (a j s).val) := by
  simp [op, table, List.getD, j.isLt, s.isLt]

private theorem complete {i : Inst} (hw : WellFormed i) {σ : J i → S i → ℕ}
    {a : J i → S i → Fin 2} (hs : IsPrecedenceSchedule 2 i.1 i.2.2.1 σ a)
    (hl : (∑ j, (completionTime (fun _ _ => 1) σ j - i.2.1.get j)) ≤ i.2.2.2) :
    check (i, table σ a) = true := by
  obtain ⟨⟨hm, hst, hd⟩, hp⟩ := hs
  obtain ⟨hw, hn, ha, hb, h₁, h₂, -⟩ := hw
  simp only [check, decide_eq_true_eq, ← List.map_coe_finRange_eq_range, List.forall_mem_map,
    List.mem_finRange, forall_const, getD_fin, total_eq, op_table]
  refine ⟨stage_iff.mpr ⟨hw, hn⟩, ⟨ha, hb, h₁, h₂⟩, fun j s => ⟨hm j s, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    rw [op_table σ a j ⟨s.val + 1, h⟩]
    exact hst j s h
  · intro j s k t he
    by_contra hne
    exact (unit_disjoint _ _).mp (hd j s k t
      (fun e => hne ⟨congrArg (fun p => p.1.val) e, congrArg (fun p => p.2.val) e⟩)
      (Fin.ext (congrArg Prod.snd he))) (congrArg Prod.fst he)
  · intro e he s t
    obtain ⟨hj, hk⟩ := hb e he
    let j : J i := ⟨e.1, hj⟩
    let k : J i := ⟨e.2, hk⟩
    change (op (table σ a) j.val s.val).1 < (op (table σ a) k.val t.val).1
    rw [op_table, op_table]
    exact (Finset.le_sup (f := fun u => σ j u + 1) (Finset.mem_univ s)).trans (hp j k he t)
  · refine le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le_sub_right ?_ _) hl
    let last : S i := ⟨i.1.length - 1, Nat.sub_lt (List.length_pos_iff.mpr hw.1) Nat.one_pos⟩
    rw [op_table σ a j last]
    exact Finset.le_sup (f := fun u => σ j u + 1) (Finset.mem_univ last)

private theorem len_table {i : Inst} (σ : J i → S i → ℕ) (a : J i → S i → Fin 2) (n b : ℕ)
    (hj : i.2.1.length ≤ n) (hs : i.1.length ≤ n) (hb : ∀ j s, σ j s ≤ b) :
    (bitEncode (table σ a)).length ≤ n * (2 * (n * (2 * (2 * b + 2) + 1)) + 1) := by
  have h := length_bitEncode_list_le (l := table σ a) (m := n * (2 * (2 * b + 2) + 1)) (by
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hrow
    have h := length_bitEncode_list_le (l := List.ofFn fun s => (σ j s, (a j s).val))
      (m := 2 * b + 2) (by
      intro e he
      obtain ⟨s, rfl⟩ := List.mem_ofFn.mp he
      have h₁ := size_le_self (σ j s)
      have h₂ := size_le_self (a j s).val
      have h₃ := hb j s
      have h₄ := (a j s).isLt
      simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega)
    rw [List.length_ofFn] at h
    exact h.trans (Nat.mul_le_mul_right _ hs))
  rw [show (table σ a).length = i.2.1.length by simp [table]] at h
  exact h.trans (Nat.mul_le_mul_right _ hj)

end Helpers

/-- **MPM FLOW SHOP FMPM2|chains;p_ij=1|ΣT_i belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem mpmFlowShopTwoMachinesUnitChainsTotalTardiness_mem_NP :
    mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have cp := polyCanonical_list (polyCanonical_prod cn cn)
  have dp := polyDecodable_list (polyDecodable_prod dn dn)
  let X : Polynomial ℕ := Polynomial.X
  refine mem_NP_of_polyRaw (α := Inst) (β := Table)
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list cn))
      (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_prod cp cn)))
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list dn))
      (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_prod dp dn)))
    (polyCanonical_list cp) (polyDecodable_list dp)
    (P := fun i => WellFormed i ∧ MPMFlowShopTwoMachinesUnitChainsTotalTardinessFeasible i)
    (fun x => ?_) polyCheck (fun _ _ h => sound h)
    (X * (2 * (X * (2 * (2 * (X * X) + 2) + 1)) + 1)) ?_
  · cases hx : bitDecode (α := Inst) x <;>
      simp [mpmFlowShopTwoMachinesUnitChainsTotalTardinessDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨σ, a, hs, hl, hb⟩ := compact hf
    let n := (bitEncode i).length
    have hj : i.2.1.length ≤ n := by
      have := PolyRaw.length_le_encode_list i.2.1
      simp only [n, length_bitEncode_prod]
      omega
    have hr : i.1.length ≤ n := by
      have := PolyRaw.length_le_encode_list i.1
      simp only [n, length_bitEncode_prod]
      omega
    refine ⟨table σ a, complete hw hs hl, ?_⟩
    simpa [X] using len_table σ a n (n * n) hj hr
      (fun j s => (hb j s).trans (Nat.mul_le_mul hj hr))

end MetaMathlibExt.Complexity.NPComplete.MPMFlowShopTwoMachinesUnitChainsTotalTardiness
