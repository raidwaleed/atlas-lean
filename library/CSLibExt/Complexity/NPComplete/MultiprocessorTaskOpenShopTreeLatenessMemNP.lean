/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLatenessDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup

/-!
# MPT open shop with tree precedence and unit times belongs to NP

The verifier reads start times and a reachability matrix, taking job and stage indices from
the decoded instance. It requires at least one stage and a nonempty machine set at each stage.
In a unit-time schedule respecting the listed arcs, start times at any fixed stage increase
strictly along those arcs. If the matrix passes the closure check, its ones on job pairs then
mark exactly the pairs joined by nonempty directed paths. This lets the tree test use immediate
predecessors even when the input includes redundant arcs.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit
open MultiprocessorTaskFlowShopTreeLateness
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec UnitJobs)
open MultiprocessorTaskOpenShopPrecedenceMakespan
  (IsMPTOpenShopSchedule IsMPTOpenShopPrecedenceSchedule)

/-! ### The certificate and its checks -/

private abbrev Input := MultiprocessorTaskFlowShopTreeLatenessInstance
private abbrev Table := List (List ℕ)
private abbrev Cert := Table × Table

-- A ragged certificate still denotes a total schedule and a total relation: missing entries
-- mean start time zero or no path. All constraints are checked on the instance's full ranges.
private def cell (m : Table) (j s : ℕ) : ℕ := (m.getD j []).getD s 0

private abbrev Each {B : Type} (xs : List B) (P : ℕ → Prop) : Prop :=
  ∀ j ∈ List.range xs.length, P j

private theorem each_iff {B : Type} {xs : List B} {P : ℕ → Prop} :
    Each xs P ↔ ∀ j : Fin xs.length, P j := by
  simp [Each, Fin.forall_iff]

private abbrev Same (l r : List ℕ) : Prop :=
  (∀ a ∈ l, a ∈ r) ∧ ∀ b ∈ r, b ∈ l

private abbrev Shape (i : Input) : Prop :=
  0 < i.2.2.1.length ∧
  (0 < i.2.1.length ∧ (∀ m ∈ i.2.1, ∀ x ∈ m, x < i.1) ∧
    Each i.2.1 fun s => Each i.2.1 fun t => Same (i.2.1.getD s []) (i.2.1.getD t []) → s = t) ∧
  (∀ m ∈ i.2.1, 0 < m.length) ∧
  (∀ j ∈ i.2.2.1, j.1.length = i.2.1.length ∧ ∀ p ∈ j.1, p = 1) ∧
  ∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length

private abbrev Separate (i : Input) (m : Table) : Prop :=
  (Each i.2.2.1 fun j => Each i.2.1 fun s => Each i.2.1 fun t =>
    ¬ s = t → ¬ cell m j s = cell m j t) ∧
  (Each i.2.2.1 fun j => Each i.2.1 fun s => Each i.2.2.1 fun k => Each i.2.1 fun t =>
    ¬ (j = k ∧ s = t) → (∃ x ∈ i.2.1.getD s [], x ∈ i.2.1.getD t []) →
      ¬ cell m j s = cell m k t) ∧
  Each i.2.2.1 fun j => Each i.2.2.1 fun k => (j, k) ∈ i.2.2.2.1 →
    Each i.2.1 fun t => Each i.2.1 fun s => cell m j s < cell m k t

-- A unit operation must start strictly before the due date plus the lateness bound.
private abbrev InTime (i : Input) (m : Table) : Prop :=
  Each i.2.2.1 fun j => Each i.2.1 fun s =>
    cell m j s < (i.2.2.1.getD j ([], 0, 0)).2.1 + i.2.2.2.2.1 -
      ((i.2.2.1.getD j ([], 0, 0)).2.2 + i.2.2.2.2.2)

private abbrev Reaches (r : Table) (j k : ℕ) : Prop := cell r j k = 1

private abbrev Closed (i : Input) (r : Table) : Prop :=
  Each i.2.2.1 fun j => Each i.2.2.1 fun k =>
    (Reaches r j k ↔ (j, k) ∈ i.2.2.2.1 ∨
      ¬ Each i.2.2.1 (fun c => ¬ (Reaches r j c ∧ (c, k) ∈ i.2.2.2.1)))

private abbrev CoverArc (i : Input) (r : Table) (j k : ℕ) : Prop :=
  Reaches r j k ∧ Each i.2.2.1 fun c => ¬ (Reaches r j c ∧ Reaches r c k)

private abbrev Tree (i : Input) (r : Table) : Prop :=
  (Each i.2.2.1 fun j => Each i.2.2.1 fun a => Each i.2.2.1 fun b =>
    CoverArc i r j a → CoverArc i r j b → a = b) ∨
  (Each i.2.2.1 fun j => Each i.2.2.1 fun a => Each i.2.2.1 fun b =>
    CoverArc i r a j → CoverArc i r b j → a = b)

private def check (i : Input) (c : Cert) : Bool :=
  decide (Shape i) && decide (Separate i c.1) && decide (InTime i c.1) &&
    decide (Closed i c.2) && decide (Tree i c.2)

private theorem poly_check : PolyRaw (fun z : Input × Cert => check z.1 z.2) := by
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  have equiv (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ↔ q)] :
      decide (p ↔ q) = decide (decide p = decide q) := by simp
  unfold check Shape Same Separate InTime Closed Tree CoverArc Reaches Each cell
  simp only [Bool.decide_and, Bool.decide_or, imp, equiv, List.decide_forall_mem,
    List.decide_exists_mem]
  fun_prop

/-! ### Correctness of the checks -/

private theorem same_iff (l r : List ℕ) : Same l r ↔ l.toFinset = r.toFinset := by
  rw [Finset.ext_iff]
  simp [Same]
  grind

private theorem distinct_iff (l : Table) :
    (∀ s t : Fin l.length, (l.get s).toFinset = (l.get t).toFinset → s = t) ↔
      (l.map List.toFinset).Nodup := by
  rw [List.nodup_iff_injective_get, Function.Injective]
  simp [Fin.forall_iff, List.get_eq_getElem]

private def Basic (i : Input) : Prop :=
  i.2.2.1 ≠ [] ∧ StagesWellFormed i.1 i.2.1 ∧ (∀ m ∈ i.2.1, m ≠ []) ∧
    UnitJobs i.2.1.length (i.2.2.1.map Prod.fst) ∧
    ∀ e ∈ i.2.2.2.1, e.1 < i.2.2.1.length ∧ e.2 < i.2.2.1.length

private theorem shape_iff {i : Input} : Shape i ↔ Basic i := by
  simp only [Shape, each_iff, List.getD_eq_get, same_iff, Fin.val_inj, distinct_iff, Basic,
    StagesWellFormed, UnitJobs, List.length_pos_iff, List.forall_mem_map]

private def starts (i : Input) (m : Table) (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) : ℕ :=
  cell m j s

private theorem separate_iff {i : Input} {m : Table} :
    Separate i m ↔ IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 (starts i m) := by
  simp only [Separate, each_iff, Prec, List.getD_eq_get, Fin.val_inj,
    IsMPTOpenShopPrecedenceSchedule, IsMPTOpenShopSchedule, Prod.mk.injEq,
    completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_const, Nat.succ_le_iff,
    starts, ne_eq, and_assoc]
  simp

private abbrev Job (i : Input) := Fin i.2.2.1.length
private abbrev Stage (i : Input) := Fin i.2.1.length
private abbrev Schedule (i : Input) := Job i → Stage i → ℕ

private def Exact (i : Input) (r : Table) : Prop :=
  ∀ j k : Job i, Reaches r j k ↔ Relation.TransGen (Prec i.2.2.2.1) j k

private theorem closed_iff {i : Input} {r : Table}
    (f : Job i → ℕ) (hf : ∀ j k, Prec i.2.2.2.1 j k → f j < f k) :
    Closed i r ↔ Exact i r := by
  simp only [Closed, each_iff, not_forall, not_not]
  constructor
  · intro h j k
    constructor
    · induction k using (measure f).wf.induction with
      | h k ih =>
        intro hk
        rcases (h j k).mp hk with he | ⟨c, hc, he⟩
        · exact .single he
        · exact .tail (ih c (hf c k he) hc) he
    · intro hpath
      induction hpath with
      | single he => exact (h _ _).mpr (.inl he)
      | tail _ he ih => exact (h _ _).mpr (.inr ⟨_, ih, he⟩)
  · intro h j k
    unfold Exact at h
    simp only [h]
    exact Relation.transGen_iff _ _ _

private theorem tree_iff {i : Input} {r : Table} (hr : Exact i r) :
    Tree i r ↔ IsTreePrecedence i.2.2.1.length i.2.2.2.1 := by
  unfold Exact at hr
  simp only [Tree, CoverArc, each_iff, hr, Fin.val_inj, IsTreePrecedence, ImmediatePredecessor]

private theorem order_of_schedule {i : Input} {σ : Schedule i} (hb : Basic i)
    (hσ : IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ) :
    ∃ f : Job i → ℕ, ∀ j k, Prec i.2.2.2.1 j k → f j < f k := by
  let s : Stage i := ⟨0, List.length_pos_iff.mpr hb.2.1.1⟩
  refine ⟨fun j => σ j s, fun j k he => ?_⟩
  exact Nat.lt_of_succ_le ((Finset.le_sup (f := fun t => σ j t + 1)
    (Finset.mem_univ s)).trans (hσ.2 j k he s))

private def Timely (i : Input) (σ : Schedule i) : Prop :=
  ∀ j, (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate i j ≤ bound i

private theorem time_spec {i : Input} {m : Table} (hs : i.2.1 ≠ []) :
    InTime i m ↔ Timely i (starts i m) := by
  simp only [InTime, each_iff, List.getD_eq_get, Timely, dueDate, bound]
  apply forall_congr'
  intro j
  have h (d : ℕ) : (∀ s : Stage i, cell m j s < d) ↔
      completionTime (fun _ _ => 1) (starts i m) j ≤ d := by
    simp [completionTime, starts, Finset.sup_le_iff]
  rw [h]
  -- At a nonempty set of stages the completion time is positive, so a truncated
  -- deadline of zero cannot turn a negative deadline into a feasible one.
  let s : Stage i := ⟨0, List.length_pos_iff.mpr hs⟩
  have hpos : starts i m j s + 1 ≤ completionTime (fun _ _ => 1) (starts i m) j :=
    Finset.le_sup (f := fun t => starts i m j t + 1) (Finset.mem_univ s)
  omega

private theorem sound {i : Input} {c : Cert} (h : check i c = true) :
    WellFormed i ∧ MultiprocessorTaskOpenShopTreeLatenessFeasible i := by
  simp only [check, Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hb, hσ, ht, hc, ht'⟩ := h
  have hb' := shape_iff.mp hb
  have hσ' := separate_iff.mp hσ
  obtain ⟨f, hf⟩ := order_of_schedule hb' hσ'
  have hr := (closed_iff f hf).mp hc
  obtain ⟨hne, hm, hn, hp, he⟩ := hb'
  refine ⟨⟨hne, hm, hn, hp, ⟨he, ?_⟩, (tree_iff hr).mp ht'⟩,
    starts i c.1, hσ', (time_spec hm.1).mp ht⟩
  intro j hcycle
  have hlt := Relation.TransGen.lift (p := (· < ·)) f hf j j hcycle
  rw [Relation.transGen_eq_self] at hlt
  exact lt_irrefl (f j) hlt

/-! ### Constructing a short witness -/

private def tabulate {n m : ℕ} (f : Fin n → Fin m → ℕ) : Table :=
  List.ofFn fun j => List.ofFn (f j)

private theorem cell_tabulate {n m : ℕ} (f : Fin n → Fin m → ℕ) (j : Fin n) (k : Fin m) :
    cell (tabulate f) j k = f j k := by
  simp [cell, tabulate, List.getD, j.isLt, k.isLt]

open Classical in
private noncomputable def flag (i : Input) (j k : Job i) : ℕ :=
  if Relation.TransGen (Prec i.2.2.2.1) j k then 1 else 0

private noncomputable def certificate (i : Input) (σ : Schedule i) : Cert :=
  (tabulate σ, tabulate (flag i))

private theorem complete {i : Input} {σ : Schedule i} (hw : WellFormed i)
    (hσ : IsMPTOpenShopPrecedenceSchedule i.2.1 i.2.2.2.1 σ) (ht : Timely i σ) :
    check i (certificate i σ) = true := by
  simp only [check, Bool.and_assoc, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨hn, hm, hne, hp, ⟨he, -⟩, htree⟩ := hw
  have hb : Basic i := ⟨hn, hm, hne, hp, he⟩
  obtain ⟨f, hf⟩ := order_of_schedule hb hσ
  have hr : Exact i (tabulate (flag i)) := by
    intro j k
    simp [Reaches, cell_tabulate, flag]
  have eq : starts i (tabulate σ) = σ := funext fun j => funext fun k => cell_tabulate σ j k
  refine ⟨shape_iff.mpr hb, separate_iff.mpr ?_, (time_spec hm.1).mpr ?_,
    (closed_iff f hf).mpr hr, (tree_iff hr).mpr htree⟩
  · exact eq.symm ▸ hσ
  · exact eq.symm ▸ ht

private theorem table_bound {n m y : ℕ} (f : Fin n → Fin m → ℕ) (hn : n ≤ y) (hm : m ≤ y)
    (hf : ∀ j k, (f j k).size ≤ y) :
    (bitEncode (tabulate f)).length ≤ listSize y (listSize y y) := by
  refine list_bound (by simpa [tabulate] using hn) ?_
  rw [tabulate, List.forall_mem_ofFn_iff]
  intro j
  refine list_bound (by simpa using hm) ?_
  simpa only [List.forall_mem_ofFn_iff, BinaryNatEncoding.length_bitEncode] using hf j

private theorem short {i : Input} {σ : Schedule i} (ht : Timely i σ) :
    let n := (bitEncode i).length
    let t := listSize n (listSize n n)
    (bitEncode (certificate i σ)).length ≤ pairSize t t := by
  have hs := length_le_length_bitEncode i.2.1
  have hj := length_le_length_bitEncode i.2.2.1
  have hn : i.2.1.length ≤ (bitEncode i).length ∧ i.2.2.1.length ≤ (bitEncode i).length ∧
      1 ≤ (bitEncode i).length := by
    simp only [length_bitEncode_prod]
    omega
  refine pair_bound (table_bound σ hn.2.1 hn.1 ?_) (table_bound (flag i) hn.2.1 hn.2.1 ?_)
  · intro j s
    have h := ht j
    unfold dueDate bound at h
    have h' : σ j s + 1 ≤ completionTime (fun _ _ => 1) σ j :=
      Finset.le_sup (f := fun t => σ j t + 1) (Finset.mem_univ s)
    have hle : σ j s ≤ (i.2.2.1.get j).2.1 + i.2.2.2.2.1 := by omega
    refine (Nat.size_le_size hle).trans ((size_add_le _ _).trans ?_)
    have hm := length_bitEncode_le_of_mem (List.get_mem i.2.2.1 j)
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode] at hm ⊢
    omega
  · intro j k
    unfold flag
    split <;> simp [hn.2.2]

/-- **`OMPT|tree; p_ij = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskOpenShopTreeLateness_mem_NP :
    multiprocessorTaskOpenShopTreeLatenessDec ∈ Cslib.Complexity.NP := by
  classical
  let t : Polynomial ℕ := listSize Polynomial.X (listSize Polynomial.X Polynomial.X)
  refine mem_NP_of_polyRaw (α := Input) (β := Cert)
    (P := fun i => WellFormed i ∧ MultiprocessorTaskOpenShopTreeLatenessFeasible i)
    ?_ ?_ ?_ ?_ (fun x => ?_) poly_check (fun _ _ h => sound h) (pairSize t t) ?_
  · apply_rules [polyCanonical_prod, polyCanonical_list, polyCanonical_nat]
  · apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  · apply_rules [polyCanonical_prod, polyCanonical_list, polyCanonical_nat]
  · apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  · cases hx : bitDecode (α := Input) x <;> simp [multiprocessorTaskOpenShopTreeLatenessDec, hx]
  · rintro i ⟨hw, σ, hσ, ht⟩
    exact ⟨certificate i σ, complete hw hσ ht, by
      simpa [t, pairSize, listSize] using short (σ := σ) ht⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskOpenShopTreeLateness
