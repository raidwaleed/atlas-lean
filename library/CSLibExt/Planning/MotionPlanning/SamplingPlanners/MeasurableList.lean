/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Planning.MotionPlanning.SamplingPlanners
public import Mathlib.Data.List.OfFn
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding
public import Mathlib.MeasureTheory.MeasurableSpace.Prod

@[expose] public section

/-! # Measurable finite lists

Finite lists carry the length-stratified σ-algebra: a set of lists is measurable
exactly when its preimage under every `List.ofFn` stratum inclusion is
measurable. This file proves the resulting measurability library — `cons`,
`length`, `append`, `map`, `filter`, `foldl`, structural recursion, decidable
equality and membership tests, `dedup`, and existential membership events — and
states the oracle measurability bundle used by the sampling-based planners.

The planners are deterministic functions of explicit sample lists, and their
lift to i.i.d. streams reads raw prefixes and filters with each planner's
own collision test. The lemmas here supply the per-stratum measurability facts
that lift needs, with no continuity assumptions on the parameters.
-/

open MeasureTheory

namespace Cslib.Planning.MotionPlanning.SamplingPlanners

/-- The length-stratified σ-algebra on finite lists: a set of lists is measurable
when, for every length `n`, the set of `n`-tuples whose list lies in it is
measurable in the product σ-algebra. Equivalently, `List α` carries the
disjoint-union σ-algebra of the strata `Fin n → α`. -/
scoped instance listMeasurableSpace {α : Type*} [MeasurableSpace α] :
    MeasurableSpace (List α) :=
  ⨅ n : ℕ, MeasurableSpace.map (fun v : Fin n → α => List.ofFn v) inferInstance

/-- Measurable sets of lists are exactly those measurable on every length stratum. -/
theorem measurableSet_list_iff {α : Type*} [MeasurableSpace α] {s : Set (List α)} :
    MeasurableSet s ↔ ∀ n : ℕ, MeasurableSet ((fun v : Fin n → α => List.ofFn v) ⁻¹' s) := by
  unfold listMeasurableSpace
  simp only [MeasurableSpace.measurableSet_iInf]
  apply forall_congr'
  intro n
  rfl

/-- Each stratum inclusion `List.ofFn` is measurable. -/
theorem measurable_list_ofFn {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (fun v : Fin n → α => List.ofFn v) := by
  intro t ht
  rw [measurableSet_list_iff] at ht
  exact ht n

/-- `List.ofFn` is injective on each length stratum. -/
private theorem injective_list_ofFn {α : Type*} (n : ℕ) :
    Function.Injective (fun v : Fin n → α => List.ofFn v) :=
  fun _ _ h => List.ofFn_inj.mp h

/-- Every list is `List.ofFn` of its lookup function on its length stratum. -/
private theorem exists_list_eq_ofFn {α : Type*} (l : List α) :
    ∃ n : ℕ, ∃ v : Fin n → α, List.ofFn v = l :=
  ⟨l.length, l.get, List.ofFn_get l⟩

/-- Each length stratum includes into lists as a measurable embedding. -/
private theorem measurableEmbedding_list_ofFn {α : Type*} [MeasurableSpace α]
    (n : ℕ) :
    MeasurableEmbedding (fun v : Fin n → α => List.ofFn v) :=
  ⟨injective_list_ofFn n, measurable_list_ofFn n, by
    intro s hs
    rw [measurableSet_list_iff]
    intro m
    by_cases h : m = n
    · subst h
      rw [Set.preimage_image_eq _ (injective_list_ofFn _)]
      exact hs
    · have hempty : (fun v : Fin m → α => List.ofFn v) ⁻¹'
          ((fun v : Fin n → α => List.ofFn v) '' s) = ∅ := by
        ext v
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false]
        constructor
        · rintro ⟨w, -, hvw⟩
          have hlen := congrArg List.length hvw
          rw [List.length_ofFn, List.length_ofFn] at hlen
          exact h hlen.symm
        · intro hfalse
          exact hfalse.elim
      rw [hempty]
      exact MeasurableSet.empty⟩

/-- The stratum inclusion into a product with lists is a measurable embedding. -/
private theorem measurableEmbedding_prod_ofFn {α δ : Type*} [MeasurableSpace α]
    [MeasurableSpace δ] (n : ℕ) :
    MeasurableEmbedding (Prod.map (id : δ → δ)
      (fun v : Fin n → α => List.ofFn v)) :=
  MeasurableEmbedding.prodMap MeasurableEmbedding.id
    (measurableEmbedding_list_ofFn n)

/-- A function out of `List α` is measurable once it is measurable on every stratum. -/
theorem measurable_list_of_ofFn {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {f : List α → γ} (hf : ∀ n : ℕ, Measurable (fun v : Fin n → α => f (List.ofFn v))) :
    Measurable f := by
  intro t ht
  rw [measurableSet_list_iff]
  intro n
  exact hf n ht

/-- A function out of `δ × List α` is measurable once it is measurable on every
stratum `δ × (Fin n → α)`. -/
theorem measurable_prod_list_of_ofFn {α δ γ : Type*} [MeasurableSpace α] [MeasurableSpace δ]
    [MeasurableSpace γ] {f : δ × List α → γ}
    (hf : ∀ n : ℕ, Measurable (fun p : δ × (Fin n → α) => f (p.1, List.ofFn p.2))) :
    Measurable f := by
  intro t ht
  have hunion : f ⁻¹' t = ⋃ n : ℕ, Prod.map (id : δ → δ)
      (fun v : Fin n → α => List.ofFn v) ''
      ((fun p : δ × (Fin n → α) => f (p.1, List.ofFn p.2)) ⁻¹' t) := by
    ext ⟨d, l⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro h
      obtain ⟨n, v, rfl⟩ := exists_list_eq_ofFn l
      exact ⟨n, (d, v), h, rfl⟩
    · rintro ⟨n, x, hx, heq⟩
      obtain ⟨d', v⟩ := x
      rw [← heq]
      exact hx
  rw [hunion]
  apply MeasurableSet.iUnion
  intro n
  exact (measurableEmbedding_prod_ofFn n).measurableSet_image.mpr (hf n ht)

/-- `List.cons` is jointly measurable. -/
theorem measurable_list_cons {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : α × List α => p.1 :: p.2) := by
  have hstrat : ∀ n : ℕ, Measurable (fun p : α × (Fin n → α) =>
      p.1 :: List.ofFn p.2) := by
    intro n
    have hconsmap : Measurable (fun p : α × (Fin n → α) =>
        (Fin.cons p.1 p.2 : Fin (n + 1) → α)) := by
      apply Measurable.of_eval
      intro i
      obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · have h0 : ∀ c : α × (Fin n → α),
            (Fin.cons c.1 c.2 : Fin (n + 1) → α) 0 = c.1 :=
          fun c => Fin.cons_zero _ _
        simp only [h0]
        exact measurable_fst
      · have hs : ∀ c : α × (Fin n → α),
            (Fin.cons c.1 c.2 : Fin (n + 1) → α) j.succ = c.2 j :=
          fun c => Fin.cons_succ _ _ _
        simp only [hs]
        exact (measurable_pi_apply j).comp measurable_snd
    have hfun : (fun p : α × (Fin n → α) => p.1 :: List.ofFn p.2)
        = (fun v : Fin (n + 1) → α => List.ofFn v) ∘
          (fun p : α × (Fin n → α) => (Fin.cons p.1 p.2 : Fin (n + 1) → α)) := by
      funext p
      show p.1 :: List.ofFn p.2 = List.ofFn (Fin.cons p.1 p.2 : Fin (n + 1) → α)
      rw [List.ofFn_succ, Fin.cons_zero]
      congr 1
    rw [hfun]
    exact (measurable_list_ofFn (n + 1)).comp hconsmap
  exact measurable_prod_list_of_ofFn hstrat

/-- `List.length` is measurable (the codomain `ℕ` is discrete). -/
theorem measurable_list_length {α : Type*} [MeasurableSpace α] :
    Measurable (List.length : List α → ℕ) := by
  refine measurable_list_of_ofFn fun n => ?_
  simp only [List.length_ofFn]
  exact measurable_const

/-- `List.map` with a jointly measurable parametrized function is measurable. -/
theorem measurable_list_map {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] {f : δ × α → β} (hf : Measurable f) :
    Measurable (fun p : δ × List α => p.2.map (fun a => f (p.1, a))) := by
  refine measurable_prod_list_of_ofFn fun n => ?_
  simp only [List.map_ofFn]
  exact (measurable_list_ofFn n).comp (Measurable.of_eval fun i =>
    hf.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

/-- `List.foldl` with a jointly measurable parametrized step is measurable in the
parameter, the initial accumulator and the list. -/
theorem measurable_list_foldl {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] {g : δ × β × α → β} (hg : Measurable g) :
    Measurable (fun p : δ × β × List α => p.2.2.foldl (fun b a => g (p.1, b, a)) p.2.1) := by
  have hG : Measurable (fun q : (δ × β) × List α =>
      q.2.foldl (fun b a => g (q.1.1, b, a)) q.1.2) := by
    refine measurable_prod_list_of_ofFn fun n => ?_
    induction n with
    | zero =>
        simp only [List.ofFn_zero, List.foldl_nil]
        exact measurable_fst.snd
    | succ n ih =>
        simp only [List.ofFn_succ, List.foldl_cons]
        have hhead : Measurable (fun p : (δ × β) × (Fin (n + 1) → α) => p.2 0) :=
          (measurable_pi_apply 0).comp measurable_snd
        exact ih.comp ((measurable_fst.fst.prodMk
          (hg.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk hhead)))).prodMk
            (Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd))
  exact hG.comp (MeasurableEquiv.prodAssoc (α := δ) (β := β) (γ := List α)).symm.measurable

/-- Structural recursion on a list with measurable base and step is measurable. -/
theorem measurable_list_rec {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace δ] {nil : δ → β} {cons : δ × α × List α × β → β}
    (hnil : Measurable nil) (hcons : Measurable cons) :
    Measurable (fun p : δ × List α =>
      List.rec (motive := fun _ => β) (nil p.1) (fun a l ih => cons (p.1, a, l, ih)) p.2) := by
  refine measurable_prod_list_of_ofFn fun n => ?_
  induction n with
  | zero =>
      simp only [List.ofFn_zero]
      exact hnil.comp measurable_fst
  | succ n ih =>
      simp only [List.ofFn_succ]
      have htail : Measurable (fun p : δ × (Fin (n + 1) → α) => fun i : Fin n => p.2 i.succ) :=
        Measurable.of_eval fun i => (measurable_pi_apply i.succ).comp measurable_snd
      exact hcons.comp (measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk
        (((measurable_list_ofFn n).comp htail).prodMk (ih.comp (measurable_fst.prodMk htail)))))

/-- `List.filter` with a jointly measurable parametrized test is measurable. -/
theorem measurable_list_filter {α δ : Type*} [MeasurableSpace α] [MeasurableSpace δ]
    {q : δ × α → Bool} (hq : Measurable q) :
    Measurable (fun p : δ × List α => p.2.filter (fun a => q (p.1, a))) := by
  have hcons : Measurable (fun p : δ × α × List α × List α =>
      if q (p.1, p.2.1) then p.2.1 :: p.2.2.2 else p.2.2.2) := by
    refine Measurable.ite ?_
      (measurable_list_cons.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd))
      measurable_snd.snd.snd
    exact measurableSet_eq_fun (hq.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_const
  have hfilter : (fun p : δ × List α => p.2.filter (fun a => q (p.1, a))) = fun p =>
      List.rec (motive := fun _ => List α) []
        (fun a _ ih => if q (p.1, a) then a :: ih else ih) p.2 := by
    funext ⟨d, l⟩
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.filter_cons, ih]
  rw [hfilter]
  exact measurable_list_rec measurable_const hcons

/-- `List.append` is jointly measurable. -/
theorem measurable_list_append {α : Type*} [MeasurableSpace α] :
    Measurable (fun p : List α × List α => p.1 ++ p.2) := by
  have hcons : Measurable (fun p : List α × α × List α × List α => p.2.1 :: p.2.2.2) :=
    measurable_list_cons.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd)
  have happend : (fun p : List α × List α => p.1 ++ p.2) = fun p =>
      List.rec (motive := fun _ => List α) p.2 (fun a _ ih => a :: ih) p.1 := by
    funext ⟨xs, ys⟩
    induction xs with
    | nil => rfl
    | cons a xs ih => exact congrArg (List.cons a) ih
  rw [happend]
  exact (measurable_list_rec measurable_id hcons).comp measurable_swap

/-- The equality test is measurable on a space with measurable diagonal. -/
theorem measurable_decide_eq {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    [DecidableEq α] : Measurable (fun p : α × α => decide (p.1 = p.2)) := by
  have heq : (fun p : α × α => decide (p.1 = p.2))
      = fun p => if p.1 = p.2 then true else false := by
    funext p
    by_cases h : p.1 = p.2 <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd)
    measurable_const measurable_const

/-- The membership test is jointly measurable on a space with measurable diagonal. -/
theorem measurable_list_mem {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    [DecidableEq α] : Measurable (fun p : α × List α => decide (p.1 ∈ p.2)) := by
  have hcons : Measurable (fun p : α × α × List α × Bool =>
      if p.1 = p.2.1 then true else p.2.2.2) :=
    Measurable.ite (measurableSet_eq_fun measurable_fst measurable_snd.fst)
      measurable_const measurable_snd.snd.snd
  have hmem : (fun p : α × List α => decide (p.1 ∈ p.2)) = fun p =>
      List.rec (motive := fun _ => Bool) false
        (fun a _ ih => if p.1 = a then true else ih) p.2 := by
    funext ⟨x, l⟩
    induction l with
    | nil => rfl
    | cons a l ih => by_cases h : x = a <;> simp [h, List.mem_cons, ih]
  rw [hmem]
  exact measurable_list_rec measurable_const hcons

/-- Duplicate removal is measurable on a space with measurable diagonal. -/
theorem measurable_list_dedup {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    [DecidableEq α] : Measurable (List.dedup : List α → List α) := by
  have hcons : Measurable (fun p : Unit × α × List α × List α =>
      if p.2.1 ∈ p.2.2.1 then p.2.2.2 else p.2.1 :: p.2.2.2) := by
    refine Measurable.ite ?_ measurable_snd.snd.snd
      (measurable_list_cons.comp (measurable_snd.fst.prodMk measurable_snd.snd.snd))
    have hmem : Measurable (fun p : Unit × α × List α × List α =>
        decide (p.2.1 ∈ p.2.2.1)) :=
      measurable_list_mem.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst)
    simpa only [decide_eq_true_eq] using measurableSet_eq_fun hmem (measurable_const (a := true))
  have hdedup : (List.dedup : List α → List α) = fun l =>
      List.rec (motive := fun _ => List α) []
        (fun a t ih => if a ∈ t then ih else a :: ih) l := by
    funext l
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.dedup_cons, ih]
  rw [hdedup]
  exact (measurable_list_rec measurable_const hcons).comp (measurable_prodMk_left (x := ()))

/-- The event that some entry of a list lies in a measurable set is measurable. -/
theorem measurableSet_list_exists_mem {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) : MeasurableSet {l : List α | ∃ a ∈ l, a ∈ A} := by
  rw [measurableSet_list_iff]
  intro n
  have hset : (fun v : Fin n → α => List.ofFn v) ⁻¹'
        {l : List α | ∃ a ∈ l, a ∈ A}
      = ⋃ i : Fin n, (fun v : Fin n → α => v i) ⁻¹' A := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨a, ham, haA⟩
      rw [List.mem_ofFn] at ham
      obtain ⟨i, rfl⟩ := ham
      exact ⟨i, haA⟩
    · rintro ⟨i, hi⟩
      exact ⟨v i, List.mem_ofFn.mpr ⟨i, rfl⟩, hi⟩
  rw [hset]
  apply MeasurableSet.iUnion
  intro i
  exact (measurable_pi_apply i) hA

/-- Measurability of the oracle primitives, kept separate from `Oracles`: the
collision test is measurable and the local planner, steering function and cost
are jointly measurable (with the discrete σ-algebras on `Bool` and `ℚ`). -/
structure OraclesMeasurable {C : Type} [MeasurableSpace C] (O : Oracles C) : Prop where
  /-- The collision test is measurable. -/
  free : Measurable O.free
  /-- The local planner is jointly measurable. -/
  link : Measurable (fun p : C × C => O.link p.1 p.2)
  /-- The steering function is jointly measurable. -/
  steer : Measurable (fun p : C × C => O.steer p.1 p.2)
  /-- The cost is jointly measurable. -/
  cost : Measurable (fun p : C × C => O.cost p.1 p.2)

end Cslib.Planning.MotionPlanning.SamplingPlanners
