/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SemidirectProduct

@[expose] public section

/-!
# The structure of permutation centralizers

Proves `Equiv.Perm.centralizer_mulEquiv_cycleWreathProducts`: for any permutation `g` of a finite
type `α` with cycle-length multiset `μ := g.partition.parts`, the centralizer `C_{S(α)}(g)` is
isomorphic to the direct product over distinct cycle lengths `j ∈ μ.toFinset` of the wreath
products `(Fin (μ.count j) → Multiplicative (ZMod j)) ⋊[mulAutArrow] Perm (Fin (μ.count j))`.

The proof builds the canonical permutation `g₀` with cycle-length multiset `μ` on the model type
`Model μ := (j : μ.toFinset) × Fin (μ.count j.val) × ZMod j.val`, proves `g₀` has the same
cycle type as `g` (hence `g` and `g₀` are conjugate after identifying `α ≃ Model μ`), and
constructs an explicit isomorphism from the product of wreath products onto `C(g₀)`.
-/

set_option autoImplicit false

namespace Equiv.Perm

section Model

/-- Canonical index type for a permutation with cycle-length multiset `μ`: a cycle length `j`,
a cycle index `i < μ.count j`, and a position `k : ZMod j` within that cycle. -/
private abbrev Model (μ : Multiset ℕ) :=
  (j : μ.toFinset) × Fin (μ.count j.val) × ZMod j.val

/-- The target direct product of wreath products for cycle-length multiset `μ`. -/
private abbrev WreathProd (μ : Multiset ℕ) :=
  (j : μ.toFinset) →
    (Fin (μ.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
      Perm (Fin (μ.count j.val))

/-- Conjugation by a bijection `e : α ≃ β` as a group isomorphism `Perm α ≃* Perm β`. -/
private def permCongrMulEquiv {α β : Type*} (e : α ≃ β) : Perm α ≃* Perm β where
  toEquiv := e.permCongr
  map_mul' σ τ := by
    refine Equiv.ext fun x => ?_
    simp [Equiv.permCongr_apply]

/-- The canonical permutation on `Model μ`, advancing each cycle coordinate by `+ 1`. -/
private def canonPerm (μ : Multiset ℕ) : Perm (Model μ) where
  toFun x := ⟨x.1, x.2.1, x.2.2 + 1⟩
  invFun x := ⟨x.1, x.2.1, x.2.2 - 1⟩
  left_inv x := by simp
  right_inv x := by simp

private theorem canonPerm_pow (μ : Multiset ℕ) (m : ℕ) (x : Model μ) :
    (canonPerm μ ^ m) x = ⟨x.1, x.2.1, x.2.2 + (m : ZMod x.1.val)⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp [canonPerm, add_assoc]

/-- The single-cycle permutation on `Model μ` acting only on block `(j, i)`. -/
private def blockCycle {μ : Multiset ℕ} (j : μ.toFinset) (i : Fin (μ.count j.val)) :
    Perm (Model μ) where
  toFun x :=
    if h : x.1 = j then
      if x.2.1 = h ▸ i then ⟨x.1, x.2.1, x.2.2 + 1⟩ else x
    else x
  invFun x :=
    if h : x.1 = j then
      if x.2.1 = h ▸ i then ⟨x.1, x.2.1, x.2.2 - 1⟩ else x
    else x
  left_inv x := by
    rcases x with ⟨j', i', k⟩
    dsimp only
    by_cases h1 : j' = j
    · subst h1
      by_cases h2 : i' = i
      · subst h2
        have hstep : (if h : j' = j' then if i' = h ▸ i' then (⟨j', i', k + 1⟩ : Model μ)
            else ⟨j', i', k⟩ else ⟨j', i', k⟩) = ⟨j', i', k + 1⟩ := by simp
        rw [hstep]
        simp
      · have hstep : (if h : j' = j' then if i' = h ▸ i then (⟨j', i', k + 1⟩ : Model μ)
            else ⟨j', i', k⟩ else ⟨j', i', k⟩) = ⟨j', i', k⟩ := by simp [h2]
        rw [hstep]
        simp [h2]
    · have hstep : (if h : j' = j then if i' = h ▸ i then (⟨j', i', k + 1⟩ : Model μ)
          else ⟨j', i', k⟩ else ⟨j', i', k⟩) = ⟨j', i', k⟩ := by simp [h1]
      rw [hstep]
      simp [h1]
  right_inv x := by
    rcases x with ⟨j', i', k⟩
    dsimp only
    by_cases h1 : j' = j
    · subst h1
      by_cases h2 : i' = i
      · subst h2
        have hstep : (if h : j' = j' then if i' = h ▸ i' then (⟨j', i', k - 1⟩ : Model μ)
            else ⟨j', i', k⟩ else ⟨j', i', k⟩) = ⟨j', i', k - 1⟩ := by simp
        rw [hstep]
        simp
      · have hstep : (if h : j' = j' then if i' = h ▸ i then (⟨j', i', k - 1⟩ : Model μ)
            else ⟨j', i', k⟩ else ⟨j', i', k⟩) = ⟨j', i', k⟩ := by simp [h2]
        rw [hstep]
        simp [h2]
    · have hstep : (if h : j' = j then if i' = h ▸ i then (⟨j', i', k - 1⟩ : Model μ)
          else ⟨j', i', k⟩ else ⟨j', i', k⟩) = ⟨j', i', k⟩ := by simp [h1]
      rw [hstep]
      simp [h1]

private theorem blockCycle_apply_same {μ : Multiset ℕ} (j : μ.toFinset)
    (i : Fin (μ.count j.val)) (k : ZMod j.val) :
    blockCycle j i ⟨j, i, k⟩ = ⟨j, i, k + 1⟩ := by
  simp [blockCycle]

private theorem blockCycle_apply_ne {μ : Multiset ℕ} (j : μ.toFinset)
    (i : Fin (μ.count j.val)) (x : Model μ) (h : ¬ (x.1 = j ∧ HEq x.2.1 i)) :
    blockCycle j i x = x := by
  dsimp only [blockCycle, Equiv.coe_fn_mk]
  split_ifs with h1 h2
  · exfalso
    apply h
    refine ⟨h1, ?_⟩
    subst h1
    simpa using h2
  · rfl
  · rfl

private theorem blockCycle_pow_same {μ : Multiset ℕ} (j : μ.toFinset)
    (i : Fin (μ.count j.val)) (m : ℕ) (k : ZMod j.val) :
    (blockCycle j i ^ m) ⟨j, i, k⟩ = ⟨j, i, k + (m : ZMod j.val)⟩ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Perm.mul_apply, ih, blockCycle_apply_same]
    simp [add_assoc]

private theorem blockCycle_isCycle {μ : Multiset ℕ} (j : μ.toFinset) (hj : 2 ≤ j.val)
    (i : Fin (μ.count j.val)) : (blockCycle j i).IsCycle := by
  have : NeZero j.val := ⟨by omega⟩
  have : Fact (1 < j.val) := ⟨by omega⟩
  refine ⟨⟨j, i, 0⟩, ?_, ?_⟩
  · rw [blockCycle_apply_same]
    intro heq
    have h1 : (1 : ZMod j.val) = 0 := by
      simpa using (Sigma.mk.inj heq).2
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one] at hval
    exact one_ne_zero hval
  · intro x hx
    have hne : blockCycle j i x ≠ x := hx
    have hmem : x.1 = j ∧ HEq x.2.1 i := by
      by_contra hnot
      exact hne (blockCycle_apply_ne j i x hnot)
    rcases x with ⟨j', i', k⟩
    rcases hmem with ⟨rfl, hi⟩
    cases eq_of_heq hi
    refine ⟨(k.val : ℤ), ?_⟩
    rw [zpow_natCast, blockCycle_pow_same, zero_add, ZMod.natCast_zmod_val]

private theorem blockCycle_support {μ : Multiset ℕ} [∀ j : μ.toFinset, NeZero j.val]
    (j : μ.toFinset) (hj : 2 ≤ j.val) (i : Fin (μ.count j.val)) :
    (blockCycle j i).support =
      Finset.univ.map ⟨fun k : ZMod j.val => (⟨j, i, k⟩ : Model μ), fun k₁ k₂ h => by
        simpa using h⟩ := by
  have : Fact (1 < j.val) := ⟨by omega⟩
  have h1ne0 : (1 : ZMod j.val) ≠ 0 := by
    intro h1
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one] at hval
    exact one_ne_zero hval
  ext x
  simp only [Perm.mem_support, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · intro hx
    have hmem : x.1 = j ∧ HEq x.2.1 i := by
      by_contra hnot
      exact hx (blockCycle_apply_ne j i x hnot)
    rcases x with ⟨j', i', k⟩
    rcases hmem with ⟨rfl, hi⟩
    cases eq_of_heq hi
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    change blockCycle j i ⟨j, i, k⟩ ≠ ⟨j, i, k⟩
    rw [blockCycle_apply_same]
    intro heq
    exact h1ne0 (by simp at heq)

private theorem blockCycle_support_card {μ : Multiset ℕ} [∀ j : μ.toFinset, NeZero j.val]
    (j : μ.toFinset) (hj : 2 ≤ j.val) (i : Fin (μ.count j.val)) :
    (blockCycle j i).support.card = j.val := by
  rw [blockCycle_support j hj i, Finset.card_map, Finset.card_univ, ZMod.card]

private theorem blockCycle_disjoint {μ : Multiset ℕ}
    {j₁ j₂ : μ.toFinset} {i₁ : Fin (μ.count j₁.val)} {i₂ : Fin (μ.count j₂.val)}
    (hne : (⟨j₁, i₁⟩ : (j : μ.toFinset) × Fin (μ.count j.val)) ≠ ⟨j₂, i₂⟩) :
    Perm.Disjoint (blockCycle j₁ i₁) (blockCycle j₂ i₂) := by
  intro x
  by_cases h1 : x.1 = j₁ ∧ HEq x.2.1 i₁
  · right
    apply blockCycle_apply_ne
    intro h2
    apply hne
    rcases h1 with ⟨rfl, hi1⟩
    rcases h2 with ⟨rfl, hi2⟩
    cases eq_of_heq hi1
    cases eq_of_heq hi2
    rfl
  · left
    exact blockCycle_apply_ne j₁ i₁ x h1

/-- Cycle type of `canonPerm μ` equals `μ.filter (2 ≤ ·)` when all parts are positive. -/
private theorem canonPerm_cycleType {μ : Multiset ℕ} [∀ j : μ.toFinset, NeZero j.val]
    (hpos : ∀ a ∈ μ, 0 < a) :
    (canonPerm μ).cycleType = μ.filter (fun n => 2 ≤ n) := by
  classical
  let Idx := {p : (j : μ.toFinset) × Fin (μ.count j.val) // 2 ≤ p.1.val}
  let f : Idx → Perm (Model μ) := fun p => blockCycle p.1.1 p.1.2
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h
    by_contra hne
    have hne' : p₁.1 ≠ p₂.1 := fun heq => hne (Subtype.ext heq)
    have hdisj := blockCycle_disjoint hne'
    have hcyc := blockCycle_isCycle p₁.1.1 p₁.2 p₁.1.2
    have h1 : f p₁ = 1 := by
      refine Equiv.ext fun x => ?_
      rcases hdisj x with hx | hx
      · exact hx
      · exact (congrArg (fun τ : Perm (Model μ) => τ x) h).trans hx
    exact hcyc.ne_one h1
  let s : Finset (Perm (Model μ)) := Finset.univ.image f
  have h1 : ∀ c ∈ s, c.IsCycle := by
    intro c hc
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
    exact blockCycle_isCycle p.1.1 p.2 p.1.2
  have h2 : (s : Set (Perm (Model μ))).Pairwise Perm.Disjoint := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨p₂, _, rfl⟩ := Finset.mem_image.mp hc₂
    exact blockCycle_disjoint fun heq => hne (by congr 1; exact Subtype.ext heq)
  have hcomm : (s : Set (Perm (Model μ))).Pairwise Commute :=
    h2.imp fun _ _ h => h.commute
  have hprod_apply : ∀ (t : Finset (Perm (Model μ))) (ht : t ⊆ s) (x : Model μ),
      t.noncommProd id (hcomm.mono ht) x =
        if ∃ p : Idx, f p ∈ t ∧ x.1 = p.1.1 ∧ HEq x.2.1 p.1.2 then
          canonPerm μ x
        else x := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ x
      rw [Finset.noncommProd_empty]
      simp
    | insert c t hct ih =>
      intro ht x
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (ht (Finset.mem_insert_self c t))
      have ht' : t ⊆ s := (Finset.subset_insert (f p) t).trans ht
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hct, id_eq, Perm.mul_apply, ih ht' x]
      by_cases hxp : x.1 = p.1.1 ∧ HEq x.2.1 p.1.2
      · have hnot_t : ¬ ∃ q : Idx, f q ∈ t ∧ x.1 = q.1.1 ∧ HEq x.2.1 q.1.2 := by
          rintro ⟨q, hqt, hxq1, hxq2⟩
          have hqp : q = p := by
            apply Subtype.ext
            rcases x with ⟨xj, xi, xk⟩
            cases p with | mk p hp =>
            cases q with | mk q hq =>
            cases p with | mk pj pi =>
            cases q with | mk qj qi =>
            dsimp only at hxp hxq1 hxq2
            rcases hxp with ⟨rfl, hpi⟩
            subst hxq1
            cases eq_of_heq hpi
            cases eq_of_heq hxq2
            rfl
          exact hct (hqp ▸ hqt)
        have hmem_ins : ∃ q : Idx, f q ∈ insert (f p) t ∧ x.1 = q.1.1 ∧ HEq x.2.1 q.1.2 :=
          ⟨p, Finset.mem_insert_self _ _, hxp.1, hxp.2⟩
        simp only [hnot_t, hmem_ins, ite_false, ite_true]
        rcases x with ⟨xj, xi, xk⟩
        rcases hxp with ⟨rfl, hpi⟩
        cases eq_of_heq hpi
        exact blockCycle_apply_same p.1.1 p.1.2 xk
      · have hiff : (∃ q : Idx, f q ∈ insert (f p) t ∧ x.1 = q.1.1 ∧ HEq x.2.1 q.1.2) ↔
            (∃ q : Idx, f q ∈ t ∧ x.1 = q.1.1 ∧ HEq x.2.1 q.1.2) := by
          constructor
          · rintro ⟨q, hq, hxq1, hxq2⟩
            rcases Finset.mem_insert.mp hq with hqp | hqt
            · have := hf_inj hqp
              subst this
              exact absurd ⟨hxq1, hxq2⟩ hxp
            · exact ⟨q, hqt, hxq1, hxq2⟩
          · rintro ⟨q, hqt, hxq1, hxq2⟩
            exact ⟨q, Finset.mem_insert_of_mem hqt, hxq1, hxq2⟩
        by_cases h_t : ∃ q : Idx, f q ∈ t ∧ x.1 = q.1.1 ∧ HEq x.2.1 q.1.2
        · simp only [h_t, hiff.mpr h_t, ite_true]
          exact blockCycle_apply_ne p.1.1 p.1.2 (canonPerm μ x) (by simpa [canonPerm] using hxp)
        · simp only [h_t, mt hiff.mp h_t, ite_false]
          exact blockCycle_apply_ne p.1.1 p.1.2 x hxp
  have hprod : s.noncommProd id hcomm = canonPerm μ := by
    refine Equiv.ext fun x => ?_
    rw [hprod_apply s (Finset.Subset.refl s) x]
    rcases x with ⟨j, i, k⟩
    by_cases hj : 2 ≤ j.val
    · have hex : ∃ p : Idx, f p ∈ s ∧ j = p.1.1 ∧ HEq i p.1.2 :=
        ⟨⟨⟨j, i⟩, hj⟩, Finset.mem_image_of_mem f (Finset.mem_univ _), rfl, HEq.rfl⟩
      simp [hex]
    · have hnot : ¬ ∃ p : Idx, f p ∈ s ∧ j = p.1.1 ∧ HEq i p.1.2 := by
        rintro ⟨p, _, rfl, _⟩
        exact hj p.2
      simp only [hnot, ite_false]
      have hj1 : j.val = 1 := by
        have := hpos j.val (Multiset.mem_toFinset.mp j.property)
        omega
      dsimp only [canonPerm, Equiv.coe_fn_mk]
      have : Subsingleton (ZMod j.val) := by rw [hj1]; infer_instance
      have hk : k + 1 = k := Subsingleton.elim _ _
      rw [hk]
  rw [cycleType_eq' s h1 h2 hprod]
  have hs_val : s.val = Finset.univ.val.map f :=
    Finset.image_val_of_injOn (hf_inj.injOn)
  rw [hs_val, Multiset.map_map]
  have hmap_eq : (Finset.card ∘ support) ∘ f = fun p : Idx => p.1.1.val := by
    funext p
    exact blockCycle_support_card p.1.1 p.2 p.1.2
  rw [hmap_eq]
  refine Multiset.ext.mpr fun m => ?_
  rw [Multiset.count_filter, Multiset.count_map]
  have hcard_filter : (Multiset.filter (fun p : Idx => m = p.1.1.val) Finset.univ.val).card =
      (Finset.univ.filter fun p : Idx => m = p.1.1.val).card := rfl
  rw [hcard_filter]
  by_cases hm : 2 ≤ m
  · simp only [hm, ite_true]
    by_cases hmem : m ∈ μ.toFinset
    · refine (Finset.card_bij
        (fun (p : Idx) (hp : p ∈ Finset.univ.filter fun p : Idx => m = p.1.1.val) =>
          ((Finset.mem_filter.mp hp).2.symm ▸ p.1.2 : Fin (μ.count m))) ?_ ?_ ?_).trans
        (Finset.card_fin (μ.count m))
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hm₁ : m = p₁.1.1.val := (Finset.mem_filter.mp hp₁).2
        have hm₂ : m = p₂.1.1.val := (Finset.mem_filter.mp hp₂).2
        apply Subtype.ext
        cases p₁ with | mk p₁ h₁ =>
        cases p₂ with | mk p₂ h₂ =>
        cases p₁ with | mk j₁ i₁ =>
        cases p₂ with | mk j₂ i₂ =>
        dsimp only at hm₁ hm₂ hEq
        have hj : j₁ = j₂ := Subtype.ext (hm₁.symm.trans hm₂)
        subst hj
        cases hm₁
        simpa using hEq
      · intro i _
        refine ⟨⟨⟨⟨m, hmem⟩, i⟩, hm⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    · have h0 : μ.count m = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr hmem)
      rw [h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ heq
      exact hmem (heq ▸ p.1.1.property)
  · simp only [hm, ite_false]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ heq
    exact hm (heq ▸ p.2)

/-- Conjugating a permutation by a bijection `e : β ≃ α` preserves its `cycleType`. -/
private theorem cycleType_permCongr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : β ≃ α) (σ : Perm β) :
    (e.permCongr σ).cycleType = σ.cycleType := by
  classical
  let φ : Perm β ≃* Perm α := permCongrMulEquiv e
  let s : Finset (Perm α) := σ.cycleFactorsFinset.map φ.toEquiv.toEmbedding
  have hφ_apply : ∀ (d : Perm β) (y : α), φ d y = e (d (e.symm y)) := fun _ _ => rfl
  have h1 : ∀ c ∈ s, c.IsCycle := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp hc
    have hcyc : d.IsCycle := (mem_cycleFactorsFinset_iff.mp hd).1
    obtain ⟨x, hx, hsame⟩ := hcyc
    refine ⟨e x, ?_, ?_⟩
    · intro heq
      apply hx
      exact e.injective (by simpa [hφ_apply] using heq)
    · intro y hy
      have hne : d (e.symm y) ≠ e.symm y := by
        intro heq
        apply hy
        simp [hφ_apply, heq]
      obtain ⟨k, hk⟩ := hsame hne
      refine ⟨k, ?_⟩
      change (φ d ^ k) (e x) = y
      rw [← map_zpow, hφ_apply, e.symm_apply_apply, hk, e.apply_symm_apply]
  have h2 : (s : Set (Perm α)).Pairwise Perm.Disjoint := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨d₁, hd₁, rfl⟩ := Finset.mem_map.mp hc₁
    obtain ⟨d₂, hd₂, rfl⟩ := Finset.mem_map.mp hc₂
    have hdne : d₁ ≠ d₂ := fun heq => hne (by rw [heq])
    have hdisj := σ.cycleFactorsFinset_pairwise_disjoint hd₁ hd₂ hdne
    intro y
    rcases hdisj (e.symm y) with h | h
    · left; simp [hφ_apply, h]
    · right; simp [hφ_apply, h]
  have hcomm : (s : Set (Perm α)).Pairwise Commute :=
    h2.imp fun _ _ h => h.commute
  have hcommβ : (σ.cycleFactorsFinset : Set (Perm β)).Pairwise Commute :=
    σ.cycleFactorsFinset_pairwise_disjoint.imp fun _ _ h => h.commute
  have hprod : s.noncommProd id hcomm = e.permCongr σ := by
    have hmap : ∀ (t : Finset (Perm β)) (hct : (t : Set (Perm β)).Pairwise Commute)
        (hcm : ((t.map φ.toEquiv.toEmbedding : Finset (Perm α)) :
          Set (Perm α)).Pairwise Commute),
        (t.map φ.toEquiv.toEmbedding).noncommProd id hcm = φ (t.noncommProd id hct) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro hct hcm
        have hemp : (∅ : Finset (Perm β)).map φ.toEquiv.toEmbedding = ∅ := Finset.map_empty _
        refine (Finset.noncommProd_congr hemp (fun _ _ => rfl) (comm := hcm)).trans ?_
        exact (Finset.noncommProd_empty _ _).trans (by rw [Finset.noncommProd_empty, map_one])
      | insert d t hdt ih =>
        intro hct hcm
        have hdt' : φ d ∉ t.map φ.toEquiv.toEmbedding := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
          rintro ⟨d', hd', heq⟩
          exact hdt (φ.injective heq ▸ hd')
        have hins : (insert d t).map φ.toEquiv.toEmbedding =
            insert (φ d) (t.map φ.toEquiv.toEmbedding) := Finset.map_insert _ _ _
        have hcm' : ((insert (φ d) (t.map φ.toEquiv.toEmbedding) : Finset (Perm α)) :
            Set (Perm α)).Pairwise Commute := by
          simpa [hins] using hcm
        have hcm_t : ((t.map φ.toEquiv.toEmbedding : Finset (Perm α)) :
            Set (Perm α)).Pairwise Commute :=
          hcm'.mono (Finset.subset_insert _ _)
        have hct_t : (t : Set (Perm β)).Pairwise Commute :=
          hct.mono (Finset.subset_insert _ _)
        have h1 : ((insert d t).map φ.toEquiv.toEmbedding).noncommProd id hcm =
            (insert (φ d) (t.map φ.toEquiv.toEmbedding)).noncommProd id hcm' :=
          Finset.noncommProd_congr hins (fun _ _ => rfl) (comm := hcm)
        rw [h1, Finset.noncommProd_insert_of_notMem _ _ _ _ hdt',
          Finset.noncommProd_insert_of_notMem _ _ _ _ hdt, id_eq, id_eq, map_mul, ih hct_t hcm_t]
    rw [show s.noncommProd id hcomm =
      (σ.cycleFactorsFinset.map φ.toEquiv.toEmbedding).noncommProd id hcomm from rfl,
      hmap _ hcommβ hcomm, σ.cycleFactorsFinset_noncommProd]
    rfl
  rw [cycleType_eq' s h1 h2 hprod, cycleType_def]
  simp only [s, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun d _ => ?_
  change (φ d).support.card = d.support.card
  refine Finset.card_bij (fun y _ => e.symm y) ?_ ?_ ?_
  · intro y hy
    simp only [Perm.mem_support] at hy ⊢
    intro heq
    apply hy
    simp [hφ_apply, heq]
  · intro y₁ _ y₂ _ h
    exact e.symm.injective h
  · intro x hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    simp only [Perm.mem_support] at hx ⊢
    intro heq
    apply hx
    exact e.injective (by simpa [hφ_apply] using heq)

private theorem sum_toFinset_count_mul (μ : Multiset ℕ) :
    ∑ j ∈ μ.toFinset, μ.count j * j = μ.sum := by
  classical
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a μ ih =>
    rw [Multiset.sum_cons, ← ih]
    by_cases ha : a ∈ μ.toFinset
    · have hfin : (a ::ₘ μ).toFinset = μ.toFinset := by
        ext x
        simp only [Multiset.mem_toFinset, Multiset.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact Multiset.mem_toFinset.mp ha
          · exact hx
        · exact Or.inr
      rw [hfin, ← Finset.add_sum_erase _ _ ha, ← Finset.add_sum_erase _ _ ha]
      have hrest : ∑ j ∈ μ.toFinset.erase a, (a ::ₘ μ).count j * j =
          ∑ j ∈ μ.toFinset.erase a, μ.count j * j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hj)]
      rw [hrest, Multiset.count_cons_self]
      ring
    · have hfin : (a ::ₘ μ).toFinset = insert a μ.toFinset := by
        ext x
        simp [Multiset.mem_toFinset]
      rw [hfin, Finset.sum_insert ha, Multiset.count_cons_self]
      have h0 : μ.count a = 0 := Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha)
      have hrest : ∑ j ∈ μ.toFinset, (a ::ₘ μ).count j * j =
          ∑ j ∈ μ.toFinset, μ.count j * j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hne : j ≠ a := fun heq => ha (heq ▸ hj)
        rw [Multiset.count_cons_of_ne hne]
      rw [h0, hrest]
      ring

/-- Action of the wreath product `WreathProd μ` on `Model μ`. -/
private def wreathToPerm (μ : Multiset ℕ) (w : WreathProd μ) : Perm (Model μ) where
  toFun x :=
    ⟨x.1, (w x.1).right x.2.1,
      x.2.2 + Multiplicative.toAdd ((w x.1).left ((w x.1).right x.2.1))⟩
  invFun x :=
    ⟨x.1, (w x.1).right.symm x.2.1,
      x.2.2 - Multiplicative.toAdd ((w x.1).left x.2.1)⟩
  left_inv x := by simp
  right_inv x := by simp

private def wreathHom (μ : Multiset ℕ) :
    WreathProd μ →* Subgroup.centralizer ({canonPerm μ} : Set (Perm (Model μ))) where
  toFun w := ⟨wreathToPerm μ w, by
    rw [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq]
    refine Equiv.ext fun x => ?_
    simp only [Perm.mul_apply, wreathToPerm, canonPerm, Equiv.coe_fn_mk]
    congr 1
    simp only [Prod.mk.injEq, true_and]
    ring⟩
  map_one' := by
    apply Subtype.ext
    refine Equiv.ext fun x => ?_
    simp [wreathToPerm]
  map_mul' w₁ w₂ := by
    apply Subtype.ext
    refine Equiv.ext fun x => ?_
    change (⟨x.1, ((w₁ x.1).right * (w₂ x.1).right) x.2.1,
        x.2.2 + Multiplicative.toAdd
          (((w₁ x.1).left * (mulAutArrow (w₁ x.1).right) (w₂ x.1).left)
            (((w₁ x.1).right * (w₂ x.1).right) x.2.1))⟩ : Model μ) =
      ⟨x.1, (w₁ x.1).right ((w₂ x.1).right x.2.1),
        x.2.2 + Multiplicative.toAdd ((w₂ x.1).left ((w₂ x.1).right x.2.1)) +
          Multiplicative.toAdd ((w₁ x.1).left ((w₁ x.1).right ((w₂ x.1).right x.2.1)))⟩
    have hact : ((mulAutArrow (w₁ x.1).right) (w₂ x.1).left)
        ((w₁ x.1).right ((w₂ x.1).right x.2.1)) =
        (w₂ x.1).left ((w₂ x.1).right x.2.1) := by
      change (w₂ x.1).left ((w₁ x.1).right⁻¹ ((w₁ x.1).right ((w₂ x.1).right x.2.1))) = _
      simp
    simp only [Perm.mul_apply, Pi.mul_apply, hact, toAdd_mul]
    congr 1
    simp only [Prod.mk.injEq, true_and]
    ring

/-- Explicit isomorphism between `WreathProd μ` and the centralizer of `canonPerm μ`. -/
private noncomputable def wreathMulEquiv {μ : Multiset ℕ} (hpos : ∀ a ∈ μ, 0 < a) :
    WreathProd μ ≃* Subgroup.centralizer ({canonPerm μ} : Set (Perm (Model μ))) :=
  MulEquiv.ofBijective (wreathHom μ) ⟨by
    intro w₁ w₂ h
    have hperm : wreathToPerm μ w₁ = wreathToPerm μ w₂ := congrArg Subtype.val h
    funext j
    have hσ : (w₁ j).right = (w₂ j).right := by
      refine Equiv.ext fun i => ?_
      have hx := congrArg (fun τ : Perm (Model μ) => τ ⟨j, i, 0⟩) hperm
      simp only [wreathToPerm, Equiv.coe_fn_mk, Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq,
        true_and] at hx
      exact hx.1
    apply SemidirectProduct.ext
    · funext i'
      have hx := congrArg (fun τ : Perm (Model μ) => τ ⟨j, (w₁ j).right.symm i', 0⟩) hperm
      simp only [wreathToPerm, Equiv.coe_fn_mk, zero_add, hσ, Equiv.apply_symm_apply,
        Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at hx
      exact Multiplicative.toAdd.injective hx
    · exact hσ,
    by
    classical
    rintro ⟨τ, hτ⟩
    have hcomm : ∀ x : Model μ, τ (canonPerm μ x) = canonPerm μ (τ x) := fun x =>
      congrArg (fun ρ : Perm (Model μ) => ρ x)
        (Subgroup.mem_centralizer_singleton_iff.mp hτ).eq
    have hcomm_pow : ∀ (m : ℕ) (x : Model μ),
        τ ((canonPerm μ ^ m) x) = (canonPerm μ ^ m) (τ x) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro x
        rw [pow_succ', Perm.mul_apply, Perm.mul_apply, hcomm, ih]
    -- `τ` preserves the cycle-length coordinate `x.1`.
    have hpres : ∀ x : Model μ, (τ x).1 = x.1 := by
      intro x
      have h1 : (canonPerm μ ^ x.1.val) (τ x) = τ x := by
        rw [← hcomm_pow, canonPerm_pow, ZMod.natCast_self, add_zero]
      have h2 : (canonPerm μ ^ (τ x).1.val) x = x := by
        apply τ.injective
        rw [hcomm_pow, canonPerm_pow, ZMod.natCast_self, add_zero]
      have hdvd1 : (τ x).1.val ∣ x.1.val := by
        rw [canonPerm_pow] at h1
        rcases hτx : τ x with ⟨j', i', k'⟩
        rw [hτx] at h1
        dsimp only at h1
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h1
        have hz : (x.1.val : ZMod j'.val) = 0 := by
          simpa using congrArg (· - k') h1
        exact (ZMod.natCast_eq_zero_iff x.1.val j'.val).mp hz
      have hdvd2 : x.1.val ∣ (τ x).1.val := by
        rw [canonPerm_pow] at h2
        rcases hx : x with ⟨j, i, k⟩
        rw [hx] at h2
        dsimp only at h2
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h2
        have hz : ((τ ⟨j, i, k⟩).1.val : ZMod j.val) = 0 := by
          simpa using congrArg (· - k) h2
        exact (ZMod.natCast_eq_zero_iff (τ ⟨j, i, k⟩).1.val j.val).mp hz
      exact Subtype.ext (Nat.dvd_antisymm hdvd1 hdvd2)
    -- Extract the permutation `σ j` and shift `c j i` on each cycle-length block `j`.
    have hblock : ∀ j : μ.toFinset,
        ∃ (σ : Perm (Fin (μ.count j.val))) (c : Fin (μ.count j.val) → ZMod j.val),
          ∀ (i : Fin (μ.count j.val)) (k : ZMod j.val),
            τ ⟨j, i, k⟩ = ⟨j, σ i, k + c i⟩ := by
      intro j
      have : NeZero j.val := ⟨(hpos j.val (Multiset.mem_toFinset.mp j.property)).ne'⟩
      have hex0 : ∀ i : Fin (μ.count j.val),
          ∃ (i' : Fin (μ.count j.val)) (k' : ZMod j.val),
            τ ⟨j, i, 0⟩ = ⟨j, i', k'⟩ := by
        intro i
        rcases h : τ ⟨j, i, 0⟩ with ⟨j', i', k'⟩
        have hj' : j' = j := by simpa [h] using hpres ⟨j, i, 0⟩
        subst hj'
        exact ⟨i', k', rfl⟩
      let σFun : Fin (μ.count j.val) → Fin (μ.count j.val) := fun i => (hex0 i).choose
      let c : Fin (μ.count j.val) → ZMod j.val := fun i => (hex0 i).choose_spec.choose
      have hτ0 : ∀ i : Fin (μ.count j.val), τ ⟨j, i, 0⟩ = ⟨j, σFun i, c i⟩ := fun i =>
        (hex0 i).choose_spec.choose_spec
      have hτk : ∀ (i : Fin (μ.count j.val)) (k : ZMod j.val),
          τ ⟨j, i, k⟩ = ⟨j, σFun i, k + c i⟩ := by
        intro i k
        have hk : (⟨j, i, k⟩ : Model μ) = (canonPerm μ ^ k.val) ⟨j, i, 0⟩ := by
          rw [canonPerm_pow, zero_add, ZMod.natCast_zmod_val]
        rw [hk, hcomm_pow, hτ0, canonPerm_pow, ZMod.natCast_zmod_val, add_comm]
      have hσ_inj : Function.Injective σFun := by
        intro i₁ i₂ hEq
        have hEqτ : τ ⟨j, i₁, c i₂ - c i₁⟩ = τ ⟨j, i₂, 0⟩ := by
          rw [hτk, hτk, hEq, sub_add_cancel, zero_add]
        have hEqx := τ.injective hEqτ
        exact (by simpa using hEqx : i₁ = i₂ ∧ _).1
      let σ : Perm (Fin (μ.count j.val)) :=
        Equiv.ofBijective σFun ⟨hσ_inj, Finite.injective_iff_surjective.mp hσ_inj⟩
      exact ⟨σ, c, fun i k => hτk i k⟩
    let w : WreathProd μ := fun j =>
      let σ := (hblock j).choose
      let c := (hblock j).choose_spec.choose
      SemidirectProduct.mk (fun i' => Multiplicative.ofAdd (c (σ.symm i'))) σ
    refine ⟨w, Subtype.ext ?_⟩
    refine Equiv.ext fun x => ?_
    rcases x with ⟨j, i, k⟩
    have hspec := (hblock j).choose_spec.choose_spec i k
    simpa [wreathHom, wreathToPerm, w] using hspec.symm⟩

end Model

/-- **Structure of a permutation centralizer by cycle length.** Let $g$ be a permutation of a
finite set $X$ with $n$ elements. If $a_j$ counts its cycles of length $j$, including one
$1$-cycle for each fixed point, then the centralizer of $g$ is isomorphic to
$\prod_{j:\,a_j>0}((\mathbb Z/j\mathbb Z)^{a_j}\rtimes S_{a_j})$.
In the $j$th factor, $\sigma$ acts on a tuple $r$ of rotations by
$(\sigma\cdot r)_i = r_{\sigma^{-1}(i)}$. The outer product has componentwise multiplication;
when $X$ is empty it is the trivial group.

Source: [R. M. Adin, P. Hegedüs and Y. Roichman, *Higher Lie characters and cyclic descent
extension on conjugacy classes* (§1.2.1, Definition 1.6, p. 1559)][adin2023higherlie]. -/
public theorem centralizer_mulEquiv_cycleWreathProducts {α : Type*} [Fintype α]
    [DecidableEq α] (g : Perm α) :
    let μ := g.partition.parts
    Nonempty (Subgroup.centralizer ({g} : Set (Perm α)) ≃*
      ((j : μ.toFinset) →
        (Fin (μ.count j.val) → Multiplicative (ZMod j.val)) ⋊[mulAutArrow]
          Perm (Fin (μ.count j.val)))) := by
  classical
  intro μ
  have hpos : ∀ a ∈ μ, 0 < a := fun a ha => g.partition.parts_pos ha
  have : ∀ j : μ.toFinset, NeZero j.val := fun j =>
    ⟨(hpos j.val (Multiset.mem_toFinset.mp j.property)).ne'⟩
  have hcard : Fintype.card α = Fintype.card (Model μ) := by
    rw [← g.partition.parts_sum]
    change μ.sum = Fintype.card ((j : μ.toFinset) × Fin (μ.count j.val) × ZMod j.val)
    rw [Fintype.card_sigma]
    simp_rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
    rw [Finset.sum_coe_sort μ.toFinset (fun j => μ.count j * j)]
    exact (sum_toFinset_count_mul μ).symm
  let e₀ : α ≃ Model μ := Fintype.equivOfCardEq hcard
  let g₁ : Perm α := e₀.symm.permCongr (canonPerm μ)
  have hct : g.cycleType = g₁.cycleType := by
    have h1 : g₁.cycleType = (canonPerm μ).cycleType :=
      cycleType_permCongr e₀.symm (canonPerm μ)
    rw [h1, canonPerm_cycleType hpos, filter_parts_partition_eq_cycleType]
  obtain ⟨h, hh⟩ := isConj_iff_cycleType_eq.mpr hct
  let e : α ≃ Model μ := h.val.trans e₀
  let φ : Perm α ≃* Perm (Model μ) := permCongrMulEquiv e
  have he : φ g = canonPerm μ := by
    have hsem : h.val * g * h.val⁻¹ = g₁ := mul_inv_eq_of_eq_mul hh.eq
    have h1 : e₀.permCongr (h.val * g * h.val⁻¹) = canonPerm μ := by
      rw [hsem]
      exact e₀.permCongr.apply_symm_apply (canonPerm μ)
    have h2 : φ g = e₀.permCongr (h.val.permCongr g) := by
      refine Equiv.ext fun x => ?_
      change e (g (e.symm x)) = e₀ (h.val (g (h.val.symm (e₀.symm x))))
      rfl
    have h3 : h.val.permCongr g = h.val * g * h.val⁻¹ := by
      refine Equiv.ext fun x => ?_
      simp
    rw [h2, h3, h1]
  let centEquiv : Subgroup.centralizer ({g} : Set (Perm α)) ≃*
      Subgroup.centralizer ({canonPerm μ} : Set (Perm (Model μ))) :=
    { toFun := fun x => ⟨φ x.val, by
        rw [Subgroup.mem_centralizer_singleton_iff, ← he]
        exact (Subgroup.mem_centralizer_singleton_iff.mp x.property).map φ⟩
      invFun := fun y => ⟨φ.symm y.val, by
        rw [Subgroup.mem_centralizer_singleton_iff]
        have hcomm := (Subgroup.mem_centralizer_singleton_iff.mp y.property).map φ.symm
        simpa [← he] using hcomm⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (φ.apply_symm_apply y.val)
      map_mul' := fun x y => Subtype.ext (map_mul φ x.val y.val) }
  exact ⟨centEquiv.trans (wreathMulEquiv hpos).symm⟩

end Equiv.Perm
