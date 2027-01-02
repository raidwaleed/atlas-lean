/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.Terminality
import MathlibExt.GroupTheory.Kourovka13Problem12.TreeBound

/-!
# Finitely many orbits of compatible systems of splittings
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open EndAlg Subgroup

universe u

variable {G : Type u} [Group G]

private def TailSide (A : Set G) (r t : G) : Prop := ∃ n : ℕ, ∀ m ≥ n, r * t ^ m ∈ A

private lemma stable_tail {A : Set G} (ha : AlmostInvariant A) (r t : G) (ht : ¬ IsOfFinOrder t) :
    ∃ n : ℕ, ∀ m ≥ n, r * t ^ m ∈ A ↔ TailSide A r t := by
  have hi : Function.Injective (fun n : ℕ => r * t ^ n) :=
    (mul_right_injective r).comp (injective_pow_iff_not_isOfFinOrder.mpr ht)
  obtain ⟨N, hN⟩ := ((ha.symmDiff_finite t).preimage hi.injOn).bddAbove
  have he (m : ℕ) (hm : N < m) : r * t ^ (m + 1) ∈ A ↔ r * t ^ m ∈ A := by
    rw [pow_succ, ← mul_assoc]
    constructor
    · intro h
      by_contra h'
      exact hm.not_ge (hN (show m ∈ _ from Or.inr ⟨h', h⟩))
    · intro h
      by_contra h'
      exact hm.not_ge (hN (show m ∈ _ from Or.inl ⟨h, h'⟩))
  have hs (m : ℕ) (hm : N + 1 ≤ m) : r * t ^ m ∈ A ↔ r * t ^ (N + 1) ∈ A := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact (he m hm).trans ih
  refine ⟨N + 1, fun m hm => (hs m hm).trans ⟨fun h => ⟨N + 1, fun k hk => (hs k hk).mpr h⟩, ?_⟩⟩
  rintro ⟨k, hk⟩
  exact (hs (max k (N + 1)) (le_max_right _ _)).mp (hk _ (le_max_left _ _))

private lemma finite_difference_of_tail {I : Type*} [Finite I] (r t : I → G)
    (ht : ∀ i, ¬ IsOfFinOrder (t i))
    (hc : ∀ x : G, ∃ i, ∃ n : ℕ, x = r i * t i ^ n)
    {A B : Set G} (ha : AlmostInvariant A) (hb : AlmostInvariant B)
    (he : ∀ i, TailSide A (r i) (t i) ↔ TailSide B (r i) (t i)) : (A \ B).Finite := by
  choose n hn using fun i => stable_tail ha (r i) (t i) (ht i)
  choose m hm using fun i => stable_tail hb (r i) (t i) (ht i)
  apply (Set.finite_iUnion fun i => (Set.finite_Iio (max (n i) (m i))).image
    (fun k => r i * t i ^ k)).subset
  rintro x ⟨hx, hy⟩
  obtain ⟨i, k, rfl⟩ := hc x
  refine Set.mem_iUnion.mpr ⟨i, k, ?_, rfl⟩
  exact lt_of_not_ge fun h => hy ((hm i k ((le_max_right _ _).trans h)).mpr
    ((he i).mp ((hn i k ((le_max_left _ _).trans h)).mp hx)))

/- If a cyclic subgroup has finite index, the Boolean algebra of ends is finite. -/
private theorem finite_endAlg_of_zpowers (g : G) (hg : (zpowers g).FiniteIndex) : Finite
    (EndAlg G) := by
  classical
  by_cases h : IsOfFinOrder g
  · have : Finite G := Nat.finite_of_card_ne_zero (by
      rw [← card_mul_index (zpowers g), Nat.card_zpowers]
      exact mul_ne_zero h.orderOf_pos.ne' hg.index_ne_zero)
    have : Subsingleton (EndAlg G) := by
      constructor
      intro a b
      obtain ⟨A, ha, rfl⟩ := exists_rep a
      obtain ⟨B, hb, rfl⟩ := exists_rep b
      exact mk_eq_mk.mpr ⟨Set.toFinite _, Set.toFinite _⟩
    infer_instance
  let I := (G ⧸ zpowers g) × Bool
  let r (i : I) : G := i.1.out
  let t (i : I) : G := if i.2 then g else g⁻¹
  have ht (i : I) : ¬ IsOfFinOrder (t i) := by
    unfold t
    split
    · exact h
    exact fun he => h (by simpa using he.inv)
  have hc (x : G) : ∃ i : I, ∃ n : ℕ, x = r i * t i ^ n := by
    let q : G ⧸ zpowers g := QuotientGroup.mk x
    have he : (QuotientGroup.mk q.out : G ⧸ zpowers g) = QuotientGroup.mk x := Quotient.out_eq q
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (QuotientGroup.eq.mp he)
    have hx : x = q.out * g ^ k := by rw [hk, mul_inv_cancel_left]
    cases k with
    | ofNat n => exact ⟨(q, true), n, by simpa [r, t] using hx⟩
    | negSucc n => exact ⟨(q, false), n + 1, by simpa [r, t, zpow_negSucc] using hx⟩
  choose A ha he using fun a : EndAlg G => exists_rep a
  let f (a : EndAlg G) (i : I) := TailSide (A a) (r i) (t i)
  refine Finite.of_injective f ?_
  intro a b hab
  have eq (i : I) : TailSide (A a) (r i) (t i) ↔ TailSide (A b) (r i) (t i) :=
    Iff.of_eq (congrFun hab i)
  exact (he a).symm.trans ((mk_eq_mk.mpr
    ⟨finite_difference_of_tail r t ht hc (ha a) (ha b) eq,
      finite_difference_of_tail r t ht hc (ha b) (ha a) (fun i => (eq i).symm)⟩).trans (he b))

attribute [local instance] normalConj

private theorem exists_weight_bound (G : Type u) [Group G] [Group.FG G] :
    ∃ n : ℕ, TreeWeightBound G n := by
  obtain ⟨S, hS, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  refine ⟨hf.toFinset.card, ?_⟩
  intro X _ T _ ht hn _ _ _
  exact tree_weight_le ht hn hf.toFinset (by simpa using hS)

/- For a word-hyperbolic group, a single finite set of splittings contains an outer
translate of every finite compatible system. -/
theorem finite_compatible_systems (hG : Group.IsHyperbolic G) :
    ∃ U : Set (FinSplitting G), U.Finite ∧ ∀ S : SplittingSystem G,
      ∃ p : Outer G, ∀ s ∈ S.cells, p • s ∈ U := by
  have := hG.fg
  obtain ⟨n, ht⟩ := exists_weight_bound G
  by_cases hn : ∀ g : G, ¬ (zpowers g).FiniteIndex
  · exact SplittingSystem.finite_models_of_terminal hG ht
      (fun S => ⟨S.discrete, S.proper hn, S.recovers (S.proper hn)⟩)
      (fun S => S.terminal_of_maximal hG S.discrete (S.proper hn) (S.recovers (S.proper hn)))
  push Not at hn
  obtain ⟨g, hg⟩ := hn
  have := finite_endAlg_of_zpowers g hg
  have : Finite (FinSplitting G) := by unfold FinSplitting; infer_instance
  exact ⟨Set.univ, Set.finite_univ, fun _ => ⟨1, fun _ _ => Set.mem_univ _⟩⟩

/- The ordered triples of pairwise compatible splittings of a word-hyperbolic group
have finitely many outer automorphism orbits. -/
theorem finite_compatible_triples (hG : Group.IsHyperbolic G) :
    ∃ U : Set (FinSplitting G), U.Finite ∧ ∀ x y z : FinSplitting G, x.Compat y →
      y.Compat z → x.Compat z → ∃ p : Outer G, p • x ∈ U ∧ p • y ∈ U ∧ p • z ∈ U :=
  SplittingSystem.triples_of_finite_models (finite_compatible_systems hG)

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
