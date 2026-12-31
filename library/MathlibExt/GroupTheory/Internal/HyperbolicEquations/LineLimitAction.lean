/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.AbelianStableKernel
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.StableLimitAction

/-!
# Limit actions with an invariant line
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)
open Group.Generators (encard_le_of_collisions)

open Set Metric Filter MathlibExt.GroupTheory.BestvinaPaulin.Internal
open scoped commutatorElement

namespace Metric.TreeAction.Internal

variable {X G : Type*} [MetricSpace X] [Group G] [MulAction G X] {N M : ℕ}

-- In an action with uniform tripod and slider bounds, suppose that a subgroup moves each
-- point of a set of unbounded diameter by a bounded distance, with a bound allowed to depend on
-- the subgroup element but not on the point. The subgroup has finitely many commutator values.
theorem Control.finite_commutatorSet_of_bounded_motion (h : Control G X N M) (A : Subgroup G)
    {S : Set X} (hu : ∀ R : ℝ, ∃ a ∈ S, ∃ b ∈ S, R < dist a b)
    (hb : ∀ g : A, ∃ C : ℝ, ∀ x ∈ S, dist x ((g : G) • x) ≤ C) :
    Finite (commutatorSet A) := by
  have hbound : ∀ g k : Fin (M + 1) → A, ∃ i j, i ≠ j ∧ ⁅g i, k i⁆ = ⁅g j, k j⁆ := by
    intro g k
    choose C hC using hb
    obtain ⟨R, hR⟩ := ((Set.finite_range fun i => C (g i)).union
      (Set.finite_range fun i => C (k i))).bddAbove
    obtain ⟨a, ha, b, hb, hd⟩ := hu (max 0 (100 * R))
    have hd' := (le_max_left _ _).trans_lt hd
    have hr : R < dist a b / 100 := by linarith [(le_max_right _ _).trans_lt hd]
    have hs : ∀ y : A, C y ≤ R → (y : G) ∈ sliders G a b := fun y hy =>
      ⟨(hC y a ha).trans_lt (hy.trans_lt hr), (hC y b hb).trans_lt (hy.trans_lt hr)⟩
    let D := {c : G | ∃ x ∈ sliders G a b, ∃ y ∈ sliders G a b, x * y * x⁻¹ * y⁻¹ = c}
    let f : Fin (M + 1) → G := fun i => A.subtype ⁅g i, k i⁆
    have hf : ∀ i, f i ∈ D := fun i =>
      ⟨g i, hs _ (hR (Or.inl ⟨i, rfl⟩)), k i, hs _ (hR (Or.inr ⟨i, rfl⟩)), rfl⟩
    by_contra! hn
    have hi : Function.Injective f := fun i j he => by
      by_contra hij
      exact hn i j hij (Subtype.ext he)
    have ht := ((le_encard_iff_exists_fin_injective D (M + 1)).mpr ⟨f, hf, hi⟩).trans
      (h.slide a b hd')
    exact Nat.not_succ_le_self M (ENat.natCast_le_natCast.mp ht)
  refine (finite_of_encard_le_coe (k := M) (encard_le_of_collisions fun f hf => ?_)).to_subtype
  choose g k h using fun i => show ∃ x y : A, ⁅x, y⁆ = f i from hf i
  obtain ⟨i, j, hij, he⟩ := hbound g k
  exact ⟨i, j, hij, by rw [← h i, ← h j, he]⟩

-- The subgroup of elements acting by translations along a parametrized line.
def translators (G : Type*) [Group G] [MulAction G X] (l : ℝ → X) : Subgroup G where
  carrier := {g | ∃ d : ℝ, ∀ t : ℝ, g • l t = l (t + d)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro g k ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨e + d, fun t => ?_⟩
    rw [mul_smul, he, hd, add_assoc]
  inv_mem' := by
    rintro g ⟨d, hd⟩
    refine ⟨-d, fun t => ?_⟩
    rw [inv_smul_eq_iff, hd, neg_add_cancel_right]

-- In an action with uniform tripod and slider bounds, the elements translating an isometrically
-- embedded real line form a subgroup with finitely many commutator values.
theorem Control.finite_commutatorSet_translators (h : Control G X N M) {l : ℝ → X}
    (hl : Isometry l) : Finite (commutatorSet (translators G l)) := by
  refine h.finite_commutatorSet_of_bounded_motion _ (S := range l) (fun R => ?_) (fun g => ?_)
  · refine ⟨l (R + 1), mem_range_self _, l 0, mem_range_self _, ?_⟩
    rw [hl.dist_eq, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le (lt_add_one R) (le_abs_self _)
  · obtain ⟨d, hd⟩ := g.2
    refine ⟨|d|, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [hd, hl.dist_eq, Real.dist_eq, show t - (t + d) = -d by ring, abs_neg]

-- An isometric map from the real line to itself is a translation or a reflection.
private theorem isometry_cases {f : ℝ → ℝ} (hf : Isometry f) :
    (∀ t, f t = t + f 0) ∨ ∀ t, f t = f 0 - t := by
  have h : ∀ s t : ℝ, f s - f t = s - t ∨ f s - f t = -(s - t) := fun s t =>
    abs_eq_abs.mp (by simpa only [Real.dist_eq] using hf.dist_eq s t)
  rcases h 1 0 with h₁ | h₁
  · left
    intro t
    rcases h t 0 with h₂ | h₂ <;> rcases h t 1 with h₃ | h₃ <;> linarith
  · right
    intro t
    rcases h t 0 with h₂ | h₂ <;> rcases h t 1 with h₃ | h₃ <;> linarith

-- The translation subgroup of an invariant line in an isometric action has finite index.
theorem finiteIndex_translators [IsIsometricSMul G X] {l : ℝ → X} (hl : Isometry l)
    (hinv : ∀ g : G, ∀ t : ℝ, g • l t ∈ range l) : (translators G l).FiniteIndex := by
  let A := translators G l
  have hclass : ∀ g : G, g ∈ A ∨ ∃ d : ℝ, ∀ t : ℝ, g • l t = l (d - t) := by
    intro g
    choose f hf using fun t => show ∃ s : ℝ, g • l t = l s from (hinv g t).imp fun _ h => h.symm
    have hi : Isometry f := Isometry.of_dist_eq fun s t => by
      rw [← hl.dist_eq, ← hf, ← hf, dist_smul, hl.dist_eq]
    rcases isometry_cases hi with h | h
    · exact Or.inl ⟨f 0, fun t => by rw [hf, h]⟩
    · exact Or.inr ⟨f 0, fun t => by rw [hf, h]⟩
  suffices ∃ a : G, ∀ g : G, (g : G ⧸ A) = ↑(1 : G) ∨ (g : G ⧸ A) = ↑a by
    obtain ⟨a, ha⟩ := this
    have hfin : (Set.univ : Set (G ⧸ A)).Finite := by
      refine (Set.finite_singleton (a : G ⧸ A)).insert (↑(1 : G)) |>.subset ?_
      intro q _
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ha g
    have : Finite (G ⧸ A) := Set.finite_univ_iff.mp hfin
    exact Subgroup.finiteIndex_of_finite_quotient
  have h1 : ∀ g ∈ A, (g : G ⧸ A) = ↑(1 : G) := fun g hg =>
    (QuotientGroup.eq.mpr (by simpa using hg) : (↑(1 : G) : G ⧸ A) = ↑g).symm
  by_cases ht : ∀ g : G, g ∈ A
  · exact ⟨1, fun g => Or.inl (h1 g (ht g))⟩
  push Not at ht
  obtain ⟨a, ha⟩ := ht
  obtain ⟨d, hd⟩ := (hclass a).resolve_left ha
  refine ⟨a, fun g => ?_⟩
  rcases hclass g with hg | ⟨e, he⟩
  · exact Or.inl (h1 g hg)
  · right
    symm
    refine QuotientGroup.eq.mpr ⟨d - e, fun t => ?_⟩
    rw [mul_smul, inv_smul_eq_iff, he, hd, show d - (t + (d - e)) = e - t by ring]

end Metric.TreeAction.Internal

namespace MathlibExt.GroupTheory.BestvinaPaulin.Internal

open Metric.TreeAction.Internal StableKernel.Internal

-- If a limit action of a sequence with finitely generated source is isometric and leaves a
-- line invariant, then the sequence factors through its limit.
theorem LimitAction.factorsThroughLimit_of_line {G Γ : Type*} [Group G] [Group Γ] [Group.FG G]
    {ι κ : Type*} {P : Group.Generators Γ ι} {s : κ → G} {ω : Ultrafilter ℕ}
    {φ : ℕ → G →* Γ} {T : Type*} [MetricSpace T] [MulAction (G ⧸ stableKernel ω φ) T]
    [IsIsometricSMul (G ⧸ stableKernel ω φ) T] (h : LimitAction P s ω φ T)
    {l : ℝ → T} (hl : Isometry l) (hinv : ∀ g : G ⧸ stableKernel ω φ, ∀ t : ℝ,
      g • l t ∈ range l) : FactorsThroughLimit ω φ := by
  obtain ⟨N, M, hc⟩ := h.control
  have := hc.finite_commutatorSet_translators hl
  have := finiteIndex_translators hl hinv
  exact factorsThroughLimit_of_finiteIndex (translators _ l)

end MathlibExt.GroupTheory.BestvinaPaulin.Internal
