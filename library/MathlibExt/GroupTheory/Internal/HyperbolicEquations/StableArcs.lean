/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SkeletonCases

/-!
# Maximal arc stabilizers and ellipticity in invariant subtrees
-/

@[expose] public section

universe u v

open Set Metric MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

open Metric.TreeAction.Internal

variable {G : Type v} [Group G] {T : Type u} [MetricSpace T] [MulAction G T]
  [IsIsometricSMul G T]

-- In a tame isometric action, any nonempty family of nondegenerate arcs has a member whose
-- pointwise stabilizer contains the pointwise stabilizer of each of its subarcs in the family.
theorem Tame.maximal_arc (h : Tame G T) (P : T → T → Prop)
    (hne : ∃ x y, P x y) (hpos : ∀ x y, P x y → x ≠ y) :
    ∃ x y, P x y ∧ ∀ a b, P a b → dist x a + dist a y = dist x y →
      dist x b + dist b y = dist x y → arc G a b ≤ arc G x y := by
  obtain ⟨-, ht, N, M, hc⟩ := h
  by_contra! hn
  have hb (x y : T) (hp : P x y) :
      (arc G x y : Set G).Finite ∧ (arc G x y : Set G).ncard ≤ M * N := by
    obtain ⟨a, b, hab, ha, hb, hlt⟩ := hn x y hp
    exact encard_le_coe_iff_finite_ncard_le.mp (hc.encard_arc_of_unstable ht ha hb
      (dist_pos.mpr (hpos a b hab)) hlt)
  have hu (n : ℕ) : ∃ x y, P x y ∧ n ≤ (arc G x y : Set G).ncard := by
    induction n with
    | zero =>
      obtain ⟨x, y, hp⟩ := hne
      exact ⟨x, y, hp, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨x, y, hp, hxy⟩ := ih
      obtain ⟨a, b, hab, ha, hb', hlt⟩ := hn x y hp
      exact ⟨a, b, hab, Nat.succ_le_of_lt (hxy.trans_lt
        (ncard_lt_ncard ⟨arc_le_subarc ht ha hb', hlt⟩ (hb a b hab).1))⟩
  obtain ⟨x, y, hp, hn'⟩ := hu (M * N + 1)
  exact (Nat.not_succ_le_self _) (hn'.trans (hb x y hp).2)

-- An elliptic subgroup fixes a point in the given invariant convex set.
theorem Tame.fixed_in (h : Tame G T) {D : Set T} (hne : D.Nonempty)
    (hc : IsConvexSubtree D) (hi : ∀ g : G, ∀ t ∈ D, g • t ∈ D)
    (L : Subgroup G) (hl : L ∈ Elliptic G T) : ∃ t ∈ D, L ≤ stabilizer G t := by
  obtain ⟨p, hp⟩ := hl
  by_cases hd : p ∈ D
  · exact ⟨p, hd, hp⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨x, y, ⟨hxp, hy⟩, hmax⟩ := h.maximal_arc (fun x y => x = p ∧ y ∈ D)
    ⟨p, a, rfl, ha⟩ (by rintro _ z ⟨rfl, hz⟩ rfl; exact hd hz)
  subst x
  refine ⟨y, hy, fun g hg => ?_⟩
  have hgp : g • p = p := hp hg
  obtain ⟨m, -, hmy, hmg, hym⟩ := h.2.1.2.exists_median h.2.1.1 p y (g • y)
  have hgm : g • m = m := by
    refine eq_of_dist_add_dist_eq h.2.1.2 ?_ hmg ?_
    · rw [← hgp, dist_smul, dist_smul, dist_smul]; exact hmy
    · exact (congrArg (fun z => dist z (g • m)) hgp.symm).trans (dist_smul g p m)
  exact (hmax p m ⟨rfl, hc hy (hi g y hy) hym⟩ (by simp) hmy
    (show g ∈ arc G p m from ⟨hgp, hgm⟩)).2

-- Fixed points of elliptic subgroups may be taken in the minimal part.
theorem MinimalPart.fixed {D : Set T} (hD : MinimalPart G D) (h : Tame G T) :
    ∀ L ∈ Elliptic G T, ∃ t ∈ D, L ≤ stabilizer G t :=
  h.fixed_in hD.1 hD.2.1 hD.2.2.1

end MathlibExt.GroupTheory.Shortening.Internal
