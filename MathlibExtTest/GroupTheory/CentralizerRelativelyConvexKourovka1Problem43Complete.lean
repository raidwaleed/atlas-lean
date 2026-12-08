/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Group.Int
import MathlibExt.GroupTheory.CentralizerRelativelyConvexKourovka1Problem43Complete

namespace MathlibExtTest.GroupTheory.CentralizerRelativelyConvexKourovka1Problem43Complete

open MathlibExt.GroupTheory.CentralizerRelativelyConvexKourovka1Problem43Wanted

/-- Positive test: the main refutation theorem has the expected type and yields a counterexample
group `G` and relatively convex subgroup `H` whose centralizer is not relatively convex. -/
example :
    ∃ (G : Type) (_ : Group G) (H : Subgroup G),
      IsRelativelyConvex H ∧ ¬ IsRelativelyConvex (Subgroup.centralizer (H : Set G)) := by
  by_contra h
  apply centralizerOfRelativelyConvexIsRelativelyConvex_refuted
  intro G instG H hH
  by_contra hC
  exact h ⟨G, instG, H, hH, hC⟩

@[instance_reducible]
private def mulIntOrder : LinearOrder (Multiplicative ℤ) :=
  inferInstanceAs (LinearOrder ℤ)

private lemma mulIntOrder_biInvariant : IsBiInvariantOrder mulIntOrder := by
  intro a b hab c
  change Multiplicative.toAdd c + Multiplicative.toAdd a ≤
      Multiplicative.toAdd c + Multiplicative.toAdd b ∧
    Multiplicative.toAdd a + Multiplicative.toAdd c ≤
      Multiplicative.toAdd b + Multiplicative.toAdd c
  have h : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := hab
  omega

/-- Positive non-vacuity test: on the orderable group `Multiplicative ℤ`, the trivial subgroup `⊥`
is relatively convex and its centralizer (`⊤`) is also relatively convex, confirming that Kourovka
1.43 fails "not always" rather than "never". -/
example :
    IsRelativelyConvex (⊥ : Subgroup (Multiplicative ℤ)) ∧
      IsRelativelyConvex
        (Subgroup.centralizer (((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ)))) := by
  refine ⟨?_, ?_⟩
  · refine ⟨mulIntOrder, mulIntOrder_biInvariant, ?_⟩
    intro h hh g h1g hgh
    have hh0 : Multiplicative.toAdd h = 0 := by
      have h1 : h = 1 := hh
      simp [h1]
    have h1 : (0 : ℤ) ≤ Multiplicative.toAdd g := h1g
    have h2 : Multiplicative.toAdd g ≤ Multiplicative.toAdd h := hgh
    change g = 1
    exact Multiplicative.toAdd.injective (by rw [toAdd_one]; omega)
  · refine ⟨mulIntOrder, mulIntOrder_biInvariant, ?_⟩
    intro _ _ _ _ _ y hy
    have hy1 : y = 1 := hy
    simp [hy1]

private def evenSubgroup : Subgroup (Multiplicative ℤ) where
  carrier := {x | ∃ k : ℤ, Multiplicative.toAdd x = 2 * k}
  mul_mem' := by
    rintro x y ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    change Multiplicative.toAdd x + Multiplicative.toAdd y = 2 * (k₁ + k₂)
    omega
  one_mem' := ⟨0, rfl⟩
  inv_mem' := by
    rintro x ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    change -Multiplicative.toAdd x = 2 * (-k)
    omega

/-- Negative boundary test: even in the abelian orderable group `Multiplicative ℤ` (whose
centralizer of `evenSubgroup` is `⊤`, which is relatively convex), the subgroup `evenSubgroup`
(`2ℤ`) itself is NOT relatively convex, because `g = ofAdd 1 ∉ 2ℤ` satisfies `g * g = ofAdd 2 ∈ 2ℤ`
and therefore violates convexity in every bi-invariant linear order. -/
example : ¬ IsRelativelyConvex evenSubgroup := by
  intro hRC
  refine hRC.elim fun o ho hconv => ?_
  let g : Multiplicative ℤ := Multiplicative.ofAdd 1
  have hg_not : g ∉ evenSubgroup := by
    rintro ⟨k, hk⟩
    change (1 : ℤ) = 2 * k at hk
    omega
  have hg2_mem : g * g ∈ evenSubgroup := ⟨1, rfl⟩
  rcases o.le_total 1 g with h1g | hg1
  · have hgle : o.le g (g * g) := by
      simpa using ho.mul_le_mul_left h1g g
    exact hg_not (hconv (g * g) hg2_mem g h1g hgle)
  · have h1gi : o.le 1 g⁻¹ := by
      simpa using ho.mul_le_mul_right hg1 g⁻¹
    have hgle : o.le g⁻¹ (g⁻¹ * g⁻¹) := by
      simpa using ho.mul_le_mul_left h1gi g⁻¹
    have hgi2_mem : g⁻¹ * g⁻¹ ∈ evenSubgroup := by
      have heq : g⁻¹ * g⁻¹ = (g * g)⁻¹ := by simp [mul_inv_rev]
      rw [heq]
      exact evenSubgroup.inv_mem hg2_mem
    have hgi_mem : g⁻¹ ∈ evenSubgroup := hconv (g⁻¹ * g⁻¹) hgi2_mem g⁻¹ h1gi hgle
    exact hg_not (by simpa using evenSubgroup.inv_mem hgi_mem)

end MathlibExtTest.GroupTheory.CentralizerRelativelyConvexKourovka1Problem43Complete
