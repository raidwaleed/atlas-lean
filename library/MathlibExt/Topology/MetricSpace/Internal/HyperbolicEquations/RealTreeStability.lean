/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.Finiteness
public import MathlibExt.GroupTheory.HyperbolicGroup.Conjugators
public import MathlibExt.Topology.MetricSpace.Internal.HyperbolicEquations.RealTree

/-!
# Stabilizers of unstable arcs in a real tree

## References

V. Guirardel, *Actions of finitely generated groups on R-trees*, arXiv:math/0607295v3,
Definition 1.1 and Theorem 5.1 (stability terminology and hypotheses).
-/

@[expose] public section

open Group.Generators (commute_inv_mul_of_commutator_eq)
open Group.Generators (encard_le_mul_of_fibres)

open Set Metric MulAction

namespace Metric.TreeAction.Internal

variable {X G : Type*} [MetricSpace X] [Group G] [MulAction G X]

-- The subgroup fixing both `a` and `b` in an action of `G` on `X`.
def arc (G : Type*) [Group G] [MulAction G X] (a b : X) : Subgroup G :=
  stabilizer G a ⊓ stabilizer G b

-- Elements moving `a` and `b` by less than one hundredth of their distance.
def sliders (G : Type*) [Group G] [MulAction G X] (a b : X) : Set G :=
  {g | dist a (g • a) < dist a b / 100 ∧ dist b (g • b) < dist a b / 100}

-- In an action on a metric space, the numbers of pointwise stabilizers' elements for
-- nondegenerate tripods and of commutator values of pairs of sliders on nondegenerate arcs are at
-- most `N` and `M`, respectively.
structure Control (G X : Type*) [Group G] [MetricSpace X] [MulAction G X] (N M : ℕ) : Prop where
  -- The pointwise stabilizer of every nondegenerate tripod has at most `N` elements.
  tripod : ∀ a b c z : X, gromovProduct z a b = 0 → gromovProduct z b c = 0 →
    gromovProduct z a c = 0 → 0 < dist z a → 0 < dist z b → 0 < dist z c →
    {g : G | g • a = a ∧ g • b = b ∧ g • c = c}.encard ≤ N
  -- For every two distinct points, there are at most `M` commutators of pairs of sliders.
  slide : ∀ a b : X, 0 < dist a b →
    {c : G | ∃ g ∈ sliders G a b, ∃ h ∈ sliders G a b, g * h * g⁻¹ * h⁻¹ = c}.encard ≤ M

-- A bound on the commutator values for sliders bounds those of pointwise stabilizers of
-- nondegenerate arcs.
theorem Control.commutators {N M : ℕ} (h : Control G X N M) (a b : X) (hab : 0 < dist a b) :
    {c : G | ∃ g ∈ arc G a b, ∃ k ∈ arc G a b, g * k * g⁻¹ * k⁻¹ = c}.encard ≤ M := by
  have hl : (arc G a b : Set G) ⊆ sliders G a b := by
    intro g hg
    obtain ⟨ha, hb⟩ : g • a = a ∧ g • b = b := hg
    simp only [sliders, mem_ofPred_eq, ha, hb, dist_self]
    exact ⟨by positivity, by positivity⟩
  refine le_trans (encard_mono ?_) (h.slide a b hab)
  rintro _ ⟨g, hg, k, hk, rfl⟩
  exact ⟨g, hl hg, k, hl hk, rfl⟩

variable [IsIsometricSMul G X] {N M : ℕ}

-- Suppose a group acts by isometries on a real tree with tripod and commutator bounds `N, M`.
-- If `g` fixes `f` and a distinct point `u` between `f` and `e`, but moves `e`, then the pointwise
-- stabilizer of the arc from `f` to `e` has at most `M * N` elements.
private theorem Control.encard_arc_of_moved_end (h : Control G X N M) (hT : IsRealTree X)
    {f u e : X} (hfe : dist f u + dist u e = dist f e) (hfu : 0 < dist f u) {g : G}
    (hgf : g • f = f) (hgu : g • u = u) (hne : g • e ≠ e) :
    (arc G f e : Set G).encard ≤ ↑(M * N) := by
  obtain ⟨m, h₁, h₂, h₃, hf, he, hge⟩ := hT.exists_tripod_of_smul_ne hfe hfu hgf hgu hne
  rw [Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul' (h.commutators f u hfu) (h.tripod f e _ m h₁ h₂ h₃ hf he hge))
  refine encard_le_mul_of_fibres (fun x => x * g * x⁻¹ * g⁻¹) ?_ ?_
  · intro x hx
    exact ⟨x, ⟨hx.1, hT.2.isConvexSubtree_fixedPoints x hx.1 hx.2 hfe⟩, g, ⟨hgf, hgu⟩, rfl⟩
  · intro x hx y hy hxy
    have hm := (arc G f e).mul_mem ((arc G f e).inv_mem hx) hy
    have hfix : (x⁻¹ * y) • e = e := hm.2
    exact ⟨hm.1, hfix, by rw [← mul_smul, (commute_inv_mul_of_commutator_eq hxy).eq,
      mul_smul, hfix]⟩

-- In an isometric action on a real tree, any element fixing two points fixes both ends of
-- every subarc.
theorem arc_le_subarc (hT : IsRealTree X) {x y u v : X}
    (hu : dist x u + dist u y = dist x y) (hv : dist x v + dist v y = dist x y) :
    arc G x y ≤ arc G u v := fun g hg =>
  ⟨hT.2.isConvexSubtree_fixedPoints g hg.1 hg.2 hu, hT.2.isConvexSubtree_fixedPoints g hg.1 hg.2 hv⟩

-- In an isometric action on a real tree with bounds `N, M`, if the pointwise stabilizer of a
-- nondegenerate subarc strictly contains that of the whole arc, the latter has at most `M * N`
-- elements.
theorem Control.encard_arc_of_unstable (h : Control G X N M) (hT : IsRealTree X) {x y u v : X}
    (hu : dist x u + dist u y = dist x y) (hv : dist x v + dist v y = dist x y)
    (huv : 0 < dist u v) (hne : ¬ arc G u v ≤ arc G x y) :
    (arc G x y : Set G).encard ≤ ↑(M * N) := by
  have haux : ∀ a b : X, dist x a + dist a y = dist x y → dist x b + dist b y = dist x y →
      0 < dist a b → dist x a ≤ dist x b → (¬ arc G a b ≤ arc G x y) →
      (arc G x y : Set G).encard ≤ ↑(M * N) := by
    intro a b ha hb hab hd hne'
    have h₁ := hT.dist_eq_of_between_of_between ha hb hd
    have h₂ := dist_add_dist_eq_trans' h₁ hb
    have h₃ : dist b a + dist a x = dist b x := by
      rw [dist_comm b a, dist_comm a x, dist_comm b x, add_comm]; exact h₁
    change ¬ ∀ ⦃g : G⦄, g ∈ arc G a b → g ∈ arc G x y at hne'
    push Not at hne'
    obtain ⟨g, hg, hg'⟩ := hne'
    by_cases hx : g • x = x
    · have hy : g • y ≠ y := fun hy => hg' ⟨hx, hy⟩
      refine le_trans (encard_mono ?_) (h.encard_arc_of_moved_end hT h₂ hab hg.1 hg.2 hy)
      exact fun f hf => ⟨hT.2.isConvexSubtree_fixedPoints f hf.1 hf.2 ha, hf.2⟩
    · have hba : 0 < dist b a := by rwa [dist_comm]
      refine le_trans (encard_mono ?_) (h.encard_arc_of_moved_end hT h₃ hba hg.2 hg.1 hx)
      exact fun f hf => ⟨hT.2.isConvexSubtree_fixedPoints f hf.1 hf.2 hb, hf.1⟩
  rcases le_total (dist x u) (dist x v) with h₁ | h₁
  · exact haux u v hu hv huv h₁ hne
  · exact haux v u hv hu (dist_comm u v ▸ huv) h₁ fun hle =>
      hne fun _ hg => hle ⟨hg.2, hg.1⟩

end Metric.TreeAction.Internal
