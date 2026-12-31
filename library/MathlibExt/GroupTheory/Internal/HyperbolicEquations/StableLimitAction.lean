/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.StableKernel
public import MathlibExt.Topology.MetricSpace.Internal.HyperbolicEquations.RealTree
public import MathlibExt.Topology.MetricSpace.Internal.HyperbolicEquations.RealTreeStability

/-!
# Stable actions of limit groups on real trees
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)
open Group.Generators (encard_le_of_collisions)
open Group.Generators (exists_limitTree)
open Group.Generators (minDisp)

universe u v

open Filter Set Topology Metric Metric.TreeAction.Internal

namespace MathlibExt.GroupTheory.BestvinaPaulin.Internal

open StableKernel.Internal

variable {G : Type v} [Group G] {X : Type*} [MetricSpace X] {K : Subgroup G} [K.Normal]

-- An isometric action trivial on a normal subgroup descends to an isometric action of the
-- quotient.
private theorem exists_quotient_action [MulAction G X] (hiso : ∀ g : G, Isometry fun x : X => g • x)
    (hK : ∀ g ∈ K, ∀ x : X, g • x = x) :
    ∃ (_ : MulAction (G ⧸ K) X) (_ : IsIsometricSMul (G ⧸ K) X),
      ∀ g : G, ∀ x : X, (g : G ⧸ K) • x = g • x := by
  have hk : K ≤ (MulAction.toPermHom G X).ker := fun g hg => Equiv.ext (hK g hg)
  let f := QuotientGroup.lift K (MulAction.toPermHom G X) hk
  let := MulAction.compHom X f
  have hs : ∀ g : G, ∀ x : X, (g : G ⧸ K) • x = g • x := fun _ _ => rfl
  refine ⟨inferInstance, ⟨fun g => ?_⟩, hs⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  exact hiso g

-- With compatible actions of `G` and its quotient on a metric space, a bound on the number of
-- tripod fixers and a bound on the number of slider commutator values, both counted modulo the
-- normal subgroup, give the same bounds for the quotient action.
private theorem control_of_quotient [MulAction G X] [MulAction (G ⧸ K) X]
    (hs : ∀ g : G, ∀ x : X, (g : G ⧸ K) • x = g • x) {N M : ℕ}
    (hN : ∀ a b c z : X, gromovProduct z a b = 0 → gromovProduct z b c = 0 →
      gromovProduct z a c = 0 → 0 < dist z a → 0 < dist z b → 0 < dist z c →
      ∀ g : Fin (N + 1) → G, (∀ j, g j • a = a ∧ g j • b = b ∧ g j • c = c) →
      ∃ i j, i ≠ j ∧ (g i)⁻¹ * g j ∈ K)
    (hM : ∀ a b : X, 0 < dist a b → ∀ g h : Fin (M + 1) → G,
      (∀ j, dist a (g j • a) < dist a b / 100 ∧ dist b (g j • b) < dist a b / 100) →
      (∀ j, dist a (h j • a) < dist a b / 100 ∧ dist b (h j • b) < dist a b / 100) →
      ∃ i j, i ≠ j ∧ (g i * h i * (g i)⁻¹ * (h i)⁻¹)⁻¹ * (g j * h j * (g j)⁻¹ * (h j)⁻¹) ∈ K) :
    Control (G ⧸ K) X N M := by
  constructor
  · intro a b c z hab hbc hac ha hb hc
    refine encard_le_of_collisions fun f hf => ?_
    choose g hg using fun i => QuotientGroup.mk_surjective (f i)
    obtain ⟨i, j, hne, heq⟩ := hN a b c z hab hbc hac ha hb hc g (fun i => by
      rw [← hs, ← hs, ← hs, hg]; exact hf i)
    exact ⟨i, j, hne, by rw [← hg i, ← hg j]; exact QuotientGroup.eq.mpr heq⟩
  · intro a b hab
    refine encard_le_of_collisions fun f hf => ?_
    have lift : ∀ i, ∃ g h : G,
        (dist a (g • a) < dist a b / 100 ∧ dist b (g • b) < dist a b / 100) ∧
        (dist a (h • a) < dist a b / 100 ∧ dist b (h • b) < dist a b / 100) ∧
        ((g * h * g⁻¹ * h⁻¹ : G) : G ⧸ K) = f i := by
      intro i
      obtain ⟨g, hg, h, hh, he⟩ := hf i
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective h
      refine ⟨g, h, ?_, ?_, he⟩
      · rw [← hs, ← hs]; exact hg
      · rw [← hs, ← hs]; exact hh
    choose g h hg hh he using lift
    obtain ⟨i, j, hne, heq⟩ := hM a b hab g h hg hh
    exact ⟨i, j, hne, by rw [← he i, ← he j]; exact QuotientGroup.eq.mpr heq⟩

variable {Γ : Type u} [Group Γ] {ι κ : Type*} (P : Group.Generators Γ ι) (s : κ → G)

-- A normalized limit action on a metric space `T`: a real tree with a fixed-point-free
-- element, a point displaced by at most one by all marked generators, representatives realizing the
-- scaled distances from each point to each translate, and uniform tripod and commutator bounds.
structure LimitAction (ω : Ultrafilter ℕ) (φ : ℕ → G →* Γ) (T : Type*) [MetricSpace T]
    [MulAction (G ⧸ stableKernel ω φ) T] : Prop where
  -- The metric space is a real tree.
  tree : IsRealTree T
  -- Some element has no fixed point.
  moves : ∃ g : G ⧸ stableKernel ω φ, ∀ t : T, g • t ≠ t
  -- A basepoint with all generator displacements at most one exists.
  base : ∃ t : T, ∀ i, dist t ((s i : G ⧸ stableKernel ω φ) • t) ≤ 1
  -- The orbit distances are limits of rescaled word distances.
  reps : ∃ r : T → ℕ → Γ, ∀ x y : T, ∀ g : G,
    Tendsto (fun k => (P.wordLength ((r x k)⁻¹ * φ k g * r y k) : ℝ) / minDisp P s (φ k)) ω
      (𝓝 (dist x ((g : G ⧸ stableKernel ω φ) • y)))
  -- Uniform bounds on tripod fixers and on slider commutator values.
  control : ∃ N M, Control (G ⧸ stableKernel ω φ) T N M

-- A sequence of homomorphisms to a group with a hyperbolic word metric has an isometric limit
-- action of the stable quotient if the least simultaneous displacement of a finite generating
-- family diverges along the ultrafilter. Both generating families must be finite.
theorem exists_limitAction [Finite ι] [Finite κ] {δ : ℝ}
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hs : Subgroup.closure (range s) = ⊤) (ω : Ultrafilter ℕ) (φ : ℕ → G →* Γ)
    (hdiv : ∀ R : ℕ, ∀ᶠ k in ω, ∀ c : Γ, ∃ i, R < P.wordLength (c * φ k (s i) * c⁻¹)) :
    ∃ (T : Type u) (_ : MetricSpace T) (_ : MulAction (G ⧸ stableKernel ω φ) T)
      (_ : IsIsometricSMul (G ⧸ stableKernel ω φ) T), LimitAction P s ω φ T := by
  obtain ⟨T, hT, hG, hgeo, hhyp, hi, hK, -, ⟨g, hg⟩, ⟨t, ht⟩, ⟨r, hr⟩, ⟨N, hN⟩, ⟨M, hM⟩, -⟩ :=
    exists_limitTree P s hP hs ω φ hdiv
  obtain ⟨act, hact, hq⟩ := exists_quotient_action hi hK
  refine ⟨T, hT, act, hact, ⟨hgeo, hhyp⟩, ⟨g, ?_⟩, ⟨t, ?_⟩, ⟨r, ?_⟩,
    ⟨N, M, control_of_quotient hq hN hM⟩⟩
  · intro y; rw [hq]; exact hg y
  · intro i; rw [hq]; exact ht i
  · intro x y a; rw [hq]; exact hr x y a

end MathlibExt.GroupTheory.BestvinaPaulin.Internal
