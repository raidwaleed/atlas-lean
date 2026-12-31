/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.AxialShortening
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.ExtensionShrink
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TreeShrink

/-!
# Axial and recurrent actions and restriction of control to subgroups

## References

V. Guirardel, *Actions of finitely generated groups on R-trees*, arXiv:math/0607295v3, Theorem 5.1.
R. Weidmann and C. Reinfeldt, *Makanin–Razborov diagrams for hyperbolic groups*, Annales
mathématiques Blaise Pascal 26 (2019), 119–208, §5.2.
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

universe u v

open Filter Set Metric Topology MulAction

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal Metric.TreeAction.Internal

variable {G : Type v} [Group G] {T : Type u} [MetricSpace T] [MulAction G T]

-- An invariant line with a dense orbit, finitely generated offset group and a fixed point on
-- the line for each designated subgroup.
def Axial (G : Type v) [Group G] (T : Type u) [MetricSpace T] [MulAction G T]
    (H : Set (Subgroup G)) : Prop :=
  ∃ (L : Submodule ℤ ℝ) (_ : Module.Finite ℤ L) (D : LineCoordinates G L) (l : ℝ → T),
    D.Models l ∧ Isometry l ∧
      (∀ a b : ℝ, a < b → ∃ g, a < (D.offset g : ℝ) ∧ (D.offset g : ℝ) < b) ∧
      ∀ A ∈ H, ∃ t, ∀ g ∈ A, g • l t = l t

-- A finite-kernel quotient with surjective markings of bounded presentation type and sublinear
-- (in fact vanishing) generator displacements at points fixed by the kernel. The finitely many
-- peripheral tuples have lifts modulo the kernel from finitely many lists, up to conjugation on
-- each tuple. Every designated subgroup is conjugate into some peripheral group.
def Recurrent (G : Type v) [Group G] (T : Type u) [MetricSpace T] [MulAction G T]
    (H : Set (Subgroup G)) : Prop :=
  ∃ (F Q : Type v) (_ : Group F) (_ : Group Q) (_ : Group.FG F) (q : G →* Q) (_ : Finite q.ker)
    (p : ℕ → F →* G) (D : Set F) (x : ℕ → T) (S : Set F) (I J : Type) (_ : Finite I)
    (_ : Finite J) (a : I → J → G) (w : ℕ → I → J → F),
    (∀ n, Function.Surjective (q.comp (p n))) ∧ D.Finite ∧
    (∀ n, ∃ R ⊆ D, (q.comp (p n)).ker = Subgroup.normalClosure R) ∧
    (∀ n, ∀ g ∈ q.ker, g • x n = x n) ∧ Subgroup.closure S = ⊤ ∧
    (∀ g ∈ S, Tendsto (fun n => dist (x n) (p n g • x n)) atTop (𝓝 0)) ∧ (range w).Finite ∧
    (∀ n i, ∃ c : Q, ∀ j, q (p n (w n i j)) = c * q (a i j) * c⁻¹) ∧
    ∀ A ∈ H, ∃ i, ∃ c : G, ∀ g ∈ A, c * g * c⁻¹ ∈ Subgroup.closure (range (a i))

-- The bounds on stabilizers persist under passage to a subgroup.
theorem control_subgroup {N M : ℕ} (h : Control G T N M) (L : Subgroup G) : Control L T N M := by
  constructor
  · intro a b c z h₁ h₂ h₃ ha hb hc
    refine le_trans ?_ (h.tripod a b c z h₁ h₂ h₃ ha hb hc)
    exact encard_le_encard_of_injOn (f := L.subtype) (fun _ hg => hg) L.subtype_injective.injOn
  · intro a b hab
    refine le_trans ?_ (h.slide a b hab)
    refine encard_le_encard_of_injOn (f := L.subtype) ?_ L.subtype_injective.injOn
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩

end MathlibExt.GroupTheory.Shortening.Internal
