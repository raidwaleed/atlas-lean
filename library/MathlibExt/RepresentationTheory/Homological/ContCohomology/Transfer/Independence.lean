/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.Transfer.Prism
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# Independence of representatives in degree two

For an open subgroup of finite index and a jointly continuous coefficient action, the coset sum
of the prism is an invariant cochain whose boundary is the difference of the transferred
cocycles. Their classes therefore agree. Changing only the outer representatives already gives
the same cochain map.
-/

@[expose] public noncomputable section

universe u

namespace ContinuousCohomology.VertexTransfer

open CategoryTheory CategoryTheory.Limits TopRep ContRepresentation HomologicalComplex

variable {k : Type*} {G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {U : Subgroup G} [Fintype (G ⧸ U)] (Y : TopRep k G)
  (s s' : Section U) (ho : IsOpen (U : Set G)) (t t' : Section U)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem norm_eq (v : Y) (hv : ∀ h : U, Y.ρ (h : G) v = v) : norm Y s v = norm Y s' v := by
  rw [norm_apply, norm_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  let h : U := ⟨_, QuotientGroup.eq.mp ((s.property q).trans (s'.property q).symm)⟩
  calc
    _ = Y.ρ (s.val q) (Y.ρ h.val v) := congrArg _ (hv h).symm
    _ = _ := by rw [ContRepresentation.apply_apply]; congr 2; exact mul_inv_cancel_left _ _

/-- Changing the representatives of the outer sum does not change the cochain map. -/
theorem cochains_outer : cochains Y s ho t = cochains Y s' ho t := by
  ext n v : 3
  exact Subtype.ext (norm_eq _ s s' _ (pull_invariant Y ho t n v))

variable (joint : Continuous fun p : G × Y => Y.ρ p.1 p.2)
  (c : cocycles (res U.subtype Y) 2)

include joint in
/-- The classes computed using two vertex sections are equal. -/
theorem class_eq :
    π Y 2 (cyclesMap (cochains Y s ho t') 2 c) = π Y 2 (cyclesMap (cochains Y s ho t) 2 c) := by
  let K := homogeneousCochains Y
  let b : K.X 1 := ⟨norm (resolutionX Y 2) s (prism Y ho t t' joint c),
    norm_invariant _ s _ (prism_invariant Y ho t t' joint c)⟩
  suffices hb : K.toCycles 1 2 b =
      cyclesMap (cochains Y s ho t') 2 c - cyclesMap (cochains Y s ho t) 2 c by
    apply sub_eq_zero.mp
    rw [← map_sub, ← hb]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ 1 2) b
  apply (ModuleCat.mono_iff_injective
    ((forget₂ (TopModuleCat k) (ModuleCat k)).map (K.iCycles 2))).mp inferInstance
  rw [map_sub]
  have h₁ := ConcreteCategory.congr_hom (K.toCycles_i 1 2) b
  have h₂ (a : Section U) := ConcreteCategory.congr_hom (cyclesMap_i (cochains Y s ho a) 2) c
  change (K.iCycles 2) (K.toCycles 1 2 b) = (K.iCycles 2) _ - (K.iCycles 2) _
  rw [show K.iCycles 2 (K.toCycles 1 2 b) = K.d 1 2 b from h₁,
    show K.iCycles 2 (cyclesMap (cochains Y s ho t') 2 c) = _ from h₂ t',
    show K.iCycles 2 (cyclesMap (cochains Y s ho t) 2 c) = _ from h₂ t]
  apply Subtype.ext
  rw [homogeneousCochains.d_apply]
  change (d Y 2).hom (norm (resolutionX Y 2) s _) =
    norm (resolutionX Y 3) s _ - norm (resolutionX Y 3) s _
  rw [← map_sub]
  calc
    _ = norm (resolutionX Y 3) s ((d Y 2).hom (prism Y ho t t' joint c)) := by
      rw [norm_apply, norm_apply, map_sum]
      exact Finset.sum_congr rfl fun q _ => (d Y 2).hom.isIntertwining (s.val q) _
    _ = _ := congrArg (norm (resolutionX Y 3) s) (prism_d Y ho t t' joint c)

/-- Evaluate the transferred homogeneous cocycle on three vertices. -/
theorem trace_values (x y z : G) :
    values Y (cyclesMap (cochains Y s ho t) 2 c) x y z = ∑ q, Y.ρ (s.val q)
      (values (res U.subtype Y) c (vertex ho t ((s.val q)⁻¹ * x))
        (vertex ho t ((s.val q)⁻¹ * y)) (vertex ho t ((s.val q)⁻¹ * z))) := by
  have h := ConcreteCategory.congr_hom (cyclesMap_i (cochains Y s ho t) 2) c
  let F := values (res U.subtype Y) c
  let ev (A : (homogeneousCochains Y).X 2) := A.val x y z
  calc
    _ = (norm (resolutionX Y 3) s (pull (res U.subtype Y) Y (vertex ho t) (.id k _) 3 F)) x y z :=
      congrArg ev h
    _ = _ := by
      rw [norm_apply]
      change (∑ q, ((resolutionX Y 3).ρ (s.val q) _) : C(G, C(G, C(G, Y)))) x y z = _
      simp only [ContinuousMap.sum_apply]
      rfl

end ContinuousCohomology.VertexTransfer
