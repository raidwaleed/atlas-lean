/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.Transfer.Trace

/-!
# Comparing two vertex sections by a continuous prism

Let the subgroup be open and the coefficient action jointly continuous. The ratio of the two
vertex coordinates depends only on the right coset, which is locally constant. Thus the prism
between two vertex sections is continuous even for the curried model of homogeneous cochains.
-/

@[expose] public noncomputable section

universe u

namespace ContinuousCohomology.VertexTransfer

open CategoryTheory TopRep ContRepresentation

variable {k : Type*} {G : Type u} [Ring k] [TopologicalSpace k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {U : Subgroup G} (Y : TopRep k G)

/-- The underlying continuous function of a homogeneous two-cocycle. -/
abbrev values (c : cocycles Y 2) : C(G, C(G, C(G, Y))) :=
  ((homogeneousCochains Y).iCycles 2 c).val

/-- A compatible pair acts on the coefficient and precomposes all three vertices. -/
theorem values_map {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (X : TopRep k H) (φ : G →ₜ* H) (f : res φ X ⟶ Y) (c : cocycles X 2) (a b d : G) :
    values Y (cocyclesMap φ f 2 c) a b d = f.hom (values X c (φ a) (φ b) (φ d)) := by
  have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (cochainsMap φ f) 2) c
  exact congrArg (fun F : (homogeneousCochains Y).X 2 => F.val a b d) h

/-- Simultaneous left translation of three vertices acts on the value by the same element. -/
theorem values_mul (c : cocycles Y 2) (g x y z : G) :
    values Y c (g * x) (g * y) (g * z) = Y.ρ g (values Y c x y z) := by
  have h := ((homogeneousCochains Y).iCycles 2 c).property g
  have he := congrArg (fun F : C(G, C(G, C(G, Y))) => F (g*x) (g*y) (g*z)) h
  simpa only [coind₁_apply_apply, inv_mul_cancel_left] using he.symm

/-- The alternating sum of the values on the four faces of a tetrahedron is zero. -/
theorem values_closed (c : cocycles Y 2) (w x y z : G) :
    values Y c x y z - values Y c w y z + values Y c w x z - values Y c w x y = 0 := by
  have h := ConcreteCategory.congr_hom ((homogeneousCochains Y).iCycles_d 2 3) c
  have he := congrArg (fun F : (homogeneousCochains Y).X 3 => F.val w x y z) h
  change (((homogeneousCochains Y).d 2 3).hom ((homogeneousCochains Y).iCycles 2 c)).val w x y z =
    0 at he
  rw [homogeneousCochains.d_apply] at he
  change values Y c x y z - (values Y c w y z - (values Y c w x z - values Y c w x y)) = 0 at he
  rw [← he]; abel

variable (ho : IsOpen (U : Set G)) (t t' : Section U)

private def ratio (q : G ⧸ U) : U :=
  ⟨(t.val q)⁻¹ * t'.val q, QuotientGroup.eq.mp ((t.property q).trans (t'.property q).symm)⟩

private theorem vertex_ratio (x : G) :
    vertex ho t x * ratio t t' (QuotientGroup.mk x⁻¹) = vertex ho t' x := by
  apply Subtype.ext
  change (x * t.val _) * ((t.val _)⁻¹ * t'.val _) = x * t'.val _
  simp only [mul_assoc, mul_inv_cancel_left]

local notation "X" => res U.subtype Y

variable (joint : Continuous fun p : G × Y => Y.ρ p.1 p.2)
  (c : cocycles (res U.subtype Y) 2)

include joint in
private theorem diagonal_continuous :
    Continuous fun x => values X c 1 (vertex ho t x) (vertex ho t' x) := by
  let discreteCosets : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology ho
  let r := vertex ho t
  let f (p : G × (G ⧸ U)) : Y := Y.ρ (r p.1 : G)
    (values X c (r p.1)⁻¹ 1 (ratio t t' p.2))
  have hf : Continuous f := by
    apply continuous_prod_of_discrete_right.mpr
    intro q
    exact joint.comp ((continuous_subtype_val.comp r.continuous).prodMk
      ((continuous_eval_const (ratio t t' q)).comp ((continuous_eval_const (1 : U)).comp
        ((values X c).continuous.comp r.continuous.inv))))
  apply (hf.comp (continuous_id.prodMk (QuotientGroup.continuous_mk.comp continuous_inv))).congr
  intro x
  have h := values_mul X c (r x) (r x)⁻¹ 1 (ratio t t' (QuotientGroup.mk x⁻¹))
  change (res U.subtype Y).ρ (r x) (values X c (r x)⁻¹ 1 (ratio t t' (QuotientGroup.mk x⁻¹))) = _
  simpa only [r, mul_inv_cancel, mul_one, vertex_ratio] using h.symm

/-- A primitive of the difference of the two vertex pullbacks, before taking the coset sum. -/
def prism : C(G, C(G, Y)) :=
  let D : C(G, Y) := ⟨fun x => values X c 1 (vertex ho t x) (vertex ho t' x), by
    exact diagonal_continuous Y ho t t' joint c⟩
  pull X Y (vertex ho t') (.id k _) 2 (values X c 1) -
    pull X Y (vertex ho t) (.id k _) 2 (values X c 1) +
    (⟨_, (ContinuousMap.continuous_const').comp D.continuous⟩ : C(G, C(G, Y))) -
    ContinuousMap.const G D

private theorem face (x y z : U) :
    values X c x y z = values X c 1 y z - values X c 1 x z + values X c 1 x y := by
  have h := values_closed X c 1 x y z
  rw [← sub_eq_zero]
  calc
    _ = values X c x y z - values X c 1 y z + values X c 1 x z - values X c 1 x y := by abel
    _ = 0 := h

/-- On an edge the prism evaluates the cocycle on the two triangles between the sections. -/
theorem prism_apply (x y : G) :
    prism Y ho t t' joint c x y =
      values X c (vertex ho t x) (vertex ho t' x) (vertex ho t' y) -
        values X c (vertex ho t x) (vertex ho t y) (vertex ho t' y) := by
  rw [face Y c (vertex ho t x) (vertex ho t' x), face Y c (vertex ho t x) (vertex ho t y)]
  change values X c 1 (vertex ho t' x) (vertex ho t' y) -
    values X c 1 (vertex ho t x) (vertex ho t y) + values X c 1 (vertex ho t x) (vertex ho t' x) -
    values X c 1 (vertex ho t y) (vertex ho t' y) = _
  abel

/-- The prism is fixed by the subgroup acting on its two vertices and its coefficients. -/
theorem prism_invariant (h : U) :
    (resolutionX Y 2).ρ (h : G) (prism Y ho t t' joint c) = prism Y ho t t' joint c := by
  ext x y
  change Y.ρ (h : G) (prism Y ho t t' joint c ((h.val)⁻¹ * x) ((h.val)⁻¹ * y)) = _
  rw [prism_apply, prism_apply, map_sub]
  change (res U.subtype Y).ρ h _ - (res U.subtype Y).ρ h _ = _
  rw [← values_mul X c h, ← values_mul X c h]
  simp only [← vertex_mul ho _ h, mul_inv_cancel_left]

/-- The boundary of the prism is the second vertex pullback minus the first. -/
theorem prism_d : (d Y 2).hom (prism Y ho t t' joint c) =
    pull X Y (vertex ho t') (.id k _) 3 (values X c) -
      pull X Y (vertex ho t) (.id k _) 3 (values X c) := by
  ext x y z
  let r := vertex ho t
  let R := vertex ho t'
  let B (x y : G) := values X c 1 (R x) (R y) - values X c 1 (r x) (r y)
  let D (x : G) := values X c 1 (r x) (R x)
  change B y z + D y - D z - (B x z + D x - D z - (B x y + D x - D y)) =
    values X c (R x) (R y) (R z) - values X c (r x) (r y) (r z)
  rw [face Y c (R x), face Y c (r x)]
  dsimp only [B]
  abel

end ContinuousCohomology.VertexTransfer
