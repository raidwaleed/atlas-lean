/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.ContCohomology.Transfer.Vertices

/-!
# The coset sum on homogeneous cochains

For an open subgroup of finite index, pull back along the subgroup-equivariant vertex map and
sum the translates over the left cosets. The resulting map of continuous homogeneous cochains
commutes with the differential in every degree.
-/

@[expose] public noncomputable section

namespace ContinuousCohomology.VertexTransfer

open CategoryTheory TopRep ContRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (U : Subgroup G)

/-- A section of the projection onto left cosets, with no normalization at the unit coset. -/
abbrev Section := {s : G ⧸ U → G // ∀ q, (QuotientGroup.mk (s q) : G ⧸ U) = q}

variable {U}

/-- The subgroup coordinate of `x` is `x` times the representative of `x⁻¹ U`. -/
def vertex (ho : IsOpen (U : Set G)) (t : Section U) : C(G, U) := by
  letI discreteCosets : DiscreteTopology (G ⧸ U) := QuotientGroup.discreteTopology ho
  refine ⟨fun x => ⟨x * t.val (QuotientGroup.mk x⁻¹), ?_⟩, ?_⟩
  · have h := (QuotientGroup.eq.mp (t.property (QuotientGroup.mk x⁻¹)).symm)
    simpa only [inv_inv] using h
  · exact (continuous_id.mul (continuous_of_discreteTopology.comp
      (QuotientGroup.continuous_mk.comp continuous_inv))).subtype_mk _

/-- The vertex map is equivariant for left multiplication by the subgroup. -/
theorem vertex_mul (ho : IsOpen (U : Set G)) (t : Section U) (h : U) (x : G) :
    vertex ho t (h * x) = h * vertex ho t x := by
  have he : (QuotientGroup.mk ((h.val * x)⁻¹) : G ⧸ U) = QuotientGroup.mk x⁻¹ := by
    rw [QuotientGroup.eq, inv_inv, mul_assoc, mul_inv_cancel, mul_one]
    exact h.property
  exact Subtype.ext (by change (h.val * x) * t.val _ = h.val * (x * t.val _); rw [he, mul_assoc])

variable {k : Type*} [Ring k] [TopologicalSpace k] (Y : TopRep k G)
  [Fintype (G ⧸ U)] (s : Section U)

/-- Sum the translates of a coefficient or cochain over representatives of left cosets. -/
def norm : Y →L[k] Y := ∑ q, Y.ρ (s.val q)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The coset sum evaluates pointwise as a sum of translates. -/
theorem norm_apply (v : Y) : norm Y s v = ∑ q, Y.ρ (s.val q) v := by
  classical
  simp [norm]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Summing the translates of a subgroup-fixed vector gives a group-fixed vector. -/
theorem norm_invariant (v : Y) (hv : ∀ h : U, Y.ρ (h : G) v = v) (g : G) :
    Y.ρ g (norm Y s v) = norm Y s v := by
  rw [norm_apply, map_sum]
  refine Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_
  have he : (QuotientGroup.mk (s.val (g • q)) : G ⧸ U) = QuotientGroup.mk (g * s.val q) := by
    rw [s.property, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, s.property]
  let h : U := ⟨_, QuotientGroup.eq.mp he⟩
  calc
    _ = Y.ρ (g * s.val q) v := Y.ρ.apply_apply _ _ _
    _ = Y.ρ (s.val (g • q)) (Y.ρ h.val v) := by
      rw [ContRepresentation.apply_apply]; congr 2; exact (mul_inv_cancel_left _ _).symm
    _ = _ := by rw [hv]; rfl

variable (ho : IsOpen (U : Set G)) (t : Section U)

/-- Pull back a cochain on `U` and sum its translates. -/
def traceMap (n : ℕ) := (norm (resolutionX Y n) s).comp
  (pull (res U.subtype Y) Y (vertex ho t) (.id k _) n)

omit [Fintype (G ⧸ U)] in
/-- Pullback along the vertex map sends subgroup cochains to subgroup-fixed functions. -/
theorem pull_invariant (n : ℕ) (v : (homogeneousCochains (res U.subtype Y)).X n) (h : U) :
    (resolutionX Y (n + 1)).ρ (h : G)
      (pull (res U.subtype Y) Y (vertex ho t) (.id k _) (n + 1) v.val) =
        pull (res U.subtype Y) Y (vertex ho t) (.id k _) (n + 1) v.val :=
  (pull_action (res U.subtype Y) Y (vertex ho t) (.id k _) U.subtype
    (vertex_mul ho t) (fun _ _ => rfl) (n + 1) h v.val).symm.trans
    (congrArg _ (v.property h))

/-- The continuous homogeneous transfer cochain map. The two sections can be chosen separately. -/
def cochains : homogeneousCochains (res U.subtype Y) ⟶ homogeneousCochains Y where
  f n := TopModuleCat.ofHom (((traceMap Y s ho t (n + 1)).comp
    (Submodule.subtypeL _)).codRestrict _ fun v => norm_invariant _ s _ (pull_invariant Y ho t n v))
  comm' i j hij := by
    change i + 1 = j at hij
    subst j
    ext v : 2
    apply Subtype.ext
    simp only [TopModuleCat.hom_comp, ContinuousLinearMap.comp_apply,
      homogeneousCochains.d_apply]
    change (d Y (i + 1)).hom (traceMap Y s ho t _ v.val) = traceMap Y s ho t _
      ((((res U.subtype Y).homogeneousCochains.d i (i + 1)).hom v).val)
    rw [homogeneousCochains.d_apply]
    simp only [traceMap, ContinuousLinearMap.comp_apply]
    rw [norm_apply (resolutionX Y (i + 1)) s, norm_apply (resolutionX Y (i + 2)) s,
      pull_d (res U.subtype Y) Y (vertex ho t) (.id k _) (i + 1), map_sum]
    exact Finset.sum_congr rfl fun q _ => (d Y (i + 1)).hom.isIntertwining (s.val q) _

end ContinuousCohomology.VertexTransfer
