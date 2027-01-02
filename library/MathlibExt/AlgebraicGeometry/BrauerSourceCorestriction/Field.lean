/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerCorestriction
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.Transfer.Independence

/-!
# Transfer in the separable-closure unit coordinates

For a finite field extension `L/K`, a `K`-embedding `σ : L → Kˢᵉᵖ`, and its supplied
`FiniteFieldPair`, transport cocycles to the fixing subgroup. At `(1, g, g*h)` the three vertices
are `1`, the first transversal word, and the product of the successive words. Thus the chosen
representative realizes that transversal's `transferValue`; its cohomology class is independent
of the transversal.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.BrauerCorestriction

open CategoryTheory TopRep BrauerCoefficients ContinuousCohomology VertexTransfer HomologicalComplex

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {σ : L →ₐ[K] SeparableClosure K} (P : FiniteFieldPair K L σ)

/-- Unit transport viewed as an intertwiner on the actual fixing subgroup. -/
def subgroupTransport : res (P.galois.symm : fixingSubgroup K L σ →* Field.absoluteGaloisGroup L)
    (unitsRep L) ⟶ res (fixingSubgroup K L σ).subtype (unitsRep K) :=
  TopRep.ofHom {
    toLinearMap := (transportUnits K L σ P).toIntLinearEquiv.toLinearMap
    cont := continuous_of_discreteTopology
    isIntertwining' h := by
      ext u
      have he := P.equivariant (P.galois.symm h) (u.toMul : (SeparableClosure L)ˣ).val
      rw [P.galois.apply_symm_apply] at he
      exact congrArg Additive.ofMul (Units.ext he) }

/-- The cochain map induced by the group and coefficient isomorphisms of the field dictionary. -/
def subgroupCochains := cochainsMap
  (ContinuousMonoidHom.ofClass P.galois.symm :
    fixingSubgroup K L σ →ₜ* Field.absoluteGaloisGroup L) (subgroupTransport P)

private theorem subgroup_values (c : TwoCocycles L) (a b d : fixingSubgroup K L σ) :
    values (res (fixingSubgroup K L σ).subtype (unitsRep K))
      (cyclesMap (subgroupCochains P) 2 c) a b d = transportUnits K L σ P
      (values (unitsRep L) c (P.galois.symm a) (P.galois.symm b) (P.galois.symm d)) :=
  values_map (res (fixingSubgroup K L σ).subtype (unitsRep K)) (unitsRep L)
    (ContinuousMonoidHom.ofClass P.galois.symm :
      fixingSubgroup K L σ →ₜ* Field.absoluteGaloisGroup L) (subgroupTransport P)
    c a b d

variable (t : Section (fixingSubgroup K L σ))

private theorem vertex_word (q : Field.absoluteGaloisGroup K ⧸ fixingSubgroup K L σ)
    (x : Field.absoluteGaloisGroup K) :
    vertex P.open_subgroup t ((t.val q)⁻¹ * x) =
      ⟨transversalWord _ t.val q x, transversalWord_mem _ _ t.property q x⟩ := by
  apply Subtype.ext
  change _ * t.val (QuotientGroup.mk _) = _ * t.val (x⁻¹ • q)
  congr 1
  rw [mul_inv_rev, inv_inv, ← smul_eq_mul, ← MulAction.Quotient.smul_mk, t.property]

/-- The continuous cocycle obtained from the field dictionary and a transversal has the prescribed
inhomogeneous transfer values, for every section of the left coset projection. -/
theorem transfer_values [Fintype (Field.absoluteGaloisGroup K ⧸ fixingSubgroup K L σ)]
    (c : TwoCocycles L) (g h : Field.absoluteGaloisGroup K) :
    inhomogeneousValue K (cyclesMap (cochains (unitsRep K) t P.open_subgroup t) 2
      (cyclesMap (subgroupCochains P) 2 c)) g h = transferValue K L σ P t.val t.property c g h := by
  change values _ _ 1 g (g * h) = _
  rw [trace_values]
  unfold transferValue
  classical
  refine Finset.sum_congr (by ext; simp) fun q _ => ?_
  simp only [vertex_word P t, subgroup_values P]
  let w (u : Field.absoluteGaloisGroup K ⧸ fixingSubgroup K L σ) (x : Field.absoluteGaloisGroup K) :
      fixingSubgroup K L σ := ⟨_, transversalWord_mem _ t.val t.property u x⟩
  have h₁ : w q 1 = 1 := Subtype.ext (by simp [w, transversalWord])
  have h₂ : w q (g * h) = w q g * w (g⁻¹ • q) h := Subtype.ext (transversalWord_mul _ _ q g h).symm
  change unitAction K _ (transportUnits _ _ _ P
    (values _ c (P.galois.symm (w q 1)) (P.galois.symm (w q g)) (P.galois.symm (w q (g * h))))) = _
  rw [h₁, map_one, h₂, map_mul]
  rfl

end AlgebraicGeometry.BrauerCorestriction
