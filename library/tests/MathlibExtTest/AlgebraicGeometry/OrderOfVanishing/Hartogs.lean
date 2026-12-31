/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CurvePrincipalParts.CurvePointOrders
public import MathlibExt.AlgebraicGeometry.LogPairs
public import MathlibExt.AlgebraicGeometry.OrderOfVanishing.Hartogs
import MathlibExt.AlgebraicGeometry.SmoothComponents
import MathlibExt.RingTheory.RegularLocalRing.UFD

/-!
# Tests for rational functions without poles on a normal scheme

Affine schemes of Noetherian normal domains satisfy the hypotheses. There the rational functions
without poles are the elements of the ring. Sections extend over a closed point of codimension at
least two, and a function with a pole at a point of codimension one does not lie in the local ring.

The known results for smooth proper curves and for normal varieties are special cases: the discrete
valuation rings `CurvePrincipalParts.pointDVR`, the finiteness `CurvePrincipalParts.finite_orders`,
and the units `LogPairDiscrepancyWanted.local_unit_of_ord_eq_zero`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry AlgebraicGeometry.Scheme

universe u

section Affine

variable {R : CommRingCat.{u}} [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

omit [IsNoetherianRing R] in
-- The local rings of a normal domain are integrally closed.
private theorem isIntegrallyClosed_stalk (x : Spec R) :
    IsIntegrallyClosed ((Spec R).presheaf.stalk x) :=
  let _ : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  have : x.asIdeal.IsPrime := x.isPrime
  have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  isIntegrallyClosed_of_isLocalization _ x.asIdeal.primeCompl
    x.asIdeal.primeCompl_le_nonZeroDivisors

-- The rational functions without poles on the spectrum of a normal domain are its global sections.
example (φ : (Spec R).functionField) :
    (∃ s : Γ(Spec R, ⊤), (Spec R).germToFunctionField ⊤ s = φ) ↔
      ∀ z : Spec R, coheight z = 1 → 0 ≤ ord φ z := by
  simpa using exists_germToFunctionField_eq_iff_forall_ord_nonneg (φ := φ)
    (U := (⊤ : (Spec R).Opens)) fun x _ ↦ isIntegrallyClosed_stalk x

end Affine

section Scheme

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

-- On a normal scheme, sections extend over a closed point of codimension at least two.
example (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {x : X} (hx : IsClosed {x})
    (h : 2 ≤ coheight x) : Function.Bijective (X.presheaf.map
      (homOfLE (le_top : (⟨{x}ᶜ, hx.isOpen_compl⟩ : X.Opens) ≤ ⊤)).op) := by
  let V : X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩
  have hη : genericPoint X ∈ V := by
    rintro rfl
    rw [coheight_eq_zero.2 fun z _ ↦ genericPoint_specializes z] at h
    exact absurd h (by decide)
  have : Nonempty V := ⟨⟨_, hη⟩⟩
  refine bijective_map_of_forall_coheight_eq_one_mem (V := V) le_top (fun y _ ↦ hX y) ?_
  rintro z - hz rfl
  rw [hz] at h
  exact absurd h (by decide)

-- A function with a pole at a point of codimension one does not lie in the local ring there.
example {z : X} [IsIntegrallyClosed (X.presheaf.stalk z)] (hz : coheight z = 1)
    {φ : X.functionField} (h : ord φ z < 0) :
    ¬ ∃ a, algebraMap (X.presheaf.stalk z) X.functionField a = φ :=
  fun hφ ↦ h.not_ge (exists_algebraMap_eq_iff_forall_ord_nonneg.1 hφ z hz specializes_rfl)

-- On a normal scheme, a nonzero function without zeros or poles is an invertible global section.
example (hX : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) {φ : X.functionField} (h₀ : φ ≠ 0)
    (h : ord φ = 0) : ∃ s : Γ(X, ⊤), IsUnit s ∧ X.germToFunctionField ⊤ s = φ :=
  exists_isUnit_germToFunctionField_eq_of_forall_ord_eq_zero (fun x _ ↦ hX x) h₀ fun z _ _ ↦
    congrFun h z

-- The orders of a rational function form a divisor with finite support.
example [NoetherianSpace X] (φ : X.functionField) : (Function.support (ord φ)).Finite :=
  finite_setOf_ord_ne_zero φ

end Scheme

section Curve

open MathlibExt.AlgebraicGeometry.CurvePrincipalParts (Point point_coheight curveNoetherian)

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} [IsProper C.hom]
  [SmoothOfRelativeDimension 1 C.hom] [IsIntegral C.left]

-- `CurvePrincipalParts.pointDVR`: the local rings of a smooth proper curve are regular, hence
-- integrally closed, and the points other than the generic point have codimension one.
example (x : Point C) : IsDiscreteValuationRing (C.left.presheaf.stalk x.val) := by
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth (n := 1) (f := C.hom)
  have := curveNoetherian C
  have := isRegularLocalRing_stalk_of_smooth C.hom x.val
  have := IsRegularLocalRing.uniqueFactorizationMonoid_of_ringKrullDim_le_two
    (C.left.presheaf.stalk x.val) (by rw [ringKrullDim_stalk_eq_coheight, point_coheight]; decide)
  exact isDiscreteValuationRing_stalk_of_coheight_eq_one (point_coheight x)

open scoped MathlibExt.AlgebraicGeometry.CurvePrincipalParts in
-- `CurvePrincipalParts.finite_orders`.
example (z : C.left.functionField) : Set.Finite {x : Point C | ord z x.val ≠ 0} :=
  (finite_setOf_ord_ne_zero z).preimage Subtype.val_injective.injOn

end Curve

open MathlibExt.AlgebraicGeometry.LogPairs in
-- `LogPairDiscrepancyWanted.local_unit_of_ord_eq_zero`.
example (k : Type u) [Field k] (n : ℕ) (V : NormalVariety k n) (U : V.X.left.Opens) (x : V.X.left)
    (hx : x ∈ U) (f : FunctionField V) (hf : f ≠ 0)
    (h : ∀ q : PrimePoint V, q.val ∈ U → V.X.left.ord f q.val = 0) :
    ∃ a : LocalRing V x, IsUnit a ∧ algebraMap (LocalRing V x) (FunctionField V) a = f :=
  have := V.normal x
  exists_isUnit_algebraMap_eq_of_forall_ord_eq_zero hf fun z hz hzx ↦
    h ⟨z, hz⟩ (hzx.mem_open U.isOpen hx)
