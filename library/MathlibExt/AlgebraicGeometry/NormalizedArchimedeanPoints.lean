/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HermitianModelRestrictions
import MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
import Mathlib.Analysis.Normed.Algebra.GelfandMazur
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Unbundled.IsPowMulUnique
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Normalized extensions at archimedean points

An isometric embedding of the completed place field into ℂ fixes the normalization
for every completed residue field over that place.
-/

set_option autoImplicit false
noncomputable section

namespace WantedExt.AlgebraicGeometry.HermitianModels

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.ArithmeticModelHermitianMetrics
open MathlibExt.AlgebraicGeometry.HermitianModelRestrictions
open MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
open MathlibExt.AlgebraicGeometry ValuedLineFibres

/-- Given isometric field embeddings `i : F →+* ℂ` and `b : F →+* E` of a complete normed
field into ℂ and a normed field, there is an isometric embedding `g : E →+* ℂ` with
`g.comp b = i`. Apply `NormedAlgebra.Real.nonempty_algEquiv_or` and `MulAlgebraNorm.unique`,
then use `NumberField.InfinitePlace.mk_eq_iff` to decide whether to conjugate. -/
private theorem extendComplexIsometry {F E : Type} [NormedField F] [CompleteSpace F] [NormedField E]
    (i : F →+* ℂ) (hi : ∀ a, ‖i a‖ = ‖a‖) (b : F →+* E) (hb : ∀ a, ‖b a‖ = ‖a‖) :
    ∃ g : E →+* ℂ, (∀ z, ‖g z‖ = ‖z‖) ∧ ∀ x, g (b x) = i x := by
  -- The closed image of the complete field contains ℝ.
  have hc : IsClosed (i.fieldRange : Set ℂ) :=
    (AddMonoidHomClass.isometry_of_norm i hi).isClosedEmbedding.isClosed_range
  have hreal : Complex.ofRealHom.fieldRange ≤ i.fieldRange := by
    rcases Complex.subfield_eq_of_closed hc with h | h
    · exact h.ge
    · rw [h]
      exact le_top
  let j : ℝ →+* F := i.rangeRestrictFieldEquiv.symm.toRingHom.comp
    ((Subfield.inclusion hreal).comp Complex.ofRealHom.rangeRestrictField)
  have hj (r : ℝ) : ‖j r‖ = ‖r‖ := by
    have h : i (j r) = (r : ℂ) := i.rangeRestrictFieldEquiv_apply_symm_apply
      (Subfield.inclusion hreal (Complex.ofRealHom.rangeRestrictField r))
    rw [← hi, h, Complex.norm_real]
  let : Algebra ℝ E := (b.comp j).toAlgebra
  let : NormedAlgebra ℝ E := NormedAlgebra.mk fun r x => by
    rw [Algebra.smul_def, norm_mul]
    change ‖b (j r)‖ * ‖x‖ ≤ ‖r‖ * ‖x‖
    rw [hb, hj]
  obtain ⟨e⟩ : Nonempty (E →ₐ[ℝ] ℂ) := by
    rcases NormedAlgebra.Real.nonempty_algEquiv_or E with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨(IsScalarTower.toAlgHom ℝ ℝ ℂ).comp e.toAlgHom⟩
    · exact ⟨e.toAlgHom⟩
  have : FiniteDimensional ℝ E := FiniteDimensional.of_injective e.toLinearMap e.injective
  let g := e.toRingHom
  let n : MulAlgebraNorm ℝ E :=
    { toMulRingNorm := MulRingNorm.ofAbsoluteValue (NumberField.place g)
      smul' := fun r z => by
        change ‖e (r • z)‖ = ‖r‖ * ‖e z‖
        rw [map_smul, norm_smul] }
  have hg (z : E) : ‖g z‖ = ‖z‖ :=
    DFunLike.congr_fun (MulAlgebraNorm.unique n (NormedAlgebra.toMulAlgebraNorm ℝ E)) z
  -- A single choice of conjugation works for all scalars in F.
  have same : NumberField.InfinitePlace.mk (g.comp b) = NumberField.InfinitePlace.mk i := by
    apply NumberField.InfinitePlace.ext
    intro a
    rw [NumberField.InfinitePlace.apply, NumberField.InfinitePlace.apply,
      RingHom.comp_apply, hg, hb, hi]
  rcases NumberField.InfinitePlace.mk_eq_iff.mp same with h | h
  · exact ⟨g, hg, fun x => DFunLike.congr_fun h x⟩
  · exact ⟨(starRingEnd ℂ).comp g, fun x => (Complex.norm_conj (g x)).trans (hg x),
      fun x => DFunLike.congr_fun h x⟩

/-- Given the actual standard places, every archimedean valued point has a normalized extension. -/
@[expose] public def archimedeanPoints {K : Type} [Field K] {A : AdelicField K}
    (X : Over (Spec (.of K)))
    (P : ∀ (v : A.places), IsArchimedean v → StandardArchimedeanPlace (A := A) v) :
    {S : ArchimedeanPoints (A := A) (X := X) // ∀ v hv, S.place v hv = P v hv} := by
  have extensionExists (v : A.places) (hv : IsArchimedean v)
      (p : ValuedLineFibres.Point (A.completion v) (placeScheme A X v)) :=
    private_decl% (extendComplexIsometry (P v hv).embedding (P v hv).isometry
      ((completionUnit _ _ p).comp (BerkovichAnalytification.scalarMap _ _ p.schemePoint))
      (fun a => (UniformSpace.Completion.norm_coe
        (E := Residue (A.completion v) (placeScheme A X v) p)
        (BerkovichAnalytification.scalarMap _ _ p.schemePoint a)).trans (p.extends_norm a)))
  exact ⟨{
    place := P
    extension := fun v hv p =>
      ⟨(extensionExists v hv p).choose, (extensionExists v hv p).choose_spec.1⟩
    normalized := fun v hv p => (extensionExists v hv p).choose_spec.2
  }, fun _ _ => rfl⟩

end WantedExt.AlgebraicGeometry.HermitianModels
