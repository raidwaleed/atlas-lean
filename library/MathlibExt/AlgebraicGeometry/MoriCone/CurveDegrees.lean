/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.ArithmeticCurveClassification
public import MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
import MathlibExt.AlgebraicGeometry.CurveDegreeAdditive
import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.CurveSubsheafDegree
public import MathlibExt.AlgebraicGeometry.LineBundlePullback
public import MathlibExt.AlgebraicGeometry.LineBundleTensor
import MathlibExt.AlgebraicGeometry.Modules.GeneralSection
public import MathlibExt.AlgebraicGeometry.Modules.Monoidal
public import MathlibExt.AlgebraicGeometry.Modules.TensorPowSectionSupport
public import MathlibExt.AlgebraicGeometry.MoriCone.LineBundleSections
public import MathlibExt.AlgebraicGeometry.NumericalCurveCones
import MathlibExt.AlgebraicGeometry.SchemeModulesEvaluation
public import MathlibExt.Topology.KrullDimensionOne

/-!
# Curve degrees

The Euler characteristic of a line bundle on a curve, additivity of degrees, bounds by an ample line
bundle, a line bundle for every integral combination of degrees. This file belongs to part A of the
proof of the cone theorem, which is told in `MoriCone/LineBundleSections.lean`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.CurveDegrees

open LineBundleSections

/-! ### Euler characteristics of line bundles on integral proper curves -/

section

open Opposite _root_.AlgebraicGeometry.Scheme.Modules

universe u

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProperCurve f]

/-- A nonzero section of a line bundle on an integral Noetherian scheme of dimension at most one has
finitely many zeros, that is, points near which it is not a frame. -/
theorem _root_.MathlibExt.AlgebraicGeometry.finite_zeros_of_section_ne_zero {X : Scheme.{u}}
    [IsIntegral X] [IsNoetherian X] (hX : topologicalKrullDim X ≤ 1) {M : X.Modules}
    (hM : IsLineBundle M) {s : Γ(M, ⊤)} (hs : s ≠ 0) :
    {x | ¬∃ U : X.Opens, x ∈ U ∧
      IsFrameOn (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op s) U}.Finite :=
  (finite_of_isClosed_of_ne_univ_of_topologicalKrullDim_le_one hX (isClosed_zeroSet s) fun h ↦
    genericPoint_not_mem_zeroSet hM hs (h ▸ Set.mem_univ _)).subset fun x hx ↦
      not_not.mp fun h ↦ hx ((not_mem_zeroSet_iff s x).mp h)

variable [IsIntegral X]

include f in
/- A nonzero section of a line bundle on an integral proper curve has finitely many zeros. -/
theorem finite_zeroSet_of_isProperCurve {M : X.Modules} (hM : IsLineBundle M) {s : Γ(M, ⊤)}
    (hs : s ≠ 0) : (zeroSet s).Finite := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  exact (finite_zeros_of_section_ne_zero (IsProperCurve.topologicalKrullDim_eq_one (f := f)).le hM
    hs).subset fun x hx h ↦ (not_mem_zeroSet_iff s x).mpr h hx

include f in
/- The zeros of a nonzero section of a line bundle on an integral proper curve are closed points.
-/
theorem isClosed_of_mem_zeroSet {M : X.Modules} (hM : IsLineBundle M) {s : Γ(M, ⊤)} (hs : s ≠ 0)
    {x : X} (hx : x ∈ zeroSet s) : IsClosed ({x} : Set X) :=
  (isClosed_singleton_or_eq_genericPoint_of_topologicalKrullDim_le_one
    (IsProperCurve.topologicalKrullDim_eq_one (f := f)).le x).resolve_right fun h ↦
      genericPoint_not_mem_zeroSet hM hs (h ▸ hx)

omit [IsProperCurve f] [IsIntegral X] in
/- The ring homomorphism from the field `k` to the functions on an open subset given by the
structure morphism `f`; for an object over `Spec k` it is `SchemeModuleLinear.baseRingToSections`
(`SchemeModuleLinear.lean`). -/
def secScalar (U : X.Opens) : k →+* Γ(X, U) :=
  (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp (globalScalarMap f)

variable {L M : X.Modules} (hL : IsLineBundle L) (hM : IsLineBundle M) {s : Γ(M, ⊤)} (hs : s ≠ 0)

/- The cohomology of a sheaf of modules is finite-dimensional in degrees zero and one. -/
def HasFiniteCohomology (N : X.Modules) : Prop :=
  Module.Finite k (cohomology f N 0) ∧ Module.Finite k (cohomology f N 1)

/- On an integral proper curve, every line bundle has finite-dimensional cohomology in degrees zero
and one. -/
theorem hasFiniteCohomology_of_isLineBundle {N : X.Modules} (hN : IsLineBundle N) :
    HasFiniteCohomology f N :=
  have hv := (CurveVectorBundles.isVectorBundle_one_iff N).mpr hN
  ⟨WantedExt.AlgebraicGeometry.HermitianModels.finiteDimensional_cohomology f hv (Nat.zero_le 1),
    WantedExt.AlgebraicGeometry.HermitianModels.finiteDimensional_cohomology f hv le_rfl⟩

omit [IsProperCurve f] [IsIntegral X] in
/- The zeroth cohomology of a sheaf of modules is finite-dimensional exactly when its space of
global sections is. -/
theorem finite_cohomology_zero_iff (N : X.Modules) : Module.Finite k (cohomology f N 0) ↔
    Module.Finite k ((sectionsFunctor f).obj N) := by
  let e := ((sectionsFunctor f).rightDerivedZeroIsoSelf.app N).toLinearEquiv
  exact ⟨fun h ↦ Module.Finite.equiv e, fun h ↦ Module.Finite.equiv e.symm⟩

omit [IsProperCurve f] [IsIntegral X] in
/- The zeroth cohomology of a sheaf of modules has the same dimension as its space of global
sections. -/
theorem finrank_cohomology_zero (N : X.Modules) : Module.finrank k (cohomology f N 0) =
    Module.finrank k ((sectionsFunctor f).obj N) :=
  ((sectionsFunctor f).rightDerivedZeroIsoSelf.app N).toLinearEquiv.finrank_eq

open CurveVectorBundles in
include hL hM hs in
/-- Let `s` be a nonzero section of a line bundle `M` on an integral proper curve, and let `L` be a
line bundle. The cokernel of `L ⟶ L ⊗ M`, `a ↦ a ⊗ s`, has a finite-dimensional space of global
sections. -/
private theorem finite_sections_cokernel :
    Module.Finite k ((sectionsFunctor f).obj (cokernel (mulSection L s))) := by
  have := mono_mulSection hL hM hs
  exact (finite_cohomology_zero_iff f _).mp (Internal.bundleDegree_eq_add_finrank_cokernel f
    ((isVectorBundle_one_iff L).mpr hL) ((isVectorBundle_one_iff _).mpr (hL.tensor hM)) _).1

open CurveCohomologyCalculus CurveVectorBundles in
include hL hM hs in
/- Let `s` be a nonzero section of a line bundle `M` on an integral proper curve, and let `L` be a
line bundle. The Euler characteristic of `L ⊗ M` is that of `L` plus the dimension of the space of
global sections of the cokernel of `L ⟶ L ⊗ M`, `a ↦ a ⊗ s`. -/
theorem euler_tensor :
    finrankEuler01 f (L ⊗ M) = finrankEuler01 f L + Module.finrank k ((sectionsFunctor f).obj
      (cokernel (mulSection L s))) := by
  have := mono_mulSection hL hM hs
  have h := (Internal.bundleDegree_eq_add_finrank_cokernel f ((isVectorBundle_one_iff L).mpr hL)
    ((isVectorBundle_one_iff _).mpr (hL.tensor hM)) (mulSection L s)).2
  rw [bundleDegree_eq_finrankEuler01_sub, bundleDegree_eq_finrankEuler01_sub,
    finrank_cohomology_zero] at h
  linarith

open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus in
include hL hM hs in
/- Let `s` be a nonzero section of a line bundle `M` on an integral proper curve, and let `L` be a
line bundle. The dimension of the first cohomology of `L ⊗ M` is at most that of `L`. -/
theorem finrank_cohomology_one_tensor_le :
    Module.finrank k (cohomology f (L ⊗ M) 1) ≤ Module.finrank k (cohomology f L 1) := by
  have hmono := mono_mulSection hL hM hs
  have := finite_sections_cokernel f hL hM hs
  have := (finite_cohomology_zero_iff f _).mp (hasFiniteCohomology_of_isLineBundle f hL).1
  have := (finite_cohomology_zero_iff f _).mp
    (hasFiniteCohomology_of_isLineBundle f (hL.tensor hM)).1
  let u := ((sectionsFunctor f).map (mulSection L s)).hom
  let v := ((sectionsFunctor f).map (cokernel.π (mulSection L s))).hom
  have hker : LinearMap.range u = LinearMap.ker v :=
    (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      ((ShortComplex.exact_cokernel (mulSection L s)).map_of_mono_of_preservesKernel
        (sectionsFunctor f) inferInstance inferInstance)
  have h := v.finrank_range_add_finrank_ker
  rw [← hker] at h
  have h1 := u.finrank_range_le
  have h2 := (LinearMap.range v).finrank_le
  have h3 := euler_tensor f hL hM hs
  rw [finrankEuler01, finrankEuler01, finrank_cohomology_zero, finrank_cohomology_zero] at h3
  omega

end

/-! ### Additivity of Euler characteristics on integral proper curves -/

section

open Opposite _root_.AlgebraicGeometry.Scheme.Modules CurveCohomologyCalculus CurveVectorBundles

universe u

section Additivity

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProperCurve f]
  [IsIntegral X]

/- On an integral proper curve, a line bundle with a nonzero section has an Euler characteristic at
least that of the structure sheaf. -/
theorem euler_le_of_section {M : X.Modules} (hM : IsLineBundle M) {s : Γ(M, ⊤)} (hs : s ≠ 0) :
    finrankEuler01 f (structureModule X) ≤ finrankEuler01 f M := by
  have h := euler_tensor f (isLineBundle_structureModule X) hM hs
  rw [finrankEuler01_eq_of_iso f (show structureModule X ⊗ M ≅ M from λ_ M)] at h
  omega

/- On an integral proper curve, the first cohomology of a line bundle with a nonzero section has
dimension at most that of the structure sheaf. -/
theorem finrank_cohomology_one_le_of_section {M : X.Modules} (hM : IsLineBundle M) {s : Γ(M, ⊤)}
    (hs : s ≠ 0) : Module.finrank k (cohomology f M 1) ≤
      Module.finrank k (cohomology f (structureModule X) 1) := by
  have h := finrank_cohomology_one_tensor_le f (isLineBundle_structureModule X) hM hs
  rwa [(((sectionsFunctor f).rightDerived 1).mapIso
    (show structureModule X ⊗ M ≅ M from λ_ M)).toLinearEquiv.finrank_eq] at h

/-- On an integral proper curve the tensor product of two line bundles is a line bundle, and line
bundles have finite-dimensional cohomology in degrees zero and one. -/
private theorem curveTensorEulerInputs : CurveTensorEulerInputs f where
  tensor_line _ _ hL hM := hL.moduleTensor hM
  finite L hL _ hj := WantedExt.AlgebraicGeometry.HermitianModels.finiteDimensional_cohomology f
    ((isVectorBundle_one_iff L).mpr hL) hj

/- For line bundles `L` and `M` on an integral proper curve, the Euler characteristics of `L ⊗ M`
and the structure sheaf have the same sum as those of `L` and `M`. This is the additivity of the
degree. -/
theorem euler_add {L M : X.Modules} (hL : IsLineBundle L) (hM : IsLineBundle M) :
    finrankEuler01 f (L ⊗ M) + finrankEuler01 f (structureModule X) =
      finrankEuler01 f L + finrankEuler01 f M := by
  have h := WantedExt.AlgebraicGeometry.CurveCohomologyCalculusWanted.isDegreeAdditive f
    (curveTensorEulerInputs f) L M hL hM
  rw [degree_eq_finrankEuler01_sub, degree_eq_finrankEuler01_sub, degree_eq_finrankEuler01_sub,
    finrankEuler01_eq_of_iso f (Scheme.Modules.moduleTensorIso L M)] at h
  omega

end Additivity

end

/-! ### Degrees of line bundles along curves -/

section

open CurveCohomologyCalculus CurveVectorBundles CurvePositivity ProjectiveLineSystems
open NumericalCurveCones

universe u

variable {k : Type u} [Field k]

/- The tensor product of two line bundles, as a line bundle. -/
abbrev tensorLine {X : Scheme.{u}} (L M : LineBundle X) : LineBundle X :=
  ⟨moduleTensor X L.val M.val, L.2.moduleTensor M.2⟩

private theorem curveDegrees_nonneg {X : Over (Spec (.of k))} (C : Curve X) (L : LineBundle X.left)
    (h : GloballyGenerated L.val) : 0 ≤ curveDegrees C L := by
  have hL' := L.2.pullback C.map.left
  obtain ⟨s, hs⟩ := GloballyGenerated.exists_section_ne_zero
    (GloballyGenerated.pullback C.map.left h)
    (Scheme.Modules.not_isZero_pullback_of_isLineBundle C.map.left L.2)
  have hle := euler_le_of_section C.source.hom hL' hs
  have : 0 ≤ degree C.source.hom ((Scheme.Modules.pullback C.map.left).obj L.val) hL' := by
    rw [degree_eq_finrankEuler01_sub]
    omega
  unfold curveDegrees
  exact_mod_cast this

/- For an ample line bundle `H` and a line bundle `M` on a Noetherian scheme, there is an `m` such
that the tensor products of the `m`th power of `H` with `M` and with the structure sheaf are
globally generated. -/
theorem exists_twist {X : Scheme.{u}} [IsNoetherian X] (H : LineBundle X) (hH : IsAmpleLine H)
    (M : LineBundle X) : ∃ m : ℕ, GloballyGenerated (moduleTensor X M.val (power H.val m)) ∧
      GloballyGenerated (moduleTensor X (structureModule X) (power H.val m)) := by
  obtain ⟨N₁, h₁⟩ := hH M.val M.2.isFinitePresentation
  obtain ⟨N₂, h₂⟩ := hH (structureModule X) (IsLineBundle.isFinitePresentation
      (isLineBundle_structureModule X))
  exact ⟨max N₁ N₂, h₁ _ (le_max_left _ _), h₂ _ (le_max_right _ _)⟩

/-- The degree along a curve is additive for tensor products of line bundles. This is
`isDegreeAdditive` for the pullbacks to the curve. -/
theorem _root_.MathlibExt.AlgebraicGeometry.NumericalCurveCones.curveDegrees_tensor
    {X : Over (Spec (.of k))} (C : Curve X) (L M : LineBundle X.left) :
    curveDegrees C ⟨moduleTensor X.left L.val M.val, L.2.moduleTensor M.2⟩ =
      curveDegrees C L + curveDegrees C M := by
  have h := euler_add C.source.hom (L.2.pullback C.map.left) (M.2.pullback C.map.left)
  rw [← finrankEuler01_eq_of_iso C.source.hom
    ((Scheme.Modules.pullback C.map.left).mapIso (Scheme.Modules.moduleTensorIso _ _) ≪≫
      Scheme.Modules.pullbackTensorObjIso C.map.left _ _)] at h
  simp only [curveDegrees, degree_eq_finrankEuler01_sub]
  norm_cast
  omega

/- Isomorphic line bundles have the same degree along every curve. -/
theorem curveDegrees_congr {X : Over (Spec (.of k))} (C : Curve X) {L M : LineBundle X.left}
    (e : L.val ≅ M.val) : curveDegrees C L = curveDegrees C M := by
  rw [curveDegrees, curveDegrees]
  exact congrArg _ (degree_eq_of_iso _ ((Scheme.Modules.pullback C.map.left).mapIso e) _ _)

/-- The structure sheaf as a line bundle. -/
private def trivialLine (X : Scheme.{u}) : LineBundle X :=
  ⟨structureModule X, isLineBundle_structureModule X⟩

/-- The structure sheaf has degree zero along every curve. -/
private theorem curveDegrees_trivial {X : Over (Spec (.of k))} (C : Curve X) :
    curveDegrees C (trivialLine X.left) = 0 := by
  have h : degree C.source.hom ((Scheme.Modules.pullback C.map.left).obj (structureModule X.left))
      ((isLineBundle_structureModule X.left).pullback C.map.left) = 0 := by
    rw [degree_eq_of_iso _ (pullbackStructureModuleIso C.map.left) _
      (isLineBundle_structureModule _), degree_structureModule]
  exact (congrArg (Int.cast : ℤ → ℝ) h).trans Int.cast_zero

/- A tensor power, as a line bundle. -/
abbrev powerLine {X : Scheme.{u}} (L : LineBundle X) (n : ℕ) : LineBundle X :=
  ⟨power L.val n, L.2.power n⟩

/- Every line bundle has an inverse. -/
theorem nonempty_inverseLine {X : Scheme.{u}} (L : LineBundle X) : Nonempty (InverseLine L) := by
  obtain ⟨D, hD, ⟨e⟩⟩ := IsLineBundle.exists_inverse L.2
  exact ⟨⟨⟨D, hD⟩, ⟨e⟩⟩⟩

variable {X : Over (Spec (.of k))}

/-- The degree of the `n`th tensor power of `L` along a curve is `n` times the degree of `L`. -/
theorem _root_.MathlibExt.AlgebraicGeometry.NumericalCurveCones.curveDegrees_power (C : Curve X)
    (L : LineBundle X.left) (n : ℕ) :
    curveDegrees C ⟨power L.val n, L.2.power n⟩ = n * curveDegrees C L := by
  induction n with
  | zero =>
      rw [Nat.cast_zero, zero_mul]
      exact curveDegrees_trivial C
  | succ n ih =>
      refine (curveDegrees_tensor C (powerLine L n) L).trans ?_
      rw [ih]
      push_cast
      ring

/- The degree of an inverse of `L` along a curve is minus the degree of `L`. -/
theorem curveDegrees_inverse (C : Curve X) (L : LineBundle X.left) (I : InverseLine L) :
    curveDegrees C I.inverse = -curveDegrees C L := by
  obtain ⟨e⟩ := I.tensor
  have h := curveDegrees_tensor C L I.inverse
  rw [curveDegrees_congr C (M := trivialLine X.left) (L := tensorLine L I.inverse) e,
    curveDegrees_trivial] at h
  linarith

/-- On a Noetherian scheme an ample line bundle `H` has nonnegative degree along every curve, and
for every line bundle `L` some multiple of the degree of `H` bounds the absolute value of the degree
of `L` along all curves. -/
theorem _root_.MathlibExt.AlgebraicGeometry.NumericalCurveCones.exists_abs_curveDegrees_le
    [IsNoetherian X.left] (H : LineBundle X.left) (hH : IsAmpleLine H) :
    (∀ C : Curve X, 0 ≤ curveDegrees C H) ∧ ∀ L : LineBundle X.left, ∃ N : ℝ, 0 ≤ N ∧
      ∀ C : Curve X, |curveDegrees C L| ≤ N * curveDegrees C H := by
  have key : ∀ L : LineBundle X.left, ∃ N : ℕ, ∀ m ≥ N, ∀ C : Curve X,
      0 ≤ curveDegrees C L + m * curveDegrees C H := by
    intro L
    obtain ⟨N, hN⟩ := hH L.val L.2.isFinitePresentation
    refine ⟨N, fun m hm C ↦ ?_⟩
    have h := curveDegrees_nonneg C (tensorLine L (powerLine H m)) (hN m hm)
    rwa [curveDegrees_tensor, curveDegrees_power] at h
  have h0 : ∀ C : Curve X, 0 ≤ curveDegrees C H := by
    intro C
    obtain ⟨N, hN⟩ := key (trivialLine X.left)
    have h := hN (N + 1) (Nat.le_succ N) C
    rw [curveDegrees_trivial, zero_add] at h
    exact nonneg_of_mul_nonneg_right h (by positivity)
  refine ⟨h0, fun L ↦ ?_⟩
  obtain ⟨I⟩ := nonempty_inverseLine L
  obtain ⟨N₁, h₁⟩ := key L
  obtain ⟨N₂, h₂⟩ := key I.inverse
  refine ⟨(max N₁ N₂ : ℕ), Nat.cast_nonneg _, fun C ↦ abs_le.mpr ⟨?_, ?_⟩⟩
  · have := h₁ _ (le_max_left N₁ N₂) C
    linarith
  · have := h₂ _ (le_max_right N₁ N₂) C
    rw [curveDegrees_inverse] at this
    linarith

end

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.CurveDegrees
end

@[expose] public section

/-! ### Integral combinations of line bundles -/

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.CurveDegrees

open Set Topology
open Finsupp (linearCombination)
open scoped BigOperators

variable {Λ : Type*}

/- Evaluation at a coordinate. -/
abbrev coordForm (L : Λ) : (Λ → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Λ ↦ ℝ) L

/- An integral combination of evaluations, as a continuous linear form. -/
noncomputable def integralForm (m : Λ →₀ ℤ) : (Λ → ℝ) →L[ℝ] ℝ :=
  ∑ L ∈ m.support, (m L : ℝ) • coordForm L

/- The value of the linear form `integralForm m` at `v` is the combination of the values of `v`
with the coefficients `m`. -/
theorem integralForm_apply (m : Λ →₀ ℤ) (v : Λ → ℝ) :
    integralForm m v = linearCombination ℤ v m := by
  simp [integralForm, Finsupp.linearCombination_apply, Finsupp.sum]

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.CurveDegrees
end

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MoriCone.Internal.CurveDegrees

open ProjectiveLineSystems NumericalCurveCones
open Finsupp (linearCombination)

universe u

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/- The degree of a line bundle along a curve is an integer. -/
theorem integral_degree (C : Curve X) (L : LineBundle X.left) :
    ∃ d : ℤ, curveDegrees C L = d := ⟨_, rfl⟩

/- If the degree of a line bundle along a curve is positive, then it is at least one. -/
theorem positive_degree (C : Curve X) (H : LineBundle X.left) (h : 0 < curveDegrees C H) :
    1 ≤ curveDegrees C H := by
  obtain ⟨d, hd⟩ := integral_degree C H
  rw [hd] at h ⊢
  exact Int.cast_one_le_of_pos (Int.cast_pos.mp h)

/- Every integral combination of line bundles is realized by a line bundle `L`: the degree of `L`
along every curve is the corresponding combination of degrees. -/
theorem realize (D : LineBundle X.left →₀ ℤ) :
    ∃ L : LineBundle X.left, ∀ C : Curve X,
      curveDegrees C L = linearCombination ℤ (curveDegrees C) D := by
  classical
  induction D using Finsupp.induction_linear with
  | zero => exact ⟨trivialLine _, fun C ↦ by simp [curveDegrees_trivial]⟩
  | add a b ha hb =>
    obtain ⟨L, hL⟩ := ha
    obtain ⟨M, hM⟩ := hb
    exact ⟨tensorLine L M, fun C ↦ by
      rw [curveDegrees_tensor, map_add, hL, hM]⟩
  | single L z =>
    cases z with
    | ofNat m => exact ⟨powerLine L m, fun C ↦ by
        rw [curveDegrees_power, Finsupp.linearCombination_single]; simp⟩
    | negSucc m =>
      obtain ⟨I⟩ := nonempty_inverseLine L
      refine ⟨powerLine I.inverse (m + 1), fun C ↦ ?_⟩
      rw [curveDegrees_power, curveDegrees_inverse C L I, Finsupp.linearCombination_single]
      simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_one, Int.cast_negSucc]
      ring

end MathlibExt.AlgebraicGeometry.MoriCone.Internal.CurveDegrees
