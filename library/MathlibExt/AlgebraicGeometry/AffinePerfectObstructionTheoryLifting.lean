/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.AffinePerfectObstructionTheoryPolynomialLiftIndependence
import MathlibExt.Algebra.Homology.QuasiIsoElements
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.LinearAlgebra.TensorProduct.Projective
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Derivation.ToSquareZero

/-!
# The normalized cocycle and the affine lifting criterion

The difference of the two lifted faces induces a linear map on base-changed differentials.
The three simplicial face identities say that this map kills the preceding boundary.

To detect vanishing, the comparison from the two-term theory has cone in degrees `≤ -2`.
Thus a map to the conormal module in degree `-1` vanishes if its pullback does. The cotangent
complex of the resolution is bounded above with projective terms, so vanishing of the derived
map supplies a cochain homotopy. Its degree-zero component gives a derivation correcting the
polynomial lift. The corrected lift agrees on the two faces and descends through the augmentation.
In the other direction, an algebra section gives a lift with equal faces; independence of the
polynomial lift then gives vanishing for the original lift.

Reference: Behrend–Fantechi, *The intrinsic normal cone*, §4,
https://arxiv.org/abs/alg-geom/9601010.
-/

set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace WantedExt.AlgebraicGeometry.AffinePerfectObstructionTheoryWanted

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Opposite Simplicial AlgebraicTopology
open scoped TensorProduct
open MathlibExt.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.GeometricCotangentComplex
open MathlibExt.AlgebraicGeometry.AffinePerfectObstructionTheory

variable {k B : Type} [Field k] [CommRing B] [Algebra k B]

private abbrev termExtension (R : PolynomialResolution k B) (n : ℕ) : Algebra.Extension k B :=
  Algebra.Extension.ofSurjective (R.augmentation.app (op ⦋n⦌)).hom (R.surjective _)

private def liftedFace (R : PolynomialResolution k B) (Q : Algebra.Extension.{0} k B)
    (L : PolynomialLift R Q) (i : Fin 2) : (termExtension R 1).Hom Q :=
  Algebra.Extension.Hom.ofAlgHom (L.hom.comp (R.algebra.δ i).hom) (by
    ext p
    exact (AlgHom.congr_fun L.over (R.algebra.δ i p)).trans (augmentation_face R i p))

private abbrev forms (R : PolynomialResolution k B) :=
  (CommAlgCat.resolutionCotangentSimplicialModule k (CommAlgCat.of k B) R.algebra
    R.augmentation).object

private abbrev differential (R : PolynomialResolution k B) (n : ℕ) :=
  CommAlgCat.resolutionCotangentTermDifferential k (CommAlgCat.of k B) R.algebra
    R.augmentation (op ⦋n⦌)

private def errorMap (R : PolynomialResolution k B) (Q : Algebra.Extension.{0} k B)
    (L : PolynomialLift R Q) : (forms R).obj (op ⦋1⦌) ⟶ ModuleCat.of B Q.Cotangent :=
  ModuleCat.ofHom (X := (forms R).obj (op ⦋1⦌)) (Y := ModuleCat.of B Q.Cotangent)
    ((liftedFace R Q L 0).sub (liftedFace R Q L 1))

private theorem errorMap_pure (R : PolynomialResolution k B) (Q : Algebra.Extension.{0} k B)
    (L : PolynomialLift R Q) (p : R.algebra.obj (op ⦋1⦌)) :
    errorMap R Q L (differential R 1 p) = liftError R Q L p :=
  Algebra.Extension.Hom.sub_one_tmul (liftedFace R Q L 0) (liftedFace R Q L 1) p

private theorem face_pure (R : PolynomialResolution k B) (n : ℕ) (i : Fin (n + 2))
    (p : R.algebra.obj (op ⦋n + 1⦌)) :
    (forms R).δ i (differential R (n + 1) p) = differential R n (R.algebra.δ i p) :=
  CommAlgCat.resolutionCotangentMap_D k (CommAlgCat.of k B) R.algebra R.augmentation
    (SimplexCategory.δ i).op p

private theorem error_boundary (R : PolynomialResolution k B) (Q : Algebra.Extension.{0} k B)
    (L : PolynomialLift R Q) :
    AlternatingFaceMapComplex.objD (forms R) 1 ≫ errorMap R Q L = 0 := by
  have hd : AlternatingFaceMapComplex.objD (forms R) 1 =
      (forms R).δ 0 - (forms R).δ 1 + (forms R).δ 2 := by
    simp [AlternatingFaceMapComplex.objD, Fin.sum_univ_three, sub_eq_add_neg]
  rw [hd, Preadditive.add_comp, Preadditive.sub_comp]
  apply CommAlgCat.resolutionCotangentTerm_hom_ext k (CommAlgCat.of k B) R.algebra
    R.augmentation (op ⦋2⦌)
  intro p
  change errorMap R Q L ((forms R).δ 0 (differential R 2 p)) -
    errorMap R Q L ((forms R).δ 1 (differential R 2 p)) +
    errorMap R Q L ((forms R).δ 2 (differential R 2 p)) = 0
  rw [face_pure, face_pure, face_pure, errorMap_pure, errorMap_pure, errorMap_pure]
  unfold liftError
  rw [← map_sub, ← map_add]
  refine (congrArg (Algebra.Extension.Cotangent.mk (P := Q)) (Subtype.ext ?_)).trans (map_zero _)
  let a (i : Fin 2) (j : Fin 3) := L.hom (R.algebra.δ i (R.algebra.δ j p))
  have h (i j : Fin 2) (hij : i ≤ j) : a i j.succ = a j i.castSucc := congrArg
    (fun f : R.algebra.obj (op ⦋2⦌) ⟶ R.algebra.obj (op ⦋0⦌) => L.hom (f p))
    (R.algebra.δ_comp_δ hij)
  change (a 0 0 - a 1 0) - (a 0 1 - a 1 1) + (a 0 2 - a 1 2) = 0
  rw [show a 0 1 = a 0 0 from h 0 0 le_rfl, show a 0 2 = a 1 0 from h 0 1 (by decide),
    show a 1 2 = a 1 1 from h 1 1 le_rfl]
  abel

/-- For a simplicial object in a preadditive category, the lowest differential of the alternating
face map complex is the difference of the two face maps. -/
private theorem lowest_face_difference {C : Type*} [Category* C] [Preadditive C]
    (X : SimplicialObject C) : AlternatingFaceMapComplex.objD X 0 = X.δ 0 - X.δ 1 := by
  simp [AlternatingFaceMapComplex.objD, Fin.sum_univ_two, sub_eq_add_neg]

private theorem forms_d (R : PolynomialResolution k B) (n : ℕ) :
    (affineComplex R).d (-((n + 1 : ℕ) : ℤ)) (-(n : ℤ)) =
      (affineDegreeIso R (n + 1)).hom ≫ AlternatingFaceMapComplex.objD (forms R) n ≫
        (affineDegreeIso R n).inv := by
  rw [← alternatingFaceMapComplex_obj_d]
  exact HomologicalComplex.extend_d_eq _ (ComplexShape.embeddingUpIntLE 0) (by simp) (by simp)

/-- The obstruction cocycle of a lift across an extension: for a field $k$, a
$k$-algebra $B$ with a polynomial resolution $\varepsilon : P_\bullet \to B$, a surjection of
$k$-algebras $Q \to B$ with kernel $I$, and a $k$-algebra map
$L : P_0 \to Q$ lifting $\varepsilon_0$, a morphism of complexes of $B$-modules from
`affineComplex R`, the complex $\Omega_{P_\bullet/k} \otimes_{P_\bullet} B$, to the conormal
module $I/I^2$ placed in degree $-1$, whose degree $-1$ component sends $1 \otimes dp$ to the
class of $L(d_0 p) - L(d_1 p)$ for every $p \in P_1$ (`CotangentExtensionCocycle`). The
construction needs no condition on $I$; the square-zero case $I^2 = 0$, the setting of the
lifting criterion, is a special case. -/
public def extensionCocycle (R : PolynomialResolution k B)
    (Q : Algebra.Extension.{0} k B)
    (L : PolynomialLift R Q) : CotangentExtensionCocycle R Q L where
  morphism := HomologicalComplex.mkHomToSingle ((affineDegreeIso R 1).hom ≫ errorMap R Q L) (by
    intro i hi
    change i + 1 = -1 at hi
    obtain rfl : i = -2 := by omega
    rw [show (affineComplex R).d (-2) (-1) = _ from forms_d R 1]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    exact (congrArg ((affineDegreeIso R 2).hom ≫ ·) (error_boundary R Q L)).trans comp_zero)
  normalization p := by
    simp only [HomologicalComplex.mkHomToSingle_f, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Iso.inv_hom_id_assoc]
    exact errorMap_pure R Q L p

attribute [local instance] HasDerivedCategory.standard

private theorem forms_projective (R : PolynomialResolution k B) (n : ℕ) :
    Projective ((forms R).obj (op ⦋n⦌)) := by
  obtain ⟨σ, ⟨e⟩⟩ := R.polynomial (op ⦋n⦌)
  let P := termExtension R n
  have : Algebra.FormallySmooth k P.Ring := Algebra.FormallySmooth.of_equiv e
  change Projective (ModuleCat.of B P.CotangentSpace)
  exact ModuleCat.projective_of_categoryTheory_projective _

private theorem forms_bounded (R : PolynomialResolution k B) :
    (affineComplex R).IsStrictlyLE 0 := by
  unfold affineComplex CommAlgCat.resolutionCotangentComplex
  infer_instance

private theorem forms_kProjective (R : PolynomialResolution k B) :
    (affineComplex R).IsKProjective := by
  have := forms_bounded R
  have (i : ℤ) : Projective ((affineComplex R).X i) := by
    rcases le_or_gt i 0 with hi | hi
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = -(n : ℤ) := ⟨i.natAbs, by omega⟩
      exact Projective.of_iso (affineDegreeIso R n).symm (forms_projective R n)
    · exact Projective.of_iso ((affineComplex R).isZero_of_isStrictlyLE 0 i hi).isoZero.symm
        inferInstance
  exact CochainComplex.isKProjective_of_projective _ 0

private theorem detect_zero (R : PolynomialResolution k B) (T : PerfectObstructionTheory R)
    {M : ModuleCat.{0} B} (c : affineDerived R ⟶ (DerivedCategory.singleFunctor _ (-1)).obj M)
    (hc : T.morphism ≫ c = 0) : c = 0 := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{0} B)
  have := forms_bounded R
  have : (affineDerived R).IsLE 0 :=
    inferInstanceAs ((DerivedCategory.Q.obj (affineComplex R)).IsLE 0)
  have : (AffineObstructionComplexes.complex B T.model).IsStrictlyLE 0 := by
    apply (CochainComplex.isStrictlyLE_iff _ _).mpr
    intro i hi
    exact AffineObstructionComplexes.supportedDegrees T.model i (by omega) (by omega)
  have : (AffineObstructionComplexes.derived B T.model).IsLE 0 :=
    inferInstanceAs ((DerivedCategory.Q.obj (AffineObstructionComplexes.complex B T.model)).IsLE 0)
  obtain ⟨Z, g, h, hΔ⟩ := Pretriangulated.distinguished_cocone_triangle T.morphism
  let Δ := Triangle.mk T.morphism g h
  have : Z.IsLE (-2) := by
    apply (DerivedCategory.isLE_iff _ _).mpr
    intro i hi
    have he : Epi ((H i).map T.morphism) := by
      rcases lt_trichotomy i 0 with hlt | rfl | hgt
      · obtain rfl : i = -1 := by omega
        exact T.hNegative
      · infer_instance
      · exact (DerivedCategory.isZero_of_isLE _ 0 i hgt).epi _
    have hm : Mono ((H (i + 1)).map T.morphism) := by
      by_cases hz : i + 1 = 0
      · rw [hz]
        infer_instance
      · exact (DerivedCategory.isZero_of_isLE _ 0 (i + 1) (by omega)).mono _
    exact (DerivedCategory.HomologySequence.exact₃ Δ hΔ i (i + 1)).isZero_X₂
      ((DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff Δ hΔ i).mp he)
      ((DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff Δ hΔ i (i + 1)).mp hm)
  obtain ⟨u, hu⟩ := Triangle.yoneda_exact₂ Δ hΔ c hc
  change Z ⟶ (DerivedCategory.singleFunctor _ (-1)).obj M at u
  rw [hu, DerivedCategory.TStructure.t.zero u (-2) (-1), comp_zero]

private theorem nullHomotopy_of_zero (R : PolynomialResolution k B)
    {Q : Algebra.Extension.{0} k B} {L : PolynomialLift R Q} (C : CotangentExtensionCocycle R Q L)
    (hc : DerivedCategory.Q.map C.morphism = 0) : Nonempty (Homotopy C.morphism 0) := by
  have := forms_kProjective R
  refine ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩
  apply (CochainComplex.IsKProjective.Qh_map_bijective (affineComplex R) _).injective
  apply (cancel_mono ((DerivedCategory.quotientCompQhIso _).hom.app _)).mp
  simp only [DerivedCategory.quotientCompQhIso_hom_naturality, hc, Functor.map_zero, comp_zero,
    zero_comp]

private theorem null_component {K : CochainComplex (ModuleCat.{0} B) ℤ} {M : ModuleCat.{0} B}
    {f : K ⟶ (CochainComplex.singleFunctor _ (-1)).obj M} (h : Homotopy f 0) :
    f.f (-1) = K.d (-1) 0 ≫ h.hom 0 (-1) := by
  have eq := h.comm (-1)
  rw [dNext_eq _ (ComplexShape.up_mk (-1) 0 (by decide)),
    prevD_eq _ (ComplexShape.up_mk (-2) (-1) (by decide)), CochainComplex.singleFunctor_obj_d,
    comp_zero, add_zero, HomologicalComplex.zero_f_apply, add_zero] at eq
  exact eq

private theorem boundary_factor (R : PolynomialResolution k B) (Q : Algebra.Extension.{0} k B)
    (L : PolynomialLift R Q) (C : CotangentExtensionCocycle R Q L) (h : Homotopy C.morphism 0) :
    ∃ v : (forms R).obj (op ⦋0⦌) ⟶ ModuleCat.of B Q.Cotangent,
      ∀ p : R.algebra.obj (op ⦋1⦌), liftError R Q L p =
        v (differential R 0 (R.algebra.δ 0 p)) - v (differential R 0 (R.algebra.δ 1 p)) := by
  let j := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) (ModuleCat.of B Q.Cotangent)
  let v : (forms R).obj (op ⦋0⦌) ⟶ ModuleCat.of B Q.Cotangent :=
    (affineDegreeIso R 0).inv ≫ h.hom 0 (-1) ≫ j.hom
  refine ⟨v, fun p => ?_⟩
  have eq := null_component (K := affineComplex R) (M := ModuleCat.of B Q.Cotangent) h
  have he : (affineDegreeIso R 1).inv ≫ C.morphism.f (-1) ≫ j.hom =
      ((forms R).δ 0 - (forms R).δ 1) ≫ v := by
    rw [eq, show (affineComplex R).d (-1) 0 = _ from forms_d R 0, lowest_face_difference]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, v]
  refine (C.normalization p).symm.trans ((congrArg
    (fun f : (forms R).obj (op ⦋1⦌) ⟶ ModuleCat.of B Q.Cotangent =>
      f (differential R 1 p)) he).trans ?_)
  refine (v.hom.map_sub ((forms R).δ 0 (differential R 1 p))
    ((forms R).δ 1 (differential R 1 p))).trans ?_
  rw [face_pure R 0 0 p, face_pure R 0 1 p]

private theorem augmentation_kernel (R : PolynomialResolution k B) (x : R.algebra.obj (op ⦋0⦌))
    (hx : (R.augmentation.app (op ⦋0⦌)).hom x = 0) :
    ∃ y : R.algebra.obj (op ⦋1⦌), R.algebra.δ 0 y - R.algebra.δ 1 y = x := by
  have := R.augmentation_quasiIso
  obtain ⟨y, hy⟩ := ((HomologicalComplex.moduleCat_quasiIsoAt_iff _ 1 0 0 (by simp) (by simp)).mp
    (this.quasiIsoAt 0)).1 x (by simp) 0 ((map_zero _).trans hx.symm)
  rw [alternatingFaceMapComplex_obj_d, lowest_face_difference] at hy
  exact ⟨y, hy⟩

private def kernelEquiv (Q : Algebra.Extension.{0} k B) (hQ : Q.ker ^ 2 = ⊥) :
    Q.ker ≃ₗ[Q.Ring] Q.Cotangent :=
  LinearEquiv.ofBijective Algebra.Extension.Cotangent.mk
    ⟨fun x y h => Subtype.ext (sub_eq_zero.mp (by
        simpa [hQ] using (Algebra.Extension.Cotangent.mk_eq_mk_iff_sub_mem x y).mp h)),
      Algebra.Extension.Cotangent.mk_surjective⟩

private theorem adjust_lift (P Q : Algebra.Extension.{0} k B) (hQ : Q.ker ^ 2 = ⊥)
    (f : P.Hom Q) (v : P.CotangentSpace →ₗ[B] Q.Cotangent) :
    ∃ g : P.Hom Q, ∀ x : P.Ring, Algebra.Extension.Cotangent.mk (f.subToKer g x) =
      v (1 ⊗ₜ[P.Ring] KaehlerDifferential.D k P.Ring x) := by
  let : Algebra P.Ring Q.Ring := f.toAlgHom.toAlgebra
  have : IsScalarTower P.Ring Q.Ring B :=
    IsScalarTower.of_algebraMap_eq (fun x => (f.algebraMap_toRingHom x).symm)
  have : IsScalarTower k P.Ring Q.Ring :=
    IsScalarTower.of_algebraMap_eq (fun x => (f.toAlgHom.commutes x).symm)
  let e := kernelEquiv Q hQ
  let r : Ω[P.Ring⁄k] →ₗ[P.Ring] Q.ker := (e.symm.toLinearMap.restrictScalars P.Ring) ∘ₗ
    (v.restrictScalars P.Ring) ∘ₗ TensorProduct.mk P.Ring B _ 1
  let d := r.compDer (KaehlerDifferential.D k P.Ring)
  let g := liftOfDerivationToSquareZero Q.ker hQ (-d)
  have hg (x : P.Ring) : g x = f.toAlgHom x - d x := neg_add_eq_sub _ _
  refine ⟨Algebra.Extension.Hom.ofAlgHom g (AlgHom.ext fun x => ?_), fun x => ?_⟩
  · change algebraMap Q.Ring B (g x) = _
    rw [hg, map_sub, show algebraMap Q.Ring B (d x) = 0 from (d x).2, sub_zero]
    exact f.algebraMap_toRingHom x
  · refine (congrArg _ (Subtype.ext ?_)).trans (e.apply_symm_apply _)
    exact (congrArg (f.toAlgHom x - ·) (hg x)).trans (sub_sub_cancel _ _)

private theorem lift_of_boundary (R : PolynomialResolution k B) (Q : Algebra.Extension.{0} k B)
    (hQ : Q.ker ^ 2 = ⊥) (L : PolynomialLift R Q)
    (v : (forms R).obj (op ⦋0⦌) ⟶ ModuleCat.of B Q.Cotangent)
    (hv : ∀ p : R.algebra.obj (op ⦋1⦌), liftError R Q L p =
      v (differential R 0 (R.algebra.δ 0 p)) - v (differential R 0 (R.algebra.δ 1 p))) :
    Nonempty (Liftings Q) := by
  let P := termExtension R 0
  let f : P.Hom Q := Algebra.Extension.Hom.ofAlgHom L.hom (AlgHom.ext (AlgHom.congr_fun L.over))
  obtain ⟨g, hg⟩ := adjust_lift P Q hQ f v.hom
  have faces (p : R.algebra.obj (op ⦋1⦌)) : g.toAlgHom (R.algebra.δ 0 p) =
      g.toAlgHom (R.algebra.δ 1 p) := by
    have eq := hv p
    erw [← hg (R.algebra.δ 0 p), ← hg (R.algebra.δ 1 p), ← map_sub] at eq
    have hk := (kernelEquiv Q hQ).injective eq
    have hz := congrArg Subtype.val hk
    change L.hom (R.algebra.δ 0 p) - L.hom (R.algebra.δ 1 p) =
      (L.hom (R.algebra.δ 0 p) - g.toAlgHom (R.algebra.δ 0 p)) -
      (L.hom (R.algebra.δ 1 p) - g.toAlgHom (R.algebra.δ 1 p)) at hz
    linear_combination hz
  let π := (R.augmentation.app (op ⦋0⦌)).hom
  have hk : RingHom.ker π.toRingHom ≤ RingHom.ker g.toAlgHom.toRingHom := by
    intro x hx
    obtain ⟨y, hy⟩ := augmentation_kernel R x hx
    change g.toAlgHom x = 0
    rw [← hy, map_sub, faces, sub_self]
  let s := AlgHom.liftOfSurjective π (R.surjective _) g.toAlgHom hk
  refine ⟨⟨s, AlgHom.ext fun b => ?_⟩⟩
  obtain ⟨x, rfl⟩ := R.surjective (op ⦋0⦌) b
  change algebraMap Q.Ring B (s (π x)) = π x
  dsimp only [s]
  erw [AlgHom.liftOfSurjective_apply]
  exact g.algebraMap_toRingHom x

private theorem zero_of_section (R : PolynomialResolution k B) (T : PerfectObstructionTheory R)
    (Q : Algebra.Extension.{0} k B)
    (L : PolynomialLift R Q) (C : CotangentExtensionCocycle R Q L) (s : Liftings Q) :
    obstructionClass T C = 0 := by
  let L' : PolynomialLift R Q :=
    { hom := s.val.comp (R.augmentation.app (op ⦋0⦌)).hom
      over := by rw [← AlgHom.comp_assoc, s.property, AlgHom.id_comp] }
  have hzero (p : R.algebra.obj (op ⦋1⦌)) : liftError R Q L' p = 0 := by
    unfold liftError
    refine (congrArg (Algebra.Extension.Cotangent.mk (P := Q)) ?_).trans (map_zero _)
    apply Subtype.ext
    change s.val ((R.augmentation.app (op ⦋0⦌)).hom (R.algebra.δ 0 p)) -
      s.val ((R.augmentation.app (op ⦋0⦌)).hom (R.algebra.δ 1 p)) = 0
    rw [augmentation_face, augmentation_face, sub_self]
  let C' : CotangentExtensionCocycle R Q L' :=
    { morphism := 0
      normalization := fun p => by rw [hzero]; simp }
  rw [polynomial_lift_independence R T Q L L' C C']
  change T.morphism ≫ DerivedCategory.Q.map (0 : affineComplex R ⟶ coefficientComplex Q) = 0
  rw [Functor.map_zero, comp_zero]

/-- The normalized class under a genuine perfect obstruction theory detects
actual algebra lifts of the identity affine point across the extension. No finiteness
assumption on $B$ is needed; the finite-type setting of Behrend–Fantechi is a special case. -/
public theorem vanishing_iff_lift
    (R : PolynomialResolution k B) (T : PerfectObstructionTheory R)
    (Q : Algebra.Extension.{0} k B) (_squareZero : Q.ker ^ 2 = ⊥)
    (L : PolynomialLift R Q) (C : CotangentExtensionCocycle R Q L) :
    obstructionClass T C = 0 ↔ Nonempty (Liftings Q) := by
  constructor
  · intro h
    obtain ⟨H⟩ := nullHomotopy_of_zero R C (detect_zero R T (DerivedCategory.Q.map C.morphism) h)
    obtain ⟨v, hv⟩ := boundary_factor R Q L C H
    exact lift_of_boundary R Q _squareZero L v hv
  · rintro ⟨s⟩
    exact zero_of_section R T Q L C s

end WantedExt.AlgebraicGeometry.AffinePerfectObstructionTheoryWanted
