/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicBundleThomDiagonals
public import MathlibExt.AlgebraicGeometry.MotivicFrameComplement
public import MathlibExt.AlgebraicGeometry.FiniteBundleThomComparisons
public import MathlibExt.AlgebraicGeometry.MotivicIntegerTensorUnit
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.SmashTransport
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.NisnevichSheaves.Support
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.FrameSchemes
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.DerivedAdd
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.Descent
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.Symmetry
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.BundleReduction.PullVisible
public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.Correspondences.Components

/-!
# The Thom isomorphism from suspension by affine spheres

Let `G` be a bundle of rank `d` over a smooth scheme `X`, with a Thom class `t`. The action of `t`
on the cohomology of `W ∧ X₊` is bijective (`of_integral_test`) if

* suspension by the affine sphere `T_d` is bijective on the cohomology of every pointed space, for
  the given coefficients in weight `q` and for integral ones in degree and weight zero;
* the integral cohomology of an irreducible smooth scheme in degree and weight zero is `ℤ`;
* the action has Mayer-Vietoris ladders for two opens of `X` (`MVWindow`).

For a framed bundle, the action of the class of the frame is suspension by `T_d` (`framed_action`).
So over an open part of one component of `X` on which the bundle is trivial, `t` is an integer
multiple of the class of a frame. Near the generic point it is itself the class of a frame, so the
integer is `±1` (`test_sign`) and the action is bijective there. The five lemma glues finitely many
such open parts (`finite_gluing`). No frame and no equality of classes has to be extended.

If `q + d < 0` or the coefficients are zero, if `W` is a point, or if `X` is empty, both sides
vanish (`thom_bijective_vanishing`, `thom_trivial_parameter`, `thom_empty`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels NisnevichTransferModels
open MotivicStandardSchemes MotivicBundleModels GeneralMotivicBundleFrameMaps
open PointedMotivicModels PointedMotivicQuotients ReducedMotivicCohomologyModels
open EffectiveMotivicComplexModels MotivicRealizationComparisons
open MotivicAffineQuotientModels MotivicAffineTateComparisons
open MotivicTensorOperations MotivicCycleProducts MotivicCohomologyProducts
open MotivicPointedProducts MotivicTateThomModels MotivicTorusClassModels
open WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom (native_bundle_thom_diagonals)
open WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom (native_frame_complement)
open MotivicCofiberComparisons GeneralMotivicBundleThom
open FiniteBundleCycleRealization FiniteBundleThomComparisons

variable {k : Type} [Field k]
  [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  {D₀ : CompositionSystem k} {G₀ : GraphSystem k}
  [CorrespondenceLaws D₀ G₀] [CorrespondenceAdditivity D₀ G₀]
  {P : SmoothProductSystem k} {E : ExternalSystem P}
  {C : CorrespondenceProductModel D₀ G₀ P E} {A : StandardSchemes P}
  {R : RepresentableSystem D₀ G₀} {S : TransferSheafificationModel D₀ G₀}
  {T : CycleComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R)}
  (N : NisTensorSystem k) [N.functor.Additive] [∀ H, (N.functor.obj H).Additive]
  (B : CoefficientComplexSystem (D := D₀) (G := G₀) (P := P) (E := E)
    (C := C) (A := A) (R := R) (S := S) T N)
  (I : KInjectiveResolutionSystem k) (Q : PointedSimplicialModuleFunctor k)
  (F : ReducedFreeNisSystem k) (J : ReducedFreeAdjunction F Q)
  (Msec : ModuleSectionSystem Q)
  (V : AffineTateMapSystem (N := N) (B := B) (I := I) (Q := Q))
  (T₀ : AffineThomCycleSections (D₀ := D₀) (G := G₀) (P := P)
    (A := A) (R := R) (N := N) (Q := Q) (M := Msec))
  {J₀ : TorusConcatenation A}
  {M₀ : SingularCycleProduct (S := S) N T J₀} {Z : EilenbergZilberModel N}
  {V₀ : NegativeTensorComparison N}
  (K : CoefficientMultiplicationSystem N T B M₀ Z V₀)
  (F₀ : KFlatResolutionSystem N) (D : DerivedTensorSource N F₀)
  (H : DerivedTensorShifts N F₀ D) (M₁ : ReducedSmashComultiplication N F)
  (hF : IsFreeTensorComparison N F₀ D F)
  (K₀ : PointedTateProducts N B I Q F J K F₀ D H M₁ hF)
  (E₀ : AffineCycleProduct (D := D₀) (G := G₀) (P := P) (A := A) (R := R)
    N Q E Msec)
  (O : TorusOpenAffine (P := P) (A := A)) (R₀ : RelativeA1CofiberSource O)
  (C₀ : CofiberChainSource F (relativeTorusMap O))
  (L₀ : TorusCycleLinearization (S := S) T F)
  (Z₀ : IntegerCoefficientInclusions (T := T) (N := N) (B := B))

local notation "AffineSource" => CanonicalAffineSource
  (N := N) (B := B) (I := I) (Q := Q) (F := F) (J := J) (V := V) (T₀ := T₀)
  (L := K) (F₀ := F₀) (D := D) (H := H) (M₁ := M₁) (hF := hF)
  K₀ E₀ O R₀ C₀ L₀ Z₀

attribute [local instance] HasDerivedCategory.standard

/- The coefficient complex vanishes termwise if either tensor factor vanishes. -/
theorem weight_isZero (q : ℤ) (A₁ : ModuleCat.{1} ℤ)
    (h : q < 0 ∨ IsZero A₁) : IsZero ((B.weightFunctor q).obj A₁) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  apply HomologicalComplex.hom_ext
  intro i
  suffices hz : IsZero (((B.weightFunctor q).obj A₁).X i) from hz.eq_of_src _ _
  refine IsZero.of_iso ?_ (B.termIso A₁ q i)
  rcases h with hq | hA
  · have ht : IsZero ((tateComplex (D := D₀) (G := G₀) (P := P) (E := E) (C := C)
        (A := A) (R := R) (S := S) T q).X i) := by
      rw [tateComplex, ite_eq_right (not_le.mpr hq)]
      exact (HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _)
    exact (Functor.isZero_iff _).mp (N.functor.map_isZero ht) _
  · apply Functor.map_isZero
    exact (constantSheaf (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)).map_isZero hA

/- Vanishing applies to all source spaces and all shifts. -/
private theorem reduced_subsingleton (Y : PointedSpaces (k := k)) (p q : ℤ)
    (A₁ : ModuleCat.{1} ℤ) (h : q < 0 ∨ IsZero A₁) :
    Subsingleton (ReducedCohomology B F Y p q A₁) := by
  have hz := (shiftFunctor _ p).map_isZero
    (DerivedCategory.Q.map_isZero (weight_isZero N B q A₁ h))
  exact ⟨fun _ _ => hz.eq_of_tgt _ _⟩

/- The part of the Thom isomorphism below the effective range. -/
theorem thom_bijective_vanishing
    {X : SmoothScheme k} {M : X.scheme.left.Modules} {d : ℕ}
    (G : BundleGeometry X M d) (Δ : BundleThomDiagonals G)
    (t : ThomClass N B I Q F J V T₀ G) (U₀ : IntegerCoefficientUnits)
    (W : PointedSpaces (k := k)) (p q : ℤ) (A₁ : ModuleCat.{1} ℤ)
    (h : q + (d : ℤ) < 0 ∨ IsZero A₁) :
    Function.Bijective (thomAction N B I Q F J V T₀ K F₀ D H M₁ hF U₀
      G Δ t W p q A₁) := by
  have ha := reduced_subsingleton N B F (smash W (representedPointed X)) p q A₁
    (h.imp_left (by omega))
  have hb := reduced_subsingleton N B F (smash W G.thom) (p + 2 * (d : ℤ))
    (q + (d : ℤ)) A₁ h
  exact ⟨fun _ _ _ => ha.elim _ _, fun _ => ⟨0, hb.elim _ _⟩⟩

section

local notation "pb" => ReducedMotivicCohomologyModels.pullback

/- The suspension operator involving only the affine sphere, without a bundle. -/
def affineSuspension (d : ℕ) (U₀ : IntegerCoefficientUnits)
    (Y : PointedSpaces (k := k)) (p q : ℤ) (A₁ : ModuleCat.{1} ℤ)
    (u : ReducedCohomology B F Y p q A₁) :
    ReducedCohomology B F (smash Y (affineThomSphere A d)) (p + 2 * (d : ℤ)) (q + (d : ℤ)) A₁ :=
  externalCup N B K F₀ D H F M₁ hF Y (affineThomSphere A d) p q (2 * (d : ℤ)) (d : ℤ)
    A₁ integerCoefficients A₁ (U₀.map A₁) u (affineOrientation N B I Q F J V T₀ d)

local notation "suspend" => affineSuspension N B I Q F J Msec V T₀ K F₀ D H M₁ hF

variable {X X' : SmoothScheme k} {M : X.scheme.left.Modules} {L : X'.scheme.left.Modules}
  {d : ℕ} (G : BundleGeometry X M d) (Δ : BundleThomDiagonals G)
  (t : ThomClass N B I Q F J V T₀ G) (U₀ : IntegerCoefficientUnits)
  (W : PointedSpaces (k := k)) (p q : ℤ) (A₁ : ModuleCat.{1} ℤ)

/- Use arbitrary classes on restrictions, so no existence theorem for normalized Thom
classes of restricted bundles is needed to restrict the action. -/
def actionBy (v : ReducedCohomology B F G.thom (2 * (d : ℤ)) (d : ℤ) integerCoefficients)
    (u : ReducedCohomology B F (smash W (representedPointed X)) p q A₁) :
    ReducedCohomology B F (smash W G.thom) (p + 2 * (d : ℤ)) (q + (d : ℤ)) A₁ :=
  pb B F (Δ.map W) (p + 2 * (d : ℤ)) (q + (d : ℤ)) A₁
    (externalCup N B K F₀ D H F M₁ hF (smash W (representedPointed X)) G.thom p q
      (2 * (d : ℤ)) (d : ℤ) A₁ integerCoefficients A₁ (U₀.map A₁) u v)

local notation "act" => actionBy N B F K F₀ D H M₁ hF

omit [N.functor.Additive] [∀ H, (N.functor.obj H).Additive] in
theorem pb_comp {Y₁ Y₂ Y₃ : PointedSpaces (k := k)} (a : Y₁ ⟶ Y₂) (b : Y₂ ⟶ Y₃)
    (p q : ℤ) (A₁ : ModuleCat.{1} ℤ) (v : ReducedCohomology B F Y₃ p q A₁) :
    pb B F a p q A₁ (pb B F b p q A₁ v) = pb B F (a ≫ b) p q A₁ v := by
  simp only [ReducedMotivicCohomologyModels.pullback, Functor.map_comp, Category.assoc]

omit [N.functor.Additive] [∀ H, (N.functor.obj H).Additive] in
theorem pb_iso {Y₁ Y₂ : PointedSpaces (k := k)} (a : Y₁ ⟶ Y₂) [IsIso a]
    (p q : ℤ) (A₁ : ModuleCat.{1} ℤ) : Function.Bijective (pb B F a p q A₁) := by
  let e := (Iso.homCongr (((reducedComplexFunctor F) ⋙ DerivedCategory.Q).mapIso (asIso a)).symm
    (Iso.refl ((DerivedCategory.Q.obj ((B.weightFunctor q).obj A₁))⟦p⟧)))
  have h : pb B F a p q A₁ = e := by
    funext v
    simp [e, ReducedMotivicCohomologyModels.pullback, Iso.homCongr]
  rw [h]
  exact e.bijective

theorem framed_action
    (φ : M ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin d))
    (cφ : FrameComplementMap A G φ)
    (u : ReducedCohomology B F (smash W (representedPointed X)) p q A₁) :
    act G Δ U₀ W p q A₁
      (pb B F (frameThomMap A G φ cφ) (2 * (d : ℤ)) (d : ℤ) integerCoefficients
        (affineOrientation N B I Q F J V T₀ d)) u =
    pb B F (framedQuotient A G Δ W φ cφ) (p + 2 * (d : ℤ)) (q + (d : ℤ)) A₁
      (suspend d U₀ (smash W (representedPointed X)) p q A₁ u) := by
  unfold framedQuotient affineSuspension actionBy
  rw [← pb_comp, externalCup_natural N F Q J]
  simp only [ReducedMotivicCohomologyModels.pullback, CategoryTheory.Functor.map_id,
    Category.id_comp]

theorem action_add (v : ReducedCohomology B F G.thom (2 * (d : ℤ)) (d : ℤ) integerCoefficients)
    (u u' : ReducedCohomology B F (smash W (representedPointed X)) p q A₁) :
    act G Δ U₀ W p q A₁ v (u + u') = act G Δ U₀ W p q A₁ v u + act G Δ U₀ W p q A₁ v u' := by
  unfold actionBy ReducedMotivicCohomologyModels.pullback
  rw [externalCup_add, Preadditive.comp_add]

def actionHom (v : ReducedCohomology B F G.thom (2 * (d : ℤ)) (d : ℤ) integerCoefficients) :
    ReducedCohomology B F (smash W (representedPointed X)) p q A₁ →+
      ReducedCohomology B F (smash W G.thom) (p + 2 * (d : ℤ)) (q + (d : ℤ)) A₁ where
  toFun := act G Δ U₀ W p q A₁ v
  map_add' := action_add N B F K F₀ D H M₁ hF G Δ U₀ W p q A₁ v
  map_zero' := by
    have h := action_add N B F K F₀ D H M₁ hF G Δ U₀ W p q A₁ v 0 0
    rw [add_zero] at h
    exact add_left_cancel ((add_zero _).trans h).symm

def actionPairing :
    ReducedCohomology B F G.thom (2 * (d : ℤ)) (d : ℤ) integerCoefficients →+
    (ReducedCohomology B F (smash W (representedPointed X)) p q A₁ →+
      ReducedCohomology B F (smash W G.thom) (p + 2 * (d : ℤ)) (q + (d : ℤ)) A₁) := by
  let f := actionHom N B F K F₀ D H M₁ hF G Δ U₀ W p q A₁
  have h (v w) : f (v + w) = f v + f w := by
    apply AddMonoidHom.ext
    intro u
    change act G Δ U₀ W p q A₁ (v + w) u =
      act G Δ U₀ W p q A₁ v u + act G Δ U₀ W p q A₁ w u
    unfold actionBy ReducedMotivicCohomologyModels.pullback
    rw [externalCup_add_right, Preadditive.comp_add]
  refine { toFun := f, map_add' := h, map_zero' := ?_ }
  have he := h 0 0
  rw [add_zero] at he
  exact add_left_cancel ((add_zero _).trans he).symm

local notation "pairing" => actionPairing N B F K F₀ D H M₁ hF

/- The constant two-point parameter identifies the degree-zero target of the
integer test with the unparameterised Thom group. -/
def testTarget :
    ReducedCohomology B F (smash pointedTwo G.thom) (0 + 2 * (d : ℤ)) (0 + (d : ℤ))
      integerCoefficients ≃+
    ReducedCohomology B F G.thom (2 * (d : ℤ)) (d : ℤ) integerCoefficients := by
  rw [zero_add, zero_add]
  let e := pb B F (insertTwo G.thom) (2 * (d : ℤ)) (d : ℤ) integerCoefficients
  exact AddEquiv.ofBijective (show _ →+ _ from {
    toFun := e
    map_zero' := by simp [e, ReducedMotivicCohomologyModels.pullback]
    map_add' := by intros; simp [e, ReducedMotivicCohomologyModels.pullback, Preadditive.comp_add]
  }) (pb_iso N B F _ _ _ _)

local notation "test" => fun (Y : SmoothScheme k) =>
  ReducedCohomology B F (smash pointedTwo (representedPointed Y)) 0 0 integerCoefficients

/- A single integral test detects the class up to sign. It suffices to know
primitivity after *some* further restriction. No injectivity of that restriction,
independence of frames, or extension of an equality of classes is required. -/
private theorem test_sign (v w : ReducedCohomology B F G.thom (2 * (d : ℤ)) (d : ℤ)
    integerCoefficients)
    (G' : BundleGeometry X' L d) (Δ' : BundleThomDiagonals G') (a : G'.thom ⟶ G.thom)
    (e : (test) X ≃+ ℤ) (e' : (test) X' ≃+ ℤ)
    (hw : Function.Bijective (act G Δ U₀ pointedTwo 0 0 integerCoefficients w))
    (hv : Function.Bijective (act G' Δ' U₀ pointedTwo 0 0 integerCoefficients
      (pb B F a (2 * (d : ℤ)) (d : ℤ) integerCoefficients v))) : v = w ∨ v = -w := by
  let f := pairing G Δ U₀ pointedTwo 0 0 integerCoefficients
  let g := pairing G' Δ' U₀ pointedTwo 0 0 integerCoefficients
  let c := ((AddEquiv.ofBijective (f w) hw).trans (testTarget N B F G)).symm.trans e
  obtain ⟨m, hm⟩ := generates_of_bijective e c f w hw v
  let w' := pb B F a (2 * (d : ℤ)) (d : ℤ) integerCoefficients w
  have hv' : pb B F a (2 * (d : ℤ)) (d : ℤ) integerCoefficients v = m • w' := by
    rw [hm]
    exact Preadditive.comp_zsmul _ _ _
  rw [hv'] at hv
  rcases unit_multiplier e' g w' m hv with rfl | rfl
  · exact .inl (by simpa using hm)
  · exact .inr (by simpa using hm)

private theorem action_of_sign
    (v w : ReducedCohomology B F G.thom (2 * (d : ℤ)) (d : ℤ) integerCoefficients)
    (he : v = w ∨ v = -w) (hw : Function.Bijective (act G Δ U₀ W p q A₁ w)) :
    Function.Bijective (act G Δ U₀ W p q A₁ v) := by
  rcases he with rfl | rfl
  · exact hw
  change Function.Bijective ((pairing G Δ U₀ W p q A₁) (-w))
  rw [map_neg]
  exact (Equiv.neg _).bijective.comp hw

/- A local piece remembers the bundle and the two maps to the ambient geometry.
The full piece is literal, without transport along the module pullback by the identity. -/
structure Piece (G : BundleGeometry X M d) where
  base : SmoothScheme k
  j : base ⟶ X
  moduleSheaf : base.scheme.left.Modules
  bundle : BundleGeometry base moduleSheaf d
  diagonal : BundleThomDiagonals bundle
  map : bundle.thom ⟶ G.thom

def fullPiece : Piece G := ⟨X, 𝟙 X, M, G, Δ, 𝟙 G.thom⟩

def pieceValue (Y : Piece G) :=
  pb B F Y.map (2 * (d : ℤ)) (d : ℤ) integerCoefficients t.value

def pieceAction (Y : Piece G) := actionHom N B F K F₀ D H M₁ hF Y.bundle Y.diagonal U₀ W p q A₁
  (pieceValue N B I Q F J Msec V T₀ G t Y)

local notation "vertical" => pieceAction N B I Q F J Msec V T₀ K F₀ D H M₁ hF G t U₀ W

/- A five-term window in the Mayer–Vietoris comparison. The two middle outer
terms use the intersection in consecutive degrees. -/
def MVWindow (U V UV Z : Piece G) :=
  Ladder ((vertical (p-1) q A₁ U).prodMap (vertical (p-1) q A₁ V))
    (vertical (p-1) q A₁ UV) (vertical p q A₁ Z)
    ((vertical p q A₁ U).prodMap (vertical p q A₁ V)) (vertical p q A₁ UV)

include J in
private theorem trivial_parameter_complex (Y : PointedSpaces (k := k))
    (hw : ∀ (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ), Subsingleton (vals n U W)) :
    IsZero ((reducedComplexFunctor F).obj (smash W Y)) := by
  have hz : IsZero ((reducedSimplicialFunctor F).obj (smash W Y)) := by
    apply (IsZero.iff_id_eq_zero _).2
    apply (J.adjunction.homEquiv _ _).injective
    apply smash_ext
    intro n U x y
    have hx : x = pt n U W := (hw n U).elim _ _
    rw [hx, smash_left_pt, pt, at_base, at_base]
  let e := Abelian.DoldKan.equivalence (A := NisModules (k := k))
  let L := (reducedSimplicialFunctor F).obj (smash W Y)
  have h0 : IsZero (e.functor.obj L) := by
    apply (IsZero.iff_id_eq_zero _).2
    obtain ⟨f, hf⟩ := e.functor.map_surjective (0 : e.functor.obj L ⟶ e.functor.obj L)
    rw [← hf, hz.eq_of_src f (𝟙 L), e.functor.map_id]
  exact (negativeEmbedding.extendFunctor (NisModules (k := k))).map_isZero h0

theorem thom_trivial_parameter
    (hw : ∀ (n : SimplexCategoryᵒᵖ) (U : (SmoothScheme k)ᵒᵖ), Subsingleton (vals n U W)) :
    Function.Bijective (thomAction N B I Q F J V T₀ K F₀ D H M₁ hF U₀ G Δ t W p q A₁) := by
  have hz (Y) := DerivedCategory.Q.map_isZero (trivial_parameter_complex Q F J W Y hw)
  exact ⟨fun _ _ _ => (hz (representedPointed X)).eq_of_src _ _,
    fun _ => ⟨0, (hz G.thom).eq_of_src _ _⟩⟩

theorem thom_empty [IsEmpty X.scheme.left] :
    Function.Bijective (thomAction N B I Q F J V T₀ K F₀ D H M₁ hF U₀ G Δ t W p q A₁) := by
  have hs := DerivedCategory.Q.map_isZero (empty_base_complex Q F J W X)
  have ht := DerivedCategory.Q.map_isZero (empty_thom_complex Q F J W G)
  exact ⟨fun _ _ _ => hs.eq_of_src _ _, fun _ => ⟨0, ht.eq_of_src _ _⟩⟩

/- The native boundary, without making any identification of the other weights. -/
theorem suspend_one (hSource : AffineSource) (Z : PointedSpaces (k := k))
    (u : ReducedCohomology B F Z p q A₁) :
    suspend 1 U₀ Z p q A₁ u =
      externalCup N B K F₀ D H F M₁ hF Z (affineThomSphere A 1) p q (2 * ((1 : ℕ) : ℤ))
        ((1 : ℕ) : ℤ) A₁ integerCoefficients A₁ (U₀.map A₁) u
        (by exact rankOneThomClass (T := T) (F := F) (N := N) (B := B) O R₀ C₀ L₀ Z₀) := by
  have he : affineOrientation N B I Q F J V T₀ 1 =
      rankOneThomClass (T := T) (F := F) (N := N) (B := B) O R₀ C₀ L₀ Z₀ := hSource.rankOne
  unfold affineSuspension
  rw [he]

/- A choice of geometric open restrictions. No orientation or cohomological condition
is imposed on its pieces. -/
structure OpenAtlas where
  part : X.scheme.left.Opens → Piece G
  full : part ⊤ = fullPiece G Δ
  range : ∀ U, Set.range (part U).j.left = (U : Set X.scheme.left)
  restricted : ∀ U, ∃ a : PairOver (part U).bundle G (part U).j,
    OpenPair a ∧ a.map = (part U).map
  trivialize : ∀ (U V : X.scheme.left.Opens), U ≤ V →
    Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ CurveVectorBundles.trivialBundle V d) →
    Nonempty ((part U).moduleSheaf ≅
      SheafOfModules.free (R := (part U).base.scheme.left.ringCatSheaf) (Fin d))

open Restriction

/- Every actual open subset gives a piece, with its original Thom quotient map. -/
def openPiece (U : X.scheme.left.Opens) : Piece G := by
  let j := incl X U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  exact ⟨_, j, _, restricted G j, native_bundle_thom_diagonals k _ _ d (restricted G j),
    (restrictionMap G j).map⟩

theorem openPiece_spec (U : X.scheme.left.Opens) :
    Set.range (openPiece G U).j.left = (U : Set X.scheme.left) ∧
    (∃ a : PairOver (openPiece G U).bundle G (openPiece G U).j,
      OpenPair a ∧ a.map = (openPiece G U).map) ∧
    (∀ V' : X.scheme.left.Opens, U ≤ V' →
      Nonempty ((Scheme.Modules.pullback V'.ι).obj M ≅ CurveVectorBundles.trivialBundle V' d) →
      Nonempty ((openPiece G U).moduleSheaf ≅
        SheafOfModules.free (R := (openPiece G U).base.scheme.left.ringCatSheaf) (Fin d))) := by
  let j := incl X U.ι
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion U.ι)
  refine ⟨U.range_ι, ⟨restrictionMap G j, restriction_open G j, rfl⟩, ?_⟩
  intro V' h hV
  exact frame_over U.ι V' (by rw [U.range_ι]; exact h) hV

omit [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)] in
theorem fullPiece_spec : ∃ a : PairOver G G (𝟙 X), OpenPair a ∧ a.map = 𝟙 G.thom := by
  let a : PairOver G G (𝟙 X) := ⟨𝟙 _, by simp, 𝟙 _, by simp⟩
  refine ⟨a, ?_, ?_⟩
  · have hr {S : SmoothScheme k} : Set.range (𝟙 S.scheme.left) = Set.univ := Set.range_id
    exact ⟨inferInstanceAs (IsOpenImmersion (𝟙 X.scheme.left)),
      inferInstanceAs (IsOpenImmersion (𝟙 G.smoothTotal.scheme.left)),
      inferInstanceAs (IsOpenImmersion (𝟙 G.complement.scheme.left)),
      by erw [hr (S := X)]; exact hr (S := G.smoothTotal),
          by erw [hr (S := X)]; exact hr (S := G.complement)⟩
  · apply PairOver.ext_on_total
    rw [PairOver.after_quotient]
    have hi : (representedMap a.total).right = 𝟙 (representedPointed G.smoothTotal).right := by
      ext U n x
      change Option (ULift.{1} (U.unop ⟶ G.smoothTotal)) at x
      cases x with
      | none => rfl
      | some v =>
        change some (ULift.up (v.down ≫ 𝟙 G.smoothTotal)) = some v
        rw [Category.comp_id]
    rw [hi, Category.id_comp]
    exact (Category.comp_id _).symm

/- The geometric atlas exists without any world-level assumptions on cohomology. -/
def actualAtlas : OpenAtlas G Δ := by
  classical
  let Y := fun U : X.scheme.left.Opens => if U = ⊤ then fullPiece G Δ else openPiece G U
  refine ⟨Y, ite_eq_left rfl, ?_, ?_, ?_⟩
  · intro U
    dsimp only [Y]
    by_cases he : U = ⊤
    · subst U
      exact (congrArg (fun b : Piece G => Set.range b.j.left)
        (show Y ⊤ = fullPiece G Δ from ite_eq_left rfl)).trans Set.range_id
    · exact (congrArg (fun b : Piece G => Set.range b.j.left)
        (show Y U = openPiece G U from ite_eq_right he)).trans (openPiece_spec G U).1
  · intro U
    dsimp only [Y]
    by_cases he : U = ⊤
    · rw [ite_eq_left he]; exact fullPiece_spec G
    · rw [ite_eq_right he]; exact (openPiece_spec G U).2.1
  · intro U V' h hV
    let Triv (b : Piece G) := Nonempty (b.moduleSheaf ≅
      SheafOfModules.free (R := b.base.scheme.left.ringCatSheaf) (Fin d))
    change Triv (Y U)
    by_cases he : U = ⊤
    · rw [show Y U = fullPiece G Δ from ite_eq_left he]
      subst U
      have hs : Set.range (𝟙 X.scheme.left) ⊆ V' := fun _ _ => h (by simp)
      exact ⟨(Scheme.Modules.pullbackId X.scheme.left).symm.app M ≪≫
        (frame_over (𝟙 X.scheme.left) V' hs hV).some⟩
    · rw [show Y U = openPiece G U from ite_eq_right he]
      exact (openPiece_spec G U).2.2 _ h hV

variable (aa : OpenAtlas G Δ)

omit [N.functor.Additive] [∀ H, (N.functor.obj H).Additive] in
/- A frame supplied by generic normalization on a different open can be used on
a smaller overlap. The map back to the first piece need not respect its frame. -/
private theorem shrink_generic (U V' : X.scheme.left.Opens) (hUV : U ≤ V')
    (hV : Nonempty ((Scheme.Modules.pullback V'.ι).obj M ≅ CurveVectorBundles.trivialBundle V' d))
    (z : irreducibleComponents X.scheme.left) (hz : z.property.1.genericPoint ∈ U) :
    ∃ (O : X.scheme.left.Opens) (a : (aa.part O).bundle.thom ⟶ (aa.part U).bundle.thom),
      O ≤ U ∧ O ≠ ⊥ ∧
      ∃ (φ : (aa.part O).moduleSheaf ≅
          SheafOfModules.free (R := (aa.part O).base.scheme.left.ringCatSheaf) (Fin d))
        (cφ : FrameComplementMap A (aa.part O).bundle φ),
      pb B F a (2 * (d : ℤ)) (d : ℤ) integerCoefficients
        (pieceValue N B I Q F J Msec V T₀ G t (aa.part U)) =
      pb B F (frameThomMap A (aa.part O).bundle φ cφ) (2 * (d : ℤ)) (d : ℤ) integerCoefficients
        (affineOrientation N B I Q F J V T₀ d) := by
  obtain ⟨Y, j, hj, hgen, G', c, ψ, cψ, hv⟩ := t.genericNormalization z
  let O : X.scheme.left.Opens := U ⊓ j.left.opensRange
  have hO : O ≤ U := inf_le_left
  have hn : O ≠ ⊥ := by
    have hm : z.property.1.genericPoint ∈ O := ⟨hz, hgen⟩
    rintro he; rw [he] at hm; exact hm
  obtain ⟨φ⟩ := aa.trivialize O V' (hO.trans hUV) hV
  let cφ := native_frame_complement k P A _ _ d (aa.part O).bundle φ
  obtain ⟨f, hf⟩ := factor_open (aa.part O).j j hj (by rw [aa.range]; exact inf_le_right)
  obtain ⟨r, hr⟩ := PairOver.transport_exists A φ ψ (aa.part O).bundle G' f cφ cψ
  obtain ⟨b, hb, he⟩ := aa.restricted U
  let m := PairOver.ofModule (𝟙 _) c
  obtain ⟨a, ha⟩ := hb.lift (r.comp m) (by rw [hf, aa.range, aa.range]; exact hO)
  refine ⟨O, a, hO, hn, φ, cφ, ?_⟩
  unfold pieceValue
  rw [pb_comp, ← he, ha, PairOver.map_comp, ← pb_comp]
  change pb B F r.map _ _ _
    (pb B F (thomMap G' G j (𝟙 _) c) _ _ _ t.value) = _
  rw [hv, pb_comp, hr]

private theorem framed_operator
    (φ : M ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin d))
    (cφ : FrameComplementMap A G φ)
    (hs : Function.Bijective (suspend d U₀ (smash W (representedPointed X)) p q A₁)) :
    Function.Bijective (act G Δ U₀ W p q A₁
      (pb B F (frameThomMap A G φ cφ) (2 * (d : ℤ)) (d : ℤ) integerCoefficients
        (affineOrientation N B I Q F J V T₀ d))) := by
  have hc := frameCoordinates_of_bijective A G φ cφ (Coordinates.frame_bijective A G φ)
  have := framedQuotient_iso A G Δ W φ cφ hc
  rw [funext (framed_action N B I Q F J Msec V T₀ K F₀ D H M₁ hF G Δ U₀ W p q A₁ φ cφ)]
  exact (pb_iso N B F (framedQuotient A G Δ W φ cφ) _ _ A₁).comp hs

/- Alternate gluing route: an integral test on a nonempty overlap detects a unit
multiplier on the whole chart. No global extension of the normalization is used. -/
private theorem thom_of_unit_test
    (hs : ∀ (Z : PointedSpaces (k := k)) (r : ℤ), Function.Bijective (suspend d U₀ Z r q A₁))
    (hs₀ : ∀ Z : PointedSpaces (k := k),
        Function.Bijective (suspend d U₀ Z 0 0 integerCoefficients))
    (htest : ∀ U : X.scheme.left.Opens, U ≠ ⊥ → ∀ z : irreducibleComponents X.scheme.left,
      (U : Set X.scheme.left) ⊆ z.val → Nonempty ((test) (aa.part U).base ≃+ ℤ))
    (mv : ∀ (U V' : X.scheme.left.Opens) (r : ℤ),
      Nonempty (MVWindow N B I Q F J Msec V T₀ K F₀ D H M₁ hF G t U₀ W r q A₁
        (aa.part U) (aa.part V') (aa.part (U ⊓ V')) (aa.part (U ⊔ V')))) :
    Function.Bijective (thomAction N B I Q F J V T₀ K F₀ D H M₁ hF U₀ G Δ t W p q A₁) := by
  let Good := fun U => ∀ r : ℤ, Function.Bijective (vertical r q A₁ (aa.part U))
  have empty : Good ⊥ := by
    have : IsEmpty (aa.part ⊥).base.scheme.left := by
      refine ⟨fun x => ?_⟩
      have hx := Set.mem_range_self (f := (aa.part ⊥).j.left) x
      rw [aa.range] at hx
      exact hx
    have h₁ := DerivedCategory.Q.map_isZero (empty_base_complex Q F J W (aa.part ⊥).base)
    have h₂ := DerivedCategory.Q.map_isZero (empty_thom_complex Q F J W (aa.part ⊥).bundle)
    exact fun r => ⟨fun _ _ _ => h₁.eq_of_src _ _, fun _ => ⟨0, h₂.eq_of_src _ _⟩⟩
  have localGood (U V' : X.scheme.left.Opens) (hu : U ≤ V')
      (hV : Nonempty ((Scheme.Modules.pullback V'.ι).obj M ≅ CurveVectorBundles.trivialBundle V' d))
      (z : irreducibleComponents X.scheme.left) (hz : (U : Set X.scheme.left) ⊆ z.val) :
          Good U := by
    by_cases hn : U = ⊥
    · exact hn.symm ▸ empty
    obtain ⟨φ⟩ := aa.trivialize U V' hu hV
    let cφ := native_frame_complement k P A _ _ d (aa.part U).bundle φ
    obtain ⟨O, a, hO, hnO, ψ, cψ, he⟩ :=
      shrink_generic N B I Q F J Msec V T₀ G Δ t aa U V' hu hV z (generic_in_subopen z U hz hn)
    obtain ⟨e⟩ := htest U hn z hz
    obtain ⟨e'⟩ := htest O hnO z ((show (O : Set X.scheme.left) ⊆ U from hO).trans hz)
    have h₁ := framed_operator N B I Q F J Msec V T₀ K F₀ D H M₁ hF _ (aa.part U).diagonal
      U₀ pointedTwo 0 0 integerCoefficients φ cφ (hs₀ _)
    have h₂ := framed_operator N B I Q F J Msec V T₀ K F₀ D H M₁ hF _ (aa.part O).diagonal
      U₀ pointedTwo 0 0 integerCoefficients ψ cψ (hs₀ _)
    rw [← he] at h₂
    have sign := test_sign N B F K F₀ D H M₁ hF _ (aa.part U).diagonal U₀ _ _
      _ (aa.part O).diagonal a e e' h₁ h₂
    intro r
    exact action_of_sign N B F K F₀ D H M₁ hF _ (aa.part U).diagonal U₀ W r q A₁ _ _ sign
      (framed_operator N B I Q F J Msec V T₀ K F₀ D H M₁ hF _ (aa.part U).diagonal
        U₀ W r q A₁ φ cφ (hs _ r))
  have ht : Good ⊤ := by
    apply finite_gluing Good empty
    · intro x
      obtain ⟨V', hx, hV⟩ := G.locallyFree x
      let z : irreducibleComponents X.scheme.left :=
        ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
      let O : X.scheme.left.Opens := ⟨z.val, component_open G₀ (X := X) z⟩
      refine ⟨V' ⊓ O, ⟨hx, mem_irreducibleComponent⟩, ?_⟩
      intro U hu
      exact localGood U V' (hu.trans inf_le_left) hV z (show U ≤ O from hu.trans inf_le_right)
    · intro U V' hu hv hi r
      obtain ⟨L⟩ := mv U V' r
      exact L.middle ((hu _).prodMap (hv _)) (hi _) ((hu _).prodMap (hv _)) (hi _)
  have ht' := ht p
  rw [aa.full] at ht'
  have he : pieceValue N B I Q F J Msec V T₀ G t (fullPiece G Δ) = t.value := by
    simp [pieceValue, fullPiece, ReducedMotivicCohomologyModels.pullback]
  unfold pieceAction at ht'
  rw [he] at ht'
  exact ht'

omit [N.functor.Additive] [∀ H, (N.functor.obj H).Additive] in
private theorem test_of_weight_zero (U : X.scheme.left.Opens) (hn : U ≠ ⊥)
    (z : irreducibleComponents X.scheme.left) (hz : (U : Set X.scheme.left) ⊆ z.val)
    (h₀ : ∀ Y : SmoothScheme k, IrreducibleSpace Y.scheme.left →
      Nonempty (ReducedCohomology B F (representedPointed Y) 0 0 integerCoefficients ≃+ ℤ)) :
    Nonempty ((test) (aa.part U).base ≃+ ℤ) := by
  let Y := (aa.part U).base
  let j := (aa.part U).j.left
  have hr : Set.range j = (U : Set X.scheme.left) := aa.range U
  have ho : IsOpenImmersion j := (aa.restricted U).choose_spec.1.baseOpen
  have hy : IrreducibleSpace Y.scheme.left := by
    apply (irreducibleSpace_def _).2
    have he : (⊤ : Set Y.scheme.left) = j ⁻¹' z.val := by
      refine Set.Subset.antisymm ?_ (Set.subset_univ _)
      intro x _
      exact hz (hr ▸ Set.mem_range_self (f := j) x)
    rw [he]
    have hg := generic_in_subopen z U hz hn
    exact z.property.1.preimage j.isOpenEmbedding ⟨_, hz hg, hr.symm ▸ hg⟩
  let f : (test) Y →+ ReducedCohomology B F (representedPointed Y) 0 0 integerCoefficients := {
    toFun := pb B F (insertTwo _) 0 0 integerCoefficients
    map_zero' := by simp [ReducedMotivicCohomologyModels.pullback]
    map_add' := by intros; simp [ReducedMotivicCohomologyModels.pullback, Preadditive.comp_add] }
  exact ⟨(AddEquiv.ofBijective f (pb_iso N B F (insertTwo _) 0 0 integerCoefficients)).trans
    (h₀ Y hy).some⟩

/- No extension of a chosen generic frame or class is needed in this version. -/
def IntegralTestInputs : Prop :=
  (∀ (Z : PointedSpaces (k := k)) (r : ℤ), Function.Bijective (suspend d U₀ Z r q A₁)) ∧
  (∀ Z : PointedSpaces (k := k), Function.Bijective (suspend d U₀ Z 0 0 integerCoefficients)) ∧
  (∀ Y : SmoothScheme k, IrreducibleSpace Y.scheme.left →
    Nonempty (ReducedCohomology B F (representedPointed Y) 0 0 integerCoefficients ≃+ ℤ)) ∧
  ∀ (U V' : X.scheme.left.Opens) (r : ℤ),
    let Y := (actualAtlas G Δ).part
    Nonempty (MVWindow N B I Q F J Msec V T₀ K F₀ D H M₁ hF G t U₀ W r q A₁
      (Y U) (Y V') (Y (U ⊓ V')) (Y (U ⊔ V')))

theorem of_integral_test
    (h : IntegralTestInputs N B I Q F J Msec V T₀ K F₀ D H M₁ hF G Δ t U₀ W q A₁) :
    Function.Bijective (thomAction N B I Q F J V T₀ K F₀ D H M₁ hF U₀ G Δ t W p q A₁) := by
  obtain ⟨hs, hs₀, h₀, hm⟩ := h
  exact thom_of_unit_test N B I Q F J Msec V T₀ K F₀ D H M₁ hF G Δ t U₀ W p q A₁
    (actualAtlas G Δ) hs hs₀ (fun U hn z hz =>
      test_of_weight_zero N B F G Δ (actualAtlas G Δ) U hn z hz h₀) hm

end

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal
