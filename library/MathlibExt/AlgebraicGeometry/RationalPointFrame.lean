/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MeasuredLinePointHeights
import MathlibExt.AlgebraicGeometry.HermitianLinePullback
import MathlibExt.AlgebraicGeometry.MetrizedLineOperationModels
import MathlibExt.AlgebraicGeometry.PlaceLineGenerator
import MathlibExt.AlgebraicGeometry.PointSectionCoordinates

/-!
# Rational point frames

Given a field with an adelic structure, a scheme over the field, a line bundle, and
a rational point, we construct a basis of the pullback fibre at that point. At each
place we give a valued point on the base change projecting to the original scheme
point and an injection into its completed fibre, semilinear for the completed scalar
map. For every section on an open containing the rational point, this injection sends
the point section to the evaluation of the base-changed section at the valued point.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MeasuredLinePointHeights

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open PlacewiseMetrizedLineModels GenericSectionMaps ValuedLineFibres
open CoherentCurveLinearSeries RationalAdelicModelMetrics

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  (L : X.left.Modules) (x : BasePoint (K := K) ⟶ X) (v : A.places)

/-- Lift the rational point along the place embedding by `pullback.lift`. -/
private def liftAt : BasePoint (K := A.completion v) ⟶ placeScheme A X v :=
  Over.homMk (pullback.lift (Spec.map (CommRingCat.ofHom (A.embedding v)) ≫ x.left) (𝟙 _)
    (by rw [Category.assoc, show x.left ≫ X.hom = 𝟙 _ from x.w]; simp)) (by
      apply pullback.lift_snd)

/-- The point of a normed field with its norm transported by the residue isomorphism. -/
private def fieldPoint (E : Type) [NormedField E] : Point E (BasePoint (K := E)) where
  schemePoint := IsLocalRing.closedPoint E
  absoluteValue := (NormedField.toAbsoluteValue E).comp
    (Scheme.Spec.residueFieldIsoOfField (IsLocalRing.closedPoint E)).hom.hom.injective
  extends_norm a := by
    let u := Scheme.Spec.residueFieldIsoOfField (IsLocalRing.closedPoint E)
    have he : BerkovichAnalytification.scalarMap E (BasePoint (K := E))
        (IsLocalRing.closedPoint E) = u.inv.hom := by
      unfold BerkovichAnalytification.scalarMap u BasePoint
      simp [Scheme.Spec.residueFieldIsoOfField_inv]
    rw [he]
    change ‖u.hom (u.inv a)‖ = ‖a‖
    rw [Iso.inv_hom_id_apply]

/-- Push the norm along the lifted point using `MetrizedLineOperationModels.mapPoint`. -/
private def pointAt : Point (A.completion v) (placeScheme A X v) :=
  MetrizedLineOperationModels.mapPoint _ _ (liftAt A X x v) (fieldPoint _)

/-- The first projection recovers the original point by `pullback.lift_fst`. -/
private lemma pointAt_projection :
    placeProjection A X v (pointAt A X x v).schemePoint = x.left (IsLocalRing.closedPoint K) := by
  have he : (liftAt A X x v).left ≫ placeProjection A X v =
      Spec.map (CommRingCat.ofHom (A.embedding v)) ≫ x.left := by apply pullback.lift_fst
  let y := IsLocalRing.closedPoint (A.completion v)
  change ((liftAt A X x v).left ≫ placeProjection A X v) y = _
  rw [he, Scheme.Hom.comp_apply]
  let : Subsingleton (BasePoint (K := K)).left := inferInstanceAs (Subsingleton (Spec (.of K)))
  exact congrArg x.left (Subsingleton.elim _ _)

/-- The two pullbacks of a regular function agree by `Scheme.Hom.appLE_comp_appLE` and
`Scheme.ΓSpecIso_inv_naturality` applied to the base-change square. -/
private lemma liftAt_function {W : X.left.Opens} (hw : ⊤ ≤ x.left ⁻¹ᵁ W)
    (h : ⊤ ≤ (liftAt A X x v).left ⁻¹ᵁ (placeProjection A X v ⁻¹ᵁ W)) (a : Γ(X.left,W)) :
    (liftAt A X x v).left.appLE (placeProjection A X v ⁻¹ᵁ W) ⊤ h
        ((placeProjection A X v).app W a) =
      (Scheme.ΓSpecIso (.of (A.completion v))).inv
        (A.embedding v ((Scheme.ΓSpecIso (.of K)).hom (x.left.appLE W ⊤ hw a))) := by
  let g := (liftAt A X x v).left
  let f := placeProjection A X v
  let b := CommRingCat.ofHom (A.embedding v)
  have he : g ≫ f = Spec.map b ≫ x.left := by apply pullback.lift_fst
  change ⊤ ≤ (g ≫ f) ⁻¹ᵁ W at h
  have e : (g ≫ f).appLE W ⊤ h = (Spec.map b ≫ x.left).appLE W ⊤ (fun _ _ ↦ hw trivial) := by
    revert h
    rw [he]
    exact fun _ ↦ rfl
  rw [Scheme.Hom.comp_appLE, ← Scheme.Hom.appLE_comp_appLE _ _ W ⊤ ⊤ hw le_rfl] at e
  have et := ConcreteCategory.congr_hom e a
  refine et.trans ?_
  let z := x.left.appLE W ⊤ hw a
  have en := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality b)
    ((Scheme.ΓSpecIso (.of K)).hom z)
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply, Iso.hom_inv_id_apply] at en
  exact (ConcreteCategory.congr_hom ((Spec.map b).appLE_eq_app (U := ⊤)) z).trans en.symm

/-- Compare the two scalar maps after applying the injective residue map of the lift.
Use `BerkovichAnalytification.scalarMap_naturality` and `Scheme.evaluation_naturality_apply`. -/
private lemma scalar_evaluation {W : X.left.Opens} (hw : ⊤ ≤ x.left ⁻¹ᵁ W)
    (a : Γ(X.left,W))
    (hp : (pointAt A X x v).schemePoint ∈ placeProjection A X v ⁻¹ᵁ W) :
    completedScalars A X v (pointAt A X x v)
        ((Scheme.ΓSpecIso (.of K)).hom (x.left.appLE W ⊤ hw a)) =
      completionUnit _ _ (pointAt A X x v)
        ((placeScheme A X v).left.evaluation _ _ hp ((placeProjection A X v).app W a)) := by
  let g := liftAt A X x v
  let f := placeProjection A X v
  let y := IsLocalRing.closedPoint (A.completion v)
  let T := (BasePoint (K := A.completion v)).left
  let z := (Scheme.ΓSpecIso (.of K)).hom (x.left.appLE W ⊤ hw a)
  have h : ⊤ ≤ g.left ⁻¹ᵁ (f ⁻¹ᵁ W) :=
    (Scheme.preimage_eq_top_of_closedPoint_mem g.left hp).ge
  apply congrArg (completionUnit _ _ (pointAt A X x v))
  apply (g.left.residueFieldMap y).hom.injective
  refine (BerkovichAnalytification.scalarMap_naturality g y (A.embedding v z)).trans ?_
  refine Eq.trans ?_ (Scheme.evaluation_naturality_apply g.left y hp (f.app W a)).symm
  change T.Γevaluation y ((Scheme.ΓSpecIso (.of (A.completion v))).inv (A.embedding v z)) = _
  refine (congrArg (T.Γevaluation y) (liftAt_function A X x v hw h a).symm).trans ?_
  exact congrArg (T.residue y) (T.presheaf.germ_res_apply (homOfLE h) y trivial
    (g.left.app (f ⁻¹ᵁ W) (f.app W a)))

/-- Restrict scalars along the inverse `Scheme.ΓSpecIso` in `Scheme.Modules.IsFrameOn.bijective`. -/
private lemma span_pointSection {U : X.left.Opens} {s : Γ(L,U)}
    (hu : x.left (IsLocalRing.closedPoint K) ∈ U)
    (hs : Scheme.Modules.IsFrameOn (localPullbackSection x.left L U ⊤
      (Scheme.preimage_eq_top_of_closedPoint_mem x.left hu).ge s) ⊤) :
    Function.Bijective (LinearMap.toSpanSingleton K (AlgebraicFibre X L x)
      (pointSection X L x U s hu)) := by
  have hb := hs.bijective le_rfl le_rfl
  let N := (Scheme.Modules.pullback x.left).obj L
  let u : Γ(N,⊤) := pointSection X L x U s hu
  have he := ConcreteCategory.congr_hom (N.presheaf.map_id (op ⊤)) u
  have eq : (fun a : K ↦ (Scheme.ΓSpecIso (.of K)).inv a •
      N.presheaf.map (𝟙 (op ⊤)) u) =
      ⇑(LinearMap.toSpanSingleton K (AlgebraicFibre X L x) (pointSection X L x U s hu)) := by
    funext a
    exact congrArg (fun t : Γ(N,⊤) ↦ (Scheme.ΓSpecIso (.of K)).inv a • t) he
  rw [← eq]
  exact hb.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv)

/-- Pull a coefficient on a common open back to the point by
`localPullbackSection_smul_of_restrict`, writing the result in the ground field. -/
private lemma point_relation {U V W : X.left.Opens} (i : W ≤ U) (j : W ≤ V)
    (s : Γ(L,U)) (t : Γ(L,V)) (a : Γ(X.left,W))
    (ha : a • L.presheaf.map (homOfLE i).op s = L.presheaf.map (homOfLE j).op t)
    (hw : x.left (IsLocalRing.closedPoint K) ∈ W) :
    (Scheme.ΓSpecIso (.of K)).hom
        (x.left.appLE W ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem x.left hw).ge a) •
        pointSection X L x U s (i hw) =
      pointSection X L x V t (j hw) := by
  have h := (Scheme.preimage_eq_top_of_closedPoint_mem x.left hw).ge
  let z := x.left.appLE W ⊤ h a
  have e := localPullbackSection_smul_of_restrict x.left (M := L) i j s t a ha le_rfl le_rfl
    (Scheme.preimage_eq_top_of_closedPoint_mem x.left (i hw)).ge
    (Scheme.preimage_eq_top_of_closedPoint_mem x.left (j hw)).ge h
  let N := (Scheme.Modules.pullback x.left).obj L
  let u : Γ(N,⊤) := pointSection X L x U s (i hw)
  let w : Γ(N,⊤) := pointSection X L x V t (j hw)
  have e₁ := ConcreteCategory.congr_hom (N.presheaf.map_id (op ⊤)) u
  have e₂ := ConcreteCategory.congr_hom (N.presheaf.map_id (op ⊤)) w
  have e₃ : (Scheme.ΓSpecIso (.of K)).inv ((Scheme.ΓSpecIso (.of K)).hom z) = z :=
    Iso.hom_inv_id_apply _ _
  exact (congrArg₂ (fun r : Γ((BasePoint (K := K)).left,⊤) ↦ fun b : Γ(N,⊤) ↦ r • b)
    e₃ e₁.symm).trans (e.trans e₂)

open WantedExt.AlgebraicGeometry.HermitianModels (scaled_value)

/-- Evaluate a scalar relation on a common neighborhood of the rational point after
base change to a place, using the completed image of the coefficient at the point. -/
private lemma place_relation {U V W : X.left.Opens} (i : W ≤ U) (j : W ≤ V)
    (s : Γ(L,U)) (t : Γ(L,V)) (a : Γ(X.left,W))
    (ha : a • L.presheaf.map (homOfLE i).op s = L.presheaf.map (homOfLE j).op t)
    (hw : x.left (IsLocalRing.closedPoint K) ∈ W)
    (hp : (pointAt A X x v).schemePoint ∈ placeProjection A X v ⁻¹ᵁ W) :
    completedScalars A X v (pointAt A X x v)
        ((Scheme.ΓSpecIso (.of K)).hom
          (x.left.appLE W ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem x.left hw).ge a)) •
        evaluateSection _ _ _ (placeSection U s v) (pointAt A X x v) (i hp) =
      evaluateSection _ _ _ (placeSection V t v) (pointAt A X x v) (j hp) := by
  let f := placeProjection A X v
  let i' : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ U := fun _ hy ↦ i hy
  let j' : f ⁻¹ᵁ W ≤ f ⁻¹ᵁ V := fun _ hy ↦ j hy
  have e := localPullbackSection_smul_of_restrict f (M := L) i j s t a ha i' j'
    le_rfl le_rfl le_rfl
  rw [Scheme.Hom.appLE_eq_app] at e
  rw [scalar_evaluation A X x v _ _ hp]
  exact (scaled_value i' j' (placeSection U s v) (placeSection V t v) (f.app W a) e
    (pointAt A X x v) hp).symm

end MathlibExt.AlgebraicGeometry.MeasuredLinePointHeights

namespace WantedExt.AlgebraicGeometry.MeasuredLinePointHeights

open CategoryTheory _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.MeasuredLinePointHeights
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

/-- The scheme-point pullback fibre has its actual basis and source-normalized place vectors. -/
public def rationalPointFrame {K : Type} [Field K] (A : AdelicField K)
    (X : Over (Spec (.of K))) (L : X.left.Modules) (hL : IsLineBundle L)
    (x : BasePoint (K := K) ⟶ X) : PointFrame A X L x := by
  have H :=
    MathlibExt.AlgebraicGeometry.exists_frame_pullbacks L hL (x.left (IsLocalRing.closedPoint K))
  let U := H.choose
  have hu := H.choose_spec.choose
  let s := H.choose_spec.choose_spec.choose
  obtain ⟨hs, pull⟩ := H.choose_spec.choose_spec.choose_spec
  let u := pointSection X L x U s hu
  let b := LinearMap.toSpanSingleton K (AlgebraicFibre X L x) u
  let c := (LinearEquiv.ofBijective b
    (span_pointSection X L x hu
      (pull x.left ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem x.left hu).ge))).symm
  let p := pointAt A X x
  have hp (v : A.places) : (p v).schemePoint ∈ placeProjection A X v ⁻¹ᵁ U := by
    change placeProjection A X v (pointAt A X x v).schemePoint ∈ U
    rwa [pointAt_projection]
  let w (v : A.places) := MathlibExt.AlgebraicGeometry.ValuedLineFibres.evaluateSection _ _ _
    (MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics.placeSection U s v) (p v) (hp v)
  let r (v : A.places) := completedScalars A X v (p v)
  refine {
    basis := (Module.Basis.singleton Unit K).map c.symm
    point := p
    scheme_normalized := pointAt_projection A X x
    vector := fun v ↦ (LinearMap.toSpanSingleton _ _ (w v)).comp
      ((r v).toSemilinearMap.comp c.toLinearMap)
    injective := ?_
    section_normalized := ?_ }
  · intro v
    have hw : w v ≠ 0 :=
      MathlibExt.AlgebraicGeometry.ValuedLineFibres.evaluateSection_ne_zero_of_isFrameOn
        (pull (placeProjection A X v) _ le_rfl) (p v) (hp v)
    exact (smul_left_injective _ hw).comp ((r v).injective.comp c.injective)
  · intro V t hv v
    let W := U ⊓ V
    have hW : x.left (IsLocalRing.closedPoint K) ∈ W := ⟨hu, hv⟩
    obtain ⟨a, ha, _⟩ := hs.existsUnique (W := W) inf_le_left inf_le_left
      (L.presheaf.map (homOfLE inf_le_right).op t)
    let d := (Scheme.ΓSpecIso (.of K)).hom
      (x.left.appLE W ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem x.left hW).ge a)
    have hd : c (pointSection X L x V t hv) = d := by
      apply c.symm.injective
      rw [c.symm_apply_apply]
      exact (point_relation X L x inf_le_left inf_le_right s t a ha hW).symm
    change r v (c (pointSection X L x V t hv)) • w v = _
    rw [hd]
    apply place_relation A X L x v inf_le_left inf_le_right s t a ha hW
    change placeProjection A X v (pointAt A X x v).schemePoint ∈ W
    rwa [pointAt_projection]

end WantedExt.AlgebraicGeometry.MeasuredLinePointHeights
