/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.FixedParameterLambdaModuli
import MathlibExt.AlgebraicGeometry.ScalingParameterTheory

/-!
# The framed and coarse fibres of the Hodge moduli spaces

The comparison with fixed-parameter moduli is normalized on all test schemes and
is compatible with the quotient maps.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open MathlibExt.AlgebraicGeometry
open PerverseSheaves ComplexAnalytification CompactSupportBetti ProperBettiFunctoriality
open RelativeFramedLambdaFamilies RelativeLambdaPullbackSystems AdmissibleRelativeLambdaFamilies
open FramedLambdaFamilyFunctor ProjectiveLineSystems BettiCharacteristicClasses
open GeneralLinearFrameSchemes HodgeModuliSchemes FixedParameterLambdaModuli

private theorem parameterValue_const (S : ComplexScheme) (a : ℂ) :
    parameterValue (toUnit S ≫ complexParameterPoint a) = scalarParameter S a := by
  let v := CommRingCat.ofHom (Polynomial.evalRingHom a)
  have h : (toUnit S ≫ complexParameterPoint a).left = S.hom ≫ Spec.map v := by
    change (toUnit S).left ≫ scalarBase.hom ≫ Spec.map v = _
    rw [← Category.assoc, Over.w]
  unfold parameterValue
  rw [h]
  change ((Scheme.ΓSpecIso _).inv ≫ (S.hom ≫ Spec.map v).appTop).hom Polynomial.X = _
  rw [Scheme.Hom.comp_appTop, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  change CoherentCurveLinearSeries.globalScalarMap S.hom (Polynomial.eval a Polynomial.X) = _
  rw [Polynomial.eval_X]
  rfl

section BaseChange

variable {Y Z S : ComplexScheme} (p : Y ⟶ parameterLine) (c : scalarBase ⟶ parameterLine)

private abbrev base (p : Y ⟶ parameterLine) (c : scalarBase ⟶ parameterLine) : ComplexScheme :=
  baseObject Y p scalarBase c

private def fibreIso : fibre Y p c ≅ base p c :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ pullback.snd p.left c.left = pullback.snd p.left c.left ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

private def inclusion : base p c ⟶ Y := (fibreIso p c).inv ≫ fibreInclusion Y p c

private theorem inclusion_left : (inclusion p c).left = pullback.fst p.left c.left :=
  Category.id_comp _

private theorem inclusion_ext {f g : S ⟶ base p c}
    (h : f ≫ inclusion p c = g ≫ inclusion p c) : f = g := by
  ext1
  apply pullback.hom_ext
  · rw [← inclusion_left]
    exact congrArg Over.Hom.left h
  · exact (Over.w f).trans (Over.w g).symm

private theorem toUnit_left (S : ComplexScheme) : (toUnit S).left = S.hom :=
  (Category.comp_id _).symm.trans (Over.w (toUnit S))

private theorem inclusion_parameter (f : S ⟶ base p c) :
    (f ≫ inclusion p c) ≫ p = toUnit S ≫ c := by
  ext1
  change (f.left ≫ (inclusion p c).left) ≫ p.left = (toUnit S).left ≫ c.left
  erw [toUnit_left, inclusion_left, Category.assoc, pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ c.left) (Over.w f)

private theorem exists_lift (f : S ⟶ Y) (h : f ≫ p = toUnit S ≫ c) :
    ∃ g : S ⟶ base p c, g ≫ inclusion p c = f := by
  refine ⟨Over.homMk (pullback.lift f.left (toUnit S).left (congrArg Over.Hom.left h))
    ((pullback.lift_snd _ _ _).trans (toUnit_left S)), ?_⟩
  ext1
  rw [Over.comp_left, inclusion_left]
  exact pullback.lift_fst _ _ _

private theorem baseMap_inclusion (q : Z ⟶ parameterLine) (f : Y ⟶ Z) (hf : f ≫ q = p) :
    baseMap p q f hf scalarBase c ≫ inclusion q c = inclusion p c ≫ f := by
  ext1
  change (baseMap p q f hf scalarBase c).left ≫ (inclusion q c).left =
    (inclusion p c).left ≫ f.left
  rw [inclusion_left, inclusion_left]
  exact pullback.lift_fst _ _ _

end BaseChange

-- Compare the two coequalizers using the equivariant framed comparison.
private def quotientComparison {G Y Z M N : ComplexScheme}
    {p : Y ⟶ parameterLine} {r : M ⟶ parameterLine} {c : scalarBase ⟶ parameterLine}
    (e : Z ≅ base p c) (act : G ⊗ Y ⟶ Y) (act' : G ⊗ Z ⟶ Z)
    (hp : act ≫ p = snd G Y ≫ p)
    (he : ∀ (S : ComplexScheme) (g : S ⟶ G) (f : S ⟶ Z),
      (lift g f ≫ act') ≫ e.hom ≫ inclusion p c =
        lift g (f ≫ e.hom ≫ inclusion p c) ≫ act)
    (q : Y ⟶ M) (hq : q ≫ r = p) (hi : act ≫ q = snd G Y ≫ q)
    (hu : ∀ (W : ComplexScheme) (f : base p c ⟶ W),
      baseMap _ p act hp scalarBase c ≫ f = baseMap _ p (snd G Y) rfl scalarBase c ≫ f →
        ∃! g : base r c ⟶ W, baseMap p r q hq scalarBase c ≫ g = f)
    (q' : Z ⟶ N) (hi' : act' ≫ q' = snd G Z ≫ q')
    (hu' : ∀ (W : ComplexScheme) (f : Z ⟶ W), act' ≫ f = snd G Z ≫ f →
      ∃! g : N ⟶ W, q' ≫ g = f) :
    {u : base r c ≅ N // (e.hom ≫ baseMap p r q hq scalarBase c) ≫ u.hom = q'} := by
  let b := baseMap p r q hq scalarBase c
  have h : act' ≫ e.hom ≫ b = snd G Z ≫ e.hom ≫ b := by
    apply inclusion_ext r c
    have ha := he _ (fst G Z) (snd G Z)
    rw [lift_fst_snd, Category.id_comp] at ha
    have hb : b ≫ inclusion r c = inclusion p c ≫ q := baseMap_inclusion p c r q hq
    simp only [Category.assoc, hb]
    rw [← Category.assoc e.hom, ← Category.assoc _ _ q, ha, Category.assoc, hi,
      lift_snd_assoc, Category.assoc]
  let ht : IsColimit (Cofork.ofπ (e.hom ≫ b) h) := by
    apply Cofork.IsColimit.ofExistsUnique
    intro s
    let k := inclusion (snd G Y ≫ p) c
    let d := baseMap _ p (snd G Y) rfl scalarBase c
    let a := baseMap _ p act hp scalarBase c
    let l := lift (k ≫ fst G Y) (d ≫ e.inv)
    have hl : l ≫ act' = a ≫ e.inv := by
      apply (cancel_mono e.hom).mp
      apply inclusion_ext p c
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← Category.assoc l act']
      unfold l
      rw [he, Category.assoc, Iso.inv_hom_id_assoc]
      rw [show d ≫ inclusion p c = k ≫ snd G Y from baseMap_inclusion _ _ _ _ rfl,
        lift_comp_fst_snd]
      exact (baseMap_inclusion _ _ _ _ hp).symm
    have hs : a ≫ e.inv ≫ s.π = d ≫ e.inv ≫ s.π := by
      rw [← Category.assoc, ← hl, Category.assoc, s.condition]
      simp only [l, lift_snd_assoc, Category.assoc]
    obtain ⟨g, hg, huniq⟩ := hu s.pt (e.inv ≫ s.π) hs
    refine ⟨g, ?_, fun u hu ↦ huniq u ?_⟩
    · change (e.hom ≫ b) ≫ g = s.π
      rw [Category.assoc, show b ≫ g = _ from hg, Iso.hom_inv_id_assoc]
    · change (e.hom ≫ b) ≫ u = s.π at hu
      rw [← hu, Category.assoc, Iso.inv_hom_id_assoc]
  let ht' : IsColimit (Cofork.ofπ q' hi') :=
    Cofork.IsColimit.ofExistsUnique fun s ↦ hu' _ _ s.condition
  exact ⟨ht.coconePointUniqueUpToIso ht', ht.comp_coconePointUniqueUpToIso_hom ht' .one⟩

section Comparison

variable {X : ComplexScheme} {x : scalarBase ⟶ X} {n : ℕ} {P : PullbackSystem X x n}
  {V : UnitFibreComparison X x n P} {d : ℕ} {H : LineBundle X.left}
  {D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y)}
  {Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
    (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f)}
  {T : ProjectiveBundleTheory D Q}
  [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
  {F : FibreTests X x n P V d H} {a : ℂ}

private theorem forgetFixed_injective {S : ComplexScheme} :
    Function.Injective (forgetFixed X x n P V d H D Q T F (lambda := a) (S := S)) := by
  have liftChain {E G : AdmissibleFamily X x n P V d H D Q T F S}
      (h : Relation.EqvGen (familyRelation X x n P V d H D Q T F S) E G) :
      E.val.parameter = G.val.parameter ∧
      ∀ (hE : E.val.parameter = scalarParameter S a) (hG : G.val.parameter = scalarParameter S a),
        fixedClass X x n P V d H D Q T F (lambda := a) ⟨E.val, E.property, hE⟩ =
          fixedClass X x n P V d H D Q T F (lambda := a) ⟨G.val, G.property, hG⟩ := by
    induction h with
    | rel E G r =>
      obtain ⟨i⟩ := r
      exact ⟨i.parameter_eq, fun _ _ ↦ Quotient.sound (Relation.EqvGen.rel _ _ ⟨i⟩)⟩
    | refl => exact ⟨rfl, fun _ _ ↦ rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun he hg ↦ (ih.2 hg he).symm⟩
    | trans _ _ _ _ _ ih jk =>
      exact ⟨ih.1.trans jk.1, fun he hk ↦
        (ih.2 he (jk.1.trans hk)).trans (jk.2 (jk.1.trans hk) hk)⟩
  intro A B
  refine Quotient.inductionOn₂ A B ?_
  intro E G h
  exact (liftChain (E := ⟨E.val, E.property.1⟩) (G := ⟨G.val, G.property.1⟩)
    (Quotient.exact h)).2 E.property.2 G.property.2

variable {RP : ReindexingProofs X x n P V d H D Q T F}
  {AP : ActionAdmissibility X x n P V d H D Q T F}
  [FrameTheory 1] [ScalingParameterTheory] [FrameTheory n]
  (R : HodgeRepresentation X x n P V d H D Q T F RP AP)
  (Rfix : FixedRepresentation X x n P V d H D Q T F RP AP a)
  (PC : PullbackCoherence X x n P)

private def framedComparison :
    {e : Rfix.scheme ≅ base R.parameter (complexParameterPoint a) //
      ∀ (S : ComplexScheme) (f : S ⟶ Rfix.scheme),
        R.points S (f ≫ e.hom ≫ inclusion R.parameter (complexParameterPoint a)) =
          forgetFixed X x n P V d H D Q T F (Rfix.points S f)} := by
  let i := (R.points Rfix.scheme).symm
    (forgetFixed X x n P V d H D Q T F (Rfix.points Rfix.scheme (𝟙 _)))
  have hi (S : ComplexScheme) (f : S ⟶ Rfix.scheme) :
      R.points S (f ≫ i) = forgetFixed X x n P V d H D Q T F (Rfix.points S f) := by
    let A := familyFunctor X x n P V d H D Q T F RP PC
    calc
      _ = A.map f.op (R.points Rfix.scheme i) := R.naturality f i
      _ = _ := by
        rw [show R.points Rfix.scheme i = _ from Equiv.apply_symm_apply _ _]
        have h := Rfix.naturality f (𝟙 _)
        rw [Category.comp_id] at h
        exact h.symm
  have hp : i ≫ R.parameter = toUnit Rfix.scheme ≫ complexParameterPoint a := by
    apply parameter_ext
    rw [parameterValue_const]
    obtain ⟨E, hE⟩ := Quotient.exists_rep (Rfix.points Rfix.scheme (𝟙 _))
    unfold i
    rw [← hE]
    exact (R.parameter_value _ ⟨E.val, E.property.1⟩).trans E.property.2
  let j := (exists_lift _ _ i hp).choose
  have hj : j ≫ inclusion R.parameter (complexParameterPoint a) = i :=
    (exists_lift _ _ i hp).choose_spec
  have hjIso : IsIso j := by
    apply isIso_of_yoneda_map_bijective
    intro S
    constructor
    · intro f g h
      apply (Rfix.points S).injective
      apply forgetFixed_injective
      rw [← hi, ← hi, ← hj, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun k ↦ R.points S (k ≫ inclusion R.parameter (complexParameterPoint a))) h
    · intro f
      obtain ⟨E, hE⟩ := Quotient.exists_rep (R.points S
        (f ≫ inclusion R.parameter (complexParameterPoint a)))
      have hparam : E.val.parameter = scalarParameter S a := by
        have hv := R.parameter_value S E
        unfold classOf at hv
        rw [hE, Equiv.symm_apply_apply, inclusion_parameter] at hv
        exact hv.symm.trans (parameterValue_const S a)
      refine ⟨(Rfix.points S).symm (fixedClass X x n P V d H D Q T F
        (lambda := a) ⟨E.val, E.property, hparam⟩), ?_⟩
      apply inclusion_ext
      apply (R.points S).injective
      rw [Category.assoc, hj, hi, Equiv.apply_symm_apply]
      exact hE
  refine ⟨asIso j, fun S f ↦ ?_⟩
  rw [asIso_hom, hj, hi]

private theorem frame_compatibility (S : ComplexScheme) (g : S ⟶ frameScheme n)
    (f : S ⟶ Rfix.scheme) :
    letI := R.frameAction
    letI := Rfix.frameAction
    let e := (framedComparison R Rfix PC).val
    (lift g f ≫ γ[frameScheme n,Rfix.scheme]) ≫ e.hom ≫
        inclusion R.parameter (complexParameterPoint a) =
      lift g (f ≫ e.hom ≫ inclusion R.parameter (complexParameterPoint a)) ≫
        γ[frameScheme n,R.scheme] := by
  let _ := R.frameAction
  let _ := Rfix.frameAction
  let e := (framedComparison R Rfix PC).val
  have he := (framedComparison R Rfix PC).property
  obtain ⟨E, hE⟩ := Quotient.exists_rep (Rfix.points S f)
  have hf : (Rfix.points S).symm (fixedClass X x n P V d H D Q T F E) = f :=
    (Rfix.points S).symm_apply_eq.mpr hE
  have hfi : (R.points S).symm (classOf X x n P V d H D Q T F ⟨E.val, E.property.1⟩) =
      f ≫ e.hom ≫ inclusion R.parameter (complexParameterPoint a) := by
    apply (R.points S).symm_apply_eq.mpr
    rw [he, ← hE]
    rfl
  have ht := R.frame_normalization S ⟨E.val, E.property.1⟩ g
  have hu := Rfix.frame_normalization S E g
  rw [hfi] at ht
  rw [hf] at hu
  apply (R.points S).injective
  rw [he, hu, ht]
  rfl

end Comparison

public section

/-- The fibres over λ of the Hodge moduli spaces are the fixed-parameter moduli spaces. Let $X$ be
an integral, Noetherian, proper and projective complex variety, smooth of dimension $d$, with a
complex point $x$ and an ample line bundle $H$, and let $n > 0$. Families over a complex scheme $S$
are framed rank-$n$ relative λ-connections on $X \times S$ over $S$; admissibility (`IsAdmissible`)
is taken for the given pullback system with its coherence, unit-fibre comparison and fibre tests,
and the given dualizing complexes, proper pullbacks and characteristic class theory. Assume
admissibility stable under reindexing and under change of frame and scaling (`ReindexingProofs`,
`ActionAdmissibility`), and fix the given frame structures on $\mathrm{GL}_n$ and $\mathrm{GL}_1$
and scaling action of $\mathrm{GL}_1$ on $\mathbb{A}^1$ (`FrameTheory`, `ScalingParameterTheory`).
Given the framed and coarse Hodge moduli spaces $R \to M$ (`HodgeRepresentation`, `HodgeQuotient`)
and, for $\lambda \in \mathbb{C}$, fixed-parameter spaces $R_\lambda \to M_\lambda$
(`FixedRepresentation`, `FixedQuotient`), there are isomorphisms from the fibre of $R$ over
$\lambda \in \mathbb{A}^1$ to $R_\lambda$ and from the fibre of $M$ over λ to $M_\lambda$ that
identify the family classes represented by maps to the fibre of $R$ with those represented by
$R_\lambda$, and that commute with the quotient maps (`FibreIdentification`). -/
def hodgeFibreIdentification
    (X : ComplexScheme) [IsComplexVariety X] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [IsNoetherian X.left] [IsIntegral X.left]
    (_projective : ProjectiveSpace.IsProjective X)
    (x : scalarBase ⟶ X) (n : ℕ) (_rank : 0 < n)
    (H : LineBundle X.left) (_ample : IsAmpleLine H)
    (P : PullbackSystem X x n) (PC : PullbackCoherence X x n P)
    (V : UnitFibreComparison X x n P)
    [IsComplexVariety (unitProduct X)] [SmoothOfRelativeDimension d (unitProduct X).hom]
    (F : FibreTests X x n P V d H)
    (D : ∀ (Y : ComplexScheme) [IsComplexVariety Y], DualizingComplex (space Y))
    (Q : ∀ {Y Z : ComplexScheme} [IsComplexVariety Y] [IsComplexVariety Z]
      (f : Y ⟶ Z) [IsProper f.left], ProperPullback (spaceMap f))
    (T : CharacteristicClassTheory D Q)
    (RP : ReindexingProofs X x n P V d H D Q T.toProjectiveBundleTheory F)
    (AP : ActionAdmissibility X x n P V d H D Q T.toProjectiveBundleTheory F)
    [FrameTheory 1] [ScalingParameterTheory] [FrameTheory n]
    (lambda : ℂ) (R : HodgeRepresentation X x n P V d H D Q T.toProjectiveBundleTheory F RP AP)
    (C : HodgeQuotient X x n P V d H D Q T.toProjectiveBundleTheory F RP AP R)
    (Rfix : FixedRepresentation X x n P V d H D Q T.toProjectiveBundleTheory F RP AP lambda)
    (Cfix : FixedQuotient X x n P V d H D Q T.toProjectiveBundleTheory F RP AP Rfix) :
    FibreIdentification X x n P V d H D Q T.toProjectiveBundleTheory F RP AP lambda R C Rfix
      Cfix := by
  let _ := R.frameAction
  let _ := Rfix.frameAction
  let c := complexParameterPoint lambda
  let e := (framedComparison R Rfix PC).val
  let u := quotientComparison (r := C.parameter) e γ[frameScheme n,R.scheme]
    γ[frameScheme n,Rfix.scheme] R.frame_parameter (frame_compatibility R Rfix PC)
    C.quotient C.commutes (Over.OverMorphism.ext C.invariant) (C.universal scalarBase c)
    Cfix.categorical.quotient Cfix.categorical.invariant Cfix.categorical.universal
  refine ⟨fibreIso R.parameter c ≪≫ e.symm, fibreIso C.parameter c ≪≫ u.val, ?_, ?_⟩
  · intro S f
    rw [← (framedComparison R Rfix PC).property]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, e, Iso.inv_hom_id_assoc,
      inclusion, c, Iso.hom_inv_id_assoc]
  · have hq : fibreQuotientMap X x n P V d H D Q T.toProjectiveBundleTheory F RP AP C lambda ≫
        (fibreIso C.parameter c).hom = (fibreIso R.parameter c).hom ≫
          baseMap R.parameter C.parameter C.quotient C.commutes scalarBase c := by
      ext1
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, ← Category.assoc, hq, Category.assoc,
      Category.assoc]
    exact congrArg ((fibreIso R.parameter c).hom ≫ ·) (by
      rw [← show _ = Cfix.quotient X x n P V d H D Q T.toProjectiveBundleTheory F RP AP
        from u.property, Category.assoc, Iso.inv_hom_id_assoc])

end

end WantedExt.AlgebraicGeometry.AdmissibleRelativeLambdaFamiliesWanted
