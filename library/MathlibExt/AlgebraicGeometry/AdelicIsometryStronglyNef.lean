/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicSemipositiveClosures
import MathlibExt.AlgebraicGeometry.AdelicCompletionOperationsAllPlaceIso
import MathlibExt.AlgebraicGeometry.CompletedFibreIsomorphism
import MathlibExt.AlgebraicGeometry.HermitianLinePullback
import MathlibExt.AlgebraicGeometry.SheafTensorSections

/-!
# Strong nefness under isometries of fixed-gauge adelic metrics

A completed algebraic isometry preserves strong nefness for the same ground base and boundary.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WantedExt.AlgebraicGeometry.AdelicSemipositiveClosures

open CategoryTheory _root_.AlgebraicGeometry Filter
open MathlibExt.AlgebraicGeometry
open PlacewiseMetrizedLineModels BoundaryMetricCompletionModels AdelicArithmeticModelFrames
open RationalAdelicModelMetrics AdelicCompletionEvaluations AdelicCompletionOperations
open MathlibExt.AlgebraicGeometry.AdelicSemipositiveClosures
open MetrizedFibrePowerModels LineBundleTaskContracts CompactificationMetricExtensions
open ValuedLineFibres (evaluateSection)
open WantedExt.AlgebraicGeometry.MetrizedLineOperations (lineFibreIso)
open GenericSectionMaps CoherentCurveLinearSeries
open WantedExt.AlgebraicGeometry.HermitianModels (coord_frame pulled_frames)

-- Transport arguments adapted from HermitianLinePullback, here for a single change of
-- generic line.
private theorem line_iso {Y : Scheme.{0}} {P Q : Y.Modules} (i : P ≅ Q)
    (h : IsLineBundle P) : IsLineBundle Q := by
  intro x
  obtain ⟨U, hu, ⟨g⟩⟩ := h x
  exact ⟨U, hu, ⟨(Scheme.Modules.pullback U.ι).mapIso i.symm ≪≫ g⟩⟩

private def transportMetric {k : Type} [NormedField k] {Y : Over (Spec (.of k))}
    {P Q : Y.left.Modules} (i : P ≅ Q) (F : MetrizedLineOperationModels.FibreIso k Y P Q i)
    (N : ValuedLineFibres.MetrizedLine k Y P) : ValuedLineFibres.MetrizedLine k Y Q where
  line := line_iso i N.line
  fibreNorm p := {
    norm := fun z ↦ (N.fibreNorm p).norm ((F.map p).symm z)
    nonnegative := fun _ ↦ (N.fibreNorm p).nonnegative _
    zero := fun z ↦ by simp [(N.fibreNorm p).zero]
    triangle := fun z w ↦ by rw [map_add]; exact (N.fibreNorm p).triangle _ _
    homogeneous := fun a z ↦ by rw [map_smul]; exact (N.fibreNorm p).homogeneous _ _ }
  continuous U s := by
    convert N.continuous U (i.inv.app U s) using 1
    funext p
    apply congrArg (N.fibreNorm p.val).norm
    apply (F.map p.val).injective
    rw [LinearEquiv.apply_symm_apply, F.section_normalized]
    exact congrArg (fun t : Q ⟶ Q ↦ evaluateSection k Y Q (t.app U s) p.val p.property)
      i.inv_hom_id.symm

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {L M : X.left.Modules} (e : L ≅ M)

private abbrev placeIso (v : A.places) : placeLine A X L v ≅ placeLine A X M v :=
  (Scheme.Modules.pullback (placeProjection A X v)).mapIso e

private abbrev fibreIso (v : A.places) :=
  lineFibreIso (A.completion v) (placeScheme A X v) _ _ (placeIso e v)

private theorem onSection (U : X.left.Opens) (s : Γ(L, U)) (v : A.places)
    (p : Point (A := A) (X := X) v) (hp : placeProjection A X v p.schemePoint ∈ U) :
    (fibreIso e v).map p (evaluateSection _ _ _ (placeSection U s v) p hp) =
      evaluateSection _ _ _ (placeSection U (e.hom.app U s) v) p hp := by
  rw [MetrizedLineOperationModels.FibreIso.section_normalized]
  apply congrArg (fun t : Γ(placeLine A X M v, placeProjection A X v ⁻¹ᵁ U) ↦
    evaluateSection _ _ _ t p hp)
  exact localPullbackSection_map (placeProjection A X v) e.hom U _ le_rfl s

private theorem map_eq (F : AllPlaceIso (A := A) (X := X) e)
    (hL : CoherentCurveLinearSeries.IsLineBundle L) (v : A.places)
    (p : Point (A := A) (X := X) v) (z : Vector (L := L) v p) :
    F.map v p z = (fibreIso e v).map p z := by
  obtain ⟨U, hp, s, _, hs⟩ := pulled_frames (placeProjection A X v) L hL p.schemePoint
  obtain ⟨c, hc⟩ := coord_frame p hp (placeSection U s v) hs
  have hz : z = c z • evaluateSection _ _ _ (placeSection U s v) p hp :=
    c.injective (by rw [map_smul, hc, smul_eq_mul, mul_one])
  rw [hz, map_smul, map_smul, F.normalized, onSection]

private def pushMetric (N : MetrizedLine A X L) : MetrizedLine A X M where
  line := line_iso e N.line
  metric v := transportMetric (placeIso e v) (fibreIso e v) (N.metric v)

private theorem push_norm (N : MetrizedLine A X L) (v : A.places)
    (p : Point (A := A) (X := X) v) (z : Vector (L := L) v p) :
    norm (pushMetric e N) v p ((fibreIso e v).map p z) = norm N v p z :=
  congrArg (norm N v p) (((fibreIso e v).map p).symm_apply_apply z)

private theorem power_section (U : X.left.Opens) (s : Γ(L, U)) (n : ℕ) :
    (powerMap e.hom n).app U (powerSectionAt L U s n) = powerSectionAt M U (e.hom.app U s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [powerSectionAt, powerSectionAt, ← ih]
    exact SheafTensorSections.tensorMap_tensorSection X.left _ _ U (powerMap e.hom n) e.hom _ _

-- Only the last identification of the generic line changes.
private def changeLine (D : ArithmeticModel A X L) : ArithmeticModel A X M :=
  { D with genericLine := D.genericLine ≪≫ e }

private theorem placeModelLine_change (D : ArithmeticModel A X L) (v : A.places) :
    (placeModelLine (changeLine e D) v).hom = (placeModelLine D v).hom ≫ (placeIso e v).hom := by
  simp only [placeModelLine, changeLine, placeIso, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]

private theorem onModelSection (D : ArithmeticModel A X L) (v : A.places)
    {U : D.scheme.Opens} (s : Γ(D.line, U)) (p : Point (A := A) (X := X) v)
    (hp : placeModelMap D v p.schemePoint ∈ U) :
    (fibreIso e v).map p (evaluateSection _ _ _ (pullModelSection D v s) p hp) =
      evaluateSection _ _ _ (pullModelSection (changeLine e D) v s) p hp := by
  rw [MetrizedLineOperationModels.FibreIso.section_normalized, pullModelSection,
    pullModelSection, placeModelLine_change]
  rfl

private def pushIntegral (m : AdelicModelMetricSequences.ModelMetric (A := A) (X := X) (L := L)) :
    AdelicModelMetricSequences.ModelMetric (A := A) (X := X) (L := M) where
  model := changeLine e m.model
  metric := pushMetric e m.metric
  centre v h p := ⟨(m.centre v h p).map, (m.centre v h p).base, (m.centre v h p).generic⟩
  frame v h p := {
    openSet := (m.frame v h p).openSet
    centre_mem := (m.frame v h p).centre_mem
    point_mem := (m.frame v h p).point_mem
    sectionValue := (m.frame v h p).sectionValue
    basis := (m.frame v h p).basis
    local_generator := (m.frame v h p).local_generator
    fibreBasis := (m.frame v h p).fibreBasis.map ((fibreIso e v).map p.val)
    fibre_generator := by
      rw [Module.Basis.map_apply, (m.frame v h p).fibre_generator, onModelSection] }
  normalized v h p z := m.normalized v h p (((fibreIso e v).map p.val).symm z)

private theorem placeOpenLine_change (D : ArithmeticModel A X L) (v : A.places) :
    (placeOpenLine (changeLine e D) v).hom = (placeOpenLine D v).hom ≫ (placeIso e v).hom := by
  simp only [placeOpenLine, Iso.trans_hom, placeModelLine_change, Category.assoc]
  rfl

private def pushExtension {D : ArithmeticModel A X L} {N : MetrizedLine A X L}
    (E : Extension D N) : Extension (changeLine e D) (pushMetric e N) where
  metric := E.metric
  fibre := E.fibre
  pullback := E.pullback
  lineFibre v := {
    map p := ((E.lineFibre v).map p).trans ((fibreIso e v).map p)
    section_normalized U s p hp := by
      rw [placeOpenLine_change]
      exact (congrArg ((fibreIso e v).map p) ((E.lineFibre v).section_normalized U s p hp)).trans
        ((fibreIso e v).section_normalized U _ p hp) }
  norm_normalized v p z := (push_norm e N v p _).trans (E.norm_normalized v p z)

private abbrev powerIso (n : ℕ) : power L n ≅ power M n := (powerFunctor X.left n).mapIso e

private def pushPower {n : ℕ} (P : AllPlacePower (A := A) (X := X) (L := L) n) :
    AllPlacePower (A := A) (X := X) (L := M) n where
  map v p z := (fibreIso (powerIso e n) v).map p (P.map v p (((fibreIso e v).map p).symm z))
  homogeneous v p a z := by rw [map_smul, P.homogeneous, map_smul]
  section_normalized U s v p hp := by
    have hs : e.hom.app U (e.inv.app U s) = s :=
      congrArg (fun g : M ⟶ M ↦ g.app U s) e.inv_hom_id
    have h := onSection e U (e.inv.app U s) v p hp
    rw [hs] at h
    rw [← h, LinearEquiv.symm_apply_apply, P.section_normalized, onSection]
    change evaluateSection _ _ _
      (placeSection U ((powerMap e.hom n).app U (powerSectionAt L U (e.inv.app U s) n)) v) p hp = _
    rw [power_section, hs]
  nonzero hn v p z hz := by
    exact (map_ne_zero_iff _ (LinearEquiv.injective _)).mpr
      (P.nonzero hn v p _ (by simpa using hz))

private def pushRational (m : ModelMetric (A := A) (X := X) (L := L)) :
    ModelMetric (A := A) (X := X) (L := M) where
  denominator := m.denominator
  integral := pushIntegral (powerIso e m.denominator) m.integral
  compactification := pushExtension (powerIso e m.denominator) m.compactification
  metric := pushMetric e m.metric
  power := pushPower e m.power
  root_normalized v p z := by
    obtain ⟨w, rfl⟩ := ((fibreIso e v).map p).surjective z
    dsimp only [pushIntegral, pushPower]
    rw [LinearEquiv.symm_apply_apply, push_norm, push_norm, m.root_normalized]

private theorem push_nef (G : GroundBase (K := K)) (m : ModelMetric (A := A) (X := X) (L := L))
    (hm : Nonempty (NefModel G m)) : Nonempty (NefModel G (pushRational e m)) := by
  cases G with
  | integers =>
    obtain ⟨h⟩ := hm
    change ArithmeticNefModel m at h
    refine ⟨⟨h.projective, h.flat, h.archimedean, h.hermitian, ?_, h.nef⟩⟩
    intro v hv p E U s hp hq
    change norm (pushMetric (powerIso e m.denominator) m.integral.metric) v p
      (evaluateSection _ _ _ (pullModelSection (changeLine (powerIso e m.denominator)
        m.integral.model) v s) p hp) = _
    rw [← onModelSection, push_norm]
    exact h.normalized v hv p E U s hp hq
  | geometric k embedding =>
    obtain ⟨h⟩ := hm
    change GeometricNefModel k embedding m at h
    exact ⟨⟨h.nonarchimedean, h.trivial_on_ground, h.baseMap, h.generic_normalized,
      h.projective, h.nef⟩⟩

variable (G : GroundBase (K := K)) (B : EffectiveBoundary A X)

private theorem class_eq (f g : CauchySequence (L := L) B)
    (h : ∀ v p z, fibreNorm B (Quotient.mk _ f) v p z = fibreNorm B (Quotient.mk _ g) v p z) :
    (Quotient.mk (sequenceSetoid B) f) = Quotient.mk _ g := by
  apply Quotient.sound
  change Equivalent B f g
  intro ε hε
  obtain ⟨N, hN⟩ := f.property (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := g.property (ε / 2) (half_pos hε)
  refine ⟨max N M, ?_⟩
  intro i hi v p z hz
  have hlog := h v p z
  simp only [fibreNorm, ite_eq_right hz, Real.exp_injective.eq_iff] at hlog
  have hf := logNorm_tendsto B f v p z
  have hg := logNorm_tendsto B g v p z
  rw [hlog] at hf
  have bound := le_of_tendsto (tendsto_const_nhds.sub hf).abs
    (Eventually.mono (eventually_ge_atTop N) fun j hj ↦
      hN i j (le_trans (le_max_left _ _) hi) hj v p z hz)
  have bound' := le_of_tendsto (hg.sub tendsto_const_nhds).abs
    (Eventually.mono (eventually_ge_atTop M) fun j hj ↦
      hM j i hj (le_trans (le_max_right _ _) hi) v p z hz)
  refine (abs_sub_le _ _ _).trans ((add_le_add bound bound').trans ?_)
  rw [← add_mul, add_halves]

/-- Strong nefness is invariant under the actual completed algebraic isometry. -/
public theorem isometryStronglyNef (m : FixedGaugeAdelicMetric (L := L) B)
    (n : FixedGaugeAdelicMetric (L := M) B) (H : IsIsometric B m n) (hm : IsStronglyNef G B m) :
    IsStronglyNef G B n := by
  obtain ⟨e, F, hF⟩ := H
  obtain ⟨S, hS, hnef⟩ := hm
  obtain ⟨T, hT⟩ := n.property
  have hc : IsCauchy B (fun i ↦ pushMetric e (S.model i).metric) := by
    intro ε hε
    obtain ⟨N, hN⟩ := S.cauchy ε hε
    refine ⟨N, ?_⟩
    intro i j hi hj v p z hz
    obtain ⟨w, rfl⟩ := ((fibreIso e v).map p).surjective z
    rw [push_norm, push_norm]
    exact hN i j hi hj v p w (by simpa using hz)
  let R : ModelSequence (L := M) B :=
    ⟨S.base, fun i ↦ pushRational e (S.model i), S.common_base, hc⟩
  refine ⟨R, ?_, fun i ↦ push_nef e G _ (hnef i)⟩
  rw [← hT]
  apply class_eq B R.toCauchy T.toCauchy
  intro v p z
  obtain ⟨w, rfl⟩ := ((fibreIso e v).map p).surjective z
  have h := hF v p w
  rw [map_eq e F (S.model 0).metric.line, ← hS, ← hT] at h
  refine Eq.trans ?_ h.symm
  apply tendsto_nhds_unique (fibreNorm_tendsto B R.toCauchy v p _)
  exact (fibreNorm_tendsto B S.toCauchy v p w).congr fun i ↦
    (push_norm e (S.model i).metric v p w).symm

end WantedExt.AlgebraicGeometry.AdelicSemipositiveClosures
