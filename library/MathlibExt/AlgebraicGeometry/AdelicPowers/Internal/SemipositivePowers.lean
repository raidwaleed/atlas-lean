/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.HermitianPowers
import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.LocalSubmean
import MathlibExt.AlgebraicGeometry.DFLineTests
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Tensor powers of semipositive Hermitian line bundles

A Hermitian metric on a line bundle is semipositive if the logarithmic weights `-log ‖s‖` of local
frames `s` of the complexification satisfy the submean inequality along all holomorphic discs.

## Main result

* `isSemipositive_hermitianPower`: tensor powers of a semipositive Hermitian metric are
  semipositive.
-/

public section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry Module
open MathlibExt.AlgebraicGeometry.ArithmeticModelHermitianMetrics
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.ComplexAnalytification
open MathlibExt.AlgebraicGeometry.ValuedLineFibres
open AlgebraicGeometry.Scheme.Modules (IsFrameOn)
open AlgebraicGeometry.Scheme.Modules.TestSection (exists_frame)

namespace MathlibExt.AlgebraicGeometry.AdelicPowers.Internal

local notation "ev" => evaluateSection _ _ _

/-! ### Logarithmic weights along holomorphic plots -/

section Plot

variable {T : Over (Spec (.of ℂ))} (D : PointDictionary T)

private theorem eval_point (q : ComplexPoints T.hom) {U : T.left.Opens} (s : Γ(T.left, U))
    (hp : (D.point q).schemePoint ∈ U) (hq : q.Mem U) :
    (D.point q).eval ℂ T s hp = ‖ComplexPoints.eval s q hq‖ :=
  congrArg (fun z : ℂ ↦ ‖z‖) (D.regular U s q hq)

private theorem continuous_point : Continuous D.point := by
  refine continuous_generateFrom_iff.2 ?_
  rintro _ ⟨U, s, W, hW, rfl⟩
  have h := ComplexPoints.isOpen_basicSet (y := T.hom) U s (V := {z : ℂ | ‖z‖ ∈ W})
    (hW.preimage continuous_norm)
  convert h using 1
  ext q
  refine ⟨fun ⟨hp, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hq := (ComplexPoints.schemePoint_mem_iff q U).1 hp
    refine (ComplexPoints.mem_basicSet (U := U) (g := s)).2 ⟨hq, ?_⟩
    change ‖_‖ ∈ W
    rwa [← eval_point D q s hp hq]
  · obtain ⟨hq, h⟩ := (ComplexPoints.mem_basicSet (U := U) (g := s)).1 h
    have hp := (ComplexPoints.schemePoint_mem_iff q U).2 hq
    refine ⟨hp, ?_⟩
    rw [eval_point D q s hp hq]
    exact h

variable (P : HolomorphicPlot T) (V : T.left.Opens)

private def plotSet : Set ℂ := P.domain ∩ {w | (P.point w).Mem V}

private theorem isOpen_plotSet : IsOpen (plotSet P V) :=
  P.continuous.isOpen_inter_preimage P.isOpen (ComplexPoints.isOpen_setOf_mem V)

variable {L : T.left.Modules} (N : MetrizedLine ℂ T L)

open Classical in
private noncomputable def plotWeight (s : Γ(L, V)) (w : ℂ) : ℝ :=
  if h : (P.point w).Mem V then -Real.log ((N.fibreNorm (D.point (P.point w))).norm
    (ev s (D.point (P.point w)) ((ComplexPoints.schemePoint_mem_iff _ _).mpr h))) else 0

private theorem plotWeight_eq (s : Γ(L, V)) {w : ℂ} (h : (P.point w).Mem V) :
    plotWeight D P V N s w = -Real.log ((N.fibreNorm (D.point (P.point w))).norm
      (ev s (D.point (P.point w)) ((ComplexPoints.schemePoint_mem_iff _ _).mpr h))) :=
  dite_eq_left h

private theorem continuousOn_plotWeight (s : Γ(L, V))
    (hs : ∀ (p : Point ℂ T) (hp : p.schemePoint ∈ V), ev s p hp ≠ 0) :
    ContinuousOn (plotWeight D P V N s) (plotSet P V) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let i : plotSet P V → {p : Point ℂ T // p.schemePoint ∈ V} :=
    fun w ↦ ⟨D.point (P.point w.1), (ComplexPoints.schemePoint_mem_iff _ _).mpr w.2.2⟩
  have hi : Continuous i := Continuous.subtype_mk ((continuous_point D).comp
    (continuousOn_iff_continuous_domRestrict.1 (P.continuous.mono Set.inter_subset_left))) _
  have h := ((N.continuous V s).comp hi).log fun w h0 ↦
    hs _ (i w).2 (((N.fibreNorm _).zero _).1 h0)
  convert h.neg using 1
  funext w
  exact plotWeight_eq D P V N s w.2.2

private theorem exists_localFrame {M : T.left.Modules} {l : Γ(M, V)} (hl : IsFrameOn l V) :
    ∃ F : LocalFrame M V, F.sectionValue = l := by
  have h (y : T.left) (hy : y ∈ V) : Function.Bijective fun a : T.left.presheaf.stalk y ↦
      a • M.presheaf.germ V y hy l :=
    ⟨fun a b h ↦ smul_germ_injective hl hy h, fun μ ↦
      let ⟨a, ha⟩ := exists_germ_eq_smul hl hy μ
      ⟨a, ha.symm⟩⟩
  choose b hb using fun y hy ↦ exists_basis_of_bijective (h y hy)
  exact ⟨⟨l, b, hb⟩, rfl⟩

private theorem evaluateSection_localFrame_ne_zero {M : T.left.Modules} {V : T.left.Opens}
    (F : LocalFrame M V) (p : Point ℂ T) (hp : p.schemePoint ∈ V) : ev F.sectionValue p hp ≠ 0 := by
  have h := ((F.basis _ hp).baseChange (CompletedResidue ℂ T p)).ne_zero ()
  rwa [Basis.baseChange_apply, F.normalized] at h

private theorem exists_plotWeight_eq {M M' : T.left.Modules} {r : ℕ} (hM : IsLineBundle M)
    (χ : HomogeneousMap M M' r) (N : MetrizedLine ℂ T M)
    (N' : MetrizedLine ℂ T M')
    (hN : ∀ p z, (N'.fibreNorm p).norm (χ.fibre p hM z) = (N.fibreNorm p).norm z ^ r)
    (F : LocalFrame M' V) {w₀ : ℂ} (hw₀ : w₀ ∈ plotSet P V) :
    ∃ (V₀ : T.left.Opens) (G : LocalFrame M V₀) (f : ℂ → ℂ), w₀ ∈ plotSet P V₀ ∧
      DifferentiableOn ℂ f (plotSet P V₀) ∧ (∀ w ∈ plotSet P V₀, f w ≠ 0) ∧
        ∀ w ∈ plotSet P V₀, plotWeight D P V N' F.sectionValue w =
          -Real.log ‖f w‖ + r * plotWeight D P V₀ N G.sectionValue w := by
  have hx₀ : (P.point w₀).schemePoint ∈ V := (ComplexPoints.schemePoint_mem_iff _ _).2 hw₀.2
  obtain ⟨V₁, hV₁, l₁, hl₁⟩ := exists_frame hM (P.point w₀).schemePoint
  let V₀ := V ⊓ V₁
  let l := M.presheaf.map (homOfLE (inf_le_right : V₀ ≤ V₁)).op l₁
  have hl : IsFrameOn l V₀ := (hl₁.map _).mono inf_le_right
  obtain ⟨u, hu⟩ := (χ.frame hl).bijective_self.2
    (M'.presheaf.map (homOfLE (inf_le_left : V₀ ≤ V)).op F.sectionValue)
  obtain ⟨G, hG⟩ := exists_localFrame V₀ hl
  have hG' : G.sectionValue = l := hG
  have hsub (w : ℂ) (hw : w ∈ plotSet P V₀) : (P.point w).Mem V := hw.2.mono inf_le_left
  have key (w : ℂ) (hw : w ∈ plotSet P V₀) :
      (N'.fibreNorm (D.point (P.point w))).norm (ev F.sectionValue (D.point (P.point w))
        ((ComplexPoints.schemePoint_mem_iff _ _).mpr (hsub w hw))) =
      ‖plotRegularValue P.point V₀ u w‖ * (N.fibreNorm (D.point (P.point w))).norm
        (ev l (D.point (P.point w)) ((ComplexPoints.schemePoint_mem_iff _ _).mpr hw.2)) ^ r := by
    let p := D.point (P.point w)
    have hp : p.schemePoint ∈ V₀ := (ComplexPoints.schemePoint_mem_iff _ _).mpr hw.2
    have h1 : M'.presheaf.germ V _ hp.1 F.sectionValue =
        T.left.presheaf.germ V₀ _ hp u • M'.presheaf.germ V₀ _ hp (χ.map V₀ l) := by
      rw [← M'.presheaf.germ_res_apply (homOfLE (inf_le_left : V₀ ≤ V)) _ hp F.sectionValue, ← hu]
      exact Scheme.Modules.germ_smul _ _ _ _ _ _
    have h2 : ‖localScalarMap ℂ T p (T.left.presheaf.germ V₀ _ hp u)‖ =
        ‖plotRegularValue P.point V₀ u w‖ :=
      (UniformSpace.Completion.norm_coe (E := Residue ℂ T p) _).trans
        ((eval_point D (P.point w) u hp hw.2).trans (congrArg norm (dite_eq_left hw.2).symm))
    refine (congrArg _ (evaluateSection_of_germ p hp.1 hp h1)).trans ?_
    rw [(N'.fibreNorm p).homogeneous, h2, ← fibre_evaluateSection p χ hM, hN]
  have hne (w : ℂ) (hw : w ∈ plotSet P V₀) : plotRegularValue P.point V₀ u w ≠ 0 := by
    intro h0
    have h1 := key w hw
    rw [h0, norm_zero, zero_mul] at h1
    exact evaluateSection_localFrame_ne_zero F _ _ (((N'.fibreNorm _).zero _).1 h1)
  refine ⟨V₀, G, plotRegularValue P.point V₀ u, ⟨hw₀.1, ?_⟩, P.holomorphic V₀ u, hne, fun w hw ↦ ?_⟩
  · exact (ComplexPoints.schemePoint_mem_iff _ _).1 ⟨hx₀, hV₁⟩
  · rw [plotWeight_eq D P V N' F.sectionValue (hsub w hw), key w hw, hG',
      plotWeight_eq D P V₀ N l hw.2, Real.log_mul (norm_ne_zero_iff.2 (hne w hw))
        (pow_ne_zero r fun h ↦ evaluateSection_ne_zero _ hl _ (((N.fibreNorm _).zero _).1 h)),
      Real.log_pow]
    ring

end Plot

/-! ### Semipositivity of tensor powers -/

private theorem circleAverage_neg_log_add {f : ℂ → ℂ} {g : ℂ → ℝ} {S : Set ℂ} {c : ℂ} {ρ : ℝ}
    (r : ℝ) (hS : IsOpen S) (hf : DifferentiableOn ℂ f S) (hf0 : ∀ w ∈ S, f w ≠ 0) (hρ : 0 < ρ)
    (hsub : Metric.closedBall c ρ ⊆ S) (hg : CircleIntegrable g c ρ) :
    Real.circleAverage (fun w ↦ -Real.log ‖f w‖ + r * g w) c ρ =
      -Real.log ‖f c‖ + r * Real.circleAverage g c ρ := by
  have hharm : InnerProductSpace.HarmonicOnNhd (fun w ↦ Real.log ‖f w‖)
      (Metric.closedBall c |ρ|) := fun w hw ↦ by
    rw [abs_of_pos hρ] at hw
    exact (hf.analyticOnNhd hS w (hsub hw)).harmonicAt_log_norm (hf0 w (hsub hw))
  have hli : CircleIntegrable (fun w ↦ Real.log ‖f w‖) c ρ := by
    refine ContinuousOn.circleIntegrable hρ.le fun w hw ↦ ?_
    exact (hharm w (by rw [abs_of_pos hρ]; exact Metric.sphere_subset_closedBall hw)).1.continuousAt
      |>.continuousWithinAt
  have h1 : (fun w ↦ -Real.log ‖f w‖ + r * g w) =
      fun w ↦ (-1 : ℝ) • Real.log ‖f w‖ + r • g w := by
    funext w
    simp only [smul_eq_mul, neg_mul, one_mul]
  rw [h1, Real.circleAverage_fun_add (hli.const_fun_smul (a := (-1 : ℝ)))
    (hg.const_fun_smul (a := r)), Real.circleAverage_fun_smul, Real.circleAverage_fun_smul,
    hharm.circleAverage_eq]
  simp only [smul_eq_mul, neg_mul, one_mul]

-- Let `H` be a semipositive Hermitian metric on a line bundle `L`. Then its `r`-th tensor power, a
-- Hermitian metric on `L ^ ⊗ r`, is semipositive for every natural number `r`.
theorem isSemipositive_hermitianPower {Y : Scheme.{0}} {L : Y.Modules} {H : HermitianLine L}
    (hH : IsSemipositive H) (hL : IsLineBundle L) (r : ℕ) :
    IsSemipositive (hermitianPower H hL r) := by
  have hL' : IsLineBundle (complexLine L) := H.metric.line
  intro V F P z R hR hsub
  let u := plotWeight H.dictionary P V (hermitianPower H hL r).metric F.sectionValue
  have hu : frameWeight (hermitianPower H hL r) V F P = u := by
    change plotWeight (hermitianPower H hL r).dictionary P V _ _ = _
    rw [hermitianPower_dictionary]
  rw [hu]
  have hc : ContinuousOn u (Metric.closedBall z R) := (continuousOn_plotWeight _ P V _ _
    (evaluateSection_localFrame_ne_zero F)).mono hsub
  refine ⟨(hc.mono Metric.sphere_subset_closedBall).circleIntegrable hR.le, ?_⟩
  have h := le_circleAverage_of_forall_exists_le_circleAverage hR hc fun w₀ hw₀ ↦ ?_
  · rwa [Real.circleAverage_def, smul_eq_mul] at h
  obtain ⟨V₀, G, f, h₀, hf, hf0, hw⟩ := exists_plotWeight_eq H.dictionary P V hL'
    (complexPowerMap hL r) H.metric (hermitianPower H hL r).metric
      (fun p z ↦ norm_hermitianPower H hL r p hL' z) F
        (hsub (Metric.ball_subset_closedBall hw₀))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_plotSet P V₀) w₀ h₀
  refine ⟨ε, hε, fun ρ hρ hρε ↦ ?_⟩
  have hsub₀ : Metric.closedBall w₀ ρ ⊆ plotSet P V₀ :=
    (Metric.closedBall_subset_ball hρε).trans hball
  obtain ⟨hGi, hG⟩ := hH V₀ G P w₀ ρ hρ hsub₀
  let g := plotWeight H.dictionary P V₀ H.metric G.sectionValue
  have hG' : g w₀ ≤ Real.circleAverage g w₀ ρ := by
    rw [Real.circleAverage_def, smul_eq_mul]
    exact hG
  have h1 : Real.circleAverage u w₀ ρ = -Real.log ‖f w₀‖ + r * Real.circleAverage g w₀ ρ := by
    refine (Real.circleAverage_congr_sphere fun w hw' ↦ ?_).trans (circleAverage_neg_log_add r
      (isOpen_plotSet P V₀) hf hf0 hρ hsub₀ hGi)
    rw [abs_of_pos hρ] at hw'
    exact hw w (hsub₀ (Metric.sphere_subset_closedBall hw'))
  rw [h1]
  exact (hw w₀ h₀).le.trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hG' (Nat.cast_nonneg r)) _)

end MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
