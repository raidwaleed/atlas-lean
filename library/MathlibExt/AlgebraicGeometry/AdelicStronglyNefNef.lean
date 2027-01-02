/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicSemipositiveClosures
import MathlibExt.AlgebraicGeometry.AdelicPowerMetric
import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.CompletionPowers
import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.HorizontalPowers
import MathlibExt.AlgebraicGeometry.AdelicPowers.Internal.SemipositivePowers
import MathlibExt.AlgebraicGeometry.AllPlaceTensor
import MathlibExt.AlgebraicGeometry.CurveDegreeAdditive
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.ProperLineBundleCohomologyFinite

/-!
# Strongly nef adelic metrics are nef

In the fixed-gauge completion of rational adelic model metrics, a metric `m` on a line bundle `L` is
strongly nef if it is the class of a sequence of nef models, and nef if there is a strongly nef
metric `n` on some line bundle for which `a m + n` is strongly nef for every positive integer `a`.
We prove `stronglyNefNef`: every strongly nef metric is nef.
-/

public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.AdelicPowers.Internal
open MathlibExt.AlgebraicGeometry.AdelicSemipositiveClosures
open MathlibExt.AlgebraicGeometry.ArithmeticModelCurveDegrees
open MathlibExt.AlgebraicGeometry.BoundaryMetricCompletionModels
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.CurveCohomologyCalculus
open MathlibExt.AlgebraicGeometry.PlacewiseMetrizedLineModels
open MathlibExt.AlgebraicGeometry.RationalAdelicModelMetrics
open MathlibExt.AlgebraicGeometry.SchemeModulesTensor (power)

namespace WantedExt.AlgebraicGeometry.AdelicSemipositiveClosures

open CurveCohomologyCalculusWanted (isDegreeAdditive)
open HermitianModels (geometricCurveFinite)

/-! ### Degrees of tensor powers on closed curves -/

private theorem degree_pullback_power {k : Type} [Field k] {Y Z : Scheme.{0}}
    (f : Z ⟶ Spec (.of k)) [IsProperCurve f] (i : Z ⟶ Y) {L : Y.Modules} (hL : IsLineBundle L)
    (r : ℕ) (hP : IsLineBundle ((Scheme.Modules.pullback i).obj (power L r))) :
    degree f ((Scheme.Modules.pullback i).obj (power L r)) hP =
      r * degree f ((Scheme.Modules.pullback i).obj L) (hL.pullback i) := by
  have T : CurveTensorEulerInputs f := ⟨fun _ _ h h' ↦ h.moduleTensor h', fun M hM j hj ↦ by
    interval_cases j
    · exact (geometricCurveFinite f M hM).1
    · exact (geometricCurveFinite f M hM).2.1⟩
  obtain ⟨e, -⟩ := exists_pullback_power i L r
  rw [degree_eq_of_iso f e hP (power_isLine f T _ (hL.pullback i) r),
    degree_power f T (isDegreeAdditive f T)]

private theorem verticalDegree_power_nonneg {Y : Scheme.{0}} {L : Y.Modules} (hL : IsLineBundle L)
    (C : ModelCurve Y) (p : ℕ) [Fact p.Prime]
    (h : ∀ V : Vertical C L p, 0 ≤ verticalDegree C L V) (r : ℕ) (V : Vertical C (power L r) p) :
    0 ≤ verticalDegree C (power L r) V := by
  have hC : IsLineBundle (curveLine C L) := hL.pullback C.inclusion
  obtain ⟨h0, h1, -⟩ := geometricCurveFinite V.structureMap (curveLine C L) hC
  have h2 := h ⟨V.structureMap, hC, h0, h1, V.finiteO0, V.finiteO1⟩
  have h3 : degree V.structureMap (curveLine C (power L r)) V.line =
      r * degree V.structureMap (curveLine C L) hC :=
    degree_pullback_power V.structureMap C.inclusion hL r V.line
  unfold verticalDegree at h2 ⊢
  rw [h3]
  push_cast
  rw [mul_assoc]
  exact mul_nonneg (Nat.cast_nonneg r) h2

private theorem geometricDegree_power_nonneg {k : Type} [Field k] {Y : Scheme.{0}}
    (f : Y ⟶ Spec (.of k)) {L : Y.Modules} (hL : IsLineBundle L)
    (h : ∀ C : GeometricCurve k Y f L, 0 ≤ degree (C.inclusion ≫ f)
      ((Scheme.Modules.pullback C.inclusion).obj L) C.line) (r : ℕ)
    (C : GeometricCurve k Y f (power L r)) :
    0 ≤ degree (C.inclusion ≫ f) ((Scheme.Modules.pullback C.inclusion).obj (power L r))
      C.line := by
  obtain ⟨h0, h1, -⟩ := geometricCurveFinite (C.inclusion ≫ f) _ (hL.pullback C.inclusion)
  rw [degree_pullback_power (C.inclusion ≫ f) C.inclusion hL r C.line]
  exact mul_nonneg (Int.natCast_nonneg r) (h
    { C with line := hL.pullback C.inclusion, finiteH0 := h0, finiteH1 := h1 })

/-! ### Nefness of tensor powers of models -/

variable {K : Type} [Field K] {A : AdelicField K} {X : Over (Spec (.of K))}
  {L : X.left.Modules}

private theorem nonempty_geometricNefModel_power (k : Type) [Field k] (embedding : k →+* K)
    {m : ModelMetric (A := A) (X := X) (L := L)} (h : GeometricNefModel k embedding m) (r : ℕ) :
    Nonempty (GeometricNefModel k embedding (rationalModelPower m r)) :=
  ⟨{ h with
     nef := geometricDegree_power_nonneg (m.integral.model.structureMap ≫ h.baseMap)
       m.integral.model.isLine h.nef r }⟩

private theorem nonempty_arithmeticNefModel_power {m : ModelMetric (A := A) (X := X) (L := L)}
    (h : ArithmeticNefModel m) (r : ℕ) :
    Nonempty (ArithmeticNefModel (rationalModelPower m r)) := by
  have hL := m.integral.model.isLine
  exact ⟨{
    projective := h.projective
    flat := h.flat
    archimedean := h.archimedean
    hermitian := hermitianPower h.hermitian hL r
    normalized := isModelMetric_power h.normalized (swapMap m.metric.line m.denominator r)
      ((m.metric.line.power r).power m.denominator)
    nef := ⟨isSemipositive_hermitianPower h.nef.1 hL r, fun C p hp ↦
      let _ : Fact p.Prime := ⟨hp⟩
      verticalDegree_power_nonneg hL C p (h.nef.2.1 C p hp) r,
      fun C Q P s ↦ horizontalDegree_hermitianPower_nonneg hL Q (h.nef.2.2 C Q) r P s⟩ }⟩

private theorem nonempty_nefModel_power (G : GroundBase (K := K))
    {m : ModelMetric (A := A) (X := X) (L := L)} (h : Nonempty (NefModel G m)) (r : ℕ) :
    Nonempty (NefModel G (rationalModelPower m r)) := by
  obtain ⟨h⟩ := h
  cases G with
  | integers => exact nonempty_arithmeticNefModel_power h r
  | geometric k embedding => exact nonempty_geometricNefModel_power k embedding h r

variable (G : GroundBase (K := K)) (B : EffectiveBoundary A X)

/-- Strongly nef model limits satisfy the source's auxiliary-line nef definition. -/
theorem stronglyNefNef (m : FixedGaugeAdelicMetric (L := L) B)
    (H : IsStronglyNef G B m) :
    IsNef G B m := by
  obtain ⟨S, hS, hn⟩ := H
  have hL := (S.model 0).metric.line
  refine ⟨L, m, ⟨S, hS, hn⟩, fun a _ ↦ ?_⟩
  let P := AdelicCompletionOperations.power A X L B m a
    (RationalAdelicModelOperations.allPlacePower A X L hL a)
  let T := AdelicCompletionOperations.allPlaceTensor A X (power L a) L (hL.power a) hL
  obtain ⟨R, hR⟩ := exists_tensorResult S hS P T
  exact ⟨_, P, T, R, sequencePower S (a + 1), hR.symm,
    fun n ↦ nonempty_nefModel_power G (hn n) (a + 1)⟩

end WantedExt.AlgebraicGeometry.AdelicSemipositiveClosures
