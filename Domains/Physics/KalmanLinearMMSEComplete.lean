/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.KalmanFilter
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Kalman linear MMSE optimality without Gaussianity -/

namespace WantedExt.Physics

open MeasureTheory ProbabilityTheory Matrix
open Cslib.MachineLearning.Sequence.KalmanFilter
open scoped BigOperators Matrix.Norms.Elementwise

/-- Affine estimators from a finite observation history, with arbitrary matrix coefficients. -/
public def affineHistorySpace {Ω n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {k : ℕ}
    (Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p) : Set (Ω → EuclideanSpace ℝ n) :=
  {Y | ∃ (a : EuclideanSpace ℝ n) (L : Fin (k + 1) → Matrix n p ℝ),
    Y = fun ω => a + ∑ j, toEuclideanLin (L j) (Z j ω)}

section Helpers

private lemma memLp_coord {Ω a : Type*} [MeasurableSpace Ω] [Fintype a]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ a} (hX : MemLp X 2 μ) (i : a) :
    MemLp (fun ω => X ω i) 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

private lemma memLp_toEuclideanLin {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b] [DecidableEq b]
    {μ : Measure Ω} (A : Matrix a b ℝ) {X : Ω → EuclideanSpace ℝ b} (hX : MemLp X 2 μ) :
    MemLp (fun ω => toEuclideanLin A (X ω)) 2 μ :=
  (toEuclideanLin A).toContinuousLinearMap.comp_memLp' hX

private lemma memLp_finset_sum {Ω a ι : Type*} [MeasurableSpace Ω] [Fintype a]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset ι) (f : ι → Ω → EuclideanSpace ℝ a)
    (hf : ∀ j ∈ s, MemLp (f j) 2 μ) :
    MemLp (fun ω => ∑ j ∈ s, f j ω) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact memLp_const (0 : EuclideanSpace ℝ a)
  | insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun ω => ∑ i ∈ insert j s, f i ω) = fun ω => f j ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert hj
    rw [hfun]
    exact h1.add h2

private lemma integrable_of_memLp_two {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → E} (hX : MemLp X 2 μ) :
    Integrable X μ :=
  hX.integrable one_le_two

private lemma integrable_finset_sum' {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ j ∈ s, Integrable (f j) μ) :
    Integrable (fun ω => ∑ j ∈ s, f j ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero Ω E μ
  | insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun ω => ∑ i ∈ insert j s, f i ω) = fun ω => f j ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert hj
    rw [hfun]
    exact h1.add h2

private lemma integral_finset_sum' {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} (s : Finset ι) (f : ι → Ω → E)
    (hf : ∀ j ∈ s, Integrable (f j) μ) :
    ∫ ω, ∑ j ∈ s, f j ω ∂μ = ∑ j ∈ s, ∫ ω, f j ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := integrable_finset_sum' s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun ω => ∑ i ∈ insert j s, f i ω) = fun ω => f j ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert hj
    rw [hfun, integral_add h1 h2, Finset.sum_insert hj,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integral_coord {Ω a : Type*} [MeasurableSpace Ω] [Fintype a]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ a}
    (hX : MemLp X 2 μ) (i : a) :
    (∫ ω, X ω ∂μ) i = ∫ ω, X ω i ∂μ := by
  simpa using ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    (integrable_of_memLp_two hX)).symm

private lemma integral_toEuclideanLin {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b] [DecidableEq b]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (A : Matrix a b ℝ)
    {X : Ω → EuclideanSpace ℝ b} (hX : MemLp X 2 μ) :
    ∫ ω, toEuclideanLin A (X ω) ∂μ = toEuclideanLin A (∫ ω, X ω ∂μ) :=
  (toEuclideanLin A).toContinuousLinearMap.integral_comp_comm (integrable_of_memLp_two hX)

private noncomputable def crossMom {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ a) (Y : Ω → EuclideanSpace ℝ b) :
    Matrix a b ℝ :=
  ∫ ω, vecMulVec (X ω).ofLp (Y ω).ofLp ∂μ

private lemma crossMom_apply {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ a} {Y : Ω → EuclideanSpace ℝ b}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (i : a) (j : b) :
    crossMom μ X Y i j = ∫ ω, X ω i * Y ω j ∂μ := by
  classical
  let eval : Matrix a b ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M => M i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  have hcomm := eval.integral_comp_comm (μ := μ)
    (φ := fun ω => vecMulVec (X ω).ofLp (Y ω).ofLp) ?_
  · exact hcomm.symm
  · have hfun : (fun ω => vecMulVec (X ω).ofLp (Y ω).ofLp) =
        fun ω => ∑ i' : a, ∑ j' : b, (X ω i' * Y ω j') • Matrix.single i' j' (1 : ℝ) := by
      ext ω i' j'
      simp [vecMulVec_apply, Matrix.sum_apply, Matrix.single_apply, ite_and]
    rw [hfun]
    refine integrable_finset_sum' _ _ fun i' _ => integrable_finset_sum' _ _ fun j' _ => ?_
    exact ((memLp_coord hX i').integrable_mul (memLp_coord hY j')).smul_const _

private lemma crossMom_congr_ae {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} {X X' : Ω → EuclideanSpace ℝ a} {Y Y' : Ω → EuclideanSpace ℝ b}
    (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    crossMom μ X Y = crossMom μ X' Y' := by
  unfold crossMom
  refine integral_congr_ae ?_
  filter_upwards [hX, hY] with ω hωX hωY
  rw [hωX, hωY]

private lemma crossMom_transpose {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ a} {Y : Ω → EuclideanSpace ℝ b}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (crossMom μ X Y)ᵀ = crossMom μ Y X := by
  ext j i
  rw [Matrix.transpose_apply, crossMom_apply hX hY, crossMom_apply hY hX]
  congr 1; ext ω; ring

private lemma crossMom_add_left {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} {X₁ X₂ : Ω → EuclideanSpace ℝ a} {Y : Ω → EuclideanSpace ℝ b}
    (hX₁ : MemLp X₁ 2 μ) (hX₂ : MemLp X₂ 2 μ) (hY : MemLp Y 2 μ) :
    crossMom μ (fun ω => X₁ ω + X₂ ω) Y = crossMom μ X₁ Y + crossMom μ X₂ Y := by
  have hadd : MemLp (fun ω => X₁ ω + X₂ ω) 2 μ := hX₁.add hX₂
  ext i j
  rw [Matrix.add_apply, crossMom_apply hadd hY, crossMom_apply hX₁ hY, crossMom_apply hX₂ hY]
  have h1 := (memLp_coord hX₁ i).integrable_mul (memLp_coord hY j)
  have h2 := (memLp_coord hX₂ i).integrable_mul (memLp_coord hY j)
  simpa [add_mul] using integral_add h1 h2

private lemma crossMom_add_right {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ a} {Y₁ Y₂ : Ω → EuclideanSpace ℝ b}
    (hX : MemLp X 2 μ) (hY₁ : MemLp Y₁ 2 μ) (hY₂ : MemLp Y₂ 2 μ) :
    crossMom μ X (fun ω => Y₁ ω + Y₂ ω) = crossMom μ X Y₁ + crossMom μ X Y₂ := by
  have hadd : MemLp (fun ω => Y₁ ω + Y₂ ω) 2 μ := hY₁.add hY₂
  ext i j
  rw [Matrix.add_apply, crossMom_apply hX hadd, crossMom_apply hX hY₁, crossMom_apply hX hY₂]
  have h1 := (memLp_coord hX i).integrable_mul (memLp_coord hY₁ j)
  have h2 := (memLp_coord hX i).integrable_mul (memLp_coord hY₂ j)
  simpa [mul_add] using integral_add h1 h2

private lemma crossMom_sub_left {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} {X₁ X₂ : Ω → EuclideanSpace ℝ a} {Y : Ω → EuclideanSpace ℝ b}
    (hX₁ : MemLp X₁ 2 μ) (hX₂ : MemLp X₂ 2 μ) (hY : MemLp Y 2 μ) :
    crossMom μ (fun ω => X₁ ω - X₂ ω) Y = crossMom μ X₁ Y - crossMom μ X₂ Y := by
  have hsub : MemLp (fun ω => X₁ ω - X₂ ω) 2 μ := hX₁.sub hX₂
  ext i j
  rw [Matrix.sub_apply, crossMom_apply hsub hY, crossMom_apply hX₁ hY, crossMom_apply hX₂ hY]
  have h1 := (memLp_coord hX₁ i).integrable_mul (memLp_coord hY j)
  have h2 := (memLp_coord hX₂ i).integrable_mul (memLp_coord hY j)
  simpa [sub_mul] using integral_sub h1 h2

private lemma crossMom_sub_right {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ a} {Y₁ Y₂ : Ω → EuclideanSpace ℝ b}
    (hX : MemLp X 2 μ) (hY₁ : MemLp Y₁ 2 μ) (hY₂ : MemLp Y₂ 2 μ) :
    crossMom μ X (fun ω => Y₁ ω - Y₂ ω) = crossMom μ X Y₁ - crossMom μ X Y₂ := by
  have hsub : MemLp (fun ω => Y₁ ω - Y₂ ω) 2 μ := hY₁.sub hY₂
  ext i j
  rw [Matrix.sub_apply, crossMom_apply hX hsub, crossMom_apply hX hY₁, crossMom_apply hX hY₂]
  have h1 := (memLp_coord hX i).integrable_mul (memLp_coord hY₁ j)
  have h2 := (memLp_coord hX i).integrable_mul (memLp_coord hY₂ j)
  simpa [mul_sub] using integral_sub h1 h2

private lemma crossMom_toEuclideanLin_left {Ω a b c : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b] [DecidableEq b] [Fintype c]
    {μ : Measure Ω} (A : Matrix a b ℝ) {X : Ω → EuclideanSpace ℝ b}
    {Y : Ω → EuclideanSpace ℝ c} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossMom μ (fun ω => toEuclideanLin A (X ω)) Y = A * crossMom μ X Y := by
  ext i j
  rw [crossMom_apply (memLp_toEuclideanLin A hX) hY, Matrix.mul_apply]
  have hterm : ∀ ω, toEuclideanLin A (X ω) i * Y ω j = ∑ k : b, A i k * (X ω k * Y ω j) := by
    intro ω
    have hcoord : toEuclideanLin A (X ω) i = ∑ k : b, A i k * X ω k := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hcoord, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm]
  rw [integral_finset_sum']
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, crossMom_apply hX hY]
  · intro k _
    exact ((memLp_coord hX k).integrable_mul (memLp_coord hY j)).const_mul _

private lemma crossMom_toEuclideanLin_right {Ω a b c : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b] [DecidableEq b] [Fintype c]
    {μ : Measure Ω} (B : Matrix c b ℝ) {X : Ω → EuclideanSpace ℝ a}
    {Y : Ω → EuclideanSpace ℝ b} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    crossMom μ X (fun ω => toEuclideanLin B (Y ω)) = crossMom μ X Y * Bᵀ := by
  have h := crossMom_toEuclideanLin_left B hY hX
  rw [← Matrix.transpose_transpose (crossMom μ X (fun ω => toEuclideanLin B (Y ω))),
    crossMom_transpose hX (memLp_toEuclideanLin B hY), h, Matrix.transpose_mul,
    crossMom_transpose hY hX]

private lemma crossMom_const_right {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ a}
    (hX : MemLp X 2 μ) (hX0 : ∫ ω, X ω ∂μ = 0) (c : EuclideanSpace ℝ b) :
    crossMom μ X (fun _ => c) = 0 := by
  ext i j
  rw [crossMom_apply hX (memLp_const c), integral_mul_const, ← integral_coord hX i, hX0]
  simp

private lemma crossMom_const_left {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → EuclideanSpace ℝ b}
    (hY : MemLp Y 2 μ) (hY0 : ∫ ω, Y ω ∂μ = 0) (c : EuclideanSpace ℝ a) :
    crossMom μ (fun _ => c) Y = 0 := by
  have h := crossMom_const_right hY hY0 c
  rw [← Matrix.transpose_transpose (crossMom μ (fun _ => c) Y),
    crossMom_transpose (memLp_const c) hY, h, Matrix.transpose_zero]

private lemma crossMom_finset_sum_right {Ω a b ι : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → EuclideanSpace ℝ a} (hX : MemLp X 2 μ)
    (s : Finset ι) (f : ι → Ω → EuclideanSpace ℝ b) (hf : ∀ j ∈ s, MemLp (f j) 2 μ) :
    crossMom μ X (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, crossMom μ X (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext i j
    have h0 : MemLp (fun _ : Ω => (0 : EuclideanSpace ℝ b)) 2 μ := memLp_const 0
    simp only [Finset.sum_empty]
    rw [crossMom_apply hX h0]
    simp
  | insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := memLp_finset_sum s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsum : (fun ω => ∑ i ∈ insert j s, f i ω) = fun ω => f j ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert hj
    rw [hsum, crossMom_add_right hX h1 h2, Finset.sum_insert hj,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma crossMom_eq_cov_of_mean_zero_right {Ω a b : Type*} [MeasurableSpace Ω]
    [Fintype a] [Fintype b]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ a} {Y : Ω → EuclideanSpace ℝ b}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hY0 : ∫ ω, Y ω ∂μ = 0) (i : a) (j : b) :
    crossMom μ X Y i j = covariance (fun ω => X ω i) (fun ω => Y ω j) μ := by
  rw [crossMom_apply hX hY, covariance_eq_sub (memLp_coord hX i) (memLp_coord hY j)]
  have hj : ∫ ω, Y ω j ∂μ = 0 := by rw [← integral_coord hY j, hY0]; rfl
  simp [hj]

private lemma crossMom_self_posSemidef {Ω a : Type*} [MeasurableSpace Ω]
    [Fintype a] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ a} (hX : MemLp X 2 μ) :
    (crossMom μ X X).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, crossMom_apply hX hX]
    congr 1; ext ω; ring
  · intro v
    simp only [star_trivial]
    have hsum : (v.sum fun i xi => v.sum fun j xj => xi * crossMom μ X X i j * xj) =
        ∫ ω, (v.sum fun i xi => xi * X ω i) ^ 2 ∂μ := by
      simp only [Finsupp.sum]
      have hsq : ∀ ω, (∑ i ∈ v.support, v i * X ω i) ^ 2 =
          ∑ i ∈ v.support, ∑ j ∈ v.support, v i * (X ω i * X ω j) * v j := by
        intro ω
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hsq]
      rw [integral_finset_sum']
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum']
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_mul_const, integral_const_mul, crossMom_apply hX hX]
        · intro j _
          exact (((memLp_coord hX i).integrable_mul (memLp_coord hX j)).const_mul
            (v i)).mul_const (v j)
      · intro i _
        refine integrable_finset_sum' _ _ fun j _ => ?_
        exact (((memLp_coord hX i).integrable_mul (memLp_coord hX j)).const_mul
          (v i)).mul_const (v j)
    rw [hsum]
    exact integral_nonneg fun ω => sq_nonneg _

private lemma crossMom_self_trace {Ω a : Type*} [MeasurableSpace Ω]
    [Fintype a] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ a} (hX : MemLp X 2 μ) :
    (crossMom μ X X).trace = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hnorm : ∀ ω, ‖X ω‖ ^ 2 = ∑ i : a, X ω i * X ω i := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp [Real.norm_eq_abs, sq]
  simp_rw [hnorm]
  rw [integral_finset_sum']
  · refine Finset.sum_congr rfl fun i _ => crossMom_apply hX hX i i
  · intro i _
    exact (memLp_coord hX i).integrable_mul (memLp_coord hX i)

private lemma integral_norm_sq_eq_zero_iff {Ω a : Type*} [MeasurableSpace Ω]
    [Fintype a] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ a} (hX : MemLp X 2 μ) :
    (∫ ω, ‖X ω‖ ^ 2 ∂μ = 0) ↔ X =ᵐ[μ] 0 := by
  have hint : Integrable (fun ω => ‖X ω‖ ^ 2) μ := by
    simpa [Real.rpow_two] using hX.integrable_norm_rpow (by norm_num) (by norm_num)
  rw [integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hint]
  constructor
  · intro h
    filter_upwards [h] with ω hω
    simpa [Pi.zero_apply] using hω
  · intro h
    filter_upwards [h] with ω hω
    simp [hω]

private lemma predictedBelief_cov_indep {n r p : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [Fintype p] [DecidableEq p]
    (F : ℕ → Matrix n n ℝ) (G : ℕ → Matrix n r ℝ) (Q : ℕ → Matrix r r ℝ)
    (H : ℕ → Matrix n p ℝ) (R : ℕ → Matrix p p ℝ) (b₀ : Belief n) :
    ∀ (k : ℕ) (ζ ζ' : Fin k → EuclideanSpace ℝ p),
      (predictedBelief F G Q H R b₀ k ζ).cov = (predictedBelief F G Q H R b₀ k ζ').cov
  | 0, _, _ => rfl
  | k + 1, ζ, ζ' => by
    simp only [predictedBelief, predict, update, gain,
      predictedBelief_cov_indep F G Q H R b₀ k (Fin.init ζ) (Fin.init ζ')]

private lemma affineHistorySpace_const {Ω n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {k : ℕ}
    (Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p) (a : EuclideanSpace ℝ n) :
    (fun _ : Ω => a) ∈ affineHistorySpace Z :=
  ⟨a, fun _ => 0, by ext ω; simp⟩

private lemma affineHistorySpace_var {Ω p : Type*} [Fintype p] [DecidableEq p] {k : ℕ}
    (Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p) (j : Fin (k + 1)) :
    Z j ∈ affineHistorySpace Z := by
  refine ⟨0, fun i => if i = j then (1 : Matrix p p ℝ) else 0, ?_⟩
  ext ω c
  have hsum : (∑ i : Fin (k + 1), toEuclideanLin (if i = j then (1 : Matrix p p ℝ) else 0)
      (Z i ω)) = Z j ω := by
    rw [Finset.sum_eq_single j]
    · simp [Matrix.toEuclideanLin]
    · intro i _ hij; simp [hij]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rw [hsum, zero_add]

private lemma affineHistorySpace_add {Ω n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {k : ℕ}
    {Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p} {X Y : Ω → EuclideanSpace ℝ n}
    (hX : X ∈ affineHistorySpace Z) (hY : Y ∈ affineHistorySpace Z) :
    (fun ω => X ω + Y ω) ∈ affineHistorySpace Z := by
  rcases hX with ⟨a₁, L₁, rfl⟩
  rcases hY with ⟨a₂, L₂, rfl⟩
  refine ⟨a₁ + a₂, fun j => L₁ j + L₂ j, ?_⟩
  ext ω
  simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  abel

private lemma affineHistorySpace_sub {Ω n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {k : ℕ}
    {Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p} {X Y : Ω → EuclideanSpace ℝ n}
    (hX : X ∈ affineHistorySpace Z) (hY : Y ∈ affineHistorySpace Z) :
    (fun ω => X ω - Y ω) ∈ affineHistorySpace Z := by
  rcases hX with ⟨a₁, L₁, rfl⟩
  rcases hY with ⟨a₂, L₂, rfl⟩
  refine ⟨a₁ - a₂, fun j => L₁ j - L₂ j, ?_⟩
  ext ω
  simp only [map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
  abel

private lemma affineHistorySpace_toEuclideanLin {Ω m n p : Type*}
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    {k : ℕ} {Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p}
    (A : Matrix m n ℝ) {X : Ω → EuclideanSpace ℝ n}
    (hX : X ∈ affineHistorySpace Z) :
    (fun ω => toEuclideanLin A (X ω)) ∈ affineHistorySpace Z := by
  rcases hX with ⟨a, L, rfl⟩
  refine ⟨toEuclideanLin A a, fun j => A * L j, ?_⟩
  funext ω
  simp only [map_add, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ext c
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma affineHistorySpace_extend {Ω n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {k : ℕ}
    (Z : ℕ → Ω → EuclideanSpace ℝ p) {X : Ω → EuclideanSpace ℝ n}
    (hX : X ∈ affineHistorySpace (fun j : Fin (k + 1) => Z j)) :
    X ∈ affineHistorySpace (fun j : Fin (k + 2) => Z j) := by
  rcases hX with ⟨a, L, rfl⟩
  refine ⟨a, Fin.snoc L 0, ?_⟩
  ext ω
  simp [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma affineHistorySpace_trans {Ω n p : Type*} [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] {k : ℕ}
    {W Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p}
    (hW : ∀ j : Fin (k + 1), W j ∈ affineHistorySpace Z) :
    affineHistorySpace (n := n) W ⊆ affineHistorySpace (n := n) Z := by
  intro Y hY
  rcases hY with ⟨a, L, rfl⟩
  have hsum : (fun ω => ∑ j : Fin (k + 1), toEuclideanLin (L j) (W j ω)) ∈
      affineHistorySpace Z := by
    have hmem : ∀ s : Finset (Fin (k + 1)),
        (fun ω => ∑ j ∈ s, toEuclideanLin (L j) (W j ω)) ∈ affineHistorySpace Z := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simpa using affineHistorySpace_const (n := n) Z 0
      | insert j s hj ih =>
        have hterm := affineHistorySpace_toEuclideanLin (L j) (hW j)
        simpa [Finset.sum_insert hj] using affineHistorySpace_add hterm ih
    exact hmem Finset.univ
  exact affineHistorySpace_add (affineHistorySpace_const Z a) hsum

private lemma crossMom_eq_zero_of_mem_affineHistorySpace {Ω a b p : Type*}
    [MeasurableSpace Ω] [Fintype a] [Fintype b] [DecidableEq b]
    [Fintype p] [DecidableEq p] {k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p} (hZ : ∀ j, MemLp (Z j) 2 μ)
    {E : Ω → EuclideanSpace ℝ a} (hE : MemLp E 2 μ) (hE0 : ∫ ω, E ω ∂μ = 0)
    (hEZ : ∀ j, crossMom μ E (Z j) = 0)
    {Y : Ω → EuclideanSpace ℝ b} (hY : Y ∈ affineHistorySpace Z) :
    crossMom μ E Y = 0 := by
  rcases hY with ⟨c, L, rfl⟩
  have hsum_lp : MemLp (fun ω => ∑ j, toEuclideanLin (L j) (Z j ω)) 2 μ :=
    memLp_finset_sum _ _ fun j _ => memLp_toEuclideanLin (L j) (hZ j)
  rw [crossMom_add_right hE (memLp_const c) hsum_lp, crossMom_const_right hE hE0 c, zero_add,
    crossMom_finset_sum_right hE _ _ fun j _ => memLp_toEuclideanLin (L j) (hZ j)]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [crossMom_toEuclideanLin_right (L j) hE (hZ j), hEZ j, Matrix.zero_mul]

private lemma memLp_of_mem_affineHistorySpace {Ω n p : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p] {k : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p} (hZ : ∀ j, MemLp (Z j) 2 μ)
    {Y : Ω → EuclideanSpace ℝ n} (hY : Y ∈ affineHistorySpace Z) :
    MemLp Y 2 μ := by
  rcases hY with ⟨a, L, rfl⟩
  exact (memLp_const a).add (memLp_finset_sum _ _ fun j _ => memLp_toEuclideanLin (L j) (hZ j))

end Helpers

/-- For a discrete-time linear system on a probability space, square-integrable initial state
and centered process and measurement noises need only be mutually uncorrelated. Their
covariances are `P₀`, `Q k` and `R k`, with `P₀` and `Q k` positive semidefinite and `R k`
positive definite. No Gaussian law or independence is assumed. The system equations hold almost
surely. Finite index types express finite-dimensional real state, process and observation spaces.

The algebraic recursion `predictedBelief` / `filteredBelief`, initialized with `⟨m₀, P₀⟩`, uses
the existing `gain` and covariance update whose Schur form is `update_cov_eq`. The observation
operator here is `H k : Matrix p n ℝ`; its transpose is passed to the history API, which itself
transposes its argument. Prediction at time zero uses the empty history; filtering at time `k`
includes the observation at `k`. Covariance parameters are evaluated at the zero history.

The innovation covariance is positive definite and equals the innovation second moment.
Innovations are centered and pairwise uncorrelated and generate the same affine estimator space
as observations through the current time. The filtered estimate belongs to this space, its error
is centered and orthogonal to every current or past observation, and its error second moment is
the filtered covariance parameter. Every affine competitor has a larger error second moment in
Loewner order. Equality of mean squared Euclidean error with the filtered covariance trace holds
exactly for competitors equal to the filtered estimate almost surely. Error second moments are
uncentered outer products, so the comparison includes the bias of an affine competitor.

Sources: R. E. Kalman, *A New Approach to Linear Filtering and Prediction Problems*, Journal of
Basic Engineering 82(1) (1960), 35–45, https://doi.org/10.1115/1.3662552, for linear filtering by
orthogonal projection. For the recursion and one-step gain optimization, see T. D. Barfoot, *State
Estimation for Robotics*, Cambridge University Press (2017), §3.3, pp. 58–70, especially equations
(3.129)–(3.135), https://doi.org/10.1017/9781316671528. -/
public theorem kalman_linearMMSE_optimality {Ω n r p : Type*} [MeasurableSpace Ω]
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype p] [DecidableEq p]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Matrix n n ℝ) (G : ℕ → Matrix n r ℝ) (H : ℕ → Matrix p n ℝ)
    (Q : ℕ → Matrix r r ℝ) (R : ℕ → Matrix p p ℝ)
    (m₀ : EuclideanSpace ℝ n) (P₀ : Matrix n n ℝ)
    (x : ℕ → Ω → EuclideanSpace ℝ n) (w : ℕ → Ω → EuclideanSpace ℝ r)
    (v z : ℕ → Ω → EuclideanSpace ℝ p)
    (hx₀ : MemLp (x 0) 2 μ) (hw : ∀ k, MemLp (w k) 2 μ)
    (hv : ∀ k, MemLp (v k) 2 μ)
    (hx : ∀ k, x (k + 1) =ᵐ[μ] fun ω =>
      toEuclideanLin (F k) (x k ω) + toEuclideanLin (G k) (w k ω))
    (hz : ∀ k, z k =ᵐ[μ] fun ω => toEuclideanLin (H k) (x k ω) + v k ω)
    (hm₀ : ∫ ω, x 0 ω ∂μ = m₀)
    (hP₀ : ∀ i j, covariance (fun ω => x 0 ω i) (fun ω => x 0 ω j) μ = P₀ i j)
    (hP₀_nonneg : P₀.PosSemidef)
    (hw_mean : ∀ k, ∫ ω, w k ω ∂μ = 0)
    (hv_mean : ∀ k, ∫ ω, v k ω ∂μ = 0)
    (hQ : ∀ k i j, covariance (fun ω => w k ω i) (fun ω => w k ω j) μ = Q k i j)
    (hR : ∀ k i j, covariance (fun ω => v k ω i) (fun ω => v k ω j) μ = R k i j)
    (hQ_nonneg : ∀ k, (Q k).PosSemidef) (hR_pos : ∀ k, (R k).PosDef)
    (hxw : ∀ k i j, covariance (fun ω => x 0 ω i) (fun ω => w k ω j) μ = 0)
    (hxv : ∀ k i j, covariance (fun ω => x 0 ω i) (fun ω => v k ω j) μ = 0)
    (hww : ∀ k l, k ≠ l → ∀ i j,
      covariance (fun ω => w k ω i) (fun ω => w l ω j) μ = 0)
    (hvv : ∀ k l, k ≠ l → ∀ i j,
      covariance (fun ω => v k ω i) (fun ω => v l ω j) μ = 0)
    (hwv : ∀ k l i j, covariance (fun ω => w k ω i) (fun ω => v l ω j) μ = 0) :
    let b₀ : Belief n := ⟨m₀, P₀⟩
    let prior : ℕ → Ω → Belief n := fun k ω =>
      predictedBelief F G Q (fun j => (H j)ᵀ) R b₀ k (fun j => z j ω)
    let posterior : ℕ → Ω → Belief n := fun k ω =>
      filteredBelief F G Q (fun j => (H j)ᵀ) R b₀ k (fun j => z j ω)
    let xhat : ℕ → Ω → EuclideanSpace ℝ n := fun k ω => (posterior k ω).mean
    let Pminus : ℕ → Matrix n n ℝ := fun k =>
      (predictedBelief F G Q (fun j => (H j)ᵀ) R b₀ k 0).cov
    let Pplus : ℕ → Matrix n n ℝ := fun k =>
      (filteredBelief F G Q (fun j => (H j)ᵀ) R b₀ k 0).cov
    let innovation : ℕ → Ω → EuclideanSpace ℝ p := fun k ω =>
      z k ω - toEuclideanLin (H k) (prior k ω).mean
    let S : ℕ → Matrix p p ℝ := fun k => H k * Pminus k * (H k)ᵀ + R k
    let secondMoment : (Ω → EuclideanSpace ℝ n) → Matrix n n ℝ := fun e =>
      ∫ ω, vecMulVec (e ω).ofLp (e ω).ofLp ∂μ
    ∀ k,
      (S k).PosDef ∧
      S k = ∫ ω, vecMulVec (innovation k ω).ofLp (innovation k ω).ofLp ∂μ ∧
      (∀ j : Fin (k + 1), ∫ ω, innovation j ω ∂μ = 0) ∧
      (∀ i j : Fin (k + 1), i ≠ j →
        ∫ ω, vecMulVec (innovation i ω).ofLp (innovation j ω).ofLp ∂μ = 0) ∧
      (∀ d : ℕ, affineHistorySpace (n := Fin d) (fun j : Fin (k + 1) => innovation j) =
        affineHistorySpace (n := Fin d) (fun j : Fin (k + 1) => z j)) ∧
      xhat k ∈ affineHistorySpace (fun j : Fin (k + 1) => z j) ∧
      (∫ ω, x k ω - xhat k ω ∂μ = 0) ∧
      (∀ j : Fin (k + 1),
        ∫ ω, vecMulVec (x k ω - xhat k ω).ofLp (z j ω).ofLp ∂μ = 0) ∧
      Pplus k = secondMoment (fun ω => x k ω - xhat k ω) ∧
      ∀ (a : EuclideanSpace ℝ n) (L : Fin (k + 1) → Matrix n p ℝ),
        let competitor : Ω → EuclideanSpace ℝ n :=
          fun ω => a + ∑ j, toEuclideanLin (L j) (z j ω)
        (secondMoment (fun ω => x k ω - competitor ω) - Pplus k).PosSemidef ∧
        ((∫ ω, ‖x k ω - competitor ω‖ ^ 2 ∂μ) = (Pplus k).trace ↔
          competitor =ᵐ[μ] xhat k) := by
  intro b₀ prior posterior xhat Pminus Pplus innovation S secondMoment
  let xpred : ℕ → Ω → EuclideanSpace ℝ n := fun k ω => (prior k ω).mean
  let K : ℕ → Matrix n p ℝ := fun k => Pminus k * (H k)ᵀ * (S k)⁻¹
  let eminus : ℕ → Ω → EuclideanSpace ℝ n := fun k ω => x k ω - xpred k ω
  let eplus : ℕ → Ω → EuclideanSpace ℝ n := fun k ω => x k ω - xhat k ω
  -- 1. Covariance recursions, PSD validity, and innovation covariance invertibility
  have hprior_cov : ∀ k ω, (prior k ω).cov = Pminus k := fun k ω =>
    predictedBelief_cov_indep F G Q (fun j => (H j)ᵀ) R b₀ k (fun j => z j ω) 0
  have hPminus_zero : Pminus 0 = P₀ := rfl
  have hPplus_eq : ∀ k, Pplus k = (1 - K k * H k) * Pminus k := by
    intro k
    have hinit0 : (Fin.init (0 : Fin (k + 1) → EuclideanSpace ℝ p)) = 0 := by funext i; rfl
    dsimp [Pplus, filteredBelief, update, gain, K, S, Pminus]
    simp only [Matrix.transpose_transpose, hinit0]
  have hPminus_succ : ∀ k,
      Pminus (k + 1) = F k * Pplus k * (F k)ᵀ + G k * Q k * (G k)ᵀ := by
    intro k
    dsimp [Pminus, Pplus, predictedBelief, filteredBelief, predict]
  have hPminus_psd : ∀ k, (Pminus k).PosSemidef := by
    intro k
    induction k with
    | zero => exact hP₀_nonneg
    | succ k ih =>
      have hGQ : (G k * Q k * (G k)ᵀ).PosSemidef := by
        have := (hQ_nonneg k).mul_mul_conjTranspose_same (G k)
        simpa [conjTranspose_eq_transpose_of_trivial] using this
      have hupd : (filteredBelief F G Q (fun j => (H j)ᵀ) R b₀ k 0).Valid := by
        have hinit0 : (Fin.init (0 : Fin (k + 1) → EuclideanSpace ℝ p)) = 0 := by funext i; rfl
        have hvalid : (predictedBelief F G Q (fun j => (H j)ᵀ) R b₀ k
            (Fin.init (0 : Fin (k + 1) → EuclideanSpace ℝ p))).Valid := by
          rw [hinit0]; exact ih
        exact update_valid ((H k)ᵀ)ᵀ (0 : EuclideanSpace ℝ p) hvalid (hR_pos k)
      have hpred := predict_valid (F k) (G k * Q k * (G k)ᵀ) hupd hGQ
      simpa [Belief.Valid, predict, hPminus_succ k] using hpred
  have hS_posDef : ∀ k, (S k).PosDef := by
    intro k
    have hHPH : (H k * Pminus k * (H k)ᵀ).PosSemidef := by
      have := (hPminus_psd k).mul_mul_conjTranspose_same (H k)
      simpa [conjTranspose_eq_transpose_of_trivial] using this
    exact (hR_pos k).posSemidef_add hHPH
  have hinv_mul_S : ∀ k, (S k)⁻¹ * S k = 1 := fun k =>
    Matrix.nonsing_inv_mul (S k) (isUnit_iff_ne_zero.mpr (hS_posDef k).det_pos.ne')
  have hKS : ∀ k, K k * S k = Pminus k * (H k)ᵀ := by
    intro k
    dsimp [K]
    rw [Matrix.mul_assoc, hinv_mul_S k, Matrix.mul_one]
  have hPminus_symm : ∀ k, (Pminus k)ᵀ = Pminus k := fun k => by
    have h := (hPminus_psd k).1
    simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using h
  -- 2. Mean recursions for `xpred` and `xhat`
  have hxpred_zero : ∀ ω, xpred 0 ω = m₀ := fun _ => rfl
  have hxhat_eq : ∀ k ω,
      xhat k ω = xpred k ω + toEuclideanLin (K k) (innovation k ω) := by
    intro k ω
    dsimp [xhat, xpred, posterior, prior, filteredBelief, update, gain, innovation, K, S]
    have hinit : Fin.init (fun j : Fin (k + 1) => z j ω) = fun j : Fin k => z j ω := rfl
    rw [hinit, hprior_cov k ω]
    simp only [Matrix.transpose_transpose]
  have hxpred_succ : ∀ k ω, xpred (k + 1) ω = toEuclideanLin (F k) (xhat k ω) := by
    intro k ω
    dsimp [xpred, xhat, prior, posterior, predictedBelief, filteredBelief, predict]
  -- 3. `MemLp 2` for `x k` and `z k`
  have hx_lp : ∀ k, MemLp (x k) 2 μ := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      exact ((memLp_toEuclideanLin (F k) ih).add (memLp_toEuclideanLin (G k) (hw k))).ae_eq
        (hx k).symm
  have hz_lp : ∀ k, MemLp (z k) 2 μ := fun k =>
    ((memLp_toEuclideanLin (H k) (hx_lp k)).add (hv k)).ae_eq (hz k).symm
  -- 4. Second moments of `w k`, `v k`, and noise orthogonality
  have hww_mom : ∀ k, crossMom μ (w k) (w k) = Q k := by
    intro k; ext i j
    rw [crossMom_eq_cov_of_mean_zero_right (hw k) (hw k) (hw_mean k) i j, hQ k i j]
  have hvv_mom : ∀ k, crossMom μ (v k) (v k) = R k := by
    intro k; ext i j
    rw [crossMom_eq_cov_of_mean_zero_right (hv k) (hv k) (hv_mean k) i j, hR k i j]
  have hww_zero : ∀ k l, k ≠ l → crossMom μ (w k) (w l) = 0 := by
    intro k l hne; ext i j
    rw [crossMom_eq_cov_of_mean_zero_right (hw k) (hw l) (hw_mean l) i j, hww k l hne i j]
    rfl
  have hvv_zero : ∀ k l, k ≠ l → crossMom μ (v k) (v l) = 0 := by
    intro k l hne; ext i j
    rw [crossMom_eq_cov_of_mean_zero_right (hv k) (hv l) (hv_mean l) i j, hvv k l hne i j]
    rfl
  have hwv_zero : ∀ k l, crossMom μ (w k) (v l) = 0 := by
    intro k l; ext i j
    rw [crossMom_eq_cov_of_mean_zero_right (hw k) (hv l) (hv_mean l) i j, hwv k l i j]
    rfl
  have hvw_zero : ∀ k l, crossMom μ (v k) (w l) = 0 := by
    intro k l
    rw [← Matrix.transpose_transpose (crossMom μ (v k) (w l)),
      crossMom_transpose (hv k) (hw l), hwv_zero l k, Matrix.transpose_zero]
  have hxw_zero : ∀ k l, k ≤ l → crossMom μ (x k) (w l) = 0 := by
    intro k
    induction k with
    | zero =>
      intro l _
      ext i j
      rw [crossMom_eq_cov_of_mean_zero_right hx₀ (hw l) (hw_mean l) i j, hxw l i j]
      rfl
    | succ k ih =>
      intro l hle
      rw [crossMom_congr_ae (hx k) Filter.EventuallyEq.rfl,
        crossMom_add_left (memLp_toEuclideanLin (F k) (hx_lp k))
          (memLp_toEuclideanLin (G k) (hw k)) (hw l),
        crossMom_toEuclideanLin_left (F k) (hx_lp k) (hw l),
        crossMom_toEuclideanLin_left (G k) (hw k) (hw l),
        ih l (Nat.le_of_succ_le hle), hww_zero k l (Nat.ne_of_lt (Nat.lt_of_succ_le hle))]
      simp
  have hxv_zero : ∀ k l, crossMom μ (x k) (v l) = 0 := by
    intro k
    induction k with
    | zero =>
      intro l
      ext i j
      rw [crossMom_eq_cov_of_mean_zero_right hx₀ (hv l) (hv_mean l) i j, hxv l i j]
      rfl
    | succ k ih =>
      intro l
      rw [crossMom_congr_ae (hx k) Filter.EventuallyEq.rfl,
        crossMom_add_left (memLp_toEuclideanLin (F k) (hx_lp k))
          (memLp_toEuclideanLin (G k) (hw k)) (hv l),
        crossMom_toEuclideanLin_left (F k) (hx_lp k) (hv l),
        crossMom_toEuclideanLin_left (G k) (hw k) (hv l),
        ih l, hwv_zero k l]
      simp
  have hzw_zero : ∀ k l, k ≤ l → crossMom μ (z k) (w l) = 0 := by
    intro k l hle
    rw [crossMom_congr_ae (hz k) Filter.EventuallyEq.rfl,
      crossMom_add_left (memLp_toEuclideanLin (H k) (hx_lp k)) (hv k) (hw l),
      crossMom_toEuclideanLin_left (H k) (hx_lp k) (hw l),
      hxw_zero k l hle, hvw_zero k l]
    simp
  have hzv_zero : ∀ k l, k ≠ l → crossMom μ (z k) (v l) = 0 := by
    intro k l hne
    rw [crossMom_congr_ae (hz k) Filter.EventuallyEq.rfl,
      crossMom_add_left (memLp_toEuclideanLin (H k) (hx_lp k)) (hv k) (hv l),
      crossMom_toEuclideanLin_left (H k) (hx_lp k) (hv l),
      hxv_zero k l, hvv_zero k l hne]
    simp
  -- 5. Simultaneous induction on `k` for affine membership, means, covariances, orthogonality
  have hmain : ∀ k,
      xhat k ∈ affineHistorySpace (fun j : Fin (k + 1) => z j) ∧
      (∀ m, k = m + 1 → xpred (m + 1) ∈ affineHistorySpace (fun j : Fin (m + 1) => z j)) ∧
      MemLp (xpred k) 2 μ ∧
      MemLp (xhat k) 2 μ ∧
      MemLp (innovation k) 2 μ ∧
      (∫ ω, eminus k ω ∂μ = 0) ∧
      (∫ ω, innovation k ω ∂μ = 0) ∧
      (∫ ω, eplus k ω ∂μ = 0) ∧
      crossMom μ (eminus k) (eminus k) = Pminus k ∧
      crossMom μ (innovation k) (innovation k) = S k ∧
      (∀ j < k, crossMom μ (eminus k) (z j) = 0) ∧
      (∀ j ≤ k, crossMom μ (eplus k) (z j) = 0) ∧
      crossMom μ (eplus k) (eplus k) = Pplus k := by
    intro k
    induction k with
    | zero =>
      have hxpred0_fun : xpred 0 = fun _ => m₀ := funext hxpred_zero
      have hxpred0_lp : MemLp (xpred 0) 2 μ := by
        rw [hxpred0_fun]; exact memLp_const m₀
      have heminus0_lp : MemLp (eminus 0) 2 μ := (hx_lp 0).sub hxpred0_lp
      have hinnov0_ae : innovation 0 =ᵐ[μ] fun ω =>
          toEuclideanLin (H 0) (eminus 0 ω) + v 0 ω := by
        filter_upwards [hz 0] with ω hω
        dsimp [innovation, eminus]
        rw [hω, map_sub]
        abel
      have hinnov0_lp : MemLp (innovation 0) 2 μ :=
        (hz_lp 0).sub (memLp_toEuclideanLin (H 0) hxpred0_lp)
      have hxhat0_aff : xhat 0 ∈ affineHistorySpace (fun j : Fin 1 => z j) := by
        have hxhat0_eq : xhat 0 = fun ω =>
            (m₀ - toEuclideanLin (K 0) (toEuclideanLin (H 0) m₀)) +
              toEuclideanLin (K 0) (z 0 ω) := by
          funext ω
          rw [hxhat_eq 0 ω]
          dsimp [innovation, xpred]
          rw [show (prior 0 ω).mean = m₀ from rfl, map_sub]
          abel
        rw [hxhat0_eq]
        exact affineHistorySpace_add (affineHistorySpace_const _ _)
          (affineHistorySpace_toEuclideanLin (K 0) (affineHistorySpace_var _ 0))
      have hxhat0_lp : MemLp (xhat 0) 2 μ :=
        memLp_of_mem_affineHistorySpace (fun j => hz_lp j) hxhat0_aff
      have heminus0_mean : ∫ ω, eminus 0 ω ∂μ = 0 := by
        dsimp [eminus]
        rw [integral_sub (integrable_of_memLp_two (hx_lp 0)) (integrable_of_memLp_two hxpred0_lp)]
        have : ∫ ω, xpred 0 ω ∂μ = m₀ := by
          simp [hxpred_zero]
        rw [hm₀, this, sub_self]
      have hinnov0_mean : ∫ ω, innovation 0 ω ∂μ = 0 := by
        rw [integral_congr_ae hinnov0_ae,
          integral_add (integrable_of_memLp_two (memLp_toEuclideanLin (H 0) heminus0_lp))
            (integrable_of_memLp_two (hv 0)),
          integral_toEuclideanLin (H 0) heminus0_lp, heminus0_mean, hv_mean 0]
        simp
      have heplus0_eq : ∀ ω, eplus 0 ω = eminus 0 ω - toEuclideanLin (K 0) (innovation 0 ω) := by
        intro ω; dsimp [eplus, eminus]; rw [hxhat_eq 0 ω]; abel
      have heplus0_mean : ∫ ω, eplus 0 ω ∂μ = 0 := by
        have hfun : eplus 0 = fun ω => eminus 0 ω - toEuclideanLin (K 0) (innovation 0 ω) :=
          funext heplus0_eq
        rw [hfun, integral_sub (integrable_of_memLp_two heminus0_lp)
          (integrable_of_memLp_two (memLp_toEuclideanLin (K 0) hinnov0_lp)),
          heminus0_mean, integral_toEuclideanLin (K 0) hinnov0_lp, hinnov0_mean]
        simp
      have heminus0_mom : crossMom μ (eminus 0) (eminus 0) = Pminus 0 := by
        rw [hPminus_zero]
        ext i j
        rw [crossMom_apply heminus0_lp heminus0_lp, ← hP₀ i j, covariance]
        have hi : ∫ ω, x 0 ω i ∂μ = m₀ i := by rw [← integral_coord hx₀ i, hm₀]
        have hj : ∫ ω, x 0 ω j ∂μ = m₀ j := by rw [← integral_coord hx₀ j, hm₀]
        simp only [hi, hj]
        rfl
      have heminus0_v0 : crossMom μ (eminus 0) (v 0) = 0 := by
        dsimp [eminus]
        rw [crossMom_sub_left (hx_lp 0) hxpred0_lp (hv 0), hxv_zero 0 0, hxpred0_fun,
          crossMom_const_left (hv 0) (hv_mean 0) m₀, sub_self]
      have hv0_eminus0 : crossMom μ (v 0) (eminus 0) = 0 := by
        rw [← Matrix.transpose_transpose (crossMom μ (v 0) (eminus 0)),
          crossMom_transpose (hv 0) heminus0_lp, heminus0_v0, Matrix.transpose_zero]
      have hinnov0_mom : crossMom μ (innovation 0) (innovation 0) = S 0 := by
        have hadd0 : MemLp (fun ω => toEuclideanLin (H 0) (eminus 0 ω) + v 0 ω) 2 μ :=
          (memLp_toEuclideanLin (H 0) heminus0_lp).add (hv 0)
        rw [crossMom_congr_ae hinnov0_ae hinnov0_ae,
          crossMom_add_left (memLp_toEuclideanLin (H 0) heminus0_lp) (hv 0) hadd0,
          crossMom_add_right (memLp_toEuclideanLin (H 0) heminus0_lp)
            (memLp_toEuclideanLin (H 0) heminus0_lp) (hv 0),
          crossMom_add_right (hv 0) (memLp_toEuclideanLin (H 0) heminus0_lp) (hv 0),
          crossMom_toEuclideanLin_left (H 0) heminus0_lp (memLp_toEuclideanLin (H 0) heminus0_lp),
          crossMom_toEuclideanLin_right (H 0) heminus0_lp heminus0_lp,
          crossMom_toEuclideanLin_left (H 0) heminus0_lp (hv 0),
          crossMom_toEuclideanLin_right (H 0) (hv 0) heminus0_lp,
          heminus0_mom, heminus0_v0, hv0_eminus0, hvv_mom 0]
        simp [S, Matrix.mul_assoc]
      have heminus0_innov0 : crossMom μ (eminus 0) (innovation 0) = Pminus 0 * (H 0)ᵀ := by
        rw [crossMom_congr_ae Filter.EventuallyEq.rfl hinnov0_ae,
          crossMom_add_right heminus0_lp (memLp_toEuclideanLin (H 0) heminus0_lp) (hv 0),
          crossMom_toEuclideanLin_right (H 0) heminus0_lp heminus0_lp,
          heminus0_mom, heminus0_v0, add_zero]
      have heplus0_innov0 : crossMom μ (eplus 0) (innovation 0) = 0 := by
        have hfun : eplus 0 = fun ω => eminus 0 ω - toEuclideanLin (K 0) (innovation 0 ω) :=
          funext heplus0_eq
        rw [hfun, crossMom_sub_left heminus0_lp (memLp_toEuclideanLin (K 0) hinnov0_lp) hinnov0_lp,
          crossMom_toEuclideanLin_left (K 0) hinnov0_lp hinnov0_lp,
          heminus0_innov0, hinnov0_mom, hKS 0, sub_self]
      have heplus0_z0 : ∀ j ≤ 0, crossMom μ (eplus 0) (z j) = 0 := by
        intro j hj
        obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
        have hz0 : z 0 = fun ω => innovation 0 ω + toEuclideanLin (H 0) m₀ := by
          funext ω
          dsimp [innovation]
          rw [show (prior 0 ω).mean = m₀ from rfl]
          abel
        have heplus0_lp : MemLp (eplus 0) 2 μ := (hx_lp 0).sub hxhat0_lp
        rw [hz0, crossMom_add_right heplus0_lp hinnov0_lp (memLp_const _),
          heplus0_innov0, crossMom_const_right heplus0_lp heplus0_mean _, add_zero]
      have heplus0_mom : crossMom μ (eplus 0) (eplus 0) = Pplus 0 := by
        have hfun : eplus 0 = fun ω => eminus 0 ω - toEuclideanLin (K 0) (innovation 0 ω) :=
          funext heplus0_eq
        have heplus0_lp : MemLp (eplus 0) 2 μ := (hx_lp 0).sub hxhat0_lp
        have hinnov0_eplus0 : crossMom μ (innovation 0) (eplus 0) = 0 := by
          rw [← Matrix.transpose_transpose (crossMom μ (innovation 0) (eplus 0)),
            crossMom_transpose hinnov0_lp heplus0_lp, heplus0_innov0, Matrix.transpose_zero]
        have hstep : crossMom μ (eplus 0) (eplus 0) = crossMom μ (eminus 0) (eplus 0) := by
          calc
            crossMom μ (eplus 0) (eplus 0)
                = crossMom μ (fun ω => eminus 0 ω - toEuclideanLin (K 0) (innovation 0 ω))
                    (eplus 0) := by rw [← hfun]
            _ = crossMom μ (eminus 0) (eplus 0) := by
                rw [crossMom_sub_left heminus0_lp (memLp_toEuclideanLin (K 0) hinnov0_lp)
                    heplus0_lp,
                  crossMom_toEuclideanLin_left (K 0) hinnov0_lp heplus0_lp, hinnov0_eplus0,
                  Matrix.mul_zero, sub_zero]
        rw [hstep, hfun,
          crossMom_sub_right heminus0_lp heminus0_lp (memLp_toEuclideanLin (K 0) hinnov0_lp),
          crossMom_toEuclideanLin_right (K 0) heminus0_lp hinnov0_lp,
          heminus0_mom, heminus0_innov0, hPplus_eq 0, Matrix.sub_mul, Matrix.one_mul]
        have hsymm : K 0 * H 0 * Pminus 0 = Pminus 0 * (H 0)ᵀ * (K 0)ᵀ := by
          have hS_symm : (S 0)ᵀ = S 0 := by
            have h := (hS_posDef 0).1
            simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using h
          have hSinv_symm : ((S 0)⁻¹)ᵀ = (S 0)⁻¹ := by
            rw [Matrix.transpose_nonsing_inv, hS_symm]
          have hKT : (K 0)ᵀ = (S 0)⁻¹ * H 0 * Pminus 0 := by
            dsimp [K]
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              hPminus_symm 0, hSinv_symm, Matrix.mul_assoc]
          dsimp [K]
          rw [hKT]
          simp only [Matrix.mul_assoc]
        rw [hsymm]
      refine ⟨hxhat0_aff, fun m hm => absurd hm (Nat.succ_ne_zero m).symm,
        hxpred0_lp, hxhat0_lp, hinnov0_lp, heminus0_mean, hinnov0_mean, heplus0_mean,
        heminus0_mom, hinnov0_mom, fun j hj => (Nat.not_lt_zero j hj).elim, heplus0_z0,
        heplus0_mom⟩
    | succ k ih =>
      rcases ih with ⟨hxhat_aff, _, hxpred_lp, hxhat_lp, hinnov_lp,
        heminus_mean, hinnov_mean, heplus_mean, heminus_mom, hinnov_mom,
        heminus_z, heplus_z, heplus_mom⟩
      have hxpred_succ_aff :
          xpred (k + 1) ∈ affineHistorySpace (fun j : Fin (k + 1) => z j) := by
        have hfun : xpred (k + 1) = fun ω => toEuclideanLin (F k) (xhat k ω) :=
          funext (hxpred_succ k)
        rw [hfun]
        exact affineHistorySpace_toEuclideanLin (F k) hxhat_aff
      have hxpred_succ_lp : MemLp (xpred (k + 1)) 2 μ :=
        memLp_of_mem_affineHistorySpace (fun j => hz_lp j) hxpred_succ_aff
      have heminus_succ_lp : MemLp (eminus (k + 1)) 2 μ := (hx_lp (k + 1)).sub hxpred_succ_lp
      have heplus_lp : MemLp (eplus k) 2 μ := (hx_lp k).sub hxhat_lp
      have heminus_succ_ae : eminus (k + 1) =ᵐ[μ] fun ω =>
          toEuclideanLin (F k) (eplus k ω) + toEuclideanLin (G k) (w k ω) := by
        filter_upwards [hx k] with ω hω
        dsimp [eminus, eplus]
        rw [hω, hxpred_succ k ω, map_sub]
        abel
      have hinnov_succ_ae : innovation (k + 1) =ᵐ[μ] fun ω =>
          toEuclideanLin (H (k + 1)) (eminus (k + 1) ω) + v (k + 1) ω := by
        filter_upwards [hz (k + 1)] with ω hω
        dsimp [innovation, eminus]
        rw [hω, map_sub]
        abel
      have hinnov_succ_lp : MemLp (innovation (k + 1)) 2 μ :=
        (hz_lp (k + 1)).sub (memLp_toEuclideanLin (H (k + 1)) hxpred_succ_lp)
      have hxpred_succ_ext :
          xpred (k + 1) ∈ affineHistorySpace (fun j : Fin (k + 2) => z j) :=
        affineHistorySpace_extend z hxpred_succ_aff
      have hinnov_succ_aff :
          innovation (k + 1) ∈ affineHistorySpace (fun j : Fin (k + 2) => z j) :=
        affineHistorySpace_sub (affineHistorySpace_var (fun j : Fin (k + 2) => z j) (Fin.last _))
          (affineHistorySpace_toEuclideanLin (H (k + 1)) hxpred_succ_ext)
      have hxhat_succ_aff :
          xhat (k + 1) ∈ affineHistorySpace (fun j : Fin (k + 2) => z j) := by
        have hfun : xhat (k + 1) = fun ω =>
            xpred (k + 1) ω + toEuclideanLin (K (k + 1)) (innovation (k + 1) ω) :=
          funext (hxhat_eq (k + 1))
        rw [hfun]
        exact affineHistorySpace_add hxpred_succ_ext
          (affineHistorySpace_toEuclideanLin (K (k + 1)) hinnov_succ_aff)
      have hxhat_succ_lp : MemLp (xhat (k + 1)) 2 μ :=
        memLp_of_mem_affineHistorySpace (fun j => hz_lp j) hxhat_succ_aff
      have heplus_succ_lp : MemLp (eplus (k + 1)) 2 μ := (hx_lp (k + 1)).sub hxhat_succ_lp
      -- Means
      have heminus_succ_mean : ∫ ω, eminus (k + 1) ω ∂μ = 0 := by
        rw [integral_congr_ae heminus_succ_ae,
          integral_add (integrable_of_memLp_two (memLp_toEuclideanLin (F k) heplus_lp))
            (integrable_of_memLp_two (memLp_toEuclideanLin (G k) (hw k))),
          integral_toEuclideanLin (F k) heplus_lp, heplus_mean,
          integral_toEuclideanLin (G k) (hw k), hw_mean k]
        simp
      have hinnov_succ_mean : ∫ ω, innovation (k + 1) ω ∂μ = 0 := by
        rw [integral_congr_ae hinnov_succ_ae,
          integral_add
            (integrable_of_memLp_two (memLp_toEuclideanLin (H (k + 1)) heminus_succ_lp))
            (integrable_of_memLp_two (hv (k + 1))),
          integral_toEuclideanLin (H (k + 1)) heminus_succ_lp, heminus_succ_mean,
          hv_mean (k + 1)]
        simp
      have heplus_succ_eq : ∀ ω, eplus (k + 1) ω =
          eminus (k + 1) ω - toEuclideanLin (K (k + 1)) (innovation (k + 1) ω) := by
        intro ω; dsimp [eplus, eminus]; rw [hxhat_eq (k + 1) ω]; abel
      have heplus_succ_mean : ∫ ω, eplus (k + 1) ω ∂μ = 0 := by
        have hfun : eplus (k + 1) = fun ω =>
            eminus (k + 1) ω - toEuclideanLin (K (k + 1)) (innovation (k + 1) ω) :=
          funext heplus_succ_eq
        rw [hfun, integral_sub (integrable_of_memLp_two heminus_succ_lp)
          (integrable_of_memLp_two (memLp_toEuclideanLin (K (k + 1)) hinnov_succ_lp)),
          heminus_succ_mean, integral_toEuclideanLin (K (k + 1)) hinnov_succ_lp,
          hinnov_succ_mean]
        simp
      -- Orthogonality of `eplus k` to `w k`, and `eminus (k + 1)` to `v (k + 1)`
      have hw_xhat : crossMom μ (w k) (xhat k) = 0 :=
        crossMom_eq_zero_of_mem_affineHistorySpace (fun j => hz_lp j) (hw k) (hw_mean k)
          (fun j => by
            rw [← Matrix.transpose_transpose (crossMom μ (w k) (z j)),
              crossMom_transpose (hw k) (hz_lp j), hzw_zero j k (Nat.le_of_lt_succ j.isLt),
              Matrix.transpose_zero])
          hxhat_aff
      have heplus_wk : crossMom μ (eplus k) (w k) = 0 := by
        dsimp [eplus]
        rw [crossMom_sub_left (hx_lp k) hxhat_lp (hw k), hxw_zero k k le_rfl]
        have hxhat_w : crossMom μ (xhat k) (w k) = 0 := by
          rw [← Matrix.transpose_transpose (crossMom μ (xhat k) (w k)),
            crossMom_transpose hxhat_lp (hw k), hw_xhat, Matrix.transpose_zero]
        rw [hxhat_w, sub_self]
      have hwk_eplus : crossMom μ (w k) (eplus k) = 0 := by
        rw [← Matrix.transpose_transpose (crossMom μ (w k) (eplus k)),
          crossMom_transpose (hw k) heplus_lp, heplus_wk, Matrix.transpose_zero]
      have hv_xpred : crossMom μ (v (k + 1)) (xpred (k + 1)) = 0 :=
        crossMom_eq_zero_of_mem_affineHistorySpace (fun j => hz_lp j) (hv (k + 1))
          (hv_mean (k + 1))
          (fun j => by
            rw [← Matrix.transpose_transpose (crossMom μ (v (k + 1)) (z j)),
              crossMom_transpose (hv (k + 1)) (hz_lp j),
              hzv_zero j (k + 1) (Nat.ne_of_lt j.isLt), Matrix.transpose_zero])
          hxpred_succ_aff
      have heminus_succ_v : crossMom μ (eminus (k + 1)) (v (k + 1)) = 0 := by
        dsimp [eminus]
        rw [crossMom_sub_left (hx_lp (k + 1)) hxpred_succ_lp (hv (k + 1)),
          hxv_zero (k + 1) (k + 1)]
        have hxpred_v : crossMom μ (xpred (k + 1)) (v (k + 1)) = 0 := by
          rw [← Matrix.transpose_transpose (crossMom μ (xpred (k + 1)) (v (k + 1))),
            crossMom_transpose hxpred_succ_lp (hv (k + 1)), hv_xpred, Matrix.transpose_zero]
        rw [hxpred_v, sub_self]
      have hv_eminus_succ : crossMom μ (v (k + 1)) (eminus (k + 1)) = 0 := by
        rw [← Matrix.transpose_transpose (crossMom μ (v (k + 1)) (eminus (k + 1))),
          crossMom_transpose (hv (k + 1)) heminus_succ_lp, heminus_succ_v, Matrix.transpose_zero]
      -- Second moments `Pminus (k + 1)` and `S (k + 1)`
      have heminus_succ_mom : crossMom μ (eminus (k + 1)) (eminus (k + 1)) = Pminus (k + 1) := by
        have hadd1 : MemLp (fun ω => toEuclideanLin (F k) (eplus k ω) +
            toEuclideanLin (G k) (w k ω)) 2 μ :=
          (memLp_toEuclideanLin (F k) heplus_lp).add (memLp_toEuclideanLin (G k) (hw k))
        rw [crossMom_congr_ae heminus_succ_ae heminus_succ_ae,
          crossMom_add_left (memLp_toEuclideanLin (F k) heplus_lp)
            (memLp_toEuclideanLin (G k) (hw k)) hadd1,
          crossMom_add_right (memLp_toEuclideanLin (F k) heplus_lp)
            (memLp_toEuclideanLin (F k) heplus_lp) (memLp_toEuclideanLin (G k) (hw k)),
          crossMom_add_right (memLp_toEuclideanLin (G k) (hw k))
            (memLp_toEuclideanLin (F k) heplus_lp) (memLp_toEuclideanLin (G k) (hw k)),
          crossMom_toEuclideanLin_left (F k) heplus_lp (memLp_toEuclideanLin (F k) heplus_lp),
          crossMom_toEuclideanLin_right (F k) heplus_lp heplus_lp,
          crossMom_toEuclideanLin_left (F k) heplus_lp (memLp_toEuclideanLin (G k) (hw k)),
          crossMom_toEuclideanLin_right (G k) heplus_lp (hw k),
          crossMom_toEuclideanLin_left (G k) (hw k) (memLp_toEuclideanLin (F k) heplus_lp),
          crossMom_toEuclideanLin_right (F k) (hw k) heplus_lp,
          crossMom_toEuclideanLin_left (G k) (hw k) (memLp_toEuclideanLin (G k) (hw k)),
          crossMom_toEuclideanLin_right (G k) (hw k) (hw k),
          heplus_mom, heplus_wk, hwk_eplus, hww_mom k, hPminus_succ k]
        simp [Matrix.mul_assoc]
      have hinnov_succ_mom : crossMom μ (innovation (k + 1)) (innovation (k + 1)) = S (k + 1) := by
        have hadd2 : MemLp (fun ω => toEuclideanLin (H (k + 1)) (eminus (k + 1) ω) +
            v (k + 1) ω) 2 μ :=
          (memLp_toEuclideanLin (H (k + 1)) heminus_succ_lp).add (hv (k + 1))
        rw [crossMom_congr_ae hinnov_succ_ae hinnov_succ_ae,
          crossMom_add_left (memLp_toEuclideanLin (H (k + 1)) heminus_succ_lp) (hv (k + 1)) hadd2,
          crossMom_add_right (memLp_toEuclideanLin (H (k + 1)) heminus_succ_lp)
            (memLp_toEuclideanLin (H (k + 1)) heminus_succ_lp) (hv (k + 1)),
          crossMom_add_right (hv (k + 1))
            (memLp_toEuclideanLin (H (k + 1)) heminus_succ_lp) (hv (k + 1)),
          crossMom_toEuclideanLin_left (H (k + 1)) heminus_succ_lp
            (memLp_toEuclideanLin (H (k + 1)) heminus_succ_lp),
          crossMom_toEuclideanLin_right (H (k + 1)) heminus_succ_lp heminus_succ_lp,
          crossMom_toEuclideanLin_left (H (k + 1)) heminus_succ_lp (hv (k + 1)),
          crossMom_toEuclideanLin_right (H (k + 1)) (hv (k + 1)) heminus_succ_lp,
          heminus_succ_mom, heminus_succ_v, hv_eminus_succ, hvv_mom (k + 1)]
        simp [S, Matrix.mul_assoc]
      -- Orthogonality of `eminus (k + 1)` and `eplus (k + 1)` to past observations
      have heminus_succ_z : ∀ j < k + 1, crossMom μ (eminus (k + 1)) (z j) = 0 := by
        intro j hj
        have hjle : j ≤ k := Nat.le_of_lt_succ hj
        have hwk_zj : crossMom μ (w k) (z j) = 0 := by
          rw [← Matrix.transpose_transpose (crossMom μ (w k) (z j)),
            crossMom_transpose (hw k) (hz_lp j), hzw_zero j k hjle, Matrix.transpose_zero]
        rw [crossMom_congr_ae heminus_succ_ae Filter.EventuallyEq.rfl,
          crossMom_add_left (memLp_toEuclideanLin (F k) heplus_lp)
            (memLp_toEuclideanLin (G k) (hw k)) (hz_lp j),
          crossMom_toEuclideanLin_left (F k) heplus_lp (hz_lp j),
          crossMom_toEuclideanLin_left (G k) (hw k) (hz_lp j),
          heplus_z j hjle, hwk_zj]
        simp
      have heminus_succ_innov :
          crossMom μ (eminus (k + 1)) (innovation (k + 1)) = Pminus (k + 1) * (H (k + 1))ᵀ := by
        rw [crossMom_congr_ae Filter.EventuallyEq.rfl hinnov_succ_ae,
          crossMom_add_right heminus_succ_lp
            (memLp_toEuclideanLin (H (k + 1)) heminus_succ_lp) (hv (k + 1)),
          crossMom_toEuclideanLin_right (H (k + 1)) heminus_succ_lp heminus_succ_lp,
          heminus_succ_mom, heminus_succ_v, add_zero]
      have heplus_succ_innov : crossMom μ (eplus (k + 1)) (innovation (k + 1)) = 0 := by
        have hfun : eplus (k + 1) = fun ω =>
            eminus (k + 1) ω - toEuclideanLin (K (k + 1)) (innovation (k + 1) ω) :=
          funext heplus_succ_eq
        rw [hfun,
          crossMom_sub_left heminus_succ_lp
            (memLp_toEuclideanLin (K (k + 1)) hinnov_succ_lp) hinnov_succ_lp,
          crossMom_toEuclideanLin_left (K (k + 1)) hinnov_succ_lp hinnov_succ_lp,
          heminus_succ_innov, hinnov_succ_mom, hKS (k + 1), sub_self]
      have heplus_succ_z_lt : ∀ j < k + 1, crossMom μ (eplus (k + 1)) (z j) = 0 := by
        intro j hj
        have hfun : eplus (k + 1) = fun ω =>
            eminus (k + 1) ω - toEuclideanLin (K (k + 1)) (innovation (k + 1) ω) :=
          funext heplus_succ_eq
        have hinnov_zj : crossMom μ (innovation (k + 1)) (z j) = 0 := by
          have hv_zj : crossMom μ (v (k + 1)) (z j) = 0 := by
            rw [← Matrix.transpose_transpose (crossMom μ (v (k + 1)) (z j)),
              crossMom_transpose (hv (k + 1)) (hz_lp j),
              hzv_zero j (k + 1) (Nat.ne_of_lt hj), Matrix.transpose_zero]
          rw [crossMom_congr_ae hinnov_succ_ae Filter.EventuallyEq.rfl,
            crossMom_add_left (memLp_toEuclideanLin (H (k + 1)) heminus_succ_lp)
              (hv (k + 1)) (hz_lp j),
            crossMom_toEuclideanLin_left (H (k + 1)) heminus_succ_lp (hz_lp j),
            heminus_succ_z j hj, hv_zj]
          simp
        rw [hfun,
          crossMom_sub_left heminus_succ_lp
            (memLp_toEuclideanLin (K (k + 1)) hinnov_succ_lp) (hz_lp j),
          crossMom_toEuclideanLin_left (K (k + 1)) hinnov_succ_lp (hz_lp j),
          heminus_succ_z j hj, hinnov_zj]
        simp
      have heplus_succ_z : ∀ j ≤ k + 1, crossMom μ (eplus (k + 1)) (z j) = 0 := by
        intro j hj
        rcases lt_or_eq_of_le hj with hlt | rfl
        · exact heplus_succ_z_lt j hlt
        · have hz_eq : z (k + 1) = fun ω =>
              innovation (k + 1) ω + toEuclideanLin (H (k + 1)) (xpred (k + 1) ω) := by
            ext ω; dsimp [innovation]; abel
          have heplus_xpred : crossMom μ (eplus (k + 1)) (xpred (k + 1)) = 0 :=
            crossMom_eq_zero_of_mem_affineHistorySpace (fun j : Fin (k + 1) => hz_lp j)
              heplus_succ_lp heplus_succ_mean (fun j => heplus_succ_z_lt j j.isLt) hxpred_succ_aff
          rw [hz_eq,
            crossMom_add_right heplus_succ_lp hinnov_succ_lp
              (memLp_toEuclideanLin (H (k + 1)) hxpred_succ_lp),
            crossMom_toEuclideanLin_right (H (k + 1)) heplus_succ_lp hxpred_succ_lp,
            heplus_succ_innov, heplus_xpred]
          simp
      have heplus_succ_mom : crossMom μ (eplus (k + 1)) (eplus (k + 1)) = Pplus (k + 1) := by
        have hfun : eplus (k + 1) = fun ω =>
            eminus (k + 1) ω - toEuclideanLin (K (k + 1)) (innovation (k + 1) ω) :=
          funext heplus_succ_eq
        have hinnov_eplus : crossMom μ (innovation (k + 1)) (eplus (k + 1)) = 0 := by
          rw [← Matrix.transpose_transpose (crossMom μ (innovation (k + 1)) (eplus (k + 1))),
            crossMom_transpose hinnov_succ_lp heplus_succ_lp, heplus_succ_innov,
            Matrix.transpose_zero]
        have hstep : crossMom μ (eplus (k + 1)) (eplus (k + 1)) =
            crossMom μ (eminus (k + 1)) (eplus (k + 1)) := by
          calc
            crossMom μ (eplus (k + 1)) (eplus (k + 1))
                = crossMom μ (fun ω =>
                    eminus (k + 1) ω - toEuclideanLin (K (k + 1)) (innovation (k + 1) ω))
                    (eplus (k + 1)) := by rw [← hfun]
            _ = crossMom μ (eminus (k + 1)) (eplus (k + 1)) := by
                rw [crossMom_sub_left heminus_succ_lp
                    (memLp_toEuclideanLin (K (k + 1)) hinnov_succ_lp) heplus_succ_lp,
                  crossMom_toEuclideanLin_left (K (k + 1)) hinnov_succ_lp heplus_succ_lp,
                  hinnov_eplus, Matrix.mul_zero, sub_zero]
        rw [hstep, hfun,
          crossMom_sub_right heminus_succ_lp heminus_succ_lp
            (memLp_toEuclideanLin (K (k + 1)) hinnov_succ_lp),
          crossMom_toEuclideanLin_right (K (k + 1)) heminus_succ_lp hinnov_succ_lp,
          heminus_succ_mom, heminus_succ_innov, hPplus_eq (k + 1),
          Matrix.sub_mul, Matrix.one_mul]
        have hsymm : K (k + 1) * H (k + 1) * Pminus (k + 1) =
            Pminus (k + 1) * (H (k + 1))ᵀ * (K (k + 1))ᵀ := by
          have hS_symm : (S (k + 1))ᵀ = S (k + 1) := by
            have h := (hS_posDef (k + 1)).1
            simpa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] using h
          have hSinv_symm : ((S (k + 1))⁻¹)ᵀ = (S (k + 1))⁻¹ := by
            rw [Matrix.transpose_nonsing_inv, hS_symm]
          have hKT : (K (k + 1))ᵀ = (S (k + 1))⁻¹ * H (k + 1) * Pminus (k + 1) := by
            dsimp [K]
            rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
              hPminus_symm (k + 1), hSinv_symm, Matrix.mul_assoc]
          dsimp [K]
          rw [hKT]
          simp only [Matrix.mul_assoc]
        rw [hsymm]
      refine ⟨hxhat_succ_aff, fun m hm => by cases hm; exact hxpred_succ_aff,
        hxpred_succ_lp, hxhat_succ_lp, hinnov_succ_lp, heminus_succ_mean, hinnov_succ_mean,
        heplus_succ_mean, heminus_succ_mom, hinnov_succ_mom, heminus_succ_z, heplus_succ_z,
        heplus_succ_mom⟩
  -- 6. Innovation affine membership & equality of affine history spaces
  have hinnov_aff : ∀ k, innovation k ∈ affineHistorySpace (fun j : Fin (k + 1) => z j) := by
    intro k
    cases k with
    | zero =>
      have hfun : innovation 0 = fun ω => (-toEuclideanLin (H 0) m₀) + z 0 ω := by
        ext ω; dsimp [innovation, xpred]; abel
      rw [hfun]
      exact affineHistorySpace_add (affineHistorySpace_const _ _) (affineHistorySpace_var _ 0)
    | succ m =>
      have hxpred_m := (hmain (m + 1)).2.1 m rfl
      have hxpred_ext := affineHistorySpace_extend z hxpred_m
      exact affineHistorySpace_sub (affineHistorySpace_var _ (Fin.last _))
        (affineHistorySpace_toEuclideanLin (H (m + 1)) hxpred_ext)
  have hinnov_aff_le : ∀ {j k : ℕ}, j ≤ k →
      innovation j ∈ affineHistorySpace (fun i : Fin (k + 1) => z i) := by
    intro j k hjk
    induction k with
    | zero =>
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
      exact hinnov_aff 0
    | succ k ih =>
      rcases lt_or_eq_of_le hjk with hlt | rfl
      · exact affineHistorySpace_extend z (ih (Nat.le_of_lt_succ hlt))
      · exact hinnov_aff (k + 1)
  have hz_in_innov : ∀ k (j : Fin (k + 1)),
      z j ∈ affineHistorySpace (fun i : Fin (k + 1) => innovation i) := by
    intro k
    induction k with
    | zero =>
      intro j
      fin_cases j
      have hz0 : z 0 = fun ω => toEuclideanLin (H 0) m₀ + innovation 0 ω := by
        funext ω; dsimp [innovation]; rw [show (prior 0 ω).mean = m₀ from rfl]; abel
      rw [hz0]
      exact affineHistorySpace_add (affineHistorySpace_const _ _) (affineHistorySpace_var _ 0)
    | succ k ih =>
      intro j
      by_cases hlast : (j : ℕ) < k + 1
      · exact affineHistorySpace_extend innovation (ih ⟨j, hlast⟩)
      · have hj_eq : (j : ℕ) = k + 1 := by
          have := j.isLt; linarith
        have hzj : z j = fun ω =>
            innovation (k + 1) ω + toEuclideanLin (H (k + 1)) (xpred (k + 1) ω) := by
          ext ω; rw [hj_eq]; dsimp [innovation]; abel
        have hxpred_in_innov :
            xpred (k + 1) ∈ affineHistorySpace (fun i : Fin (k + 1) => innovation i) :=
          affineHistorySpace_trans ih ((hmain (k + 1)).2.1 k rfl)
        rw [hzj]
        exact affineHistorySpace_add
          (affineHistorySpace_var (fun i : Fin (k + 2) => innovation i) (Fin.last _))
          (affineHistorySpace_toEuclideanLin (H (k + 1))
            (affineHistorySpace_extend innovation hxpred_in_innov))
  -- 7. Pairwise orthogonality of innovations
  have hinnov_orth_lt : ∀ {i j : ℕ}, j < i →
      crossMom μ (innovation i) (innovation j) = 0 := by
    intro i j hji
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (by linarith))
    have hjm : j ≤ m := Nat.le_of_lt_succ hji
    have hj_aff : innovation j ∈ affineHistorySpace (fun l : Fin (m + 1) => z l) :=
      hinnov_aff_le hjm
    have hinnov_i_ae : innovation (m + 1) =ᵐ[μ] fun ω =>
        toEuclideanLin (H (m + 1)) (eminus (m + 1) ω) + v (m + 1) ω := by
      filter_upwards [hz (m + 1)] with ω hω
      dsimp [innovation, eminus]
      rw [hω, map_sub]
      abel
    have heminus_lp : MemLp (eminus (m + 1)) 2 μ :=
      (hx_lp (m + 1)).sub (hmain (m + 1)).2.2.1
    have heminus_orth : ∀ l : Fin (m + 1), crossMom μ (eminus (m + 1)) (z l) = 0 := fun l =>
      (hmain (m + 1)).2.2.2.2.2.2.2.2.2.2.1 l l.isLt
    have hv_orth : ∀ l : Fin (m + 1), crossMom μ (v (m + 1)) (z l) = 0 := fun l => by
      rw [← Matrix.transpose_transpose (crossMom μ (v (m + 1)) (z l)),
        crossMom_transpose (hv (m + 1)) (hz_lp l),
        hzv_zero l (m + 1) (Nat.ne_of_lt l.isLt), Matrix.transpose_zero]
    have hinnov_z : ∀ l : Fin (m + 1), crossMom μ (innovation (m + 1)) (z l) = 0 := fun l => by
      rw [crossMom_congr_ae hinnov_i_ae Filter.EventuallyEq.rfl,
        crossMom_add_left (memLp_toEuclideanLin (H (m + 1)) heminus_lp)
          (hv (m + 1)) (hz_lp l),
        crossMom_toEuclideanLin_left (H (m + 1)) heminus_lp (hz_lp l),
        heminus_orth l, hv_orth l]
      simp
    exact crossMom_eq_zero_of_mem_affineHistorySpace (fun l : Fin (m + 1) => hz_lp l)
      (hmain (m + 1)).2.2.2.2.1 (hmain (m + 1)).2.2.2.2.2.2.1 hinnov_z hj_aff
  -- 8. Assemble all conclusions for arbitrary `k`
  intro k
  rcases hmain k with ⟨hxhat_aff, _, _, hxhat_lp, _, _, _, heplus_mean, _, hinnov_mom,
    _, heplus_z, heplus_mom⟩
  have heplus_lp : MemLp (eplus k) 2 μ := (hx_lp k).sub hxhat_lp
  refine ⟨hS_posDef k, hinnov_mom.symm, fun j => (hmain j).2.2.2.2.2.2.1, ?_,
    fun d => Set.Subset.antisymm
      (affineHistorySpace_trans fun j => hinnov_aff_le (Nat.le_of_lt_succ j.isLt))
      (affineHistorySpace_trans (hz_in_innov k)),
    hxhat_aff, heplus_mean,
    fun j => heplus_z j (Nat.le_of_lt_succ j.isLt), heplus_mom.symm, ?_⟩
  · intro i j hij
    change crossMom μ (innovation i) (innovation j) = 0
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · rw [← Matrix.transpose_transpose (crossMom μ (innovation i) (innovation j)),
        crossMom_transpose (hmain i).2.2.2.2.1 (hmain j).2.2.2.2.1,
        hinnov_orth_lt hlt, Matrix.transpose_zero]
    · exact hinnov_orth_lt hgt
  · intro a L competitor
    have hcomp_aff : competitor ∈ affineHistorySpace (fun j : Fin (k + 1) => z j) :=
      ⟨a, L, rfl⟩
    let δ : Ω → EuclideanSpace ℝ n := fun ω => xhat k ω - competitor ω
    have hδ_aff : δ ∈ affineHistorySpace (fun j : Fin (k + 1) => z j) :=
      affineHistorySpace_sub hxhat_aff hcomp_aff
    have hδ_lp : MemLp δ 2 μ := memLp_of_mem_affineHistorySpace (fun j => hz_lp j) hδ_aff
    have herr_eq : (fun ω => x k ω - competitor ω) = fun ω => eplus k ω + δ ω := by
      ext ω; dsimp [eplus, δ]; abel
    have herr_lp : MemLp (fun ω => x k ω - competitor ω) 2 μ := by
      rw [herr_eq]; exact heplus_lp.add hδ_lp
    have heplus_δ : crossMom μ (eplus k) δ = 0 :=
      crossMom_eq_zero_of_mem_affineHistorySpace (fun j : Fin (k + 1) => hz_lp j)
        heplus_lp heplus_mean (fun j => heplus_z j (Nat.le_of_lt_succ j.isLt)) hδ_aff
    have hδ_eplus : crossMom μ δ (eplus k) = 0 := by
      rw [← Matrix.transpose_transpose (crossMom μ δ (eplus k)),
        crossMom_transpose hδ_lp heplus_lp, heplus_δ, Matrix.transpose_zero]
    have hdecomp : crossMom μ (fun ω => x k ω - competitor ω) (fun ω => x k ω - competitor ω) =
        Pplus k + crossMom μ δ δ := by
      have hadd_lp : MemLp (fun ω => eplus k ω + δ ω) 2 μ := heplus_lp.add hδ_lp
      rw [herr_eq, crossMom_add_left heplus_lp hδ_lp hadd_lp,
        crossMom_add_right heplus_lp heplus_lp hδ_lp,
        crossMom_add_right hδ_lp heplus_lp hδ_lp,
        heplus_mom, heplus_δ, hδ_eplus, add_zero, zero_add]
    refine ⟨?_, ?_⟩
    · change (crossMom μ (fun ω => x k ω - competitor ω) (fun ω => x k ω - competitor ω) -
        Pplus k).PosSemidef
      rw [hdecomp, add_sub_cancel_left]
      exact crossMom_self_posSemidef hδ_lp
    · have htr : ∫ ω, ‖x k ω - competitor ω‖ ^ 2 ∂μ =
          (Pplus k).trace + ∫ ω, ‖δ ω‖ ^ 2 ∂μ := by
        rw [← crossMom_self_trace herr_lp, hdecomp, Matrix.trace_add, crossMom_self_trace hδ_lp]
      rw [htr, add_eq_left, integral_norm_sq_eq_zero_iff hδ_lp]
      constructor
      · intro h
        filter_upwards [h] with ω hω
        have hsub : xhat k ω - competitor ω = 0 := hω
        exact (sub_eq_zero.mp hsub).symm
      · intro h
        filter_upwards [h] with ω hω
        simp [δ, hω]

end WantedExt.Physics
