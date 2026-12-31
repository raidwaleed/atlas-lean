/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.BrownianVector
public import MathlibExt.Probability.Process.BrownianWithDrift
public import MathlibExt.Probability.MartingaleBenamouBrenier
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import MathlibExt.Probability.Distributions.GaussianConditioning
import MathlibExt.Probability.OrnsteinUhlenbeck
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Multidimensional Brownian motion

Independent real Brownian coordinates give standard vector Brownian motion. Matrix images
include singular covariances, and their laws on continuous paths are determined by the
covariance matrix.
-/

open MeasureTheory Matrix
open scoped NNReal ProbabilityTheory MatrixOrder Matrix.Norms.L2Operator

namespace ProbabilityTheory

noncomputable section

local notation "E" d => EuclideanSpace ℝ (Fin d)
local notation "M" d => Matrix (Fin d) (Fin d) ℝ

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {d : ℕ}

private lemma sphericalLaw {X : Fin d → Ω → ℝ} {h : ℝ≥0}
    (hi : iIndepFun X P) (hl : ∀ i, HasLaw (X i) (gaussianReal 0 h) P) :
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω)
      (multivariateGaussian 0 ((h : ℝ) • (1 : M d))) P := by
  have := hi.isProbabilityMeasure
  have hg := (hi.hasGaussianLaw (fun i ↦ (hl i).hasGaussianLaw)).toLp_pi 2
  have hc (i j : Fin d) : cov[X i, X j; P] = if i = j then (h : ℝ) else 0 := by
    split
    · subst j
      rw [covariance_self (hl i).aemeasurable, (hl i).variance_eq, variance_id_gaussianReal]
    · exact (hi.indepFun ‹_›).covariance_eq_zero (hl i).hasGaussianLaw.memLp_two
        (hl j).hasGaussianLaw.memLp_two
  refine ⟨hg.aemeasurable, ?_⟩
  have := hg.isGaussian_map
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian', integral_map hg.aemeasurable (by fun_prop)]
    ext i
    rw [eval_integral_piLp (fun j ↦ (hl j).hasGaussianLaw.integrable)]
    exact (hl i).integral_eq.trans integral_id_gaussianReal
  · ext x y
    rw [covarianceBilin_apply_pi (X := X) (fun i ↦ (hl i).hasGaussianLaw.memLp_two),
      covarianceBilin_multivariateGaussian (PosSemidef.one.smul h.coe_nonneg)]
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [hc, dotProduct, mul_comm, mul_left_comm]

private lemma gridLaw {n : ℕ} {X : Fin d → Fin n → Ω → ℝ} {h : Fin n → ℝ≥0}
    (hi : iIndepFun (fun i ω j ↦ X i j ω) P) (hr : ∀ i, iIndepFun (X i) P)
    (hl : ∀ i j, HasLaw (X i j) (gaussianReal 0 (h j)) P) :
    iIndepFun (fun j ω ↦ WithLp.toLp 2 fun i ↦ X i j ω) P ∧
    ∀ j, HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X i j ω)
      (multivariateGaussian 0 ((h j : ℝ) • (1 : M d))) P := by
  have hm (i j) := (hl i j).hasGaussianLaw.memLp_two
  have hG := hi.hasGaussianLaw fun i ↦ (hr i).hasGaussianLaw fun j ↦ (hl i j).hasGaussianLaw
  let L : (Fin d → Fin n → ℝ) →ₗ[ℝ] (Fin n → Fin d → ℝ) :=
    { toFun := fun z j i ↦ z i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hcols : iIndepFun (fun j ω i ↦ X i j ω) P := by
    refine HasGaussianLaw.iIndepFun_of_covariance_eval (X := fun j i ↦ X i j)
      (hG.map L.toContinuousLinearMap) ?_
    intro j k hjk i l
    apply IndepFun.covariance_eq_zero _ (hm i j) (hm l k)
    by_cases hil : i = l
    · subst l
      exact (hr i).indepFun hjk
    · exact (hi.indepFun hil).comp (measurable_pi_apply j) (measurable_pi_apply k)
  refine ⟨hcols.comp (fun _ ↦ WithLp.toLp 2)
    (fun _ ↦ (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable), fun j ↦ ?_⟩
  exact sphericalLaw (X := fun i ↦ X i j)
    (hi.comp (fun _ z ↦ z j) (fun _ ↦ measurable_pi_apply _)) (fun i ↦ hl i j)

variable {B : ℝ≥0 → Ω → E d}

private lemma coordinates [NeZero d] (hb : IsBrownianVector B 0 P) :
    iIndepFun (fun i ω t ↦ B t ω i) P ∧ ∀ i, IsBrownianReal (fun t ω ↦ B t ω i) P := by
  simpa using isBrownianVector_iff.mp hb

private lemma jointGaussian [NeZero d] (hb : IsBrownianVector B 0 P) : IsGaussianProcess B P where
  hasGaussianLaw I := by
    obtain ⟨hi, h⟩ := coordinates hb
    have hind : iIndepFun (fun i ω (t : I) ↦ B t ω i) P :=
      hi.comp (fun _ f (t : I) ↦ f t) fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hg := hind.hasGaussianLaw fun i ↦ (h i).isGaussianProcess.hasGaussianLaw I
    let L : (Fin d → I → ℝ) →ₗ[ℝ] (I → E d) :=
      { toFun := fun z t ↦ WithLp.toLp 2 fun i ↦ z i t
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    exact hg.map L.toContinuousLinearMap

private lemma standard [NeZero d] (hb : IsBrownianVector B 0 P) :
    IsBrownianWithDrift B 0 1 P ∧ (∀ᵐ ω ∂P, B 0 ω = 0) ∧ IsGaussianProcess B P := by
  obtain ⟨hi, h⟩ := coordinates hb
  have hg := jointGaussian hb
  have law (s t : ℝ≥0) (hst : s ≤ t) (i : Fin d) :
      HasLaw (fun ω ↦ B t ω i - B s ω i) (gaussianReal 0 (t - s)) P := by
    have hd : nndist t.val s.val = t - s := by
      apply NNReal.eq
      rw [coe_nndist, Real.dist_eq, NNReal.coe_sub hst]
      exact abs_of_nonneg (sub_nonneg.mpr hst)
    simpa only [Pi.sub_def, hd] using (h i).hasLaw_sub t s
  have hzero : ∀ᵐ ω ∂P, B 0 ω = 0 := by
    filter_upwards [ae_all_iff.2 (fun i ↦ (h i).eval_zero_ae_eq_zero)] with ω hω
    exact PiLp.ext hω
  refine ⟨isBrownianWithDrift_iff.mpr ⟨hg.aemeasurable, ?_, ?_, ?_⟩, hzero, hg⟩
  · intro n t ht
    let X := fun i (j : Fin n) ω ↦ B (t j.succ) ω i - B (t j.castSucc) ω i
    have hind : iIndepFun (fun i ω j ↦ X i j ω) P := by
      exact hi.comp (fun _ f (j : Fin n) ↦ f (t j.succ) - f (t j.castSucc)) fun _ ↦
        Measurable.of_eval fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    exact (gridLaw (X := X) (h := fun j ↦ t j.succ - t j.castSucc) hind
      (fun i ↦ (h i).hasIndepIncrements n t ht)
      (fun i _ ↦ law _ _ (ht Fin.castSucc_lt_succ.le) i)).1
  · filter_upwards [ae_all_iff.2 (fun i ↦ (h i).cont)] with ω hω
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hω)
  · intro s t hst
    have hind : iIndepFun (fun i ω ↦ B t ω i - B s ω i) P :=
      hi.comp (fun _ f ↦ f t - f s) fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
    rw [smul_zero, transpose_one, mul_one]
    exact sphericalLaw hind (law s t hst)

private lemma linearStats [NeZero d] (hb : IsBrownianVector B 0 P) (A : M d) :
    (∀ t i, ∫ ω, (toEuclideanLin A (B t ω)) i ∂P = 0) ∧
    ∀ s t i j, cov[fun ω ↦ (toEuclideanLin A (B s ω)) i,
      fun ω ↦ (toEuclideanLin A (B t ω)) j; P] = (min s t : ℝ≥0) * (A * Aᵀ) i j := by
  obtain ⟨hi, h⟩ := coordinates hb
  have := hi.isProbabilityMeasure
  have hm (t : ℝ≥0) (i : Fin d) : MemLp (fun ω ↦ B t ω i) 2 P :=
    ((h i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hc (s t : ℝ≥0) (i j : Fin d) :
      cov[fun ω ↦ B s ω i, fun ω ↦ B t ω j; P] = if i = j then ↑(min s t) else (0 : ℝ) := by
    split
    · subst j
      exact (h i).covariance_eval s t
    · exact ((hi.indepFun ‹_›).comp (measurable_pi_apply s)
        (measurable_pi_apply t)).covariance_eq_zero (hm s i) (hm t j)
  constructor
  · intro t i
    change (∫ ω, ∑ j, A i j * B t ω j ∂P) = 0
    rw [integral_finsetSum _ (fun j _ ↦ ((h j).integrable_eval t).const_mul (A i j))]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, (h j).integral_eval, mul_zero]
  · intro s t i j
    change cov[fun ω ↦ ∑ k, A i k * B s ω k, fun ω ↦ ∑ l, A j l * B t ω l; P] = _
    have hY : MemLp (fun ω ↦ ∑ l, A j l * B t ω l) 2 P :=
      memLp_finsetSum _ (fun l _ ↦ (hm t l).const_mul (A j l))
    rw [covariance_fun_sum_left (fun k ↦ (hm s k).const_mul (A i k)) hY,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [covariance_fun_sum_right (fun l ↦ (hm t l).const_mul (A j l))
      ((hm s k).const_mul (A i k))]
    simp [covariance_const_mul_left, covariance_const_mul_right, hc, mul_assoc, mul_comm,
      mul_left_comm]

namespace MultidimensionalBrownian.Internal

-- Represent the process on continuous path space, using zero off the continuity event.
@[expose, nolint docBlame] public def path (X : ℝ≥0 → Ω → E d) (ω : Ω) : C(ℝ≥0, E d) := by
  classical
  exact if hc : Continuous (fun t ↦ X t ω) then ⟨_, hc⟩ else 0

end MultidimensionalBrownian.Internal

open MultidimensionalBrownian.Internal

private lemma path_ext {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    {X : ℝ≥0 → Ω → E d} {Y : ℝ≥0 → Ω' → E d}
    (hg : IsGaussianProcess X P) (hg' : IsGaussianProcess Y Q)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hc' : ∀ᵐ ω ∂Q, Continuous (fun t ↦ Y t ω))
    (hm : ∀ t i, ∫ ω, X t ω i ∂P = ∫ ω, Y t ω i ∂Q)
    (hv : ∀ s t i j, cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; P] =
      cov[fun ω ↦ Y s ω i, fun ω ↦ Y t ω j; Q]) : IdentDistrib (path X) (path Y) P Q := by
  classical
  let t := TopologicalSpace.denseSeq ℝ≥0
  let e : C(ℝ≥0, E d) → ℕ × Fin d → ℝ := fun f p ↦ f (t p.1) p.2
  have he : MeasurableEmbedding e := by
    have h : Continuous e := continuous_pi fun p ↦
      (PiLp.continuous_apply 2 _ p.2).comp (continuous_eval_const (t p.1))
    apply h.measurableEmbedding
    intro f g hfg
    apply ContinuousMap.coe_injective
    apply (TopologicalSpace.denseRange_denseSeq ℝ≥0).equalizer f.continuous g.continuous
    funext n
    ext i
    exact congrFun hfg (n, i)
  let U := fun p : ℕ × Fin d ↦ fun ω ↦ X (t p.1) ω p.2
  let V := fun p : ℕ × Fin d ↦ fun ω ↦ Y (t p.1) ω p.2
  have hu : IsGaussianProcess U P :=
    (hg.comp_right fun p : ℕ × Fin d ↦ t p.1).comp_left (fun p ↦ EuclideanSpace.proj p.2)
  have hv' : IsGaussianProcess V Q :=
    (hg'.comp_right fun p : ℕ × Fin d ↦ t p.1).comp_left (fun p ↦ EuclideanSpace.proj p.2)
  have hU : AEMeasurable (fun ω p ↦ U p ω) P := .of_eval hu.aemeasurable
  have hV : AEMeasurable (fun ω p ↦ V p ω) Q := .of_eval hv'.aemeasurable
  have hx : e ∘ path X =ᵐ[P] fun ω p ↦ U p ω := by
    filter_upwards [hc] with ω hω
    simp only [Function.comp_apply, path, dite_eq_left hω]
    rfl
  have hy : e ∘ path Y =ᵐ[Q] fun ω p ↦ V p ω := by
    filter_upwards [hc'] with ω hω
    simp only [Function.comp_apply, path, dite_eq_left hω]
    rfl
  have hX := he.aemeasurable_comp_iff.mp (hU.congr hx.symm)
  have hY := he.aemeasurable_comp_iff.mp (hV.congr hy.symm)
  refine ⟨hX, hY, he.map_injective ?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hX,
    AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hY,
    Measure.map_congr hx, Measure.map_congr hy]
  have := hg'.isProbabilityMeasure
  have heq := hu.map_restrict_eq_of_covariance_eq hv' (fun p ↦ hm _ _)
    (fun p q ↦ hv _ _ _ _)
  have hp := isProjectiveLimit_map (X := U) hU
  simp_rw [heq] at hp
  exact hp.unique (isProjectiveLimit_map (X := V) hV)

open MathlibExt.Probability.MartingaleBenamouBrenier

private lemma filtered [NeZero d] (hb : IsBrownianVector B 0 P) (F : Filtration ℝ≥0 mΩ) :
    IsFBrownianMotion P F (fun i t ω ↦ B t ω i) ↔ Adapted F B ∧
      ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (B t - B s) inferInstance) (F s) P := by
  have eq (s t : ℝ≥0) : MeasurableSpace.comap (fun ω i ↦ B t ω i - B s ω i) inferInstance =
      MeasurableSpace.comap (B t - B s) inferInstance := by
    let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
    change MeasurableSpace.comap (e ∘ (B t - B s)) _ = _
    rw [← MeasurableSpace.comap_comp, e.measurableEmbedding.comap_eq]
  obtain ⟨hind, hr⟩ := coordinates hb
  constructor
  · intro h
    refine ⟨fun t ↦ ?_, fun s t hst ↦ by rw [← eq]; exact h.indep_increment _ _ hst⟩
    let : MeasurableSpace Ω := F t
    have hm : Measurable (fun ω i ↦ B t ω i) := Measurable.of_eval fun i ↦ h.adapted i t
    exact (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurable.comp hm
  · rintro ⟨ha, hi⟩
    refine ⟨hr, fun i t ↦ (PiLp.continuous_apply 2 _ i).measurable.comp (ha t), ?_, hind⟩
    intro s t hst
    rw [eq]
    exact hi _ _ hst

/-- Independent real Brownian motions starting at zero almost surely, with continuous paths
at every outcome, form a vector Brownian motion in positive dimension. On each strictly
increasing grid starting at zero, the first value and subsequent increments are independent;
the increments are centred normal with covariance the interval length times the identity.

Source: [J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires*
(September 2006, Définition 14.1.1, p. 221, properties (P1) and (P2), and the end of the
proof of Théorème 14.2.1, p. 225)][legall2006ippa]. -/
public theorem brownianVector_of_independent_coordinates (_hd : 0 < d)
    (hi : iIndepFun (fun i ω t ↦ B t ω i) P)
    (hzero : ∀ i, ∀ᵐ ω ∂P, B 0 ω i = 0)
    (hc : ∀ i ω, Continuous (fun t ↦ B t ω i))
    (hgrid : ∀ i (n : ℕ), 0 < n → ∀ t : Fin (n + 1) → ℝ≥0, t 0 = 0 → StrictMono t →
      iIndepFun (fun j : Fin n ↦ fun ω ↦ if j.val = 0 then B (t j.succ) ω i
        else B (t j.succ) ω i - B (t j.castSucc) ω i) P ∧
      ∀ j : Fin n, HasLaw (fun ω ↦ B (t j.succ) ω i - B (t j.castSucc) ω i)
        (gaussianReal 0 (t j.succ - t j.castSucc)) P) :
    (∀ᵐ ω ∂P, B 0 ω = 0) ∧ (∀ ω, Continuous (fun t ↦ B t ω)) ∧
    ∀ n : ℕ, 0 < n → ∀ t : Fin (n + 1) → ℝ≥0, t 0 = 0 → StrictMono t →
      iIndepFun (fun j : Fin n ↦ fun ω ↦ if j.val = 0 then B (t j.succ) ω
        else B (t j.succ) ω - B (t j.castSucc) ω) P ∧
      ∀ j : Fin n, HasLaw (B (t j.succ) - B (t j.castSucc))
        (multivariateGaussian 0 (((t j.succ - t j.castSucc : ℝ≥0) : ℝ) • (1 : M d))) P := by
  have hz : ∀ᵐ ω ∂P, B 0 ω = 0 := (ae_all_iff.2 hzero).mono fun _ hω ↦ PiLp.ext hω
  refine ⟨hz, fun ω ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hc i ω), ?_⟩
  intro n hn t ht hmono
  let X := fun i (j : Fin n) ω ↦ B (t j.succ) ω i - B (t j.castSucc) ω i
  have hrows : iIndepFun (fun i ω j ↦ X i j ω) P :=
    hi.comp (fun _ f (j : Fin n) ↦ f (t j.succ) - f (t j.castSucc)) fun _ ↦
      Measurable.of_eval fun _ ↦ (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hfirst (j : Fin n) (hj : j.val = 0) : t j.castSucc = 0 := by
    rw [show j.castSucc = 0 from Fin.ext hj, ht]
  have hr (i) : iIndepFun (X i) P := by
    refine iIndepFun.congr (fun j ↦ ?_) (hgrid i n hn t ht hmono).1
    filter_upwards [hzero i] with ω hω
    split <;> simp_all only [X, sub_zero]
  obtain ⟨hind, hl⟩ := gridLaw (X := X) (h := fun j ↦ t j.succ - t j.castSucc)
    hrows hr (fun i ↦ (hgrid i n hn t ht hmono).2)
  refine ⟨iIndepFun.congr (fun j ↦ ?_) hind, hl⟩
  filter_upwards [hz] with ω hω
  change B (t j.succ) ω - B (t j.castSucc) ω = _
  split
  · rw [hfirst j ‹_›, hω, sub_zero]
  · rfl

/-- Adding an arbitrary random initial position and a deterministic drift to a matrix image
of a standard Brownian motion in positive dimension gives Brownian motion with that drift
and diffusion matrix. The initial law is that of the added position; independence of the
position from the Brownian motion is not required.

Source: P. Mörters and Y. Peres, *Brownian Motion*, Cambridge Series in Statistical and
Probabilistic Mathematics 30, Cambridge University Press (2010), Motivation, p. 2, the
paragraph after the definition of Brownian motion with drift and diffusion matrix. -/
public theorem IsBrownianWithDrift.affine (hb : IsBrownianWithDrift B 0 1 P)
    (hzero : ∀ᵐ ω ∂P, B 0 ω = 0) {X : Ω → E d} (hx : AEMeasurable X P)
    (μ : E d) (σ : M d) :
    let Y := fun (t : ℝ≥0) ω ↦ X ω + (t : ℝ) • μ + toEuclideanLin σ (B t ω)
    IsBrownianWithDrift Y μ σ P ∧ P.map (Y 0) = P.map X := by
  intro Y
  obtain ⟨hd, hm, hi, -, hc, hl⟩ := hb
  have hL := MetaMathlibExt.continuous_toEuclideanLin σ
  have inc (s t : ℝ≥0) (ω : Ω) : Y t ω - Y s ω =
      ((t : ℝ) - s) • μ + toEuclideanLin σ (B t ω - B s ω) := by
    simp only [Y, map_sub, sub_smul]
    abel
  have law (t h : ℝ≥0) : HasLaw (Y (t + h) - Y t)
      (multivariateGaussian ((h : ℝ) • μ) ((h : ℝ) • (σ * σᵀ))) P := by
    have h₁ := hl t h
    rw [smul_zero, transpose_one, mul_one] at h₁
    have h₂ : HasLaw (toEuclideanLin σ)
        (multivariateGaussian 0 ((h : ℝ) • (σ * σᵀ)))
        (multivariateGaussian 0 ((h : ℝ) • (1 : M d))) := by
      refine ⟨hL.measurable.aemeasurable, ?_⟩
      rw [MetaMathlibExt.map_toEuclideanLin_multivariateGaussian σ 0
        (PosSemidef.one.smul h.coe_nonneg), map_zero, Matrix.mul_smul, mul_one, Matrix.smul_mul]
    have h₃ : HasLaw (fun z : E d ↦ (h : ℝ) • μ + z)
        (multivariateGaussian ((h : ℝ) • μ) ((h : ℝ) • (σ * σᵀ)))
        (multivariateGaussian 0 ((h : ℝ) • (σ * σᵀ))) := by
      refine ⟨(measurable_const.add measurable_id).aemeasurable, ?_⟩
      rw [MetaMathlibExt.map_add_multivariateGaussian, add_zero]
    simpa only [Pi.sub_def, inc, NNReal.coe_add, add_sub_cancel_left, Function.comp_def] using
      h₃.comp (h₂.comp h₁)
  refine ⟨⟨hd, fun t ↦ (hx.add aemeasurable_const).add (hL.measurable.comp_aemeasurable (hm t)),
    ?_, fun s t h ↦ (law s h).map_eq.trans (law t h).map_eq.symm, ?_, law⟩, ?_⟩
  · intro n t ht
    simp_rw [inc]
    exact (hi n t ht).comp (fun j z ↦ ((t j.succ : ℝ) - t j.castSucc) • μ +
      toEuclideanLin σ z) fun _ ↦ measurable_const.add hL.measurable
  · filter_upwards [hc] with ω hω
    exact (continuous_const.add (NNReal.continuous_coe.smul continuous_const)).add (hL.comp hω)
  · apply Measure.map_congr
    filter_upwards [hzero] with ω hω using by simp [Y, hω]

/-- A standard Brownian motion in positive dimension has continuous paths and starts at zero
almost surely, with independent stationary centred Gaussian increments of covariance the
elapsed time times the identity. Relative to a filtration, the additional conditions are
adaptedness and independence of each increment from the past at its left endpoint.

For a positive semidefinite matrix `C`, possibly singular, multiplication by its positive
square root gives Brownian motion with zero drift and that diffusion matrix. The process is
centred Gaussian with cross-covariance `min s t • C`. These data determine its Borel law on
continuous paths among continuous centred Gaussian processes started at zero. The identity
matrix leaves the process unchanged, and every factor `A` with `A * Aᵀ = C` gives the same
path law. Starting values and continuity are almost sure; on exceptional discontinuous paths
we use the zero path.

Source: [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*
(2nd ed., 1991, multidimensional Brownian motion, definition)][karatzas1991brownian].

Source: P. Mörters and Y. Peres, *Brownian Motion*, Cambridge University Press (2010),
Motivation, pp. 1–2, and Definition 2.1, p. 36.

Source: [J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires*
(September 2006, Chapter 14, pp. 221–227)][legall2006ippa]. -/
public theorem IsBrownianVector.multidimensional.{v} [NeZero d] (hb : IsBrownianVector B 0 P)
    (C : M d) (hC : C.PosSemidef) :
    let Y := fun t ω ↦ toEuclideanLin (CFC.sqrt C) (B t ω)
    (∀ F : Filtration ℝ≥0 mΩ, IsFBrownianMotion P F (fun i t ω ↦ B t ω i) ↔ Adapted F B ∧
      ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (B t - B s) inferInstance) (F s) P) ∧
    IsBrownianWithDrift B 0 1 P ∧ (∀ᵐ ω ∂P, B 0 ω = 0) ∧
    IsBrownianWithDrift Y 0 (CFC.sqrt C) P ∧ IsGaussianProcess Y P ∧
    (∀ t i, ∫ ω, Y t ω i ∂P = 0) ∧
    (∀ s t i j, cov[fun ω ↦ Y s ω i, fun ω ↦ Y t ω j; P] = (min s t : ℝ≥0) * C i j) ∧
    (∀ {Ω' : Type v} [MeasurableSpace Ω'] {Q : Measure Ω'} {X : ℝ≥0 → Ω' → E d},
      IsGaussianProcess X Q → (∀ᵐ ω ∂Q, Continuous (fun t ↦ X t ω)) →
      (∀ᵐ ω ∂Q, X 0 ω = 0) → (∀ t i, ∫ ω, X t ω i ∂Q = 0) →
      (∀ s t i j, cov[fun ω ↦ X s ω i, fun ω ↦ X t ω j; Q] = (min s t : ℝ≥0) * C i j) →
      IdentDistrib (path X) (path Y) Q P) ∧
    (C = 1 → Y = B) ∧
    ∀ A : M d, A * Aᵀ = C →
      IdentDistrib (path (fun t ω ↦ toEuclideanLin A (B t ω))) (path Y) P P := by
  intro Y
  obtain ⟨hw, hz, hg⟩ := standard hb
  have hs : (CFC.sqrt C).PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)
  have hsq : CFC.sqrt C * (CFC.sqrt C)ᵀ = C := by
    rw [(isHermitian_iff_isSymm.mp hs.isHermitian).eq]
    exact CFC.sqrt_mul_sqrt_self C (nonneg_iff_posSemidef.mpr hC)
  have hY : IsBrownianWithDrift Y 0 (CFC.sqrt C) P := by
    simpa [Y] using (hw.affine hz (X := fun _ ↦ 0) aemeasurable_const 0 (CFC.sqrt C)).1
  have g (A : M d) : IsGaussianProcess (fun t ω ↦ toEuclideanLin A (B t ω)) P :=
    hg.comp_left fun _ ↦ (toEuclideanLin A).toContinuousLinearMap
  have gy : IsGaussianProcess Y P := g (CFC.sqrt C)
  obtain ⟨hy, hv⟩ := linearStats hb (CFC.sqrt C)
  rw [hsq] at hv
  have cy : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) := hY.2.2.2.2.1
  refine ⟨filtered hb, hw, hz, hY, gy, hy, hv, ?_, ?_, ?_⟩
  · intro Ω' mΩ' Q X hX hc _ hm hcov
    exact path_ext hX gy hc cy (fun t i ↦ (hm t i).trans (hy t i).symm)
      (fun s t i j ↦ (hcov s t i j).trans (hv s t i j).symm)
  · intro h
    funext t ω
    simp only [Y, h, CFC.sqrt_one]
    change toEuclideanCLM (𝕜 := ℝ) 1 (B t ω) = _
    rw [map_one, one_apply_eq_self]
  · intro A ha
    obtain ⟨hm, hcov⟩ := linearStats hb A
    rw [ha] at hcov
    refine path_ext (g A) gy ?_ cy (fun t i ↦ (hm t i).trans (hy t i).symm)
      (fun s t i j ↦ (hcov s t i j).trans (hv s t i j).symm)
    exact hw.2.2.2.2.1.mono fun ω hω ↦ (MetaMathlibExt.continuous_toEuclideanLin A).comp hω

end

end ProbabilityTheory
