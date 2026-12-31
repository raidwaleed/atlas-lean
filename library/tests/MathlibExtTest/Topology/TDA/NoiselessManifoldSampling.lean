/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import MathlibExt.Geometry.Manifold.ImmersionOfInjectiveMFDeriv
import MathlibExt.Topology.TDA.NoiselessManifoldSampling

/-!
# Tests for the noiseless manifold sampling conditions

* The conventions of the module. If `ρ_x` is continuous, it has a finite limit at zero. If `ρ > 0`
  and `d ≥ 1`, then `ρ_*` has one too. Asking for the derivatives on `[0, t₀)` instead of `[0, t₀]`
  gives the same regularity condition.
* What the definitions reject: two crossing lines do not have positive reach, and a point mass is
  not regular in any dimension `d ≥ 1`.
* An example that satisfies all the conditions together: independent points with the uniform law on
  the unit circle, where `ρ_x(t) = 2 / (π t) * arcsin (t / 4)` and `ρ = 1 / (2 π)`. The derivative
  of `ρ_x` tends to zero at zero there.
-/

open MeasureTheory Metric ProbabilityTheory Set Filter MathlibExt.Topology.TDA Module
open MathlibExt.Geometry.Manifold.ImmersionOfInjectiveMFDerivWanted
open scoped Manifold Topology Real ContDiff

namespace MathlibExtTest.Topology.TDA.NoiselessManifoldSampling

noncomputable section

/-! ### The conventions -/

section Conventions

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] {P : Measure E} {d : ℕ}

-- The value at zero is the right limit whenever that limit exists.
theorem localMassRatio_zero_eq {x : E} {c : ℝ}
    (h : Tendsto (fun s => P.real (closedBall x (s / 2)) / s ^ d) (𝓝[>] 0) (𝓝 c)) :
    localMassRatio P d x 0 = c := by
  rw [localMassRatio, ite_eq_left rfl]
  exact rightLim_eq_of_tendsto h

-- It is zero when there is no such limit, and the ratio is zero for negative `t`.
example {x : E} (hd : d ≠ 0)
    (h : ¬ ∃ y, Tendsto (fun s => P.real (closedBall x (s / 2)) / s ^ d) (𝓝[>] 0) (𝓝 y)) :
    localMassRatio P d x 0 = 0 := by
  rw [localMassRatio, ite_eq_left rfl, rightLim_eq_of_not_tendsto _ h]
  simp [hd]

example {x : E} {t : ℝ} (ht : t < 0) : localMassRatio P d x t = 0 := by
  rw [localMassRatio, ite_eq_right ht.ne, closedBall_eq_empty.2 (by linarith), measureReal_empty,
    zero_div]

-- A local mass ratio that has no right limit at zero is not continuous there.
theorem exists_tendsto_of_continuousOn {x : E} (h : ContinuousOn (localMassRatio P d x) (Ici 0)) :
    ∃ y, Tendsto (fun s => P.real (closedBall x (s / 2)) / s ^ d) (𝓝[>] 0) (𝓝 y) := by
  refine ⟨localMassRatio P d x 0, Tendsto.congr' ?_
    ((h 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [localMassRatio, ite_eq_right (ne_of_gt hs)]

-- The positive mass condition includes that the limit `ρ` exists.
theorem tendsto_of_localMassLimit_pos (hd : d ≠ 0) (h : 0 < localMassLimit P d) :
    Tendsto (infLocalMassRatio P d) (𝓝[>] 0) (𝓝 (localMassLimit P d)) := by
  have heq : infLocalMassRatio P d =ᶠ[𝓝[>] 0]
      fun s => ⨅ x : P.support, P.real (closedBall (x : E) (s / 2)) / s ^ d := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [infLocalMassRatio, ite_eq_right (ne_of_gt hs)]
    exact iInf_congr fun x => by rw [localMassRatio, ite_eq_right (ne_of_gt hs)]
  refine (tendsto_congr' heq).2 (tendsto_rightLim_of_tendsto ?_)
  by_contra hno
  rw [localMassLimit, rightLim_eq_of_not_tendsto _ hno] at h
  simp [hd] at h

-- So does the regularity condition.
theorem tendsto_of_localMassRegular (h : LocalMassRegular P d) :
    Tendsto (infLocalMassRatio P d) (𝓝[>] 0) (𝓝 (localMassLimit P d)) := by
  obtain ⟨t₀, ht₀, _, _, _, hinf⟩ := h.exists_deriv_bounds
  have hc := (hinf 0 ⟨le_rfl, ht₀.le⟩).1.continuousWithinAt.tendsto
  rw [infLocalMassRatio, ite_eq_left rfl] at hc
  exact hc.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

-- For a finite measure, boundedness of a local mass ratio follows from its continuity.
theorem isBounded_localMassRatio [IsFiniteMeasure P] {x : E}
    (h : ContinuousOn (localMassRatio P d x) (Ici 0)) :
    Bornology.IsBounded (localMassRatio P d x '' Ici 0) := by
  have hsplit : Ici (0 : ℝ) ⊆ Icc 0 1 ∪ Ici 1 := fun t ht => by
    rcases le_total t 1 with h1 | h1
    · exact Or.inl ⟨ht, h1⟩
    · exact Or.inr h1
  refine Bornology.IsBounded.subset ?_ (image_mono hsplit)
  rw [image_union]
  refine (isCompact_Icc.image_of_continuousOn (h.mono Icc_subset_Ici_self)).isBounded.union ?_
  refine (isBounded_Icc 0 (P.real univ)).subset ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht1 : (1 : ℝ) ≤ t := ht
  rw [localMassRatio, ite_eq_right (by linarith)]
  exact ⟨by positivity, (div_le_self measureReal_nonneg (one_le_pow₀ ht1)).trans
    (measureReal_mono (subset_univ _))⟩

-- The derivative on `[0, ∞)`: the usual one for `t > 0`, and the right derivative at zero.
theorem bounds_iff (f : ℝ → ℝ) (C t₀ : ℝ) (ht₀ : 0 < t₀) :
    ((∀ t ∈ Ioo 0 t₀, DifferentiableAt ℝ f t ∧ |deriv f t| ≤ C) ∧
        DifferentiableWithinAt ℝ f (Ici 0) 0 ∧ |derivWithin f (Ici 0) 0| ≤ C) ↔
      ∀ t ∈ Ico 0 t₀, DifferentiableWithinAt ℝ f (Ici 0) t ∧ |derivWithin f (Ici 0) t| ≤ C := by
  have hin : ∀ t : ℝ, 0 < t → Ici (0 : ℝ) ∈ 𝓝 t := fun t ht => Ici_mem_nhds ht
  constructor
  · rintro ⟨h1, h2⟩ t ⟨h0, ht⟩
    rcases h0.eq_or_lt with rfl | h0
    · exact h2
    · rw [derivWithin_of_mem_nhds (hin t h0)]
      exact ⟨(h1 t ⟨h0, ht⟩).1.differentiableWithinAt, (h1 t ⟨h0, ht⟩).2⟩
  · refine fun h => ⟨fun t ht => ?_, h 0 ⟨le_rfl, ht₀⟩⟩
    obtain ⟨h1, h2⟩ := h t ⟨ht.1.le, ht.2⟩
    rw [derivWithin_of_mem_nhds (hin t ht.1)] at h2
    exact ⟨h1.differentiableAt (hin t ht.1), h2⟩

-- The regularity condition with the derivatives asked on `(0, t₀)` and, from the right, at zero.
theorem localMassRegular_iff : LocalMassRegular P d ↔
    (∀ x ∈ P.support, Bornology.IsBounded (localMassRatio P d x '' Ici 0) ∧
      ContinuousOn (localMassRatio P d x) (Ici 0)) ∧
    ∃ t₀ > 0, ∃ C₁ C₂ : ℝ,
      (∀ x ∈ P.support,
        (∀ t ∈ Ioo 0 t₀, DifferentiableAt ℝ (localMassRatio P d x) t ∧
          |deriv (localMassRatio P d x) t| ≤ C₁) ∧
        DifferentiableWithinAt ℝ (localMassRatio P d x) (Ici 0) 0 ∧
          |derivWithin (localMassRatio P d x) (Ici 0) 0| ≤ C₁) ∧
      (∀ t ∈ Ioo 0 t₀, DifferentiableAt ℝ (infLocalMassRatio P d) t ∧
          |deriv (infLocalMassRatio P d) t| ≤ C₂) ∧
        DifferentiableWithinAt ℝ (infLocalMassRatio P d) (Ici 0) 0 ∧
          |derivWithin (infLocalMassRatio P d) (Ici 0) 0| ≤ C₂ := by
  constructor
  · rintro ⟨hb, hc, t₀, ht₀, C₁, C₂, h1, h2⟩
    refine ⟨fun x hx => ⟨hb x hx, hc x hx⟩, t₀, ht₀, C₁, C₂, fun x hx => ?_, ?_⟩
    · exact (bounds_iff _ _ _ ht₀).2 fun t ht => h1 x hx t (Ico_subset_Icc_self ht)
    · exact (bounds_iff _ _ _ ht₀).2 fun t ht => h2 t (Ico_subset_Icc_self ht)
  · rintro ⟨hbc, t₀, ht₀, C₁, C₂, h1, h2⟩
    have hsub : Icc 0 (t₀ / 2) ⊆ Ico 0 t₀ := fun t ht => ⟨ht.1, by linarith [ht.2]⟩
    exact ⟨fun x hx => (hbc x hx).1, fun x hx => (hbc x hx).2, t₀ / 2, half_pos ht₀, C₁, C₂,
      fun x hx t ht => (bounds_iff _ _ _ ht₀).1 (h1 x hx) t (hsub ht),
      fun t ht => (bounds_iff _ _ _ ht₀).1 h2 t (hsub ht)⟩

end Conventions

-- The sample space is a probability space: independence of the observations includes that.
example {Ω : Type*} [MeasurableSpace Ω] {n D d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin D))}
    {μ : Measure Ω} {X : Fin n → Ω → EuclideanSpace ℝ (Fin D)}
    (h : NoiselessManifoldSamplingConditions d P μ X) : IsProbabilityMeasure μ :=
  h.iIndepFun.isProbabilityMeasure

-- A `C^k` embedding with `k ≥ 1`, for instance a smooth one, is a `C^1` embedding.
theorem isSmoothEmbedding_one {d D : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {k : ℕ∞ω} (hk : 1 ≤ k)
    {f : M → EuclideanSpace ℝ (Fin D)} (h : Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 D) k f) :
    Manifold.IsSmoothEmbedding (𝓡 d) (𝓡 D) 1 f := by
  have hf := h.isImmersion.isImmersionOfComplement_complement
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := h.isImmersion.complement) fun x => ?_,
    h.isEmbedding⟩
  exact .mk_of_charts (hf x).equiv (hf x).domChart (hf x).codChart (hf x).mem_domChart_source
    (hf x).mem_codChart_source
    (IsManifold.maximalAtlas_subset_of_le hk (hf x).domChart_mem_maximalAtlas)
    (IsManifold.maximalAtlas_subset_of_le hk (hf x).codChart_mem_maximalAtlas)
    (hf x).source_subset_preimage_source (hf x).writtenInCharts

/-! ### What the definitions reject -/

-- The empty set has positive reach.
example : HasPositiveReach (∅ : Set ℝ) := ⟨1, one_pos, fun x hx => by simp at hx⟩

-- Two crossing lines do not have positive reach: `(s, s)` has the nearest points `(s, 0)` and
-- `(0, s)`, however small `s > 0` is.
example : ¬ HasPositiveReach {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} := by
  rintro ⟨ε, hε, h⟩
  obtain ⟨s, hs, hsε⟩ := exists_between hε
  let p : EuclideanSpace ℝ (Fin 2) := !₂[s, s]
  let a : EuclideanSpace ℝ (Fin 2) := !₂[s, 0]
  let b : EuclideanSpace ℝ (Fin 2) := !₂[0, s]
  have ha : dist p a = s := by simp [p, a, EuclideanSpace.dist_eq, Real.sqrt_sq hs.le]
  have hb : dist p b = s := by simp [p, b, EuclideanSpace.dist_eq, Real.sqrt_sq hs.le]
  have hcoord : ∀ w i, |p i - w i| ≤ dist p w := fun w i => by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (p - w) i
  have hma : a ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} := Or.inr rfl
  have hmb : b ∈ {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} := Or.inl rfl
  have hinf : infDist p {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} = s := by
    refine le_antisymm (ha ▸ infDist_le_dist_of_mem hma) ?_
    refine (le_infDist ⟨a, hma⟩).2 fun w hw => ?_
    rcases hw with hw | hw
    · simpa [p, hw, abs_of_pos hs] using hcoord w 0
    · simpa [p, hw, abs_of_pos hs] using hcoord w 1
  obtain ⟨y, -, hy⟩ := h p (mem_thickening_iff.2 ⟨a, hma, by rwa [ha]⟩)
  have hab : a = b :=
    (hy a ⟨hma, ha.trans hinf.symm⟩).trans (hy b ⟨hmb, hb.trans hinf.symm⟩).symm
  have h0 : a 0 = b 0 := by rw [hab]
  exact hs.ne' (by simpa [a, b] using h0)

-- A point mass is not regular in any dimension `d ≥ 1`: its local mass ratio `1 / t ^ d` is
-- unbounded near zero.
example {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E] (x : E) {d : ℕ} (hd : d ≠ 0) :
    ¬ LocalMassRegular (Measure.dirac x) d := by
  intro h
  have hx : x ∈ (Measure.dirac x).support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    exact zero_lt_one.trans_le (Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)).ge
  obtain ⟨B, hB⟩ := (h.isBounded x hx).bddAbove
  have hs : 0 < (|B| + 1)⁻¹ := by positivity
  have hle := hB ⟨(|B| + 1)⁻¹, hs.le, rfl⟩
  have hmem : x ∈ closedBall x ((|B| + 1)⁻¹ / 2) := mem_closedBall_self (by positivity)
  rw [localMassRatio, ite_eq_right hs.ne', measureReal_def, Measure.dirac_apply_of_mem hmem,
    ENNReal.toReal_one, one_div, inv_pow, inv_inv] at hle
  have h1 := le_self_pow₀ (by linarith [abs_nonneg B] : (1 : ℝ) ≤ |B| + 1) hd
  linarith [le_abs_self B]

/-! ### The unit circle as an embedded manifold of positive reach -/

-- The unit sphere of an inner product space has positive reach: a point `x` at distance less than
-- one from it is not the centre, and `x / ‖x‖` is its only nearest point.
theorem hasPositiveReach_sphere {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    HasPositiveReach (sphere (0 : F) 1) := by
  refine ⟨1, one_pos, fun x hx => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
  have hz1 : ‖z‖ = 1 := by simpa using hz
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [dist_zero_left, hz1] at hxz
    exact lt_irrefl _ hxz
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hlow : ∀ w ∈ sphere (0 : F) 1, |‖x‖ - 1| ≤ dist x w := by
    intro w hw
    have hw1 : ‖w‖ = 1 := by simpa using hw
    have h := abs_norm_sub_norm_le x w
    rwa [hw1, ← dist_eq_norm] at h
  have hmem : ‖x‖⁻¹ • x ∈ sphere (0 : F) 1 := by
    simp [norm_smul, hxpos.ne']
  have hdist : dist x (‖x‖⁻¹ • x) = |‖x‖ - 1| := by
    have h : x - ‖x‖⁻¹ • x = (1 - ‖x‖⁻¹) • x := by rw [sub_smul, one_smul]
    calc dist x (‖x‖⁻¹ • x) = |1 - ‖x‖⁻¹| * |‖x‖| := by
          rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, abs_norm]
      _ = |‖x‖ - 1| := by rw [← abs_mul, sub_mul, inv_mul_cancel₀ hxpos.ne', one_mul]
  have hinf : infDist x (sphere (0 : F) 1) = |‖x‖ - 1| :=
    le_antisymm (hdist ▸ infDist_le_dist_of_mem hmem)
      ((le_infDist ⟨_, hmem⟩).2 fun w hw => hlow w hw)
  refine ⟨‖x‖⁻¹ • x, ⟨hmem, hdist.trans hinf.symm⟩, ?_⟩
  rintro w ⟨hw, hxw⟩
  have hw1 : ‖w‖ = 1 := by simpa using hw
  have hinner : inner ℝ x w = ‖x‖ * ‖w‖ := by
    have h1 := norm_sub_sq_real x w
    rw [← dist_eq_norm, hxw, hinf, sq_abs, hw1] at h1
    rw [hw1]
    linarith
  have h2 := inner_eq_norm_mul_iff_real.1 hinner
  rw [hw1, one_smul] at h2
  exact (eq_inv_smul_iff₀ hxpos.ne').2 h2.symm

-- In finite dimension, an immersion at every point is an immersion: all the complements have the
-- same dimension.
theorem isImmersion_of_forall_isImmersionAt {d D : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {k : ℕ∞ω} {f : M → EuclideanSpace ℝ (Fin D)}
    (h : ∀ x, Manifold.IsImmersionAt (𝓡 d) (𝓡 D) k f x) :
    Manifold.IsImmersion (𝓡 d) (𝓡 D) k f := by
  refine Manifold.IsImmersionOfComplement.isImmersion
    (F := EuclideanSpace ℝ (Fin (D - d))) fun x => ?_
  have hx := (h x).isImmersionAtOfComplement_complement
  have e := (h x).equiv
  have hfin : FiniteDimensional ℝ (EuclideanSpace ℝ (Fin d) × (h x).complement) :=
    e.symm.toLinearEquiv.finiteDimensional
  have hfin' : FiniteDimensional ℝ (h x).complement :=
    FiniteDimensional.of_injective (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin d)) (h x).complement)
      LinearMap.inr_injective
  have hrank : finrank ℝ (h x).complement = finrank ℝ (EuclideanSpace ℝ (Fin (D - d))) := by
    have h1 := e.toLinearEquiv.finrank_eq
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    rw [finrank_euclideanSpace_fin]
    omega
  exact hx.trans_F (ContinuousLinearEquiv.ofFinrankEq hrank)

-- The unit circle of the plane is an embedded manifold of dimension one without boundary.
theorem exists_chartedSpace_circle :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
      IsManifold (𝓡 1) 1 (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
        BoundarylessManifold (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
        Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) 1
          (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  have hm : IsManifold (𝓡 1) 1 (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    IsManifold.of_le (n := ω) le_top
  refine ⟨inferInstance, hm, inferInstance, ?_, Topology.IsEmbedding.subtypeVal⟩
  refine isImmersion_of_forall_isImmersionAt fun x => ?_
  refine immersionAt_of_injective_mfderiv le_rfl
    (Eventually.of_forall fun _ => contMDiff_coe_sphere.contMDiffAt) ?_
  exact injective_mvfderiv_subtypeVal_sphere x

/-! ### The uniform law on the unit circle -/

instance factTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- The point of the unit circle at a given angle. -/
def arc (θ : AddCircle (2 * π)) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (AddCircle.toCircle θ : ℂ)

/-- The uniform law on the unit circle of the plane. -/
def uniformCircle : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (AddCircle.haarAddCircle (T := 2 * π)).map arc

theorem continuous_arc : Continuous arc := by
  unfold arc
  fun_prop

theorem norm_arc (θ : AddCircle (2 * π)) : ‖arc θ‖ = 1 := by
  simp [arc]

theorem range_arc : range arc = sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    simpa using norm_arc θ
  · intro hx
    have hx1 : ‖Complex.orthonormalBasisOneI.repr.symm x‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]
      simpa using hx
    let z : Circle := ⟨Complex.orthonormalBasisOneI.repr.symm x, by
      simpa [Submonoid.unitSphere] using hx1⟩
    refine ⟨(AddCircle.homeomorphCircle (T := 2 * π) (by positivity)).symm z, ?_⟩
    rw [arc, ← AddCircle.homeomorphCircle_apply (by positivity), Homeomorph.apply_symm_apply]
    exact LinearIsometryEquiv.apply_symm_apply _ x

-- A chord has length at most `r` exactly when its arc has length at most `2 arcsin (r / 2)`.
theorem dist_arc_le_iff (θ φ : AddCircle (2 * π)) (r : ℝ) :
    dist (arc θ) (arc φ) ≤ r ↔ dist θ φ ≤ 2 * Real.arcsin (r / 2) := by
  have hpi := Real.pi_pos
  obtain ⟨x, hx, hxu⟩ : ∃ x ∈ Ioc (-π) (-π + 2 * π), (x : AddCircle (2 * π)) = θ - φ :=
    (AddCircle.coe_image_Ioc_eq (2 * π) (-π)).ge (mem_univ (θ - φ))
  have hxabs : |x| ≤ π := abs_le.2 ⟨hx.1.le, by linarith [hx.2]⟩
  have hnorm : dist θ φ = |x| := by
    rw [dist_eq_norm, ← hxu]
    refine (AddCircle.norm_coe_eq_abs_iff (p := 2 * π) (by positivity)).2 ?_
    rw [abs_of_pos Real.two_pi_pos]
    linarith
  have hchord : dist (arc θ) (arc φ) = 2 * Real.sin (|x| / 2) := by
    have hmul : (AddCircle.toCircle θ : ℂ) - AddCircle.toCircle φ =
        AddCircle.toCircle φ * (AddCircle.toCircle (x : AddCircle (2 * π)) - 1) := by
      rw [mul_sub, mul_one, ← Circle.coe_mul, ← AddCircle.toCircle_add, hxu, add_sub_cancel]
    rw [arc, arc, LinearIsometryEquiv.dist_map, dist_eq_norm, hmul, norm_mul, Circle.norm_coe,
      one_mul, AddCircle.toCircle_apply_mk, div_self (by positivity), one_mul, Circle.coe_exp,
      mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_two]
    congr 1
    rcases abs_cases x with ⟨h, h0⟩ | ⟨h, h0⟩
    · rw [h]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    · rw [h, neg_div, Real.sin_neg]
      exact abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith)
        (by linarith [hx.1]))
  have key := Real.le_arcsin_iff_sin_le' (x := |x| / 2) (y := r / 2)
    ⟨by linarith [abs_nonneg x], by linarith⟩
  rw [hchord, hnorm]
  constructor
  · intro h
    linarith [key.2 (by linarith)]
  · intro h
    linarith [key.1 (by linarith)]

instance isProbabilityMeasure_uniformCircle : IsProbabilityMeasure uniformCircle :=
  (Measure.isProbabilityMeasure_map_iff continuous_arc.measurable.aemeasurable).2 inferInstance

-- A closed ball of radius `r` about a point of the circle has mass `(2 / π) arcsin (r / 2)`.
theorem uniformCircle_closedBall (φ : AddCircle (2 * π)) {r : ℝ} (hr : 0 ≤ r) :
    uniformCircle.real (closedBall (arc φ) r) = 2 / π * Real.arcsin (r / 2) := by
  have hpi := Real.pi_pos
  have hpre : arc ⁻¹' closedBall (arc φ) r = closedBall φ (2 * Real.arcsin (r / 2)) := by
    ext θ
    exact dist_arc_le_iff θ φ r
  have h0 : 0 ≤ Real.arcsin (r / 2) := Real.arcsin_nonneg.2 (by linarith)
  have hvol := AddCircle.volume_closedBall (T := 2 * π) (x := φ) (2 * Real.arcsin (r / 2))
  rw [min_eq_right (by linarith [Real.arcsin_le_pi_div_two (r / 2)]),
    AddCircle.volume_eq_smul_haarAddCircle, smul_apply, smul_eq_mul] at hvol
  have hreal := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by linarith)] at hreal
  rw [uniformCircle, map_measureReal_apply continuous_arc.measurable measurableSet_closedBall, hpre,
    measureReal_def]
  field_simp
  linarith

theorem support_uniformCircle : uniformCircle.support = sphere 0 1 := by
  refine Subset.antisymm ?_ ?_
  · refine Measure.support_subset_of_isClosed isClosed_sphere ?_
    rw [uniformCircle, mem_ae_map_iff continuous_arc.measurable.aemeasurable
      isClosed_sphere.measurableSet]
    exact Eventually.of_forall fun θ => by simpa using norm_arc θ
  · rw [← range_arc]
    rintro _ ⟨φ, rfl⟩
    rw [nhds_basis_closedBall.mem_measureSupport]
    intro r hr
    have hpos : 0 < 2 / π * Real.arcsin (r / 2) :=
      mul_pos (by positivity) (Real.arcsin_pos.2 (by linarith))
    rw [← uniformCircle_closedBall φ hr.le] at hpos
    exact ((measureReal_ne_zero_iff (by finiteness)).1 hpos.ne').bot_lt

/-- The local mass ratio of the uniform law on the unit circle, as a function of `t ≥ 0`. -/
def profile (t : ℝ) : ℝ := (2 * π)⁻¹ * dslope Real.arcsin 0 (t / 4)

theorem profile_of_pos {t : ℝ} (ht : 0 < t) : profile t = 2 / (π * t) * Real.arcsin (t / 4) := by
  have hpi := Real.pi_pos
  rw [profile, dslope_of_ne _ (by positivity), slope_def_field, Real.arcsin_zero, sub_zero,
    sub_zero]
  generalize Real.arcsin (t / 4) = a
  field_simp
  ring

theorem profile_zero : profile 0 = 1 / (2 * π) := by
  rw [profile, zero_div, dslope_same, Real.deriv_arcsin]
  simp

theorem analyticAt_profile {t : ℝ} (h0 : 0 ≤ t) (h4 : t < 4) : AnalyticAt ℝ profile t := by
  have h1 : AnalyticAt ℝ Real.arcsin (t / 4) :=
    (Real.contDiffAt_arcsin (n := ⊤) (by linarith) (by linarith)).analyticAt
  have h2 : AnalyticAt ℝ (fun s : ℝ => s / 4) t := by fun_prop
  exact analyticAt_const.mul ((h1.dslope 0).comp_of_eq h2 rfl)

theorem continuousAt_profile {t : ℝ} (h0 : 0 ≤ t) : ContinuousAt profile t := by
  rcases h0.eq_or_lt with rfl | h
  · exact (analyticAt_profile le_rfl (by norm_num)).continuousAt
  · refine continuousAt_const.mul (ContinuousAt.comp (g := dslope Real.arcsin 0) ?_ (by fun_prop))
    exact (continuousAt_dslope_of_ne (by positivity)).2 Real.continuous_arcsin.continuousAt

theorem profile_neg (t : ℝ) : profile (-t) = profile t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [neg_zero]
  · rw [profile, profile, dslope_of_ne _ (by simpa using ht), dslope_of_ne _ (by simpa using ht),
      slope_def_field, slope_def_field, neg_div, Real.arcsin_neg, Real.arcsin_zero, sub_zero,
      sub_zero, sub_zero, sub_zero, neg_div_neg_eq]

theorem deriv_profile_zero : deriv profile 0 = 0 := by
  have h := deriv_comp_neg profile 0
  rw [funext profile_neg, neg_zero] at h
  linarith

theorem ratio_eq_profile {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sphere 0 1) {t : ℝ}
    (ht : 0 < t) : uniformCircle.real (closedBall x (t / 2)) / t ^ 1 = profile t := by
  rw [← range_arc] at hx
  obtain ⟨φ, rfl⟩ := hx
  rw [uniformCircle_closedBall φ (by positivity), profile_of_pos ht, pow_one, div_div]
  norm_num
  ring

theorem localMassRatio_uniformCircle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sphere 0 1) :
    EqOn (localMassRatio uniformCircle 1 x) profile (Ici 0) := by
  intro t ht
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | h
  · refine localMassRatio_zero_eq ?_
    refine Tendsto.congr' ?_ ((continuousAt_profile le_rfl).tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (ratio_eq_profile hx hs).symm
  · rw [localMassRatio, ite_eq_right h.ne']
    exact ratio_eq_profile hx h

theorem iInf_ratio_uniformCircle {t : ℝ} (ht : 0 < t) :
    ⨅ x : uniformCircle.support, uniformCircle.real (closedBall (x : EuclideanSpace ℝ (Fin 2))
      (t / 2)) / t ^ 1 = profile t := by
  have hne : Nonempty uniformCircle.support := by
    rw [support_uniformCircle, ← range_arc]
    exact ⟨⟨arc 0, mem_range_self 0⟩⟩
  rw [iInf_congr fun x : uniformCircle.support =>
    ratio_eq_profile (support_uniformCircle ▸ x.2) ht]
  exact ciInf_const

theorem localMassLimit_uniformCircle : localMassLimit uniformCircle 1 = 1 / (2 * π) := by
  rw [← profile_zero]
  refine rightLim_eq_of_tendsto (Tendsto.congr' ?_
    ((continuousAt_profile le_rfl).tendsto.mono_left nhdsWithin_le_nhds))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (iInf_ratio_uniformCircle hs).symm

theorem infLocalMassRatio_uniformCircle :
    EqOn (infLocalMassRatio uniformCircle 1) profile (Ici 0) := by
  intro t ht
  rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | h
  · rw [infLocalMassRatio, ite_eq_left rfl, localMassLimit_uniformCircle, profile_zero]
  · rw [infLocalMassRatio, ite_eq_right h.ne', ← iInf_ratio_uniformCircle h]
    refine iInf_congr fun x => ?_
    rw [localMassRatio, ite_eq_right h.ne']

theorem localMassRegular_uniformCircle : LocalMassRegular uniformCircle 1 := by
  have hcont : ∀ x ∈ uniformCircle.support,
      ContinuousOn (localMassRatio uniformCircle 1 x) (Ici 0) := by
    intro x hx
    rw [support_uniformCircle] at hx
    exact ContinuousOn.congr (fun t ht => (continuousAt_profile ht).continuousWithinAt)
      (localMassRatio_uniformCircle hx)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := deriv profile) fun t ht =>
      (analyticAt_profile ht.1 (by linarith [ht.2])).deriv.continuousAt.continuousWithinAt
  have hdiff : ∀ f : ℝ → ℝ, EqOn f profile (Ici 0) → ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ f (Ici 0) t ∧ |derivWithin f (Ici 0) t| ≤ C := by
    intro f hf t ht
    have hp := (analyticAt_profile ht.1 (by linarith [ht.2])).differentiableAt
    refine ⟨hp.differentiableWithinAt.congr hf (hf ht.1), ?_⟩
    rw [derivWithin_congr hf (hf ht.1), hp.derivWithin (uniqueDiffOn_Ici 0 t ht.1)]
    exact hC t ht
  exact ⟨fun x hx => isBounded_localMassRatio (hcont x hx), hcont, 1, one_pos, C, C,
    fun x hx => hdiff _ (localMassRatio_uniformCircle (support_uniformCircle ▸ hx)),
    hdiff _ infLocalMassRatio_uniformCircle⟩

-- The further requirement of the source fails for this law: `ρ_x'(t)` tends to zero at zero.
theorem tendsto_derivWithin_uniformCircle {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ sphere 0 1) :
    Tendsto (derivWithin (localMassRatio uniformCircle 1 x) (Ici 0)) (𝓝[>] 0) (𝓝 0) := by
  have hf := localMassRatio_uniformCircle hx
  have hc := (analyticAt_profile le_rfl (by norm_num)).deriv.continuousAt.tendsto
  rw [deriv_profile_zero] at hc
  refine Tendsto.congr' ?_ (hc.mono_left nhdsWithin_le_nhds)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 4 by norm_num)] with t ht
  rw [derivWithin_congr hf (hf ht.1.le),
    (analyticAt_profile ht.1.le ht.2).differentiableAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1.le)]

-- Independent points with the uniform law on the unit circle satisfy all the conditions.
theorem uniformCircle_conditions {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin 2)} (hlaw : ∀ i, HasLaw (X i) uniformCircle μ)
    (hind : iIndepFun X μ) : NoiselessManifoldSamplingConditions 1 uniformCircle μ X where
  isProbabilityMeasure := inferInstance
  hasLaw := hlaw
  iIndepFun := hind
  one_le_dim := le_rfl
  isCompact_support := support_uniformCircle ▸ isCompact_sphere 0 1
  exists_chartedSpace_support := support_uniformCircle ▸ exists_chartedSpace_circle
  hasPositiveReach_support := support_uniformCircle ▸ hasPositiveReach_sphere
  localMassRegular := localMassRegular_uniformCircle
  localMassLimit_pos := by
    rw [localMassLimit_uniformCircle]
    positivity

-- There are such points, in any number: the coordinates of the product space.
example (n : ℕ) : NoiselessManifoldSamplingConditions 1 uniformCircle
    (Measure.pi fun _ : Fin n => uniformCircle) fun i w => w i :=
  uniformCircle_conditions
    (fun i => (measurePreserving_eval (fun _ : Fin n => uniformCircle) i).hasLaw)
    (iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id)

end

end MathlibExtTest.Topology.TDA.NoiselessManifoldSampling
