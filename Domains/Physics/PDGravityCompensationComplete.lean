/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import MathlibExt.Analysis.ODE.MaximalSolution
public import MathlibExt.Dynamics.LaSalle

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # PD setpoint control with gravity compensation -/

namespace WantedExt.Physics

open Filter Matrix Set
open scoped Topology Matrix.Norms.Elementwise NNReal

section Helpers

private lemma inner_toEuclideanLin_eq_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (toEuclideanLin A v) = ∑ i : Fin n, ∑ j : Fin n, u.ofLp i * A i j * v.ofLp j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (A *ᵥ v.ofLp) i * u.ofLp i = ∑ j : Fin n, u.ofLp i * A i j * v.ofLp j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma inner_toEuclideanLin_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (toEuclideanLin A v) = inner ℝ v (toEuclideanLin A u) := by
  rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hji : A j i = A i j := by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using this
  rw [hji]
  ring

private lemma inner_toEuclideanLin_skew_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : Aᵀ = -A) (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (toEuclideanLin A v) = 0 := by
  have hneg : inner ℝ v (toEuclideanLin A v) = -inner ℝ v (toEuclideanLin A v) := by
    rw [inner_toEuclideanLin_eq_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hij : A i j = -A j i := by
      have := congrFun (congrFun hA j) i
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    rw [hij]
    ring
  linarith

private lemma posDef_inner_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    0 < inner ℝ v (toEuclideanLin A v) := by
  have hne : v.ofLp ≠ 0 := fun h => hv (by ext i; exact congrFun h i)
  have h := hA.dotProduct_mulVec_pos hne
  rw [inner_toEuclideanLin_eq_sum]
  simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, mul_assoc] using h

private lemma posDef_inner_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ inner ℝ v (toEuclideanLin A v) := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (posDef_inner_pos hA hv).le

private lemma posDef_lower_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin A v) := by
  by_cases hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty
  · have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
      isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) =>
        inner ℝ v (toEuclideanLin A v)) :=
      continuous_id.inner (toEuclideanLin A).continuous_of_finiteDimensional
    obtain ⟨u, huS, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
    have hu0 : u ≠ 0 := by
      intro h
      rw [Metric.mem_sphere, dist_zero_right, h, norm_zero] at huS
      norm_num at huS
    refine ⟨inner ℝ u (toEuclideanLin A u), posDef_inner_pos hA hu0, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
      have hwS : w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnv.ne']
      have hle : inner ℝ u (toEuclideanLin A u) ≤ inner ℝ w (toEuclideanLin A w) := hmin hwS
      have hscale : inner ℝ w (toEuclideanLin A w) =
          (‖v‖ ^ 2)⁻¹ * inner ℝ v (toEuclideanLin A v) := by
        dsimp only [w]
        rw [map_smul, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        ring
      rw [hscale] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)
      rw [mul_comm ((‖v‖ ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hnv.ne'),
        mul_one] at hmul
      exact hmul
  · refine ⟨1, zero_lt_one, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · exfalso
      apply hne
      refine ⟨‖v‖⁻¹ • v, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_pos_iff.mpr hv).ne']

private lemma isUnit_of_lower_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (m : ℝ) (hm : 0 < m)
    (hbound : ∀ v : EuclideanSpace ℝ (Fin n), m * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin A v)) :
    IsUnit A.det := by
  have hinj : Function.Injective (toEuclideanLin A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hle := hbound v
    rw [hv, inner_zero_right] at hle
    have hsq : ‖v‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  have hmulVec_inj : Function.Injective A.mulVecLin := by
    intro u v huv
    have h := hinj (a₁ := WithLp.toLp 2 u) (a₂ := WithLp.toLp 2 v) (by
      ext i
      exact congrFun huv i)
    ext i
    exact congrArg (fun x : EuclideanSpace ℝ (Fin n) => x.ofLp i) h
  have hdet : A.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    exact hv0 (hmulVec_inj (by simpa using hAv))
  exact isUnit_iff_ne_zero.mpr hdet

private lemma toEuclideanLin_mul_inv_self {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hdet : IsUnit A.det) (w : EuclideanSpace ℝ (Fin n)) :
    toEuclideanLin A (toEuclideanLin A⁻¹ w) = w := by
  ext i
  change (A *ᵥ (A⁻¹ *ᵥ w.ofLp)) i = w.ofLp i
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]

private lemma locallyLipschitz_lipschitzOnWith_of_isCompact
    {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : LocallyLipschitz f) {K : Set X} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L f K := by
  choose C U hU hCLip using hf
  have hcover : K ⊆ ⋃ x : K, interior (U x.1) := fun x hx =>
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hU x)⟩
  obtain ⟨s, hsub⟩ := hK.elim_finite_subcover (fun x : K => interior (U x.1))
    (fun _ => isOpen_interior) hcover
  obtain ⟨δ, hδpos, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun x : {z : K // z ∈ s} => interior (U x.1.1))
    (fun _ => isOpen_interior) (by
      intro x hx
      obtain ⟨z, hzs, hxz⟩ := Set.mem_iUnion₂.mp (hsub hx)
      exact Set.mem_iUnion.mpr ⟨⟨z, hzs⟩, hxz⟩)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (hCLip x).continuousOn.continuousAt (hU x)
  have hcomp_img : IsCompact (f '' K) := hK.image hf_cont
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hcomp_img.isBounded
  let Cmax : ℝ≥0 := s.sup (fun x => C x.1)
  let L : ℝ≥0 := max Cmax (Real.toNNReal (max D 0 / δ))
  refine ⟨L, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  by_cases hlt : dist x y < δ
  · obtain ⟨⟨z, hzs⟩, hball⟩ := hleb x hx
    have hxU : x ∈ U z.1 := interior_subset (hball (Metric.mem_ball_self hδpos))
    have hyU : y ∈ U z.1 := interior_subset (hball (by rwa [Metric.mem_ball, dist_comm]))
    have h1 := (hCLip z.1).dist_le_mul x hxU y hyU
    have hC_le : (C z.1 : ℝ) ≤ (L : ℝ) := by
      exact_mod_cast le_trans (Finset.le_sup (f := fun w : K => C w.1) hzs) (le_max_left _ _)
    exact h1.trans (mul_le_mul_of_nonneg_right hC_le dist_nonneg)
  · push Not at hlt
    have hDxy : dist (f x) (f y) ≤ max D 0 := (hD ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
    have hL_ge : max D 0 / δ ≤ (L : ℝ) := by
      have h1 : Real.toNNReal (max D 0 / δ) ≤ L := le_max_right _ _
      have h2 : (Real.toNNReal (max D 0 / δ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h1
      rwa [Real.coe_toNNReal _ (div_nonneg (le_max_right _ _) hδpos.le)] at h2
    calc
      dist (f x) (f y) ≤ max D 0 := hDxy
      _ = (max D 0 / δ) * δ := by field_simp [hδpos.ne']
      _ ≤ (L : ℝ) * dist x y :=
        mul_le_mul hL_ge hlt hδpos.le (by positivity)

private lemma antitoneOn_of_hasDerivWithinAt_nonpos {I : Set ℝ} (hI : Convex ℝ I)
    {φ : ℝ → ℝ} {φ' : ℝ → ℝ}
    (hderiv : ∀ t ∈ I, HasDerivWithinAt φ (φ' t) I t)
    (hnonpos : ∀ t ∈ I, φ' t ≤ 0) :
    AntitoneOn φ I :=
  antitoneOn_of_deriv_nonpos hI
    (fun t ht => (hderiv t ht).continuousWithinAt)
    (fun t ht =>
      ((hderiv t (interior_subset ht)).hasDerivAt
        (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have hd := (hderiv t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)
      rw [hd.deriv]
      exact hnonpos t (interior_subset ht))

private lemma hasDerivWithinAt_ofLp_coord {n : ℕ} {I : Set ℝ} {t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n)} {u' : EuclideanSpace ℝ (Fin n)}
    (hu : HasDerivWithinAt u u' I t) (i : Fin n) :
    HasDerivWithinAt (fun s => (u s).ofLp i) (u'.ofLp i) I t := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  exact proj.hasFDerivAt.comp_hasDerivWithinAt t hu

private lemma hasDerivWithinAt_matrix_entry {n : ℕ} {I : Set ℝ} {t : ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {A' : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasDerivWithinAt A A' I t) (i j : Fin n) :
    HasDerivWithinAt (fun s => A s i j) (A' i j) I t := by
  let proj : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun B => B i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  exact proj.hasFDerivAt.comp_hasDerivWithinAt t hA

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Helpers

set_option linter.unusedVariables false in
/-- For a robot in finite-dimensional real configuration space, suppose the inertia matrix `M`
is continuously differentiable and symmetric, with uniform quadratic-form bounds
`m I ≼ M θ ≼ mMax I`, where `0 < m ≤ mMax`. Suppose `C` is continuous and linear in velocity,
`g` is continuous, and the directional derivative `fderiv ℝ M θ v` satisfies the passivity
identity: its difference with `2 C θ v` is skew-symmetric. Fix a setpoint `θd` and positive
definite gains `Kp`, `Kd`. Apply exactly the torque `Kp (θd - θ) - Kd v + g θ` to the dynamics
`M θ a + (C θ v) v + g θ = τ`, and assume the resulting state vector field is locally Lipschitz.
Then:

1. Along every solution, the error energy has derivative `-⟪v, Kd v⟫ ≤ 0`.
2. Every initial state has a solution for all nonnegative times, confined to its compact
   initial-energy sublevel set. Every interval solution with that initial state agrees with
   this global solution on its nonnegative domain, giving global forward continuation.
3. Along these solutions the configuration tends to `θd` and the velocity tends to zero.

Solutions on a time set are expressed using `HasDerivWithinAt`, including the right derivative
at time zero. Matrices act through `toEuclideanLin`, and inertia bounds use the Euclidean norm.

Source: K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge
University Press (2017), Proposition 8.1, p. 279, and Section 11.4.1, Eqs. (11.38)–(11.43),
pp. 432–433. The planned result explicitly includes the uniform inertia bounds needed for
compact sublevel sets and global existence. -/
public theorem pd_gravityCompensation_setpoint {n : ℕ}
    (M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hM : ContDiff ℝ 1 M) (hMsymm : ∀ θ, (M θ).IsSymm)
    (m mMax : ℝ) (hm : 0 < m) (hmMax : m ≤ mMax)
    (hMbounds : ∀ θ v, m * ‖v‖ ^ 2 ≤ inner ℝ v (toEuclideanLin (M θ) v) ∧
      inner ℝ v (toEuclideanLin (M θ) v) ≤ mMax * ‖v‖ ^ 2)
    (hC : Continuous (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      C x.1 x.2))
    (hClinear : ∀ θ, ∃ L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      ∀ v, C θ v = L v)
    (hg : Continuous g)
    (hpassivity : ∀ θ v,
      (fderiv ℝ M θ v - (2 : ℝ) • C θ v)ᵀ = -(fderiv ℝ M θ v - (2 : ℝ) • C θ v))
    (θd : EuclideanSpace ℝ (Fin n)) (Kp Kd : Matrix (Fin n) (Fin n) ℝ)
    (hKp : Kp.PosDef) (hKd : Kd.PosDef) :
    let E := EuclideanSpace ℝ (Fin n)
    let τ : E × E → E := fun x =>
      toEuclideanLin Kp (θd - x.1) - toEuclideanLin Kd x.2 + g x.1
    let F : E × E → E × E := fun x =>
      (x.2, toEuclideanLin ((M x.1)⁻¹)
        (τ x - toEuclideanLin (C x.1 x.2) x.2 - g x.1))
    let V : E × E → ℝ := fun x =>
      1 / 2 * inner ℝ (θd - x.1) (toEuclideanLin Kp (θd - x.1)) +
        1 / 2 * inner ℝ x.2 (toEuclideanLin (M x.1) x.2)
    let Sol : Set ℝ → (ℝ → E × E) → Prop := fun I x =>
      ∀ t ∈ I, HasDerivWithinAt x (F (x t)) I t
    ∀ (hLip : LocallyLipschitz F),
      (∀ (I : Set ℝ) (x : ℝ → E × E), Sol I x → ∀ t ∈ I,
        HasDerivWithinAt (fun s => V (x s))
          (-inner ℝ (x t).2 (toEuclideanLin Kd (x t).2)) I t ∧
        -inner ℝ (x t).2 (toEuclideanLin Kd (x t).2) ≤ 0) ∧
      ∀ x₀ : E × E,
        IsCompact {z : E × E | V z ≤ V x₀} ∧
        ∃ x : ℝ → E × E, x 0 = x₀ ∧ Sol (Ici 0) x ∧
          (∀ t : ℝ, 0 ≤ t → x t ∈ {z : E × E | V z ≤ V x₀}) ∧
          Tendsto (fun t => (x t).1) atTop (𝓝 θd) ∧
          Tendsto (fun t => (x t).2) atTop (𝓝 (0 : E)) ∧
          ∀ (I : Set ℝ) (y : ℝ → E × E), I.OrdConnected → 0 ∈ I →
            y 0 = x₀ → Sol I y → EqOn x y (I ∩ Ici 0) := by
  have _ : m ≤ mMax := hmMax
  have _ : Continuous (fun x : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      C x.1 x.2) := hC
  have _ : Continuous g := hg
  intro E τ F V Sol hLip
  have hMunit : ∀ θ : E, IsUnit (M θ).det := fun θ =>
    isUnit_of_lower_bound m hm (fun v => (hMbounds θ v).1)
  have hKp_symm : Kp.IsSymm := hKp.isHermitian
  obtain ⟨cKp, hcKp_pos, hcKp_bound⟩ := posDef_lower_bound hKp
  -- Continuity of `V`.
  have hV_cont : Continuous V := by
    have h1 : Continuous (fun x : E × E =>
        inner ℝ (θd - x.1) (toEuclideanLin Kp (θd - x.1))) :=
      (continuous_const.sub continuous_fst).inner
        ((toEuclideanLin Kp).continuous_of_finiteDimensional.comp
          (continuous_const.sub continuous_fst))
    have h2 : Continuous (fun x : E × E =>
        inner ℝ x.2 (toEuclideanLin (M x.1) x.2)) := by
      have heq : (fun x : E × E => inner ℝ x.2 (toEuclideanLin (M x.1) x.2)) =
          fun x : E × E => ∑ i : Fin n, ∑ j : Fin n,
            x.2.ofLp i * M x.1 i j * x.2.ofLp j := by
        ext x; exact inner_toEuclideanLin_eq_sum (M x.1) x.2 x.2
      rw [heq]
      refine continuous_sum_finset _ fun i _ => continuous_sum_finset _ fun j _ => ?_
      have hv_i : Continuous (fun x : E × E => x.2.ofLp i) :=
        (EuclideanSpace.proj i).continuous.comp continuous_snd
      have hv_j : Continuous (fun x : E × E => x.2.ofLp j) :=
        (EuclideanSpace.proj j).continuous.comp continuous_snd
      have hM_ij : Continuous (fun x : E × E => M x.1 i j) := by
        let proj : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
          LinearMap.toContinuousLinearMap
            { toFun := fun B => B i j
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
        exact proj.continuous.comp (hM.continuous.comp continuous_fst)
      exact (hv_i.mul hM_ij).mul hv_j
    exact (continuous_const.mul h1).add (continuous_const.mul h2)
  -- Compactness of every sublevel set `{z | V z ≤ c}`.
  have hsublevel_compact : ∀ c : ℝ, IsCompact {z : E × E | V z ≤ c} := by
    intro c
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le hV_cont continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall (θd, (0 : E))]
    let R : ℝ := Real.sqrt (max (2 * c / cKp) 0) + Real.sqrt (max (2 * c / m) 0) + 1
    refine ⟨R, fun z hz => ?_⟩
    rw [Metric.mem_closedBall, Prod.dist_eq, dist_eq_norm, dist_eq_norm, sub_zero]
    have hV1 : 0 ≤ 1 / 2 * inner ℝ (θd - z.1) (toEuclideanLin Kp (θd - z.1)) :=
      mul_nonneg (by norm_num) (posDef_inner_nonneg hKp _)
    have hV2 : 0 ≤ 1 / 2 * inner ℝ z.2 (toEuclideanLin (M z.1) z.2) :=
      mul_nonneg (by norm_num) (le_trans (by positivity) (hMbounds z.1 z.2).1)
    have hnorm1 : ‖z.1 - θd‖ ≤ Real.sqrt (max (2 * c / cKp) 0) := by
      have hsq : cKp * ‖θd - z.1‖ ^ 2 ≤ 2 * c := by
        have := hcKp_bound (θd - z.1)
        have hz' : V z ≤ c := hz
        dsimp only [V] at hz'
        linarith
      have hsq' : ‖z.1 - θd‖ ^ 2 ≤ max (2 * c / cKp) 0 := by
        rw [norm_sub_rev]
        exact le_trans ((le_div_iff₀ hcKp_pos).mpr (by linarith)) (le_max_left _ _)
      calc
        ‖z.1 - θd‖ = Real.sqrt (‖z.1 - θd‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (max (2 * c / cKp) 0) := Real.sqrt_le_sqrt hsq'
    have hnorm2 : ‖z.2‖ ≤ Real.sqrt (max (2 * c / m) 0) := by
      have hsq : m * ‖z.2‖ ^ 2 ≤ 2 * c := by
        have := (hMbounds z.1 z.2).1
        have hz' : V z ≤ c := hz
        dsimp only [V] at hz'
        linarith
      have hsq' : ‖z.2‖ ^ 2 ≤ max (2 * c / m) 0 :=
        le_trans ((le_div_iff₀ hm).mpr (by linarith)) (le_max_left _ _)
      calc
        ‖z.2‖ = Real.sqrt (‖z.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (max (2 * c / m) 0) := Real.sqrt_le_sqrt hsq'
    exact max_le (by linarith [Real.sqrt_nonneg (max (2 * c / m) 0)])
      (by linarith [Real.sqrt_nonneg (max (2 * c / cKp) 0)])
  -- Part 1: Energy derivative along any solution `Sol I x`.
  have hEnergyDeriv : ∀ (I : Set ℝ) (x : ℝ → E × E), Sol I x → ∀ t ∈ I,
      HasDerivWithinAt (fun s => V (x s))
        (-inner ℝ (x t).2 (toEuclideanLin Kd (x t).2)) I t ∧
      -inner ℝ (x t).2 (toEuclideanLin Kd (x t).2) ≤ 0 := by
    intro I x hx t ht
    have hxt := hx t ht
    have hθ : HasDerivWithinAt (fun s => (x s).1) (x t).2 I t := hxt.fst
    have hv : HasDerivWithinAt (fun s => (x s).2) (F (x t)).2 I t := hxt.snd
    set θt := (x t).1
    set vt := (x t).2
    set at_ := (F (x t)).2
    -- Potential energy derivative: `-⟪vt, Kp (θd - θt)⟫`.
    have hdPot : HasDerivWithinAt
        (fun s => 1 / 2 * inner ℝ (θd - (x s).1) (toEuclideanLin Kp (θd - (x s).1)))
        (-inner ℝ vt (toEuclideanLin Kp (θd - θt))) I t := by
      have he : HasDerivWithinAt (fun s => θd - (x s).1) (-vt) I t := by
        simpa using (hasDerivWithinAt_const t I θd).fun_sub hθ
      have he_eq : (fun s => inner ℝ (θd - (x s).1) (toEuclideanLin Kp (θd - (x s).1))) =
          fun s => ∑ i : Fin n, ∑ j : Fin n,
            (θd - (x s).1).ofLp i * Kp i j * (θd - (x s).1).ofLp j := by
        ext s; exact inner_toEuclideanLin_eq_sum Kp _ _
      have hd_inner : HasDerivWithinAt
          (fun s => inner ℝ (θd - (x s).1) (toEuclideanLin Kp (θd - (x s).1)))
          (inner ℝ (-vt) (toEuclideanLin Kp (θd - θt)) +
            inner ℝ (θd - θt) (toEuclideanLin Kp (-vt))) I t := by
        rw [he_eq]
        have hsum : HasDerivWithinAt
            (fun s => ∑ i : Fin n, ∑ j : Fin n,
              (θd - (x s).1).ofLp i * Kp i j * (θd - (x s).1).ofLp j)
            (∑ i : Fin n, ∑ j : Fin n,
              (((-vt).ofLp i * Kp i j) * (θd - θt).ofLp j +
                ((θd - θt).ofLp i * Kp i j) * (-vt).ofLp j)) I t := by
          refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => ?_
          have h1 := (hasDerivWithinAt_ofLp_coord he i).mul_const (Kp i j)
          have h2 := hasDerivWithinAt_ofLp_coord he j
          exact h1.mul h2
        convert hsum using 1
        rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
      have hsymm : inner ℝ (θd - θt) (toEuclideanLin Kp (-vt)) =
          inner ℝ (-vt) (toEuclideanLin Kp (θd - θt)) :=
        inner_toEuclideanLin_symm hKp_symm _ _
      have hmul := hd_inner.const_mul (1 / 2 : ℝ)
      convert hmul using 1
      rw [hsymm, inner_neg_left]
      ring
    -- Kinetic energy derivative: `⟪vt, M θt at_⟫ + 1/2 * ⟪vt, (fderiv ℝ M θt vt) vt⟫`.
    have hdKin : HasDerivWithinAt
        (fun s => 1 / 2 * inner ℝ (x s).2 (toEuclideanLin (M (x s).1) (x s).2))
        (inner ℝ vt (toEuclideanLin (M θt) at_) +
          1 / 2 * inner ℝ vt (toEuclideanLin (fderiv ℝ M θt vt) vt)) I t := by
      have hMd : HasDerivWithinAt (fun s => M (x s).1) (fderiv ℝ M θt vt) I t :=
        ((hM.differentiable (by simp) θt).hasFDerivAt).comp_hasDerivWithinAt t hθ
      have hk_eq : (fun s => inner ℝ (x s).2 (toEuclideanLin (M (x s).1) (x s).2)) =
          fun s => ∑ i : Fin n, ∑ j : Fin n,
            (x s).2.ofLp i * M (x s).1 i j * (x s).2.ofLp j := by
        ext s; exact inner_toEuclideanLin_eq_sum (M (x s).1) (x s).2 (x s).2
      have hd_inner : HasDerivWithinAt
          (fun s => inner ℝ (x s).2 (toEuclideanLin (M (x s).1) (x s).2))
          (inner ℝ at_ (toEuclideanLin (M θt) vt) +
            inner ℝ vt (toEuclideanLin (fderiv ℝ M θt vt) vt) +
            inner ℝ vt (toEuclideanLin (M θt) at_)) I t := by
        rw [hk_eq]
        have hsum : HasDerivWithinAt
            (fun s => ∑ i : Fin n, ∑ j : Fin n,
              (x s).2.ofLp i * M (x s).1 i j * (x s).2.ofLp j)
            (∑ i : Fin n, ∑ j : Fin n,
              ((at_.ofLp i * M θt i j + vt.ofLp i * fderiv ℝ M θt vt i j) * vt.ofLp j +
                (vt.ofLp i * M θt i j) * at_.ofLp j)) I t := by
          refine HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ => ?_
          have h1 := (hasDerivWithinAt_ofLp_coord hv i).mul
            (hasDerivWithinAt_matrix_entry hMd i j)
          have h2 := hasDerivWithinAt_ofLp_coord hv j
          exact h1.mul h2
        convert hsum using 1
        rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsymm : inner ℝ at_ (toEuclideanLin (M θt) vt) =
          inner ℝ vt (toEuclideanLin (M θt) at_) :=
        inner_toEuclideanLin_symm (hMsymm θt) _ _
      have hmul := hd_inner.const_mul (1 / 2 : ℝ)
      convert hmul using 1
      rw [hsymm]
      ring
    -- Combine using `M θt at_ = Kp (θd - θt) - Kd vt - C θt vt vt` and passivity.
    have hdTotal := hdPot.add hdKin
    have hMat : toEuclideanLin (M θt) at_ =
        toEuclideanLin Kp (θd - θt) - toEuclideanLin Kd vt -
          toEuclideanLin (C θt vt) vt := by
      dsimp only [at_, F, τ]
      rw [toEuclideanLin_mul_inv_self (hMunit θt)]
      abel
    have hpass : inner ℝ vt (toEuclideanLin (fderiv ℝ M θt vt) vt) =
        2 * inner ℝ vt (toEuclideanLin (C θt vt) vt) := by
      have h0 := inner_toEuclideanLin_skew_eq_zero (hpassivity θt vt) vt
      have hlin : toEuclideanLin (fderiv ℝ M θt vt - (2 : ℝ) • C θt vt) vt =
          toEuclideanLin (fderiv ℝ M θt vt) vt - (2 : ℝ) • toEuclideanLin (C θt vt) vt := by
        simp [map_sub, map_smul]
      rw [hlin, inner_sub_right, inner_smul_right] at h0
      linarith
    refine ⟨?_, neg_nonpos.mpr (posDef_inner_nonneg hKd vt)⟩
    convert hdTotal using 1
    rw [hMat, hpass, inner_sub_right, inner_sub_right]
    ring
  -- Helper: any `Sol I y` on a convex `I ∋ 0` keeps `V (y t) ≤ V (y 0)` on `I ∩ Ici 0`.
  have hSublevel_inv : ∀ (I : Set ℝ) (y : ℝ → E × E), I.OrdConnected → 0 ∈ I →
      Sol I y → ∀ t ∈ I ∩ Ici 0, V (y t) ≤ V (y 0) := by
    intro I y hI h0I hy t ht
    have hconv : Convex ℝ (I ∩ Ici 0) :=
      hI.convex.inter (convex_Ici 0)
    have hanti : AntitoneOn (fun s => V (y s)) (I ∩ Ici 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos hconv
        (fun s hs => ((hEnergyDeriv I y hy s hs.1).1).mono Set.inter_subset_left)
        (fun s hs => (hEnergyDeriv I y hy s hs.1).2)
    exact hanti ⟨h0I, le_rfl⟩ ht ht.2
  -- Helper: uniqueness of solutions on `I ∩ Ici 0`.
  have hUnique : ∀ (x₀ : E × E) (I : Set ℝ) (x y : ℝ → E × E),
      I.OrdConnected → 0 ∈ I → x 0 = x₀ → y 0 = x₀ →
      Sol (Ici 0) x → Sol I y → EqOn x y (I ∩ Ici 0) := by
    intro x₀ I x y hI h0I hx0 hy0 hx hy t ht
    let K₀ : Set (E × E) := {z | V z ≤ V x₀}
    obtain ⟨L, hLF⟩ := locallyLipschitz_lipschitzOnWith_of_isCompact hLip (hsublevel_compact (V x₀))
    have hIcc : Icc 0 t ⊆ I ∩ Ici 0 := fun u hu =>
      ⟨hI.out h0I ht.1 hu, hu.1⟩
    have hx_sub : ∀ u ∈ Ico 0 t, x u ∈ K₀ := fun u hu => by
      have := hSublevel_inv (Ici 0) x ordConnected_Ici le_rfl hx u ⟨hu.1, hu.1⟩
      simpa [K₀, hx0] using this
    have hy_sub : ∀ u ∈ Ico 0 t, y u ∈ K₀ := fun u hu => by
      have := hSublevel_inv I y hI h0I hy u (hIcc (Ico_subset_Icc_self hu))
      simpa [K₀, hy0] using this
    have hx_cont : ContinuousOn x (Icc 0 t) := fun u hu =>
      (hx u hu.1).continuousWithinAt.mono (fun r hr => hr.1)
    have hy_cont : ContinuousOn y (Icc 0 t) := fun u hu =>
      (hy u (hIcc hu).1).continuousWithinAt.mono (fun r hr => (hIcc hr).1)
    have hx_deriv : ∀ u ∈ Ico 0 t, HasDerivWithinAt x (F (x u)) (Ici u) u := fun u hu =>
      (hx u hu.1).mono (Ici_subset_Ici.mpr hu.1)
    have hy_deriv : ∀ u ∈ Ico 0 t, HasDerivWithinAt y (F (y u)) (Ici u) u := fun u hu => by
      have hnhds : I ∩ Ici u ∈ 𝓝[Ici u] u := by
        rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
        refine ⟨Iio t, Iio_mem_nhds hu.2, fun r hr => ⟨?_, hr.2⟩⟩
        exact (hIcc ⟨le_trans hu.1 hr.2, hr.1.le⟩).1
      exact ((hy u (hIcc (Ico_subset_Icc_self hu)).1).mono
        Set.inter_subset_left).mono_of_mem_nhdsWithin hnhds
    have hdist := dist_le_of_trajectories_ODE_of_mem (K := L) (v := fun _ => F)
      (s := fun _ => K₀) (δ := 0) (fun _ _ => hLF) hx_cont hx_deriv hx_sub
      hy_cont hy_deriv hy_sub (by rw [hx0, hy0, dist_self]) t ⟨ht.2, le_rfl⟩
    rw [zero_mul] at hdist
    exact dist_le_zero.mp hdist
  -- Global forward existence for every initial state `x₀`.
  have hGlobalExists : ∀ x₀ : E × E,
      ∃ x : ℝ → E × E, x 0 = x₀ ∧ Sol (Ici 0) x ∧
        ∀ t : ℝ, 0 ≤ t → x t ∈ {z : E × E | V z ≤ V x₀} := by
    intro x₀
    have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun z =>
      let ⟨_, U, hU, hL⟩ := hLip z
      hL.continuousOn.continuousAt hU
    have hcontF : ContinuousOn (fun p : ℝ × (E × E) => F p.2) Set.univ :=
      (hF_cont.comp continuous_snd).continuousOn
    have hlipF : ∀ p ∈ (Set.univ : Set (ℝ × (E × E))), ∃ C : ℝ≥0, ∃ s ∈ 𝓝 p,
        ∀ t : ℝ, ∀ z₁ z₂ : E × E, (t, z₁) ∈ s ∩ Set.univ → (t, z₂) ∈ s ∩ Set.univ →
          dist (F z₁) (F z₂) ≤ C * dist z₁ z₂ := by
      intro p _
      obtain ⟨C, U, hU, hCU⟩ := hLip p.2
      refine ⟨C, Set.univ ×ˢ U, prod_mem_nhds Filter.univ_mem hU, fun t z₁ z₂ h1 h2 => ?_⟩
      exact hCU.dist_le_mul z₁ h1.1.2 z₂ h2.1.2
    obtain ⟨Imax, x, hx0, hIopen, h0I, hIord, hIderiv, hIexit⟩ :=
      MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact
        Set.univ (fun p : ℝ × (E × E) => F p.2) 0 x₀ isOpen_univ trivial hcontF hlipF
    have hIord' : Imax.OrdConnected := ⟨fun a ha b hb => hIord a ha b hb⟩
    have hSolI : Sol Imax x := fun t ht => (hIderiv t ht).2.hasDerivWithinAt
    have hIci_sub : Ici (0 : ℝ) ⊆ Imax := by
      intro T hT
      by_contra hTnot
      let K : Set (ℝ × (E × E)) := Icc 0 T ×ˢ {z : E × E | V z ≤ V x₀}
      have hKcomp : IsCompact K := isCompact_Icc.prod (hsublevel_compact (V x₀))
      obtain ⟨⟨c, hcI, hcexit⟩, _⟩ := hIexit K hKcomp (Set.subset_univ K)
      have hc_lt : c < T := by
        by_contra hge
        push Not at hge
        exact hTnot (hIord' |>.out h0I hcI ⟨hT, hge⟩)
      let t₀ : ℝ := max 0 c
      have ht₀I : t₀ ∈ Imax := by
        dsimp only [t₀]
        rcases le_total 0 c with h0c | hc0
        · rwa [max_eq_right h0c]
        · rwa [max_eq_left hc0]
      have ht₀_mem : (t₀, x t₀) ∈ K := by
        refine ⟨⟨le_max_left 0 c, max_le hT hc_lt.le⟩, ?_⟩
        have hVle := hSublevel_inv Imax x hIord' h0I hSolI t₀ ⟨ht₀I, le_max_left 0 c⟩
        rwa [hx0] at hVle
      exact hcexit t₀ ht₀I (le_max_right 0 c) ht₀_mem
    have hSolIci : Sol (Ici 0) x := fun t ht => (hIderiv t (hIci_sub ht)).2.hasDerivWithinAt
    refine ⟨x, hx0, hSolIci, fun t ht => ?_⟩
    have hVle := hSublevel_inv (Ici 0) x ordConnected_Ici le_rfl hSolIci t ⟨ht, ht⟩
    rwa [hx0] at hVle
  -- Construct the global forward flow `ϕ : Flow ℝ≥0 (E × E)` for LaSalle's invariance principle.
  choose flowSol hflow0 hflowSol hflowInv using hGlobalExists
  have hflow_add : ∀ (s t : ℝ≥0) (z : E × E),
      flowSol z (s + t : ℝ≥0) = flowSol (flowSol z t) s := by
    intro s t z
    let y : ℝ → E × E := fun r => flowSol z (r + (t : ℝ))
    have hy0 : y 0 = flowSol z t := by simp [y]
    have hySol : Sol (Ici 0) y := by
      intro r hr
      have hrt : 0 ≤ r + (t : ℝ) := add_nonneg hr t.2
      have h1 := hflowSol z (r + (t : ℝ)) hrt
      have h2 : HasDerivWithinAt (fun u : ℝ => u + (t : ℝ)) 1 (Ici 0) r :=
        ((hasDerivAt_id' r).add_const (t : ℝ)).hasDerivWithinAt
      have hcomp := h1.scomp r h2 (fun u hu => Set.mem_Ici.mpr (add_nonneg hu t.2))
      simpa [y, Function.comp_def, one_smul] using hcomp
    have heq_on := hUnique (flowSol z t) (Ici 0) (flowSol (flowSol z t)) y
      ordConnected_Ici le_rfl (hflow0 _) hy0 (hflowSol _) hySol
    have heq := heq_on (⟨s.2, s.2⟩ : (s : ℝ) ∈ Ici 0 ∩ Ici 0)
    simpa [y, NNReal.coe_add] using heq.symm
  have hflow_cont : Continuous (fun p : ℝ≥0 × (E × E) => flowSol p.2 (p.1 : ℝ)) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, z₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    let K₁ : Set (E × E) := {z | V z ≤ V z₀ + 1}
    obtain ⟨L, hLF⟩ := locallyLipschitz_lipschitzOnWith_of_isCompact hLip
      (hsublevel_compact (V z₀ + 1))
    -- Continuity of `V` at `z₀` gives `δ₁ > 0` such that `dist z z₀ < δ₁ → V z ≤ V z₀ + 1`.
    obtain ⟨δ₁, hδ₁pos, hδ₁⟩ := Metric.continuousAt_iff.mp hV_cont.continuousAt 1 zero_lt_one
    -- Continuity of `t ↦ flowSol z₀ t` at `t₀` gives `δ₂ > 0`.
    have hcont_t : ContinuousAt (fun t : ℝ≥0 => flowSol z₀ (t : ℝ)) t₀ := by
      have hct : ContinuousWithinAt (flowSol z₀) (Ici 0) (t₀ : ℝ) :=
        (hflowSol z₀ (t₀ : ℝ) t₀.2).continuousWithinAt
      exact hct.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        NNReal.continuous_coe.continuousAt.tendsto
        (Filter.Eventually.of_forall fun t : ℝ≥0 => Set.mem_Ici.mpr t.2))
    obtain ⟨δ₂, hδ₂pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcont_t (ε / 2) (half_pos hε)
    let Mexp : ℝ := Real.exp (L * ((t₀ : ℝ) + 1))
    have hMexp_pos : 0 < Mexp := Real.exp_pos _
    let δ : ℝ := min (min δ₁ (min δ₂ 1)) (ε / (2 * Mexp))
    have hδpos : 0 < δ := by positivity
    refine ⟨δ, hδpos, fun ⟨t, z⟩ hdist => ?_⟩
    have hdt : dist t t₀ < δ := lt_of_le_of_lt (le_max_left _ _) hdist
    have hdz : dist z z₀ < δ := lt_of_le_of_lt (le_max_right _ _) hdist
    have ht_le : (t : ℝ) ≤ (t₀ : ℝ) + 1 := by
      have h1 : |(t : ℝ) - (t₀ : ℝ)| < 1 := by
        simpa [NNReal.dist_eq, Real.dist_eq] using
          lt_of_lt_of_le hdt
            (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
      linarith [(abs_lt.mp h1).2]
    have hVz : V z ≤ V z₀ + 1 := by
      have h1 := hδ₁ (lt_of_lt_of_le hdz (le_trans (min_le_left _ _) (min_le_left _ _)))
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.mp h1).2]
    have hgron : dist (flowSol z (t : ℝ)) (flowSol z₀ (t : ℝ)) ≤
        dist z z₀ * Real.exp (L * (t : ℝ)) := by
      have h1 := dist_le_of_trajectories_ODE_of_mem (K := L) (v := fun _ => F)
        (s := fun _ => K₁) (δ := dist z z₀) (fun _ _ => hLF)
        (fun u hu => (hflowSol z u hu.1).continuousWithinAt.mono (fun r hr => hr.1))
        (fun u hu => (hflowSol z u hu.1).mono (Ici_subset_Ici.mpr hu.1))
        (fun u hu => show V (flowSol z u) ≤ V z₀ + 1 from le_trans (hflowInv z u hu.1) hVz)
        (fun u hu => (hflowSol z₀ u hu.1).continuousWithinAt.mono (fun r hr => hr.1))
        (fun u hu => (hflowSol z₀ u hu.1).mono (Ici_subset_Ici.mpr hu.1))
        (fun u hu => show V (flowSol z₀ u) ≤ V z₀ + 1 from
          le_trans (hflowInv z₀ u hu.1) (by linarith))
        (by rw [hflow0, hflow0]) (t : ℝ) ⟨t.2, le_rfl⟩
      simpa using h1
    have h1 : dist (flowSol z (t : ℝ)) (flowSol z₀ (t : ℝ)) < ε / 2 := by
      have hexp_le : Real.exp (L * (t : ℝ)) ≤ Mexp :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le L.2)
      have hdz_lt : dist z z₀ < ε / (2 * Mexp) := lt_of_lt_of_le hdz (min_le_right _ _)
      calc
        dist (flowSol z (t : ℝ)) (flowSol z₀ (t : ℝ)) ≤ dist z z₀ * Real.exp (L * (t : ℝ)) := hgron
        _ ≤ dist z z₀ * Mexp := mul_le_mul_of_nonneg_left hexp_le dist_nonneg
        _ < (ε / (2 * Mexp)) * Mexp := mul_lt_mul_of_pos_right hdz_lt hMexp_pos
        _ = ε / 2 := by field_simp [hMexp_pos.ne']
    have h2 : dist (flowSol z₀ (t : ℝ)) (flowSol z₀ (t₀ : ℝ)) < ε / 2 :=
      hδ₂ (lt_of_lt_of_le hdt
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
    exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
  let ϕ : Flow ℝ≥0 (E × E) :=
    { toFun := fun t z => flowSol z (t : ℝ)
      cont' := hflow_cont
      map_add' := fun s t z => hflow_add s t z
      map_zero' := fun z => hflow0 z }
  -- Part 3: Convergence via LaSalle's invariance principle.
  have hconv_pair : ∀ x₀ : E × E,
      Tendsto (fun t : ℝ => flowSol x₀ t) atTop (𝓝 (θd, (0 : E))) := by
    intro x₀
    let K₀ : Set (E × E) := {z | V z ≤ V x₀}
    let Eset : Set (E × E) := {z | z.2 = 0}
    have hanti : Antitone fun t : ℝ≥0 => V (ϕ t x₀) := by
      intro s t hst
      have hantiR := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
        (fun u hu => (hEnergyDeriv (Ici 0) (flowSol x₀) (hflowSol x₀) u hu).1)
        (fun u hu => (hEnergyDeriv (Ici 0) (flowSol x₀) (hflowSol x₀) u hu).2)
      exact hantiR s.2 t.2 hst
    have hEcond : ∀ y ∈ K₀, (∀ t : ℝ≥0, V (ϕ t y) = V y) → y ∈ Eset := by
      intro y _ hconst
      have hd0 : HasDerivWithinAt (fun s : ℝ => V (flowSol y s)) 0 (Ici 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (V y)).congr
          (fun s hs => hconst ⟨s, hs⟩) (by rw [hflow0])
      have hd1 := (hEnergyDeriv (Ici 0) (flowSol y) (hflowSol y) 0 le_rfl).1
      have heq : -inner ℝ (flowSol y 0).2 (toEuclideanLin Kd (flowSol y 0).2) = 0 :=
        (hd1.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
          (hd0.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))
      rw [hflow0] at heq
      by_contra hy2
      have hpos := posDef_inner_pos hKd hy2
      linarith
    have hinv_sub : {y : E × E | ∀ t : ℝ≥0, ϕ t y ∈ Eset} ⊆ {(θd, (0 : E))} := by
      intro y hy
      have hy2 : y.2 = 0 := by simpa [ϕ, Eset, hflow0] using hy 0
      have hv0 : HasDerivWithinAt (fun s : ℝ => (flowSol y s).2) (0 : E) (Ici 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (0 : E)).congr
          (fun s hs => hy ⟨s, hs⟩) (by rw [hflow0, hy2])
      have hv1 : HasDerivWithinAt (fun s : ℝ => (flowSol y s).2) (F (flowSol y 0)).2 (Ici 0) 0 :=
        (hflowSol y 0 le_rfl).snd
      have hF2 : (F y).2 = 0 := by
        have h := (hv1.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
          (hv0.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))
        rwa [hflow0] at h
      have hMapply : toEuclideanLin (M y.1) (F y).2 = toEuclideanLin Kp (θd - y.1) := by
        dsimp only [F, τ]
        rw [toEuclideanLin_mul_inv_self (hMunit y.1), hy2]
        obtain ⟨L, hL⟩ := hClinear y.1
        rw [hL 0, map_zero, map_zero]
        abel
      rw [hF2, map_zero] at hMapply
      have hθeq : y.1 = θd := by
        by_contra hne
        have hsub : θd - y.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
        have hpos := posDef_inner_pos hKp hsub
        rw [← hMapply, inner_zero_right] at hpos
        linarith
      exact Set.mem_singleton_iff.mpr (Prod.ext hθeq hy2)
    have hLaSalle := (Flow.lasalle ϕ hV_cont (hsublevel_compact (V x₀))
      (fun t => hflowInv x₀ t t.2) hanti hEcond).2.2
    rw [tendsto_nhds]
    intro U hU hmemU
    have hev : ∀ᶠ t : ℝ≥0 in atTop, ϕ t x₀ ∈ U :=
      hLaSalle U hU (hinv_sub.trans (Set.singleton_subset_iff.mpr hmemU))
    rw [Filter.eventually_atTop] at hev
    rw [Filter.mem_atTop_sets]
    obtain ⟨T, hT⟩ := hev
    refine ⟨(T : ℝ), fun t ht => ?_⟩
    exact hT ⟨t, le_trans T.2 ht⟩ ht
  -- Assemble Part 1, Part 2, and Part 3 for every `x₀`.
  refine ⟨hEnergyDeriv, fun x₀ => ⟨hsublevel_compact (V x₀), flowSol x₀, hflow0 x₀,
    hflowSol x₀, hflowInv x₀,
    (continuous_fst.tendsto _).comp (hconv_pair x₀),
    (continuous_snd.tendsto _).comp (hconv_pair x₀),
    fun I y hI h0I hy0 hy =>
      hUnique x₀ I (flowSol x₀) y hI h0I (hflow0 x₀) hy0 (hflowSol x₀) hy⟩⟩

end WantedExt.Physics
