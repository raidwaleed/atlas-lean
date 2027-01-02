/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.UniformInwardStep
import MathlibExt.Analysis.ODE.BoundedFlow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Equivariant deformations

Short Euler steps transport a bounded family across varying sublevels. For deformation at a
Cerami level we use a bounded flow for a time that grows linearly with the initial norm.
-/

open Metric Set

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

/- Multiplication of the second component by a complex scalar. -/
@[expose] public def phaseMul (z : ℂ) (x : U × W) : U × W := (x.1, z • x.2)

/- Transport a bounded set in a sublevel of a continuously differentiable function by a
continuous equivariant field vanishing on the real axis. Assume linear growth in the sublevel,
a closed region invariant under backward Euler steps and strict inward velocity on its level
boundary. Points ending in the region stay in the sublevel; a uniform bound on the first
velocity component bounds its displacement. The transport is continuous and fixes the axis. -/
public theorem transport {G : ℝ × (U × W) → ℝ} (hG : Differentiable ℝ G)
    (hD : Continuous (fderiv ℝ G)) {V : ℝ × (U × W) → U × W} (hV : Continuous V)
    (he : ∀ t x z, ‖z‖ = 1 → V (t, phaseMul z x) = phaseMul z (V (t, x)))
    (hb : ∀ t (x : U × W), x.2 = 0 → V (t, x) = 0)
    {a C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, G (t, x) ≤ a → ‖V (t, x)‖ ≤ C * (1 + ‖x‖))
    {P : Set (ℝ × (U × W))} (hP : IsClosed P)
    (hback : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x h, 0 ≤ h →
      (t + h, x + h • V (t, x)) ∈ P → (t, x) ∈ P)
    (hdrop : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (t, x) ∈ P → G (t, x) = a →
      fderiv ℝ G (t, x) (1, V (t, x)) < 0)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ Φ : U × W → U × W, Continuous Φ ∧
      (∀ x z, ‖z‖ = 1 → Φ (phaseMul z x) = phaseMul z (Φ x)) ∧
      (∀ x, x.2 = 0 → Φ x = x) ∧
      (∀ D : ℝ, (∀ y, ‖(V y).1‖ ≤ D) → ∀ x, ‖(Φ x).1‖ ≤ ‖x.1‖ + D) ∧
      ∀ x, ‖x‖ ≤ R → G (0, x) ≤ a → (1, Φ x) ∈ P → G (1, Φ x) ≤ a := by
  let B := fun t => (1 + R) * Real.exp (C * t)
  let K := (Icc (0 : ℝ) 1 ×ˢ closedBall (0 : U × W) (B 1)) ∩ (P ∩ {y | G y ≤ a})
  have hK : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
    (hP.inter (isClosed_le hG.continuous continuous_const))
  obtain ⟨δ, hδ, hstep⟩ := exists_uniform_inward_step hG hD
    (show Continuous fun y => ((1 : ℝ), V y) from continuous_const.prodMk hV) hK
    (fun _ hy => hy.2.2) (fun y hy => hdrop y.1 hy.1.1 y.2 hy.2.1)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let h := 1 / ((n : ℝ) + 1)
  have hh : 0 < h := by unfold h; positivity
  let T (j : ℕ) := (j : ℝ) * h
  have hs (j) : T (j + 1) = T j + h := by simp [T, add_mul]
  have hf : T (n + 1) = 1 := by
    simp [T, h, mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)]
  have aux (j : ℕ) (hj : j ≤ n + 1) : ∃ Φ : U × W → U × W, Continuous Φ ∧
      (∀ x z, ‖z‖ = 1 → Φ (phaseMul z x) = phaseMul z (Φ x)) ∧
      (∀ x, x.2 = 0 → Φ x = x) ∧
      (∀ D : ℝ, (∀ y, ‖(V y).1‖ ≤ D) → ∀ x, ‖(Φ x).1‖ ≤ ‖x.1‖ + T j * D) ∧
      ∀ x, ‖x‖ ≤ R → G (0, x) ≤ a → (T j, Φ x) ∈ P →
        G (T j, Φ x) ≤ a ∧ 1 + ‖Φ x‖ ≤ B (T j) := by
    induction j with
    | zero =>
      refine ⟨id, continuous_id, fun _ _ _ => rfl, fun _ _ => rfl, by simp [T], ?_⟩
      intro x hx hg _
      simp [T, B, hg, hx]
    | succ j ih =>
      obtain ⟨Φ, hc, heq, hfix, hu, hfam⟩ := ih (by omega)
      have ht : T j ∈ Icc (0 : ℝ) 1 := by
        refine ⟨by unfold T; positivity, ?_⟩
        calc T j ≤ T (n + 1) := mul_le_mul_of_nonneg_right
                (by exact_mod_cast (show j ≤ n + 1 by omega)) hh.le
          _ = 1 := hf
      refine ⟨fun x => Φ x + h • V (T j, Φ x), by fun_prop, ?_, ?_, ?_, ?_⟩
      · intro x z hz
        dsimp only
        rw [heq x z hz, he _ _ z hz]
        exact Prod.ext rfl (by simp [phaseMul, smul_add, smul_comm z h])
      · intro u hv
        dsimp only
        rw [hfix u hv, hb _ u hv, smul_zero, add_zero]
      · intro D hD' x
        change ‖(Φ x).1 + h • (V (T j, Φ x)).1‖ ≤ _
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, hs, add_mul, ← add_assoc]
        exact add_le_add (hu D hD' x) (mul_le_mul_of_nonneg_left (hD' _) hh.le)
      · intro x hx hg hnext
        rw [hs] at hnext ⊢
        have hprev := hback _ ht (Φ x) h hh.le hnext
        obtain ⟨ha, hnorm⟩ := hfam x hx hg hprev
        have hB : B (T j) ≤ B 1 := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC)) (by positivity)
        have hk : (T j, Φ x) ∈ K :=
          ⟨⟨ht, mem_closedBall_zero_iff.mpr (by linarith)⟩, hprev, ha⟩
        constructor
        · have h' := hstep _ hk h hh.le hn
          simpa [Prod.mk_add_mk] using h'
        · have h1 := mul_le_mul_of_nonneg_left (hbound _ ht _ ha) hh.le
          have h2 := norm_add_le (Φ x) (h • V (T j, Φ x))
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh] at h2
          calc
            _ ≤ (1 + ‖Φ x‖) * (C * h + 1) := by linarith
            _ ≤ B (T j) * Real.exp (C * h) := mul_le_mul hnorm (Real.add_one_le_exp _)
              (by positivity) (by unfold B; positivity)
            _ = B (T j + h) := by simp [B, mul_add, Real.exp_add, mul_assoc]
  obtain ⟨Φ, hc, heq, hfix, hu, hfin⟩ := aux (n + 1) le_rfl
  rw [hf] at hfin hu
  simp only [one_mul] at hu
  exact ⟨Φ, hc, heq, hfix, hu, fun x hx hg hp => (hfin x hx hg hp).1⟩

open InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

/- The real Riesz representatives of the restrictions of a functional to the two factors. -/
@[expose] public noncomputable def rieszPair (L : U × W →L[ℝ] ℝ) : U × W :=
  ((toDual ℝ U).symm (L.comp (ContinuousLinearMap.inl ℝ U W)),
    (toDual ℝ W).symm (L.comp (ContinuousLinearMap.inr ℝ U W)))

/- Evaluate a real functional by pairing each coordinate with its Riesz representative. -/
public lemma apply_pair (L : U × W →L[ℝ] ℝ) (x : U × W) :
    L x = inner ℝ (rieszPair L).1 x.1 + inner ℝ (rieszPair L).2 x.2 := by
  simp only [rieszPair, toDual_symm_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← map_add]
  simp

private lemma rieszPair_bounds (L : U × W →L[ℝ] ℝ) :
    ‖L‖ ≤ 2 * ‖rieszPair L‖ ∧ ‖rieszPair L‖ ^ 2 ≤ L (rieszPair L) := by
  constructor
  · apply L.opNorm_le_bound (by positivity)
    intro x
    rw [apply_pair L x, two_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul (norm_fst_le _) (norm_fst_le _)
        (norm_nonneg _) (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le _) (norm_snd_le _)
        (norm_nonneg _) (norm_nonneg _))
  · rw [apply_pair, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Prod.norm_def]
    cases max_choice ‖(rieszPair L).1‖ ‖(rieszPair L).2‖ with
    | inl h => rw [h]; exact le_add_of_nonneg_right (sq_nonneg _)
    | inr h => rw [h]; exact le_add_of_nonneg_left (sq_nonneg _)

private def rotL (z : ℂ) : U × W →L[ℝ] U × W where
  toFun := phaseMul z
  map_add' _ _ := by simp [phaseMul, smul_add]
  map_smul' r x := by simp [phaseMul, smul_comm z r]
  cont := by unfold phaseMul; fun_prop

/- For a differentiable function invariant under unit complex scalars on the second factor,
the pair of real Riesz representatives of its derivative transforms by the same action. -/
public theorem rieszPair_rotate {f : U × W → ℝ} (hf : Differentiable ℝ f)
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    (x : U × W) {z : ℂ} (hz : ‖z‖ = 1) :
    rieszPair (fderiv ℝ f (phaseMul z x)) = phaseMul z (rieszPair (fderiv ℝ f x)) := by
  let A : U × W →L[ℝ] U × W := rotL z
  have hh : f ∘ A = f := funext fun y => hinv _ _ _ hz
  have h := (hf (A x)).hasFDerivAt.comp x A.hasFDerivAt
  rw [hh] at h
  have he (y) : fderiv ℝ f (phaseMul z x) (phaseMul z y) = fderiv ℝ f x y :=
    DFunLike.congr_fun (h.unique (hf x).hasFDerivAt) y
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro u
    simpa [phaseMul, rieszPair, toDual_symm_apply] using he (u, 0)
  · apply ext_inner_right ℝ
    intro w
    have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
    obtain ⟨v, rfl⟩ : ∃ v : W, z • v = w := ⟨z⁻¹ • w, smul_inv_smul₀ hn w⟩
    have hi (u : W) : inner ℝ (z • u) (z • v) = inner ℝ u v := by
      simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
        ← smul_add, norm_smul, hz, one_mul]
    change _ = inner ℝ (z • _) (z • v)
    rw [hi]
    simpa [phaseMul, rieszPair, toDual_symm_apply] using he (0, v)

/- Taking the pair of Riesz representatives is locally Lipschitz in the functional. -/
public lemma rieszPair_lipschitz : LocallyLipschitz (rieszPair (U := U) (W := W)) := by
  let A := ContinuousLinearMap.inl ℝ U W
  let B := ContinuousLinearMap.inr ℝ U W
  have hA : ContDiff ℝ 1 (fun L : U × W →L[ℝ] ℝ => L.comp A) := by fun_prop
  have hB : ContDiff ℝ 1 (fun L : U × W →L[ℝ] ℝ => L.comp B) := by fun_prop
  exact ((toDual ℝ U).symm.lipschitzWith.locallyLipschitz.comp hA.locallyLipschitz).prodMk
    ((toDual ℝ W).symm.lipschitzWith.locallyLipschitz.comp hB.locallyLipschitz)

private lemma trajectory_unique {V : E → E} (hV : LocallyLipschitz V) {f g : ℝ → E}
    (hf : ∀ t, HasDerivAt f (V (f t)) t) (hg : ∀ t, HasDerivAt g (V (g t)) t)
    (h0 : f 0 = g 0) (t : ℝ) : f t = g t := by
  let r := |t| + 1
  have hr : 0 < r := by unfold r; positivity
  have ht : t ∈ Ioo (-r) r := abs_lt.mp (lt_add_of_pos_right _ one_pos)
  let K := Icc (-r) r
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hgc : Continuous g := continuous_iff_continuousAt.mpr fun s => (hg s).continuousAt
  have hc : IsCompact (f '' K ∪ g '' K) :=
    (isCompact_Icc.image hfc).union (isCompact_Icc.image hgc)
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc hV.locallyLipschitzOn
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (s := fun _ => f '' K ∪ g '' K)
    (K := L) (fun _ _ => hL) (show (0 : ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr hr, hr⟩)
    (fun s hs => ⟨hf s, Or.inl (mem_image_of_mem f (Ioo_subset_Icc_self hs))⟩)
    (fun s hs => ⟨hg s, Or.inr (mem_image_of_mem g (Ioo_subset_Icc_self hs))⟩) h0 ht

private lemma flow_map {V : E → E} (hV : LocallyLipschitz V) {B : ℝ} (hb : ∀ x, ‖V x‖ ≤ B)
    [FiniteDimensional ℝ E] {φ : ℝ → E → E} (h0 : ∀ x, φ 0 x = x)
    (hd : ∀ x t, HasDerivAt (fun s => φ s x) (V (φ t x)) t) {T : ℝ} (hT : 0 ≤ T) :
    Continuous (φ T) ∧ ∀ x t, 0 ≤ t → dist (φ t x) x ≤ B * t := by
  have hdist (x t) (ht : 0 ≤ t) : dist (φ t x) x ≤ B * t := by
    simpa only [h0, ← dist_eq_norm, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht] using
      (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ => (hd x r).hasDerivWithinAt) (fun r _ => hb _) (mem_univ 0) (mem_univ t)
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_, hdist⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb x)
  let S := closedBall x (B * T + 1)
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (show IsCompact S from isCompact_closedBall _ _) hV.locallyLipschitzOn
  have hmem (y) (hy : dist y x < 1) (t) (ht : t ∈ Ico (0 : ℝ) T) : φ t y ∈ S := by
    apply mem_closedBall.mpr
    exact (dist_triangle _ y _).trans (add_le_add
      ((hdist y t ht.1).trans (mul_le_mul_of_nonneg_left ht.2.le hB)) hy.le)
  have hc (y) : Continuous fun s => φ s y := continuous_iff_continuousAt.mpr fun t =>
    (hd y t).continuousAt
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  refine ⟨min 1 (ε / Real.exp (K * (T - 0))), by positivity, ?_⟩
  intro y hy
  obtain ⟨hy1, hy2⟩ := lt_min_iff.mp hy
  have hinit : dist (φ 0 y) (φ 0 x) ≤ dist y x := by simp [h0]
  have hh := dist_le_of_trajectories_ODE_of_mem (v := fun _ => V) (s := fun _ => S)
    (fun _ _ => hK) (hc y).continuousOn (fun t _ => (hd y t).hasDerivWithinAt)
    (hmem y hy1) (hc x).continuousOn (fun t _ => (hd x t).hasDerivWithinAt)
    (hmem x (by simp)) hinit T (right_mem_Icc.mpr hT)
  exact hh.trans_lt ((lt_div_iff₀ (by positivity)).mp hy2)

open Filter
open scoped Topology

private lemma flow_variable_time {V : E → E} (hV : LocallyLipschitz V)
    {B : ℝ} (hb : ∀ x, ‖V x‖ ≤ B) [FiniteDimensional ℝ E]
    {φ : ℝ → E → E} (h0 : ∀ x, φ 0 x = x)
    (hd : ∀ x t, HasDerivAt (fun s => φ s x) (V (φ t x)) t)
    {T : E → ℝ} (hc : Continuous T) (hT : ∀ x, 0 ≤ T x) :
    Continuous (fun x => φ (T x) x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply ((flow_map hV hb h0 hd (hT x)).1.tendsto x).congr_dist
  apply squeeze_zero (fun _ => dist_nonneg) (fun y => show dist (φ (T x) y) (φ (T y) y) ≤
      B * ‖T x - T y‖ from ?_) (by
    simpa using (tendsto_const_nhds (x := B)).mul
      ((tendsto_const_nhds (x := T x)).sub (hc.tendsto x)).norm)
  rw [dist_eq_norm]
  exact (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (hd y r).hasDerivWithinAt) (fun r _ => hb _) (mem_univ (T y)) (mem_univ (T x))

/- Cerami's compactness condition at the level `c`. -/
@[expose] public def IsCeramiAt (f : U × W → ℝ) (c : ℝ) : Prop :=
  ∀ x : ℕ → U × W, Tendsto (fun n ↦ f (x n)) atTop (𝓝 c) →
    Tendsto (fun n ↦ (1 + ‖x n‖) * ‖fderiv ℝ f (x n)‖) atTop (𝓝 0) →
    ∃ (y : U × W) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y)

private lemma unweight_derivative {f : E → ℝ} {x : ℕ → E}
    (h : Tendsto (fun n => (1 + ‖x n‖) * ‖fderiv ℝ f (x n)‖) atTop (𝓝 0)) :
    Tendsto (fun n => fderiv ℝ f (x n)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg (x n)))) h

-- The distance bound is relative to the size of the point where we test the gradient.
private theorem cerami_gap {f : E → ℝ} (hf : Continuous f) (hD : Continuous (fderiv ℝ f))
    {c : ℝ} (hC : ∀ x : ℕ → E, Tendsto (fun n ↦ f (x n)) atTop (𝓝 c) →
      Tendsto (fun n ↦ (1 + ‖x n‖) * ‖fderiv ℝ f (x n)‖) atTop (𝓝 0) →
      ∃ (y : E) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 y))
    {O : Set E} (ho : IsOpen O) (hk : ∀ x, fderiv ℝ f x = 0 → f x = c → x ∈ O) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∉ O, ∀ y, dist y x ≤ ε * (1 + ‖y‖) → |f y - c| ≤ ε →
      ε ≤ (1 + ‖y‖) * ‖fderiv ℝ f y‖ := by
  by_contra! hn
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  choose x hx y hxy hfy hdy using fun n => hn (r n) (by unfold r; positivity)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto (fun n => f (y n)) atTop (𝓝 c) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa using hfy n) hr
  have hd : Tendsto (fun n => (1 + ‖y n‖) * ‖fderiv ℝ f (y n)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => by positivity) (fun n => (hdy n).le) hr
  obtain ⟨u, φ, hφ, hu⟩ := hC y hv hd
  have huO := hk u (tendsto_nhds_unique ((hD.tendsto u).comp hu)
      ((unweight_derivative hd).comp hφ.tendsto_atTop))
    (tendsto_nhds_unique ((hf.tendsto u).comp hu) (hv.comp hφ.tendsto_atTop))
  have hxt : Tendsto (x ∘ φ) atTop (𝓝 u) := by
    apply hu.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => hxy (φ n))
    simpa [Function.comp_def] using (hr.comp hφ.tendsto_atTop).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add hu.norm)
  obtain ⟨i, hi⟩ := (hxt.eventually (ho.mem_nhds huO)).exists
  exact hx _ hi

/- For a circle-invariant function with locally Lipschitz derivative, a weighted gradient gap
on the band `|f - c| ≤ ε` within distance `min m 1 * (1 + ‖x‖) / 2` of each point `x` outside
`O` gives an equivariant lowering by a definite amount. The function never increases along the
map, and points outside the band are fixed. -/
private theorem exists_deformation_of_gap {f : U × W → ℝ} (hf : Differentiable ℝ f)
    (hf' : LocallyLipschitz (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    {c ε m : ℝ} (hε : 0 < ε) (hm : 0 < m) {O : Set (U × W)}
    (hgap : ∀ x ∉ O, ∀ y, dist y x ≤ min m 1 / 2 * (1 + ‖x‖) → |f y - c| ≤ ε →
      ε ≤ (1 + ‖y‖) * ‖fderiv ℝ f y‖) :
    ∃ h : U × W → U × W, Continuous h ∧
      (∀ (x : U × W) (z : ℂ), ‖z‖ = 1 → h (x.1, z • x.2) = ((h x).1, z • (h x).2)) ∧
      (∀ x, f (h x) ≤ f x) ∧ (∀ x, ε ≤ |f x - c| → h x = x) ∧
      ∀ x, f x ≤ c + ε * min m 1 / 24 → x ∉ O → f (h x) ≤ c - ε * min m 1 / 8 := by
  let w := fun x : U × W => 1 + ‖x‖
  have hw (x) : 0 < w x := by unfold w; positivity
  let g := fun x => w x • rieszPair (fderiv ℝ f x)
  let χ := fun x => max 0 (min ε (2 * (ε - |f x - c|)))
  let V := fun x => (-(χ x) / ((ε / 2) ^ 2 + ‖g x‖ ^ 2)) • g x
  have hg : LocallyLipschitz g := by
    have hsm : ContDiff ℝ 1 (fun p : ℝ × (U × W) => p.1 • p.2) := by fun_prop
    have hw' : LocallyLipschitz w := (LipschitzWith.const (1 : ℝ)).locallyLipschitz.add
      lipschitzWith_one_norm.locallyLipschitz
    exact hsm.locallyLipschitz.comp (hw'.prodMk (rieszPair_lipschitz.comp hf'))
  have hpower (x) : ‖g x‖ ^ 2 ≤ w x * fderiv ℝ f x (g x) := by
    unfold g
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw x), mul_pow, map_smul, smul_eq_mul,
      ← mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (rieszPair_bounds _).2 (sq_nonneg _)
  have hχ : LocallyLipschitz χ := by
    have hlf := (contDiff_one_iff_fderiv.mpr ⟨hf, hf'.continuous⟩).locallyLipschitz
    have hn : LocallyLipschitz fun x => |f x - c| := by
      simp only [← Real.norm_eq_abs]
      exact lipschitzWith_one_norm.locallyLipschitz.comp
        (hlf.sub (LipschitzWith.const c).locallyLipschitz)
    have hl := (LipschitzWith.const ε).locallyLipschitz.sub hn
    unfold χ
    simp only [two_mul]
    exact (LipschitzWith.const 0).locallyLipschitz.max
      ((LipschitzWith.const ε).locallyLipschitz.min (hl.add hl))
  have hV : LocallyLipschitz V := by
    have h : ContDiff ℝ 1 (fun p : ℝ × ℝ × (U × W) =>
        (-p.1 / ((ε / 2) ^ 2 + p.2.1 ^ 2)) • p.2.2) := by
      fun_prop (disch := intro x; positivity)
    exact h.locallyLipschitz.comp (hχ.prodMk
      ((lipschitzWith_one_norm.locallyLipschitz.comp hg).prodMk hg))
  have hb (x) : ‖V x‖ ≤ 1 := by
    have hc : 0 ≤ χ x := le_max_left _ _
    have hle : χ x ≤ ε := max_le hε.le (min_le_left _ _)
    unfold V
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg hc,
      abs_of_pos (by positivity : 0 < (ε / 2) ^ 2 + ‖g x‖ ^ 2), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖g x‖ - ε / 2), mul_le_mul_of_nonneg_right hle (norm_nonneg (g x))]
  have hwrot (x : U × W) (z : ℂ) (hz : ‖z‖ = 1) : w (phaseMul z x) = w x := by
    simp [w, Prod.norm_def, phaseMul, norm_smul, hz]
  have he (x : U × W) (z : ℂ) (hz : ‖z‖ = 1) : V (phaseMul z x) = phaseMul z (V x) := by
    have hge : g (phaseMul z x) = phaseMul z (g x) := by
      simp only [g, hwrot x z hz, rieszPair_rotate hf hinv x hz]
      exact Prod.ext rfl (smul_comm _ z _)
    have hχe : χ (phaseMul z x) = χ x := by simp [χ, phaseMul, hinv _ _ z hz]
    have hnorm : ‖phaseMul z (g x)‖ = ‖g x‖ := by simp [Prod.norm_def, phaseMul, norm_smul, hz]
    simp only [V, hge, hχe, hnorm]
    exact Prod.ext rfl (smul_comm _ z _)
  obtain ⟨φ, h0, hd, _⟩ := ODE.exists_global_flow_of_bounded hV hb
  -- Keep the field bounded and let the time depend on the size of the initial point.
  let τ := min m 1 / 2
  have hτ : 0 < τ := by unfold τ; positivity
  let T x := τ * w x
  have hT (x) : 0 < T x := mul_pos hτ (hw x)
  have hc := flow_variable_time hV hb h0 hd (T := T) (by unfold T w; fun_prop)
    (fun x => (hT x).le)
  have hdist := (flow_map hV hb h0 hd (T := 0) le_rfl).2
  have hder (x : U × W) (t : ℝ) : HasDerivAt (fun s => f (φ s x))
      (fderiv ℝ f (φ t x) (V (φ t x))) t :=
    (hf _).hasFDerivAt.comp_hasDerivAt t (hd x t)
  have hdec (x : U × W) : Antitone fun t => f (φ t x) := by
    apply antitone_of_deriv_nonpos (fun t => (hder x t).differentiableAt)
    intro t
    rw [(hder x t).deriv]
    generalize φ t x = y
    have hχ0 : 0 ≤ χ y := le_max_left _ _
    unfold V
    rw [map_smul, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hχ0) (by positivity))
      (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hpower y)) (hw y))
  refine ⟨fun x => φ (T x) x, hc, ?_, ?_, ?_, ?_⟩
  · intro x z hz
    have ht : T (phaseMul z x) = T x := by simp only [T, hwrot x z hz]
    change φ (T (phaseMul z x)) (phaseMul z x) = phaseMul z (φ (T x) x)
    rw [ht]
    apply trajectory_unique hV (f := fun t => φ t (phaseMul z x))
      (g := fun t => phaseMul z (φ t x)) (hd _) _ (by simp [h0]) (T x)
    intro t
    rw [he _ _ hz]
    exact (rotL z).hasFDerivAt.comp_hasDerivAt t (hd x t)
  · intro x
    simpa [h0] using hdec x (hT x).le
  · intro x hx
    have hχx : χ x = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    have hv : V x = 0 := by simp [V, hχx]
    exact trajectory_unique hV (f := fun t => φ t x) (g := fun _ => x) (hd x)
      (fun t => by rw [hv]; exact hasDerivAt_const t x) (h0 x) (T x)
  · intro x hx hxO
    by_contra! hbad
    have hle (t) (ht : t ∈ interior (Icc 0 (T x))) :
        deriv (fun s => f (φ s x)) t ≤ -(ε / (3 * w x)) := by
      obtain ⟨ht0, htT⟩ := interior_subset ht
      have hd0 : dist (φ t x) x ≤ min m 1 / 2 * w x := by
        have h := hdist x t ht0
        rw [one_mul] at h
        exact h.trans htT
      have hab : |w (φ t x) - w x| ≤ dist (φ t x) x := by
        simpa [w, dist_eq_norm] using abs_norm_sub_norm_le (φ t x) x
      have hsmall : w (φ t x) ≤ 3 / 2 * w x := by
        linarith [(abs_le.mp hab).2, mul_le_mul_of_nonneg_right (min_le_right m 1) (hw x).le]
      have hband : |f (φ t x) - c| ≤ ε / 2 := by
        have htop : f (φ t x) ≤ f x := by simpa [h0] using hdec x ht0
        have hbot : f (φ (T x) x) ≤ f (φ t x) := hdec x htT
        have hm1 := mul_le_mul_of_nonneg_left (min_le_right m 1) hε.le
        rw [abs_le]; constructor <;> linarith
      have hl := hgap x hxO _ hd0 (hband.trans (by linarith))
      rw [(hder x t).deriv]
      generalize φ t x = y at hl hband hsmall ⊢
      have hgc : (ε / 2) ^ 2 ≤ ‖g y‖ ^ 2 := by
        have ht' : ε ≤ w y * (2 * ‖rieszPair (fderiv ℝ f y)‖) :=
          hl.trans (mul_le_mul_of_nonneg_left (rieszPair_bounds _).1 (hw y).le)
        unfold g
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hw y)]
        exact pow_le_pow_left₀ (by positivity) (by linarith) 2
      have hχy : χ y = ε := by
        unfold χ
        rw [min_eq_left (by linarith : ε ≤ 2 * (ε - |f y - c|)), max_eq_right hε.le]
      have hv : ε / 2 ≤ w y * (-(fderiv ℝ f y (V y))) := by
        unfold V
        rw [map_smul, smul_eq_mul, neg_div, neg_mul, neg_neg, mul_left_comm,
          div_mul_eq_mul_div, hχy, le_div_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left hgc hε.le,
          mul_le_mul_of_nonneg_left (hpower y) hε.le]
      have hv' := nonneg_of_mul_nonneg_right ((half_pos hε).le.trans hv) (hw y)
      rw [le_neg, div_le_iff₀ (mul_pos (by norm_num) (hw x)), mul_comm]
      linarith [mul_le_mul_of_nonneg_right hsmall hv']
    have diff : Differentiable ℝ (fun s => f (φ s x)) := fun t => (hder x t).differentiableAt
    have hh := (convex_Icc (0 : ℝ) (T x)).image_sub_le_mul_sub_of_deriv_le
      diff.continuous.continuousOn diff.differentiableOn hle 0 (left_mem_Icc.mpr (hT x).le)
      (T x) (right_mem_Icc.mpr (hT x).le) (hT x).le
    have heq : -(ε / (3 * w x)) * T x = -(ε * min m 1 / 6) := by
      unfold T τ
      have h := hw x
      field_simp
      ring
    rw [h0, sub_zero, heq] at hh
    linarith

/- Under Cerami compactness at `c`, a differentiable circle-invariant function with locally
Lipschitz derivative admits an equivariant deformation lowering a sublevel above `c`, outside
any open neighbourhood of the critical points at `c`, below `c`. It does not increase the
function and fixes every point outside the specified band. -/
public theorem exists_deformation_of_cerami {f : U × W → ℝ} (hf : Differentiable ℝ f)
    (hf' : LocallyLipschitz (fderiv ℝ f))
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w)) {c : ℝ}
    (hC : IsCeramiAt f c)
    {O : Set (U × W)} (ho : IsOpen O) (hk : ∀ x, fderiv ℝ f x = 0 → f x = c → x ∈ O)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ ∈ Ioo 0 η, ∃ h : U × W → U × W, Continuous h ∧
      (∀ (x : U × W) (z : ℂ), ‖z‖ = 1 → h (x.1, z • x.2) = ((h x).1, z • (h x).2)) ∧
      (∀ x, f (h x) ≤ f x) ∧ (∀ x, η ≤ |f x - c| → h x = x) ∧
      ∀ x, f x ≤ c + δ → x ∉ O → f (h x) ≤ c - δ := by
  obtain ⟨m, hm, hgap⟩ := cerami_gap hf.continuous hf'.continuous hC ho hk
  let ε := min m η
  have hε : 0 < ε := lt_min hm hη
  have hg (x) (hx : x ∉ O) (y) (hd : dist y x ≤ min m 1 / 2 * (1 + ‖x‖))
      (hy : |f y - c| ≤ ε) : ε ≤ (1 + ‖y‖) * ‖fderiv ℝ f y‖ := by
    refine (min_le_left _ _).trans (hgap x hx y ?_ (hy.trans (min_le_left _ _)))
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right m 1) (by positivity : 0 ≤ 1 + ‖x‖)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_left m 1) (by positivity : 0 ≤ 1 + ‖x‖)
    have h₃ : ‖x‖ - ‖y‖ ≤ dist y x := by
      rw [dist_comm, dist_eq_norm]
      exact (le_abs_self _).trans (abs_norm_sub_norm_le _ _)
    have h₄ : 1 + ‖x‖ ≤ 2 * (1 + ‖y‖) := by linarith
    linarith [mul_le_mul_of_nonneg_left h₄ hm.le]
  obtain ⟨h, hc, he, hl, hfix, hdrop⟩ := exists_deformation_of_gap hf hf' hinv hε hm hg
  have hpos : 0 < ε * min m 1 := by positivity
  have heη : ε ≤ η := min_le_right _ _
  refine ⟨ε * min m 1 / 24, ⟨by positivity, ?_⟩, h, hc, he, hl,
    fun x hx => hfix x (heη.trans hx), ?_⟩
  · linarith [mul_le_mul_of_nonneg_left (min_le_right m 1) hε.le]
  · intro x hx hO
    exact (hdrop x hx hO).trans (by linarith)

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
