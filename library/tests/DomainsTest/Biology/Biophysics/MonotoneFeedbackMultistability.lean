/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.MonotoneFeedbackMultistability
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# A bistable positive feedback loop

The system `ẋ = -2 x + u`, `y = 3 x - x³` on `X = [-1, 1]` with inputs in `U = [-2, 2]` satisfies
every hypothesis of `ae_tendsto_stableEquilibrium`. Its input-to-state characteristic is
`kX u = u / 2`, and `kY u = 3 u / 2 - u³ / 8` has the fixed points `0`, with slope `3 / 2`, and
`2` and `-2`, with slope `0`. The closed loop is `ẋ = x - x³`, so the theorem gives convergence to
`1` or to `-1` from almost every initial point, which excludes the unstable equilibrium `0`.
-/

open MeasureTheory Filter Topology Set
open MathlibExt.Dynamics.MonotoneFeedbackEquilibria
open WantedExt.Biology.Biophysics.MonotoneFeedbackMultistabilityWanted

/-! ### The scalar open loop `ẋ = -2 x + v` for a measurable input -/

private noncomputable def sol (c : ℝ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(2 * t)) * (c + ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * v s)

private theorem intervalIntegrable_exp_mul {v : ℝ → ℝ}
    (hv : ∀ a b, IntervalIntegrable v volume a b) (a b : ℝ) :
    IntervalIntegrable (fun s => Real.exp (2 * s) * v s) volume a b :=
  (hv a b).continuousOn_mul (by fun_prop)

private theorem continuous_sol (c : ℝ) {v : ℝ → ℝ}
    (hv : ∀ a b, IntervalIntegrable v volume a b) : Continuous (sol c v) :=
  (by fun_prop : Continuous fun t : ℝ => Real.exp (-(2 * t))).mul
    (continuous_const.add
      (intervalIntegral.continuous_primitive (intervalIntegrable_exp_mul hv) 0))

private theorem sol_eq (c : ℝ) {v : ℝ → ℝ} (hv : ∀ a b, IntervalIntegrable v volume a b)
    (t : ℝ) : sol c v t = c + ∫ s in (0 : ℝ)..t, (-(2 * sol c v s) + v s) := by
  have hg := intervalIntegrable_exp_mul hv
  have hf : AbsolutelyContinuousOnInterval (fun s : ℝ => Real.exp (-(2 * s))) 0 t :=
    ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
  have hP : AbsolutelyContinuousOnInterval
      (fun r : ℝ => c + ∫ s in (0 : ℝ)..r, Real.exp (2 * s) * v s) 0 t :=
    (LipschitzWith.const (α := ℝ) c).lipschitzOnWith.absolutelyContinuousOnInterval.add
      ((hg 0 t).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
  have h := hf.integral_deriv_mul_eq_sub hP
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same,
    add_zero] at h
  have hd : ∀ s : ℝ,
      HasDerivAt (fun s : ℝ => Real.exp (-(2 * s))) (-2 * Real.exp (-(2 * s))) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => -(2 * s)) (-2) s := by
      simpa using ((hasDerivAt_id' s).const_mul 2).fun_neg
    exact h1.exp.congr_deriv (mul_comm _ _)
  have hcongr : ∫ s in (0 : ℝ)..t, (-(2 * sol c v s) + v s) =
      ∫ s in (0 : ℝ)..t, (deriv (fun s : ℝ => Real.exp (-(2 * s))) s *
        (c + ∫ r in (0 : ℝ)..s, Real.exp (2 * r) * v r) + Real.exp (-(2 * s)) *
          deriv (fun r : ℝ => c + ∫ s in (0 : ℝ)..r, Real.exp (2 * s) * v s) s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(hg 0 t).ae_hasDerivAt_integral] with s hs hst
    have h2 := (hs (uIoc_subset_uIcc hst) 0 left_mem_uIcc).const_add c
    rw [(hd s).deriv, h2.deriv, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, sol]
    ring
  rw [hcongr, h, sol]
  ring

private theorem sol_const (c a t : ℝ) :
    sol c (fun _ => a) t = a / 2 + Real.exp (-(2 * t)) * (c - a / 2) := by
  have hd : ∀ s ∈ uIcc 0 t, HasDerivAt (fun s : ℝ => Real.exp (2 * s) * (a / 2))
      (Real.exp (2 * s) * a) s := by
    intro s _
    have h1 : HasDerivAt (fun s : ℝ => 2 * s) 2 s := by
      simpa using (hasDerivAt_id' s).const_mul 2
    exact (h1.exp.mul_const (a / 2)).congr_deriv (by ring)
  have hi : IntervalIntegrable (fun s : ℝ => Real.exp (2 * s) * a) volume 0 t :=
    (by fun_prop : Continuous fun s : ℝ => Real.exp (2 * s) * a).intervalIntegrable _ _
  have he : Real.exp (-(2 * t)) * Real.exp (2 * t) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [sol, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, mul_zero, Real.exp_zero]
  linear_combination (a / 2) * he

private theorem sol_mono {c c' : ℝ} {v v' : ℝ → ℝ} (hc : c ≤ c')
    (hv : ∀ a b, IntervalIntegrable v volume a b) (hv' : ∀ a b, IntervalIntegrable v' volume a b)
    {t : ℝ} (ht : 0 ≤ t) (hvv : ∀ s ∈ Icc 0 t, v s ≤ v' s) : sol c v t ≤ sol c' v' t := by
  refine mul_le_mul_of_nonneg_left (add_le_add hc ?_) (Real.exp_pos _).le
  exact intervalIntegral.integral_mono_on ht (intervalIntegrable_exp_mul hv 0 t)
    (intervalIntegrable_exp_mul hv' 0 t) fun s hs =>
      mul_le_mul_of_nonneg_left (hvv s hs) (Real.exp_pos _).le

/-! ### Inputs -/

private def input (u : ℝ → ℝ) (s : ℝ) : ℝ := u (max s 0)

private theorem input_eq (u : ℝ → ℝ) {s : ℝ} (hs : 0 ≤ s) : input u s = u s := by
  rw [input, max_eq_left hs]

private theorem input_mem {u : ℝ → ℝ} (hu : IsInput (Icc (-2) 2) u) (s : ℝ) :
    input u s ∈ Icc (-2 : ℝ) 2 := hu.2.2 _ (le_max_right _ _)

private theorem intervalIntegrable_input {u : ℝ → ℝ} (hu : IsInput (Icc (-2) 2) u) (a b : ℝ) :
    IntervalIntegrable (input u) volume a b := by
  refine (intervalIntegrable_const (c := (2 : ℝ))).mono_fun'
    (hu.1.comp (by fun_prop : Measurable fun s : ℝ => max s 0)).aestronglyMeasurable ?_
  exact Eventually.of_forall fun s => abs_le.2 (input_mem hu s)

/-! ### The system -/

private theorem eval_intervalIntegral {g : ℝ → Fin 1 → ℝ} {t : ℝ}
    (hg : IntervalIntegrable g volume 0 t) :
    (∫ s in (0 : ℝ)..t, g s) 0 = ∫ s in (0 : ℝ)..t, g s 0 :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).intervalIntegral_comp_comm
    hg).symm

private theorem ext_zero {x y : Fin 1 → ℝ} (h : x 0 = y 0) : x = y :=
  funext fun i => by rw [Subsingleton.elim i 0, h]

private theorem dist_eq_abs (x y : Fin 1 → ℝ) : dist x y = |x 0 - y 0| := by
  rw [← Real.dist_eq]
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun i => ?_) (dist_le_pi_dist x y 0)
  rw [Subsingleton.elim i 0]

private def cone : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0}

private def space : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (-1 : ℝ) 1}

private def field (x : Fin 1 → ℝ) (u : ℝ) : Fin 1 → ℝ := fun i => -(2 * x i) + u

private def output (x : Fin 1 → ℝ) : ℝ := 3 * x 0 - x 0 ^ 3

private noncomputable def flow (t : ℝ) (ξ : Fin 1 → ℝ) (u : ℝ → ℝ) : Fin 1 → ℝ :=
  fun _ => sol (ξ 0) (input u) t

private theorem mem_interior_cone {x : Fin 1 → ℝ} (hx : 0 < x 0) : x ∈ interior cone :=
  mem_interior.2 ⟨{x | 0 < x 0}, fun y (hy : 0 < y 0) => show 0 ≤ y 0 from hy.le,
    isOpen_lt continuous_const (continuous_apply 0), hx⟩

private theorem isPositivityCone_cone : IsPositivityCone cone where
  nonempty := ⟨0, show (0 : ℝ) ≤ (0 : Fin 1 → ℝ) 0 from le_rfl⟩
  closed := isClosed_le continuous_const (continuous_apply 0)
  convex := fun _ hx _ hy _ _ ha hb _ =>
    add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  smul_mem := fun _ hc _ hx => mul_nonneg hc hx
  pointed := fun _ hx hx' => ext_zero (le_antisymm (neg_nonneg.1 hx') hx)
  interior_nonempty := ⟨fun _ => 1, mem_interior_cone one_pos⟩

private theorem isClosed_space : IsClosed space := isClosed_Icc.preimage (continuous_apply 0)

private theorem closure_interior_space : closure (interior space) = space := by
  have hconv : Convex ℝ space :=
    (convex_Icc (-1 : ℝ) 1).linear_preimage (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)
  have hne : (interior space).Nonempty :=
    ⟨fun _ => 0, mem_interior.2 ⟨{x | x 0 ∈ Ioo (-1 : ℝ) 1}, fun _ hy => Ioo_subset_Icc_self hy,
      isOpen_Ioo.preimage (continuous_apply 0), by constructor <;> norm_num⟩⟩
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne, isClosed_space.closure_eq]

private theorem flow_isSolution (ξ : Fin 1 → ℝ) {u : ℝ → ℝ} (hu : IsInput (Icc (-2) 2) u) :
    IsSolution (fun x t => field x (u t)) ξ fun t => flow t ξ u := by
  have hv := intervalIntegrable_input hu
  have hc := continuous_sol (ξ 0) hv
  refine ⟨continuous_pi fun _ => hc, fun t ht => ext_zero ?_⟩
  have hcongr : ∫ s in (0 : ℝ)..t, field (flow s ξ u) (u s) =
      ∫ s in (0 : ℝ)..t, fun _ : Fin 1 => -(2 * sol (ξ 0) (input u) s) + input u s := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht] at hs
    refine funext fun i => ?_
    change -(2 * sol (ξ 0) (input u) s) + u s = -(2 * sol (ξ 0) (input u) s) + input u s
    rw [input_eq u hs.1]
  have hint : IntervalIntegrable (fun s => fun _ : Fin 1 =>
      -(2 * sol (ξ 0) (input u) s) + input u s) volume 0 t := by
    have h1 : IntervalIntegrable (fun s => -(2 * sol (ξ 0) (input u) s) + input u s) volume 0 t :=
      ((by fun_prop : Continuous fun s => -(2 * sol (ξ 0) (input u) s)).intervalIntegrable _ _).add
        (hv 0 t)
    exact ⟨Integrable.of_eval fun _ => h1.1, Integrable.of_eval fun _ => h1.2⟩
  change sol (ξ 0) (input u) t = (ξ + ∫ s in (0 : ℝ)..t, field (flow s ξ u) (u s)) 0
  rw [hcongr, Pi.add_apply, eval_intervalIntegral hint]
  exact sol_eq (ξ 0) hv t

private theorem flow_mem {ξ : Fin 1 → ℝ} (hξ : ξ ∈ space) {u : ℝ → ℝ}
    (hu : IsInput (Icc (-2) 2) u) {t : ℝ} (ht : 0 ≤ t) : flow t ξ u ∈ space := by
  have hv := intervalIntegrable_input hu
  constructor
  · have h := sol_mono hξ.1 (fun a b => intervalIntegrable_const (c := (-2 : ℝ))) hv ht
      fun s _ => (input_mem hu s).1
    rw [sol_const] at h
    norm_num at h
    exact h
  · have h := sol_mono hξ.2 hv (fun a b => intervalIntegrable_const (c := (2 : ℝ))) ht
      fun s _ => (input_mem hu s).2
    rw [sol_const] at h
    norm_num at h
    exact h

private theorem flow_unique {ξ : Fin 1 → ℝ} {u : ℝ → ℝ} (hu : IsInput (Icc (-2) 2) u)
    {x : ℝ → Fin 1 → ℝ} (hx : IsSolution (fun x t => field x (u t)) ξ x) {t : ℝ} (ht : 0 ≤ t) :
    x t = flow t ξ u := by
  have hv := intervalIntegrable_input hu
  have hy := flow_isSolution ξ hu
  -- the difference of two solutions solves `ḋ = -2 d`
  let d : ℝ → Fin 1 → ℝ := fun s => x s - flow s ξ u
  have hdc : Continuous d := hx.1.sub hy.1
  have hint : ∀ {z : ℝ → Fin 1 → ℝ}, Continuous z → ∀ r, 0 ≤ r →
      IntervalIntegrable (fun s => field (z s) (u s)) volume 0 r := by
    intro z hz r hr
    have h1 : IntervalIntegrable (fun s => field (z s) (input u s)) volume 0 r := by
      have h2 : ∀ i, IntervalIntegrable (fun s => -(2 * z s i) + input u s) volume 0 r := fun i =>
        ((by fun_prop : Continuous fun s => -(2 * z s i)).intervalIntegrable _ _).add (hv 0 r)
      exact ⟨Integrable.of_eval fun i => (h2 i).1, Integrable.of_eval fun i => (h2 i).2⟩
    refine h1.congr fun s hs => ?_
    rw [uIoc_of_le hr] at hs
    simp only [input_eq u hs.1.le]
  have hd : ∀ r, 0 ≤ r → d r = ∫ s in (0 : ℝ)..r, (-2 : ℝ) • d s := by
    intro r hr
    have h1 : d r = (ξ + ∫ s in (0 : ℝ)..r, field (x s) (u s)) -
        (ξ + ∫ s in (0 : ℝ)..r, field (flow s ξ u) (u s)) := by
      rw [← hx.2 r hr, ← hy.2 r hr]
    rw [h1, add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint hx.1 r hr)
      (hint hy.1 r hr)]
    refine intervalIntegral.integral_congr fun s _ => funext fun i => ?_
    simp only [field, d, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hderiv : ∀ r ∈ Ico 0 t, HasDerivWithinAt d ((-2 : ℝ) • d r) (Ici r) r := by
    intro r hr
    have hc : Continuous fun s => (-2 : ℝ) • d s := by fun_prop
    have h1 := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 r)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).hasDerivWithinAt
      (s := Ici r)
    exact h1.congr (fun s hs => hd s (hr.1.trans hs)) (hd r hr.1)
  have h0 := ODE_solution_unique_of_mem_Icc_right
    (v := fun (_ : ℝ) (z : Fin 1 → ℝ) => (-2 : ℝ) • z)
    (s := fun _ => univ) (K := ‖(-2 : ℝ)‖₊) (f := d) (g := fun _ => 0) (a := 0) (b := t)
    (fun _ _ => (lipschitzWith_smul (-2 : ℝ)).lipschitzOnWith) hdc.continuousOn hderiv
    (fun _ _ => mem_univ _) continuousOn_const
    (fun r _ => by simpa using hasDerivWithinAt_const r (Ici r) (0 : Fin 1 → ℝ))
    (fun _ _ => mem_univ _) (by simpa using hd 0 le_rfl) ⟨ht, le_rfl⟩
  exact sub_eq_zero.1 h0

private noncomputable def sys : IOSystem 1 where
  K := cone
  X := space
  U := Icc (-2) 2
  f := field
  h := output
  φ := flow
  cone := isPositivityCone_cone
  closure_interior := closure_interior_space
  contDiff_f := by
    unfold field Function.uncurry
    fun_prop
  contDiff_h := by
    unfold output
    fun_prop
  solution := fun ξ hξ _ hu => ⟨flow_isSolution ξ hu, fun _ ht => flow_mem hξ hu ht⟩
  unique := fun _ _ _ hu _ hx _ _ ht => flow_unique hu hx ht

private theorem sys_isMonotone : sys.IsMonotone := by
  refine ⟨fun ξ₁ _ ξ₂ _ u₁ u₂ hu₁ hu₂ hξ hu t ht => ?_, fun x hx y hy hxy => ?_⟩
  · exact sub_nonneg.2 (sol_mono (sub_nonneg.1 hξ) (intervalIntegrable_input hu₂)
      (intervalIntegrable_input hu₁) ht fun s _ => hu _ (le_max_right _ _))
  · have h1 : y 0 ≤ x 0 := sub_nonneg.1 hxy
    obtain ⟨hx1, hx2⟩ : x 0 ∈ Icc (-1 : ℝ) 1 := hx
    obtain ⟨hy1, hy2⟩ : y 0 ∈ Icc (-1 : ℝ) 1 := hy
    change 3 * y 0 - y 0 ^ 3 ≤ 3 * x 0 - x 0 ^ 3
    have h2 : x 0 ^ 2 + x 0 * y 0 + y 0 ^ 2 ≤ 3 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

private noncomputable def char (u : ℝ) : Fin 1 → ℝ := fun _ => u / 2

private theorem flow_const (t : ℝ) (ξ : Fin 1 → ℝ) (u : ℝ) :
    flow t ξ (fun _ => u) 0 - char u 0 = Real.exp (-(2 * t)) * (ξ 0 - u / 2) := by
  change sol (ξ 0) (fun _ => u) t - u / 2 = _
  rw [sol_const]
  ring

private theorem tendsto_exp_neg_two_mul :
    Tendsto (fun t : ℝ => Real.exp (-(2 * t))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop two_pos)

private theorem char_isNondegenerate : sys.IsNondegenerateCharacteristic char := by
  rintro u ⟨hu1, hu2⟩
  refine ⟨⟨by change -1 ≤ u / 2; linarith, by change u / 2 ≤ 1; linarith⟩, ?_, ?_, ?_, ?_⟩
  · refine ext_zero ?_
    change -(2 * (u / 2)) + u = 0
    ring
  · intro ε hε
    refine ⟨ε, hε, fun ξ _ hξ t ht => ?_⟩
    rw [dist_eq_abs] at hξ ⊢
    change |flow t ξ (fun _ => u) 0 - char u 0| < ε
    rw [flow_const, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 : Real.exp (-(2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hξ
  · intro ξ _
    refine tendsto_pi_nhds.2 fun i => ?_
    rw [Subsingleton.elim i 0]
    have h1 := (tendsto_exp_neg_two_mul.mul_const (ξ 0 - u / 2)).add_const (char u 0)
    rw [zero_mul, zero_add] at h1
    refine h1.congr fun t => ?_
    rw [← flow_const, sub_add_cancel]
    rfl
  · have h1 : HasFDerivAt (fun z : Fin 1 → ℝ => field z u)
        ((-2 : ℝ) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) (char u) := by
      refine (((hasFDerivAt_id (char u)).const_smul (-2 : ℝ)).add_const
        (fun _ : Fin 1 => u)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
      refine ext_zero ?_
      simp [field]
    rw [Matrix.det_fin_one]
    change fderiv ℝ (fun z => field z u) (char u) (Pi.single 0 1) 0 ≠ 0
    rw [h1.fderiv]
    simp

private theorem output_mem : ∀ x ∈ sys.X, sys.h x ∈ sys.U := by
  rintro x ⟨hx1, hx2⟩
  constructor
  · change -2 ≤ 3 * x 0 - x 0 ^ 3
    nlinarith [mul_nonneg (sq_nonneg (x 0 + 1)) (by linarith : 0 ≤ 2 - x 0)]
  · change 3 * x 0 - x 0 ^ 3 ≤ 2
    nlinarith [mul_nonneg (sq_nonneg (x 0 - 1)) (by linarith : 0 ≤ x 0 + 2)]

private theorem preperfect_Icc : Preperfect (Icc (-2 : ℝ) 2) := by
  have h := ((PerfectSpace.univ_preperfect (α := ℝ)).open_inter
    (isOpen_Ioo (a := -2) (b := 2))).perfect_closure.acc
  rwa [inter_univ, closure_Ioo (by norm_num)] at h

private theorem derivWithin_char {u : ℝ} (hu : u ∈ Icc (-2 : ℝ) 2) :
    HasDerivWithinAt (sys.h ∘ char) (3 / 2 - 3 / 8 * u ^ 2) sys.U u ∧
      derivWithin (sys.h ∘ char) sys.U u = 3 / 2 - 3 / 8 * u ^ 2 := by
  have h1 : HasDerivAt (fun u : ℝ => 3 * (u / 2) - (u / 2) ^ 3) (3 / 2 - 3 / 8 * u ^ 2) u := by
    have h2 : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) u := (hasDerivAt_id' u).div_const 2
    refine ((h2.const_mul 3).sub (h2.pow 3)).congr_deriv ?_
    norm_num
    ring
  have h3 : HasDerivWithinAt (sys.h ∘ char) (3 / 2 - 3 / 8 * u ^ 2) sys.U u :=
    h1.hasDerivWithinAt
  exact ⟨h3, h3.derivWithin (uniqueDiffOn_Icc (by norm_num) u hu)⟩

private theorem fixedPoint_cases {u : ℝ} (hu : (sys.h ∘ char) u = u) : u = 0 ∨ u ^ 2 = 4 := by
  have h1 : 3 * (u / 2) - (u / 2) ^ 3 = u := hu
  have h2 : u * (u ^ 2 - 4) = 0 := by linear_combination (-8) * h1
  rcases mul_eq_zero.1 h2 with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith)

private theorem char_hasNondegenerateFixedPoints :
    HasNondegenerateFixedPoints sys.U (sys.h ∘ char) := by
  intro u hu hfix
  obtain ⟨h1, h2⟩ := derivWithin_char hu
  refine ⟨h1.differentiableWithinAt, ?_⟩
  rw [h2]
  rcases fixedPoint_cases hfix with h | h <;> rw [h] <;> norm_num

/-! ### The closed loop `ẋ = x - x³` -/

private noncomputable def root (t a : ℝ) : ℝ := 1 + a ^ 2 * (Real.exp (2 * t) - 1)

private noncomputable def loop (t : ℝ) (ξ : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ => ξ 0 * Real.exp t / √(root t (ξ 0))

private theorem sq_le_one' {ξ : Fin 1 → ℝ} (hξ : ξ ∈ space) : ξ 0 ^ 2 ≤ 1 := by
  obtain ⟨h1, h2⟩ : ξ 0 ∈ Icc (-1 : ℝ) 1 := hξ
  nlinarith

private theorem root_pos {a : ℝ} (ha : a ^ 2 ≤ 1) (t : ℝ) : 0 < root t a := by
  have h1 := Real.exp_pos (2 * t)
  rcases ha.lt_or_eq with h | h
  · have := mul_nonneg (sq_nonneg a) h1.le
    simp only [root]
    linarith
  · rw [root, h]
    linarith

private theorem exp_sq (t : ℝ) : Real.exp t ^ 2 = Real.exp (2 * t) := by
  rw [← Real.exp_nat_mul]
  norm_num

private theorem loop_sq {ξ : Fin 1 → ℝ} (hξ : ξ ∈ space) (t : ℝ) :
    loop t ξ 0 ^ 2 = ξ 0 ^ 2 * Real.exp (2 * t) / root t (ξ 0) := by
  rw [loop, div_pow, mul_pow, exp_sq, Real.sq_sqrt (root_pos (sq_le_one' hξ) t).le]

private theorem loop_mem {ξ : Fin 1 → ℝ} (hξ : ξ ∈ space) (t : ℝ) : loop t ξ ∈ space := by
  refine abs_le.1 ((sq_le_one_iff_abs_le_one _).1 ?_)
  rw [loop_sq hξ, div_le_one (root_pos (sq_le_one' hξ) t), root]
  linarith [sq_le_one' hξ]

private theorem loop_hasDerivAt {ξ : Fin 1 → ℝ} (hξ : ξ ∈ space) (t : ℝ) :
    HasDerivAt (fun t => loop t ξ 0) (loop t ξ 0 - loop t ξ 0 ^ 3) t := by
  have hpos := root_pos (sq_le_one' hξ) t
  have hs : √(root t (ξ 0)) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h1 : HasDerivAt (fun t => root t (ξ 0)) (ξ 0 ^ 2 * (Real.exp (2 * t) * 2)) t := by
    have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    exact ((h2.exp.sub_const 1).const_mul (ξ 0 ^ 2)).const_add 1
  refine (((Real.hasDerivAt_exp t).const_mul (ξ 0)).div (h1.sqrt hpos.ne') hs).congr_deriv ?_
  have h3 : loop t ξ 0 ^ 3 = loop t ξ 0 * (ξ 0 ^ 2 * Real.exp (2 * t) / root t (ξ 0)) := by
    rw [← loop_sq hξ]
    ring
  rw [h3, loop]
  have h4 : √(root t (ξ 0)) ^ 2 = root t (ξ 0) := Real.sq_sqrt hpos.le
  obtain ⟨q, hq⟩ : ∃ q, q = √(root t (ξ 0)) := ⟨_, rfl⟩
  rw [← hq] at hs h4 ⊢
  rw [← h4]
  field_simp

private theorem loop_isSolution {ξ : Fin 1 → ℝ} (hξ : ξ ∈ space) :
    IsSolution (fun x _ => sys.f x (sys.h x)) ξ fun t => loop t ξ := by
  have hc : Continuous fun t => loop t ξ 0 :=
    continuous_iff_continuousAt.2 fun t => (loop_hasDerivAt hξ t).continuousAt
  have hcv : Continuous fun t => loop t ξ := continuous_pi fun _ => hc
  have hF : Continuous fun x => sys.f x (sys.h x) :=
    sys.contDiff_f.continuous.comp (continuous_id.prodMk sys.contDiff_h.continuous)
  refine ⟨hcv, fun t _ => ext_zero ?_⟩
  have hint : IntervalIntegrable (fun s => sys.f (loop s ξ) (sys.h (loop s ξ))) volume 0 t :=
    (hF.comp hcv).intervalIntegrable 0 t
  change loop t ξ 0 = (ξ + ∫ s in (0 : ℝ)..t, sys.f (loop s ξ) (sys.h (loop s ξ))) 0
  rw [Pi.add_apply, eval_intervalIntegral hint]
  have h1 : ∀ s, sys.f (loop s ξ) (sys.h (loop s ξ)) 0 = loop s ξ 0 - loop s ξ 0 ^ 3 := by
    intro s
    change -(2 * loop s ξ 0) + (3 * loop s ξ 0 - loop s ξ 0 ^ 3) = _
    ring
  simp only [h1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => loop_hasDerivAt hξ s)
    ((by fun_prop : Continuous fun s => loop s ξ 0 - loop s ξ 0 ^ 3).intervalIntegrable _ _)]
  simp [loop, root]

private theorem div_sqrt_lt {k a b : ℝ} (hk : 0 < k) (ha : 0 ≤ a) (hab : a < b) :
    a / √(1 + a ^ 2 * k) < b / √(1 + b ^ 2 * k) := by
  have hA : 0 < 1 + a ^ 2 * k := by positivity
  have hB : 0 < 1 + b ^ 2 * k := by positivity
  have hb : 0 < b := ha.trans_lt hab
  rw [div_lt_div_iff₀ (Real.sqrt_pos.2 hA) (Real.sqrt_pos.2 hB)]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hA.le, Real.sq_sqrt hB.le]
  nlinarith

private theorem div_sqrt_strictMono {k : ℝ} (hk : 0 < k) :
    StrictMono fun a : ℝ => a / √(1 + a ^ 2 * k) := by
  intro a b hab
  change a / √(1 + a ^ 2 * k) < b / √(1 + b ^ 2 * k)
  rcases le_or_gt 0 a with ha | ha
  · exact div_sqrt_lt hk ha hab
  rcases le_or_gt b 0 with hb | hb
  · have h := div_sqrt_lt hk (neg_nonneg.2 hb) (neg_lt_neg hab)
    rw [neg_sq, neg_sq, neg_div, neg_div] at h
    exact neg_lt_neg_iff.1 h
  · exact (div_neg_of_neg_of_pos ha (by positivity)).trans (div_pos hb (by positivity))

private theorem loop_strong : ∀ ξ₁ ∈ sys.X, ∀ ξ₂ ∈ sys.X, ξ₁ - ξ₂ ∈ sys.K → ξ₁ ≠ ξ₂ →
    ∀ t, 0 < t → loop t ξ₁ - loop t ξ₂ ∈ interior sys.K := by
  intro ξ₁ _ ξ₂ _ hξ hne t ht
  have h1 : ξ₂ 0 < ξ₁ 0 :=
    lt_of_le_of_ne (sub_nonneg.1 hξ) fun h => hne (ext_zero h.symm)
  have hk : 0 < Real.exp (2 * t) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  have h2 := mul_lt_mul_of_pos_right (div_sqrt_strictMono hk h1) (Real.exp_pos t)
  refine mem_interior_cone (sub_pos.2 ?_)
  simpa only [loop, root, div_mul_eq_mul_div] using h2

private theorem loop_bounded : ∀ ξ ∈ sys.X,
    Bornology.IsBounded (range fun t : Ici (0 : ℝ) => loop t ξ) := by
  intro ξ hξ
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_abs]
  simpa using abs_le.2 (loop_mem hξ t)

/-! ### Checks -/

-- Almost every trajectory of `ẋ = x - x³` on `[-1, 1]` converges to `1` or to `-1`.
example : ∀ᵐ ξ ∂(volume.restrict sys.X),
    Tendsto (fun t => loop t ξ) atTop (𝓝 fun _ => 1) ∨
      Tendsto (fun t => loop t ξ) atTop (𝓝 fun _ => -1) := by
  filter_upwards [ae_tendsto_stableEquilibrium sys sys_isMonotone char_isNondegenerate output_mem
    preperfect_Icc loop (fun ξ hξ => ⟨loop_isSolution hξ, fun t _ => loop_mem hξ t⟩)
    char_hasNondegenerateFixedPoints loop_strong loop_bounded] with ξ hξ
  obtain ⟨u, hu, hfix, hslope, hlim⟩ := hξ
  rw [(derivWithin_char hu).2] at hslope
  have h4 : u ^ 2 = 4 := (fixedPoint_cases hfix).resolve_left (by
    rintro rfl
    norm_num at hslope)
  have h5 : (u - 2) * (u + 2) = 0 := by linear_combination h4
  rcases mul_eq_zero.1 h5 with h | h
  · obtain rfl : u = 2 := by linarith
    left
    have h6 : char 2 = fun _ => 1 := ext_zero (by change (2 : ℝ) / 2 = 1; norm_num)
    rwa [h6] at hlim
  · obtain rfl : u = -2 := by linarith
    right
    have h6 : char (-2) = fun _ => -1 := ext_zero (by change (-2 : ℝ) / 2 = -1; norm_num)
    rwa [h6] at hlim

-- The excluded equilibrium: `0` is a fixed point of `kY` with slope `3 / 2`, and the trajectory
-- that starts at `kX 0 = 0` stays there.
example : (sys.h ∘ char) 0 = 0 ∧ 1 < derivWithin (sys.h ∘ char) sys.U 0 ∧
    ∀ t, loop t (char 0) = char 0 := by
  refine ⟨by simp [sys, output, char], ?_, fun t => ext_zero (by simp [loop, char])⟩
  rw [(derivWithin_char (by constructor <;> norm_num)).2]
  norm_num

-- The identity has degenerate fixed points.
example : ¬ HasNondegenerateFixedPoints (Icc (0 : ℝ) 1) id := fun h =>
  (h 0 (by simp) rfl).2 (derivWithin_id 0 _ (uniqueDiffOn_Icc one_pos 0 (by simp)))
