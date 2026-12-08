/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.KelvinCirculationComplete
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DomainsTest.Physics.KelvinCirculationComplete

open Set Real WantedExt.Physics

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def rotLin : E3 →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![-(x 1), x 0, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }

private lemma rotLin_apply (x : E3) :
    rotLin x = WithLp.toLp 2 ![-(x 1), x 0, 0] := rfl

private lemma hasDerivAt_unitCircle (θ s : ℝ) :
    HasDerivAt (fun s : ℝ => WithLp.toLp 2 ![cos (2 * π * s + θ), sin (2 * π * s + θ), (0 : ℝ)])
      (WithLp.toLp 2
        ![-(2 * π * sin (2 * π * s + θ)), 2 * π * cos (2 * π * s + θ), (0 : ℝ)]) s := by
  have hlin : HasDerivAt (fun s : ℝ => 2 * π * s + θ) (2 * π) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * π)).add_const θ
  have hc : HasDerivAt (fun s : ℝ => cos (2 * π * s + θ)) (-(2 * π * sin (2 * π * s + θ))) s := by
    have h := (Real.hasDerivAt_cos (2 * π * s + θ)).comp s hlin
    exact h.congr_deriv (by ring)
  have hs : HasDerivAt (fun s : ℝ => sin (2 * π * s + θ)) (2 * π * cos (2 * π * s + θ)) s := by
    have h := (Real.hasDerivAt_sin (2 * π * s + θ)).comp s hlin
    exact h.congr_deriv (by ring)
  have hz : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
  have hpi : HasDerivAt
      (fun s : ℝ => ![cos (2 * π * s + θ), sin (2 * π * s + θ), (0 : ℝ)])
      ![-(2 * π * sin (2 * π * s + θ)), 2 * π * cos (2 * π * s + θ), (0 : ℝ)] s := by
    have hfd : HasFDerivAt
        (fun s : ℝ => ![cos (2 * π * s + θ), sin (2 * π * s + θ), (0 : ℝ)])
        (ContinuousLinearMap.pi fun i =>
          ContinuousLinearMap.toSpanSingleton ℝ
            (![-(2 * π * sin (2 * π * s + θ)), 2 * π * cos (2 * π * s + θ), (0 : ℝ)] i)) s := by
      rw [hasFDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hc.hasFDerivAt
      · simpa using hs.hasFDerivAt
      · simpa using hz.hasFDerivAt
    simpa using hfd.hasDerivAt
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    s hpi

private lemma inner_rot_unitCircle (θ s : ℝ) :
    inner ℝ
      (rotLin (WithLp.toLp 2 ![cos (2 * π * s + θ), sin (2 * π * s + θ), (0 : ℝ)]))
      (WithLp.toLp 2 ![-(2 * π * sin (2 * π * s + θ)), 2 * π * cos (2 * π * s + θ), (0 : ℝ)]) =
    2 * π := by
  rw [rotLin_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  have hsc := Real.sin_sq_add_cos_sq (2 * π * s + θ)
  calc 2 * π * sin (2 * π * s + θ) * sin (2 * π * s + θ) +
        2 * π * cos (2 * π * s + θ) * cos (2 * π * s + θ)
      = 2 * π * (sin (2 * π * s + θ) ^ 2 + cos (2 * π * s + θ) ^ 2) := by ring
    _ = 2 * π := by rw [hsc, mul_one]

/-- Positive nonzero test: rigid-body rotation `v(x, t) = (-x₁, x₀, 0)` with centrifugal pressure
`p(x, t) = (x₀² + x₁²) / 2`, `ρ = 1`, `Φ = 0` on `ℝ³ × ℝ`, transporting the unit circle `γ`
around the `z`-axis, has constant nonzero circulation `Γ t = Γ 0 = 2π` for all `t ∈ ℝ`. -/
theorem test_kelvin_circulation_rigid_rotation :
    let v : E3 → ℝ → E3 := fun x _ => rotLin x
    let γ : ℝ → E3 := fun s => WithLp.toLp 2 ![cos (2 * π * s), sin (2 * π * s), 0]
    let X : ℝ → E3 → E3 := fun t a =>
      WithLp.toLp 2 ![a 0 * cos t - a 1 * sin t, a 0 * sin t + a 1 * cos t, a 2]
    let C : ℝ → ℝ → E3 := fun t s => X t (γ s)
    let Γ : ℝ → ℝ := fun t =>
      ∫ s in (0 : ℝ)..1, inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s)
    (∀ t : ℝ, Γ t = Γ 0) ∧ Γ 0 = 2 * π ∧ Γ 0 ≠ 0 := by
  intro v γ X C Γ
  let p : E3 → ℝ → ℝ := fun x _ => (1 / 2) * ((x 0) ^ 2 + (x 1) ^ 2)
  let Φ : E3 → ℝ → ℝ := fun _ _ => 0
  have hv : ContDiffOn ℝ 1 (fun z : E3 × ℝ => v z.1 z.2) (univ ×ˢ univ) :=
    (rotLin.contDiff.comp contDiff_fst).contDiffOn
  have hp : ContDiffOn ℝ 1 (fun z : E3 × ℝ => p z.1 z.2) (univ ×ˢ univ) := by
    have h0 : ContDiff ℝ 1 (fun z : E3 × ℝ => z.1 0) :=
      ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).comp contDiff_fst
    have h1 : ContDiff ℝ 1 (fun z : E3 × ℝ => z.1 1) :=
      ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).comp contDiff_fst
    exact (contDiff_const.mul ((h0.pow 2).add (h1.pow 2))).contDiffOn
  have hΦ : ContDiffOn ℝ 1 (fun z : E3 × ℝ => Φ z.1 z.2) (univ ×ˢ univ) :=
    contDiff_const.contDiffOn
  have hEuler : ∀ x ∈ (univ : Set E3), ∀ t ∈ (univ : Set ℝ),
      deriv (fun τ => v x τ) t + fderiv ℝ (fun y => v y t) x (v x t) =
        -((1 : ℝ)⁻¹ • gradient (fun y => p y t) x) - gradient (fun y => Φ y t) x := by
    intro x _ t _
    have hdt : deriv (fun τ => v x τ) t = 0 := deriv_const t (rotLin x)
    have hdx : fderiv ℝ (fun y => v y t) x (v x t) = rotLin (rotLin x) := by
      rw [rotLin.fderiv]
    have hgp : gradient (fun y => p y t) x = WithLp.toLp 2 ![x 0, x 1, 0] := by
      have hgrad : HasGradientAt (fun y : E3 => p y t) (WithLp.toLp 2 ![x 0, x 1, 0]) x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        have h0 : HasFDerivAt (fun y : E3 => (y 0) ^ 2)
            ((2 * x 0) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) x := by
          have h := ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
          simpa [pow_one] using h
        have h1 : HasFDerivAt (fun y : E3 => (y 1) ^ 2)
            ((2 * x 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) x := by
          have h := ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
          simpa [pow_one] using h
        have hp_fd := (h0.add h1).const_mul (1 / 2 : ℝ)
        refine hp_fd.congr_fderiv ?_
        ext u
        simp only [smul_apply, add_apply,
          InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct, Fin.sum_univ_three, smul_eq_mul]
        simp [EuclideanSpace.proj]
        ring
      exact hgrad.gradient
    have hgΦ : gradient (fun y => Φ y t) x = 0 := by
      have h : HasGradientAt (fun y : E3 => Φ y t) 0 x := by
        rw [hasGradientAt_iff_hasFDerivAt]
        simpa using hasFDerivAt_const (0 : ℝ) x
      exact h.gradient
    rw [hdt, zero_add, hdx, hgp, hgΦ, inv_one, one_smul, sub_zero]
    ext i
    fin_cases i <;> simp [rotLin_apply]
  have hInc : ∀ x ∈ (univ : Set E3), ∀ t ∈ (univ : Set ℝ),
      (∑ i : Fin 3, (fderiv ℝ (fun y => v y t) x (EuclideanSpace.single i 1)) i) = 0 := by
    intro x _ t _
    rw [rotLin.fderiv]
    simp [Fin.sum_univ_three, rotLin_apply]
  have hγ_cd : ContDiff ℝ 1 γ := by
    have hc : ContDiff ℝ 1 (fun s : ℝ => cos (2 * π * s)) :=
      Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    have hs : ContDiff ℝ 1 (fun s : ℝ => sin (2 * π * s)) :=
      Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
    have hpi : ContDiff ℝ 1 (fun s : ℝ => ![cos (2 * π * s), sin (2 * π * s), (0 : ℝ)]) := by
      rw [contDiff_pi]
      intro i
      fin_cases i
      · simpa using hc
      · simpa using hs
      · simpa using contDiff_const
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi
  have hγClosed : γ 0 = γ 1 := by
    ext i; fin_cases i <;> simp [γ]
  have hγC1 : ∃ (n : ℕ) (a : Fin (n + 1) → ℝ),
      StrictMono a ∧ a 0 = 0 ∧ a (Fin.last n) = 1 ∧
        ∀ i : Fin n, ContDiffOn ℝ 1 γ (Icc (a i.castSucc) (a i.succ)) :=
    ⟨1, ![0, 1], by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all, rfl, rfl,
      fun _ => hγ_cd.contDiffOn⟩
  have hXInit : ∀ a ∈ (univ : Set E3), X 0 a = a := by
    intro a _
    ext i; fin_cases i <;> simp [X]
  have hX : ∀ s ∈ Icc (0 : ℝ) 1,
      IsIntegralCurveOn (fun t => X t (γ s)) (fun t x => v x t) univ := by
    intro s _ t _
    have hc : HasDerivAt (fun τ => γ s 0 * cos τ - γ s 1 * sin τ)
        (-(γ s 0 * sin t + γ s 1 * cos t)) t := by
      have h1 := ((Real.hasDerivAt_cos t).const_mul (γ s 0)).sub
        ((Real.hasDerivAt_sin t).const_mul (γ s 1))
      exact h1.congr_deriv (by ring)
    have hs : HasDerivAt (fun τ => γ s 0 * sin τ + γ s 1 * cos τ)
        (γ s 0 * cos t - γ s 1 * sin t) t := by
      have h1 := ((Real.hasDerivAt_sin t).const_mul (γ s 0)).add
        ((Real.hasDerivAt_cos t).const_mul (γ s 1))
      exact h1.congr_deriv (by ring)
    have hz : HasDerivAt (fun _ : ℝ => γ s 2) 0 t := hasDerivAt_const t (γ s 2)
    have hpi : HasDerivAt
        (fun τ => ![γ s 0 * cos τ - γ s 1 * sin τ, γ s 0 * sin τ + γ s 1 * cos τ, γ s 2])
        ![-(γ s 0 * sin t + γ s 1 * cos t), γ s 0 * cos t - γ s 1 * sin t, 0] t := by
      have hfd : HasFDerivAt
          (fun τ => ![γ s 0 * cos τ - γ s 1 * sin τ, γ s 0 * sin τ + γ s 1 * cos τ, γ s 2])
          (ContinuousLinearMap.pi fun i =>
            ContinuousLinearMap.toSpanSingleton ℝ
              (![-(γ s 0 * sin t + γ s 1 * cos t), γ s 0 * cos t - γ s 1 * sin t, 0] i)) t := by
        rw [hasFDerivAt_pi]
        intro i
        fin_cases i
        · simpa using hc.hasFDerivAt
        · simpa using hs.hasFDerivAt
        · simpa using hz.hasFDerivAt
      simpa using hfd.hasDerivAt
    have hcomp :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        t hpi
    have heq : (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
        ![-(γ s 0 * sin t + γ s 1 * cos t), γ s 0 * cos t - γ s 1 * sin t, 0] =
        v (X t (γ s)) t := by
      ext i; fin_cases i <;> simp [v, X, rotLin_apply]
    rw [heq] at hcomp
    exact hcomp.hasDerivWithinAt
  have hconst := kelvin_circulation_constant univ isOpen_univ univ isOpen_univ ordConnected_univ
    1 one_pos v p Φ hv hp hΦ hEuler hInc 0 trivial γ hγ_cd.continuous.continuousOn
    (fun _ _ => trivial) hγClosed hγC1 univ ordConnected_univ Subset.rfl trivial X hXInit hX
    (fun _ _ _ _ => trivial)
  have hΓ0 : Γ 0 = 2 * π := by
    have hC0 : C 0 = γ := by
      funext s; exact hXInit (γ s) trivial
    have hderiv0 : ∀ s ∈ Icc (0 : ℝ) 1,
        derivWithin (C 0) (Icc 0 1) s =
          WithLp.toLp 2 ![-(2 * π * sin (2 * π * s)), 2 * π * cos (2 * π * s), (0 : ℝ)] := by
      intro s hs
      rw [hC0]
      have hd : HasDerivAt γ
          (WithLp.toLp 2 ![-(2 * π * sin (2 * π * s)), 2 * π * cos (2 * π * s), (0 : ℝ)]) s := by
        simpa [γ] using hasDerivAt_unitCircle 0 s
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs)
    have hcongr : Γ 0 = ∫ _ in (0 : ℝ)..1, (2 * π : ℝ) := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      rw [hderiv0 s hs, hC0]
      simpa [v, γ] using inner_rot_unitCircle 0 s
    rw [hcongr, intervalIntegral.integral_const]
    simp
  refine ⟨fun t => hconst t trivial, hΓ0, ?_⟩
  rw [hΓ0]
  exact mul_ne_zero two_ne_zero Real.pi_pos.ne'

/-- Negative boundary test: dropping ONLY Euler's momentum equation `hEuler` by adding viscous
exponential decay `v(x, t) = exp (-t) • (-x₁, x₀, 0)` (still `C¹`, divergence-free, with exact
Lagrangian flow rotating the unit circle by `1 - exp (-t)`) causes circulation to decay
`Γ 1 = 2π * exp (-1) ≠ 2π = Γ 0`, refuting `∀ t : ℝ, Γ t = Γ 0`. -/
theorem test_kelvin_circulation_negative_viscous :
    let v : E3 → ℝ → E3 := fun x t => Real.exp (-t) • rotLin x
    let γ : ℝ → E3 := fun s => WithLp.toLp 2 ![cos (2 * π * s), sin (2 * π * s), 0]
    let X : ℝ → E3 → E3 := fun t a =>
      let θ := 1 - Real.exp (-t)
      WithLp.toLp 2 ![a 0 * cos θ - a 1 * sin θ, a 0 * sin θ + a 1 * cos θ, a 2]
    let C : ℝ → ℝ → E3 := fun t s => X t (γ s)
    let Γ : ℝ → ℝ := fun t =>
      ∫ s in (0 : ℝ)..1, inner ℝ (v (C t s) t) (derivWithin (C t) (Icc 0 1) s)
    ¬ (∀ t : ℝ, Γ t = Γ 0) := by
  intro v γ X C Γ hall
  have hC_eq : ∀ t s : ℝ, C t s =
      WithLp.toLp 2 ![cos (2 * π * s + (1 - Real.exp (-t))),
        sin (2 * π * s + (1 - Real.exp (-t))), (0 : ℝ)] := by
    intro t s
    ext i
    fin_cases i
    · simp [C, X, γ, cos_add]
    · simp [C, X, γ, sin_add]; ring
    · simp [C, X, γ]
  have hΓ_eval : ∀ t : ℝ, Γ t = Real.exp (-t) * (2 * π) := by
    intro t
    have hcongr : Γ t = ∫ _ in (0 : ℝ)..1, (Real.exp (-t) * (2 * π)) := by
      refine intervalIntegral.integral_congr (fun s hs => ?_)
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      have hd : HasDerivAt (C t)
          (WithLp.toLp 2 ![-(2 * π * sin (2 * π * s + (1 - Real.exp (-t)))),
            2 * π * cos (2 * π * s + (1 - Real.exp (-t))), (0 : ℝ)]) s := by
        have hfun : C t = fun σ => WithLp.toLp 2 ![cos (2 * π * σ + (1 - Real.exp (-t))),
            sin (2 * π * σ + (1 - Real.exp (-t))), (0 : ℝ)] := funext (hC_eq t)
        rw [hfun]
        exact hasDerivAt_unitCircle (1 - Real.exp (-t)) s
      have hdw : derivWithin (C t) (Icc 0 1) s =
          WithLp.toLp 2 ![-(2 * π * sin (2 * π * s + (1 - Real.exp (-t)))),
            2 * π * cos (2 * π * s + (1 - Real.exp (-t))), (0 : ℝ)] :=
        hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) s hs)
      rw [hdw, hC_eq t s]
      simp only [v, inner_smul_left, RCLike.conj_to_real]
      rw [inner_rot_unitCircle]
    rw [hcongr, intervalIntegral.integral_const]
    simp
  have h1 := hall 1
  rw [hΓ_eval 1, hΓ_eval 0, neg_zero, Real.exp_zero, one_mul] at h1
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h2pi : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  nlinarith

end DomainsTest.Physics.KelvinCirculationComplete
