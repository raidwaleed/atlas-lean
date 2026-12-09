/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Physics.LegendreTransformComplete
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Tests for `Domains.Physics.LegendreTransformComplete`

Positive nonzero test for the 1D free-particle Lagrangian `L(q, v) = (1 / 2) * v ^ 2` on `Q = ℝ`,
verifying the Legendre transform, energy, regularity, symplectic 2-form, and hyperregular
Hamiltonian `H(q, p) = (1 / 2) * (p 1) ^ 2`; and a genuine negative boundary test for the
degenerate Lagrangian `L(q, v) = 0` on `Q = ℝ`, where all theorem hypotheses hold yet the fiber
Hessian vanishes, regularity fails, and the Lagrangian 2-form `ωL` is not symplectic.
-/

open scoped Manifold ContDiff
open Bundle Function Set

namespace DomainsTest.Physics.LegendreTransformComplete

private noncomputable abbrev IT1 := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)

private noncomputable abbrev IC1 := (𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)

/-- Positive nonzero test: the 1D free-particle Lagrangian `L(q, v) = (1 / 2) * v ^ 2` on `Q = ℝ`
satisfies all hypotheses of `legendreTransform_hyperregular`, has nonzero fiber derivative
`FL(0, 3)(1) = 3`, nonzero energy `E(0, 3) = 9 / 2`, bijective fiber Hessian, symplectic
Lagrangian 2-form `ωL`, and hyperregular Hamiltonian `H(q, p) = (1 / 2) * (p 1) ^ 2`. -/
example :
    let L : TangentBundle (𝓘(ℝ, ℝ)) ℝ → ℝ := fun v =>
      let r : ℝ := v.2
      (1 / 2 : ℝ) * r ^ 2
    let FL : TangentBundle (𝓘(ℝ, ℝ)) ℝ →
        TotalSpace (ℝ →L[ℝ] ℝ) (fun q : ℝ => TangentSpace (𝓘(ℝ, ℝ)) q →L[ℝ] Trivial ℝ ℝ q) :=
      fun v => ⟨v.proj, fderiv ℝ (fun w : TangentSpace (𝓘(ℝ, ℝ)) v.proj => L ⟨v.proj, w⟩) v.2⟩
    let energy : TangentBundle (𝓘(ℝ, ℝ)) ℝ → ℝ := fun v => (FL v).2 v.2 - L v
    ∃ (H : TotalSpace (ℝ →L[ℝ] ℝ)
        (fun q : ℝ => TangentSpace (𝓘(ℝ, ℝ)) q →L[ℝ] Trivial ℝ ℝ q) → ℝ),
      (FL ⟨0, (3 : ℝ)⟩).2 (1 : ℝ) = 3 ∧
      energy ⟨0, (3 : ℝ)⟩ = 9 / 2 ∧
      H ⟨0, (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ⟩ = 9 / 2 ∧
      ∀ v : TangentBundle (𝓘(ℝ, ℝ)) ℝ, L v = (FL v).2 v.2 - H (FL v) := by
  intro L FL energy
  have hL : ContMDiff IT1 𝓘(ℝ, ℝ) ∞ L := by
    intro x
    rw [contMDiffAt_iff]
    have hext_snd : ∀ v : TangentBundle (𝓘(ℝ, ℝ)) ℝ,
        (extChartAt IT1 x v).2 = (v.2 : ℝ) := fun v => by
      change (fderivWithin ℝ (id ∘ id) (Set.range (id : ℝ → ℝ)) (id v.1)) v.2 = v.2
      simp [fderivWithin_univ]; rfl
    have hext_symm_snd : ∀ p : ℝ × ℝ,
        (((extChartAt IT1 x).symm p).2 : ℝ) = p.2 := fun p => by
      change (fderivWithin ℝ (id ∘ id) (Set.range (id : ℝ → ℝ)) (id p.1)) p.2 = p.2
      simp [fderivWithin_univ]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (extChartAt IT1 x) x := continuousAt_extChartAt x
      have hf : ContinuousAt (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.2 ^ 2) (extChartAt IT1 x x) :=
        continuousAt_const.mul ((continuous_snd.continuousAt).pow 2)
      have heq : ((fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.2 ^ 2) ∘ extChartAt IT1 x) = L := by
        funext v
        dsimp only [Function.comp_apply, L]
        rw [hext_snd v]
      rw [← heq]
      exact hf.comp hc
    · have hcd : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.2 ^ 2) :=
        contDiff_const.mul (contDiff_snd.pow 2)
      have heq : (extChartAt 𝓘(ℝ, ℝ) (L x) ∘ L ∘ (extChartAt IT1 x).symm) =
          fun p : ℝ × ℝ => (1 / 2 : ℝ) * p.2 ^ 2 := by
        funext p
        dsimp only [Function.comp_apply, L]
        let r : ℝ := ((extChartAt IT1 x).symm p).2
        change (1 / 2 : ℝ) * r ^ 2 = (1 / 2 : ℝ) * p.2 ^ 2
        rw [show r = p.2 from hext_symm_snd p]
      rw [heq]
      exact hcd.contDiffWithinAt
  have hres := WantedExt.Physics.legendreTransform_hyperregular
    (n := 1) (hn := le_refl 1) (hdim := Module.finrank_self ℝ)
    (Q := ℝ) (L := L) hL
  dsimp only at hres
  rcases hres with ⟨hFL_smooth, _hFL_proj, hFL_def, _hFL_chart, _hE_smooth, _hθ₀_smooth,
    _hω₀_symp, _hforms_chart, _hθL_smooth, _hωL_smooth, _hωL_eq, hreg_iff, hreg_symp, hhyper⟩
  have hFL_snd : ∀ q v : ℝ, (FL ⟨q, v⟩).2 = v • ContinuousLinearMap.id ℝ ℝ := fun q v => by
    refine ContinuousLinearMap.ext fun w => ?_
    let wR : ℝ := w
    have h1 := hFL_def q v wR
    have h2 : HasDerivAt (fun t : ℝ => L ⟨q, v + t • wR⟩) (v * wR) 0 := by
      have hlin : HasDerivAt (fun t : ℝ => v + t * wR) wR 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const wR).const_add v
      have hsq : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * (v + t * wR) ^ 2)
          ((1 / 2 : ℝ) * (2 * (v + 0 * wR) ^ 1 * wR)) 0 := by
        simpa using (hlin.pow 2).const_mul (1 / 2 : ℝ)
      convert hsq using 1
      ring
    have h3 : (FL ⟨q, v⟩).2 wR = v * wR := h1.unique h2
    change (FL ⟨q, v⟩).2 wR = v * wR
    exact h3
  -- Fiber Hessian is the identity map, hence bijective, giving regularity and ωL symplectic
  have hreg : IsLocalDiffeomorph IT1 IC1 ∞ FL := by
    rw [hreg_iff]
    intro q v
    have hfun : (fun u : ℝ =>
        fderiv ℝ (fun w : ℝ => L ⟨q, w⟩) u) =
        fun u : ℝ => u • ContinuousLinearMap.id ℝ ℝ := by
      funext u
      exact hFL_snd q u
    have hhess : fderiv ℝ (fun u : ℝ => fderiv ℝ (fun w : ℝ => L ⟨q, w⟩) u) v =
        ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (ContinuousLinearMap.id ℝ ℝ) := by
      rw [hfun]
      exact (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt.fderiv
    change Function.Bijective (fderiv ℝ (fun u : ℝ => fderiv ℝ (fun w : ℝ => L ⟨q, w⟩) u) v)
    rw [hhess]
    refine ⟨fun u₁ u₂ hu => ?_, fun p => ⟨p 1, ?_⟩⟩
    · have h1 := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hu
      simpa using h1
    · refine ContinuousLinearMap.ext fun x => ?_
      change p 1 * x = p x
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have _hωL_symp := hreg_symp hreg
  have hd_eq_fun : (fun v : TangentBundle (𝓘(ℝ, ℝ)) ℝ =>
      let r : ℝ := v.2
      (⟨v.1, r • ContinuousLinearMap.id ℝ ℝ⟩ :
        TotalSpace (ℝ →L[ℝ] ℝ)
          (fun q : ℝ => TangentSpace (𝓘(ℝ, ℝ)) q →L[ℝ] Trivial ℝ ℝ q))) = FL := by
    funext ⟨q, v⟩
    exact TotalSpace.ext rfl (heq_of_eq (hFL_snd q v).symm)
  -- Construct the global diffeomorphism d witnessing hyperregularity
  let d : Diffeomorph IT1 IC1
      (TangentBundle (𝓘(ℝ, ℝ)) ℝ)
      (TotalSpace (ℝ →L[ℝ] ℝ)
        (fun q : ℝ => TangentSpace (𝓘(ℝ, ℝ)) q →L[ℝ] Trivial ℝ ℝ q)) ∞ :=
    { toFun := fun v =>
        let r : ℝ := v.2
        ⟨v.1, r • ContinuousLinearMap.id ℝ ℝ⟩
      invFun := fun p => ⟨p.1, p.2 (1 : ℝ)⟩
      left_inv := fun ⟨q, v⟩ => by
        refine TotalSpace.ext rfl (heq_of_eq ?_)
        let vR : ℝ := v
        change vR * (1 : ℝ) = vR
        ring
      right_inv := fun ⟨q, p⟩ => by
        refine TotalSpace.ext rfl (heq_of_eq ?_)
        refine ContinuousLinearMap.ext fun x => ?_
        let pR : ℝ →L[ℝ] ℝ := p
        let xR : ℝ := x
        change pR 1 * xR = pR xR
        rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
      contMDiff_toFun := by
        change ContMDiff IT1 IC1 ∞ (fun v : TangentBundle (𝓘(ℝ, ℝ)) ℝ =>
          let r : ℝ := v.2
          (⟨v.1, r • ContinuousLinearMap.id ℝ ℝ⟩ :
            TotalSpace (ℝ →L[ℝ] ℝ)
              (fun q : ℝ => TangentSpace (𝓘(ℝ, ℝ)) q →L[ℝ] Trivial ℝ ℝ q)))
        rw [hd_eq_fun]
        exact hFL_smooth
      contMDiff_invFun := by
        intro p
        have hloc := hreg ⟨p.1, p.2 (1 : ℝ)⟩
        have hfp : FL ⟨p.1, p.2 (1 : ℝ)⟩ = p := by
          rw [← hd_eq_fun]
          refine TotalSpace.ext rfl (heq_of_eq ?_)
          refine ContinuousLinearMap.ext fun x => ?_
          let pR : ℝ →L[ℝ] ℝ := p.2
          let xR : ℝ := x
          change pR 1 * xR = pR xR
          rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
        have hcd := hloc.contMDiffAt_localInverse
        rw [hfp] at hcd
        have heq : (fun q : TotalSpace (ℝ →L[ℝ] ℝ)
            (fun r : ℝ => TangentSpace (𝓘(ℝ, ℝ)) r →L[ℝ] Trivial ℝ ℝ r) =>
            (⟨q.1, q.2 (1 : ℝ)⟩ : TangentBundle (𝓘(ℝ, ℝ)) ℝ)) =ᶠ[nhds p]
            hloc.localInverse := by
          have hr := hloc.localInverse_eventuallyEq_right
          rw [hfp] at hr
          filter_upwards [hr] with q hq
          let v0 : TangentBundle (𝓘(ℝ, ℝ)) ℝ := hloc.localInverse q
          let r : ℝ := v0.2
          have hq_eq : (⟨v0.1, r • ContinuousLinearMap.id ℝ ℝ⟩ :
              TotalSpace (ℝ →L[ℝ] ℝ)
                (fun s : ℝ => TangentSpace (𝓘(ℝ, ℝ)) s →L[ℝ] Trivial ℝ ℝ s)) = q := by
            have hq' : FL v0 = q := hq
            rw [← hq', ← hd_eq_fun]
          change (⟨q.1, q.2 (1 : ℝ)⟩ : TangentBundle (𝓘(ℝ, ℝ)) ℝ) = v0
          rw [← hq_eq]
          refine TotalSpace.ext rfl (heq_of_eq ?_)
          change r * (1 : ℝ) = r
          ring
        exact hcd.congr_of_eventuallyEq heq }
  have hd_eq : (d : _ → _) = FL := by
    funext ⟨q, v⟩
    exact TotalSpace.ext rfl (heq_of_eq (hFL_snd q v).symm)
  rcases hhyper d hd_eq with ⟨_hH_smooth, _hFH, hL_dual⟩
  have hFL03_val : ((FL ⟨0, (3 : ℝ)⟩).2 (3 : ℝ) : ℝ) = 9 := by
    have h := congrArg (fun f : ℝ →L[ℝ] ℝ => f (3 : ℝ)) (hFL_snd 0 3)
    change ((FL ⟨0, (3 : ℝ)⟩).2 (3 : ℝ) : ℝ) = (3 : ℝ) * (3 : ℝ) at h
    linarith
  refine ⟨energy ∘ d.symm, ?_, ?_, ?_, hL_dual⟩
  · have h := congrArg (fun f : ℝ →L[ℝ] ℝ => f (1 : ℝ)) (hFL_snd 0 3)
    change ((FL ⟨0, (3 : ℝ)⟩).2 (1 : ℝ) : ℝ) = (3 : ℝ) * (1 : ℝ) at h
    change ((FL ⟨0, (3 : ℝ)⟩).2 (1 : ℝ) : ℝ) = 3
    linarith
  · change ((FL ⟨0, (3 : ℝ)⟩).2 (3 : ℝ) : ℝ) - (1 / 2 : ℝ) * (3 : ℝ) ^ 2 = 9 / 2
    rw [hFL03_val]
    norm_num
  · change energy (d.symm ⟨0, (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ⟩) = 9 / 2
    have hsymm : d.symm ⟨0, (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ⟩ = ⟨0, (3 : ℝ)⟩ := by
      refine TotalSpace.ext rfl (heq_of_eq ?_)
      change (3 : ℝ) * (1 : ℝ) = (3 : ℝ)
      ring
    rw [hsymm]
    change ((FL ⟨0, (3 : ℝ)⟩).2 (3 : ℝ) : ℝ) - (1 / 2 : ℝ) * (3 : ℝ) ^ 2 = 9 / 2
    rw [hFL03_val]
    norm_num

/-- Genuine negative boundary test: for the degenerate Lagrangian `L(q, v) = 0` on `Q = ℝ`,
all hypotheses of `legendreTransform_hyperregular` hold (`n = 1 ≥ 1`, `finrank ℝ ℝ = 1`,
`ContMDiff ∞ L`), yet the fiber Hessian vanishes identically, so `FL` is NOT a local
diffeomorphism (regularity fails) and `ωL` is NOT symplectic (nondegeneracy fails). -/
example :
    let L : TangentBundle (𝓘(ℝ, ℝ)) ℝ → ℝ := fun _ => 0
    let FL : TangentBundle (𝓘(ℝ, ℝ)) ℝ →
        TotalSpace (ℝ →L[ℝ] ℝ) (fun q : ℝ => TangentSpace (𝓘(ℝ, ℝ)) q →L[ℝ] Trivial ℝ ℝ q) :=
      fun v => ⟨v.proj, fderiv ℝ (fun w : TangentSpace (𝓘(ℝ, ℝ)) v.proj => L ⟨v.proj, w⟩) v.2⟩
    let θ₀ : (p : TotalSpace (ℝ →L[ℝ] ℝ)
        (fun q : ℝ => TangentSpace (𝓘(ℝ, ℝ)) q →L[ℝ] Trivial ℝ ℝ q)) →
        ContinuousAlternatingMap ℝ (TangentSpace IC1 p) ℝ (Fin 1) :=
      fun p => ContinuousAlternatingMap.ofSubsingleton ℝ _ _ (0 : Fin 1)
        (p.2.comp (mfderiv IC1 (𝓘(ℝ, ℝ)) (fun z => z.proj) p))
    let ω₀ := fun p => -WantedExt.Physics.legendreExteriorDerivative IC1 θ₀ p
    let ωL := fun v => (ω₀ (FL v)).compContinuousLinearMap (mfderiv IT1 IC1 FL v)
    ¬ IsLocalDiffeomorph IT1 IC1 ∞ FL ∧
    ¬ WantedExt.Physics.legendreSymplecticForm IT1 ωL := by
  intro L FL θ₀ ω₀ ωL
  have hL : ContMDiff IT1 𝓘(ℝ, ℝ) ∞ L := contMDiff_const
  have hres := WantedExt.Physics.legendreTransform_hyperregular
    (n := 1) (hn := le_refl 1) (hdim := Module.finrank_self ℝ)
    (Q := ℝ) (L := L) hL
  dsimp only at hres
  rcases hres with ⟨hFL_smooth, _hFL_proj, _hFL_def, hFL_chart, _hE_smooth, _hθ₀_smooth,
    _hω₀_symp, _hforms_chart, _hθL_smooth, _hωL_smooth, _hωL_eq, hreg_iff, _hreg_symp, _hhyper⟩
  refine ⟨?_, ?_⟩
  · -- Regularity fails because the fiber Hessian at (0, 0) is 0, which is not surjective
    rw [hreg_iff]
    intro hall
    have hbij : Function.Bijective
        (fderiv ℝ (fun u : ℝ => fderiv ℝ (fun _ : ℝ => (0 : ℝ)) u) (0 : ℝ)) := hall 0 0
    have hfun : (fun u : ℝ => fderiv ℝ (fun _ : ℝ => (0 : ℝ)) u) =
        fun _ : ℝ => (0 : ℝ →L[ℝ] ℝ) := by
      funext u
      exact fderiv_const_apply (0 : ℝ)
    rw [hfun, fderiv_const_apply] at hbij
    rcases hbij.2 (ContinuousLinearMap.id ℝ ℝ) with ⟨u, hu⟩
    have h1 := congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) hu
    simp at h1
  · -- Symplectic nondegeneracy fails: vertical vector (0, 1) is in the kernel of mfderiv FL,
    -- hence in the kernel of ωL = FL^* ω₀
    intro hsymp
    let x₀ : TangentBundle (𝓘(ℝ, ℝ)) ℝ := ⟨0, (0 : ℝ)⟩
    have hnondeg := hsymp.2.2 x₀ ((0, 1) : ℝ × ℝ)
    have hzero : ∀ w : TangentSpace IT1 x₀,
        ωL x₀ ![((0, 1) : ℝ × ℝ), w] = 0 := fun w => by
      change (ω₀ (FL x₀)) (mfderiv IT1 IC1 FL x₀ ∘ ![((0, 1) : ℝ × ℝ), w]) = 0
      have hmf : mfderiv IT1 IC1 FL x₀ ((0, 1) : ℝ × ℝ) = 0 := by
        have hfl_eq : writtenInExtChartAt IT1 IC1 x₀ FL =ᶠ[nhds (extChartAt IT1 x₀ x₀)]
            fun p : ℝ × ℝ => (p.1, (0 : ℝ →L[ℝ] ℝ)) := by
          filter_upwards [extChartAt_target_mem_nhds (I := IT1) x₀] with p hp_mem
          have hp := hFL_chart x₀ p hp_mem
          have h0 : fderiv ℝ (fun w : ℝ => L ((extChartAt IT1 x₀).symm (p.1, w))) p.2 = 0 := by
            change fderiv ℝ (fun _ : ℝ => (0 : ℝ)) p.2 = 0
            simp
          rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, hp, h0]
        have hmd : MDifferentiableAt IT1 IC1 FL x₀ :=
          (hFL_smooth x₀).mdifferentiableAt (by simp)
        have hval : mfderiv IT1 IC1 FL x₀ ((0, 1) : TangentSpace IT1 x₀) =
            (fderivWithin ℝ (writtenInExtChartAt IT1 IC1 x₀ FL)
              (Set.range IT1) (extChartAt IT1 x₀ x₀)) (0, 1) := by
          simp only [mfderiv, hmd, ↓reduceIte]
          rfl
        rw [hval, ModelWithCorners.range_eq_univ, fderivWithin_univ, hfl_eq.fderiv_eq]
        have hfd : HasFDerivAt (fun p : ℝ × ℝ => (p.1, (0 : ℝ →L[ℝ] ℝ)))
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) (extChartAt IT1 x₀ x₀) :=
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.prodMk (hasFDerivAt_const _ _)
        rw [hfd.fderiv]
        simp
        rfl
      exact (ω₀ (FL x₀)).map_coord_zero (0 : Fin 2) (by simp [hmf])
    have hcontra := hnondeg hzero
    have h1 : (1 : ℝ) = 0 := congrArg Prod.snd hcontra
    exact one_ne_zero h1

end DomainsTest.Physics.LegendreTransformComplete
