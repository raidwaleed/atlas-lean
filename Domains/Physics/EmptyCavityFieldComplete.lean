/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The electric field vanishes in an empty cavity of a conductor -/

open Set InnerProductSpace
open scoped Topology

namespace WantedExt.Physics

section Helpers

open scoped Laplacian

private lemma deriv_deriv_nonpos_of_isLocalMax {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) (hmax : IsLocalMax g 0) :
    deriv (deriv g) 0 ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hd1 : HasDerivAt g (deriv g 0) 0 :=
    (hg.differentiableAt (by norm_num)).hasDerivAt
  have h0 : deriv g 0 = 0 := hmax.deriv_eq_zero
  have hg' : ContDiffAt ℝ 1 (deriv g) 0 := by
    have h1 := hg.fderiv_right (m := 1) (by norm_num)
    have heq : (fun t => fderiv ℝ g t 1) = deriv g := by
      funext t
      simp [fderiv_eq_smul_deriv]
    rw [← heq]
    exact h1.clm_apply contDiffAt_const
  have hd2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    (hg'.differentiableAt one_ne_zero).hasDerivAt
  have htend := hasDerivAt_iff_tendsto_slope_zero.mp hd2
  have hev_pos : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ • (deriv g (0 + t) - deriv g 0) :=
    htend.eventually (lt_mem_nhds hpos)
  have hev_diff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ g t := by
    have h1 : ContDiffAt ℝ 1 g 0 := hg.of_le (by norm_num)
    rcases h1.eventually (by norm_num) with h
    filter_upwards [h] with t ht
    exact ht.differentiableAt one_ne_zero
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  rcases hev_pos with ⟨δ₁, hδ₁, hpos₁⟩
  rw [Metric.eventually_nhds_iff] at hev_diff
  rcases hev_diff with ⟨δ₂, hδ₂, hdiff₂⟩
  rw [IsLocalMax, IsMaxFilter, Metric.eventually_nhds_iff] at hmax
  rcases hmax with ⟨δ₃, hδ₃, hmax₃⟩
  let δ : ℝ := min (min δ₁ δ₂) δ₃ / 2
  have hδ_pos : 0 < δ := by positivity
  have hδ1 : δ < δ₁ := by
    have : min (min δ₁ δ₂) δ₃ ≤ δ₁ := le_trans (min_le_left _ _) (min_le_left _ _)
    dsimp only [δ]; linarith
  have hδ2 : δ < δ₂ := by
    have : min (min δ₁ δ₂) δ₃ ≤ δ₂ := le_trans (min_le_left _ _) (min_le_right _ _)
    dsimp only [δ]; linarith
  have hδ3 : δ < δ₃ := by
    have : min (min δ₁ δ₂) δ₃ ≤ δ₃ := min_le_right _ _
    dsimp only [δ]; linarith
  have hcont : ContinuousOn g (Icc 0 δ) := by
    intro t ht
    have ht2 : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hδ2
    exact (hdiff₂ ht2).continuousAt.continuousWithinAt
  have hdiff_on : ∀ t ∈ Ioo 0 δ, HasDerivAt g (deriv g t) t := by
    intro t ht
    have ht2 : dist t 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1.le]
      exact lt_trans ht.2 hδ2
    exact (hdiff₂ ht2).hasDerivAt
  rcases exists_hasDerivAt_eq_slope g (deriv g) hδ_pos hcont hdiff_on with ⟨c, hc, hslope⟩
  have hc1 : dist c 0 < δ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1.le]
    exact lt_trans hc.2 hδ1
  have hderiv_pos : 0 < deriv g c := by
    have hp := hpos₁ hc1 hc.1.ne'
    rw [zero_add, h0, sub_zero, smul_eq_mul] at hp
    have hc_pos : 0 < c := hc.1
    nlinarith [inv_pos.mpr hc_pos, mul_inv_cancel₀ hc_pos.ne']
  have hgt : g 0 < g δ := by
    have : 0 < (g δ - g 0) / (δ - 0) := by linarith
    rw [sub_zero, div_pos_iff_of_pos_right hδ_pos] at this
    linarith
  have hle : g δ ≤ g 0 := hmax₃ (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hδ_pos.le]
    exact hδ3)
  linarith

private lemma deriv_deriv_line_eq_iteratedFDeriv_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    deriv (deriv (fun t : ℝ => f (x + t • v))) 0 = iteratedFDeriv ℝ 2 f x ![v, v] := by
  let γ : ℝ → E := fun t => x + t • v
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    have h := ((hasDerivAt_id t).smul_const v).const_add x
    simpa [γ] using h
  have hγ_cont : Continuous γ := by fun_prop
  have hf_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := by
    have h1 : ContDiffAt ℝ 1 f x := hf.of_le (by norm_num)
    filter_upwards [h1.eventually (by norm_num)] with y hy
    exact hy.differentiableAt one_ne_zero
  have hderiv_ev : (fun t : ℝ => deriv (fun s : ℝ => f (γ s)) t) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ => fderiv ℝ f (γ t) v) := by
    have hγ0 : γ 0 = x := by simp [γ]
    filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hf_ev)] with t ht
    exact ((ht.hasFDerivAt).comp_hasDerivAt t (hγ_deriv t)).deriv
  have hderiv_eq : deriv (deriv (fun s : ℝ => f (γ s))) 0 =
      deriv (fun t : ℝ => fderiv ℝ f (γ t) v) 0 :=
    hderiv_ev.deriv_eq
  rw [hderiv_eq]
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun t : ℝ => fderiv ℝ f (γ t) v)
      ((fderiv ℝ (fderiv ℝ f) x v) v) 0 := by
    have hγ0 : γ 0 = x := by simp [γ]
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ f (γ t)) (fderiv ℝ (fderiv ℝ f) x v) 0 := by
      have h := (hγ0.symm ▸ hf'.hasFDerivAt).comp_hasDerivAt 0 (hγ_deriv 0)
      rw [hγ0] at h
      exact h
    simpa using h1.clm_apply (hasDerivAt_const 0 v)
  rw [hcomp.deriv]
  simp [iteratedFDeriv_two_apply]

private lemma laplacian_nonpos_of_isLocalMax {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hf : ContDiffAt ℝ 2 f x) (hmax : IsLocalMax f x) :
    Δ f x ≤ 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hlap : Δ f x = ∑ i : Fin 3, iteratedFDeriv ℝ 2 f x ![b i, b i] := by
    simpa using congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (f := f) b) x
  rw [hlap]
  refine Finset.sum_nonpos fun i _ => ?_
  rw [← deriv_deriv_line_eq_iteratedFDeriv_two hf (b i)]
  have hg_cd : ContDiffAt ℝ 2 (fun t : ℝ => f (x + t • b i)) 0 := by
    have hline : ContDiffAt ℝ 2 (fun t : ℝ => x + t • b i) 0 := by fun_prop
    have h0 : x + (0 : ℝ) • b i = x := by simp
    exact (h0.symm ▸ hf).comp (0 : ℝ) hline
  have hg_max : IsLocalMax (fun t : ℝ => f (x + t • b i)) 0 := by
    have hcont : ContinuousAt (fun t : ℝ => x + t • b i) 0 := by fun_prop
    have h0 : x + (0 : ℝ) • b i = x := by simp
    exact IsMaxFilter.comp_of_tendsto (h0.symm ▸ hmax) hcont.tendsto
  exact deriv_deriv_nonpos_of_isLocalMax hg_cd hg_max

private lemma laplacian_norm_sq_three (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) x = 6 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hcd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) x :=
    (contDiff_norm_sq ℝ).contDiffAt
  have hlap : Δ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) x =
      ∑ i : Fin 3, iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) x
        ![b i, b i] := by
    simpa using congrFun
      (laplacian_eq_iteratedFDeriv_orthonormalBasis
        (f := fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) b) x
  rw [hlap]
  have hterm : ∀ i : Fin 3,
      iteratedFDeriv ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) x ![b i, b i] = 2 := by
    intro i
    rw [← deriv_deriv_line_eq_iteratedFDeriv_two hcd (b i)]
    have hline : (fun t : ℝ => ‖x + t • b i‖ ^ 2) =
        fun t : ℝ => ‖x‖ ^ 2 + 2 * inner ℝ x (b i) * t + t ^ 2 := by
      funext t
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one,
        inner_smul_right, sq_abs]
      ring
    rw [hline]
    have hd1 : deriv (fun t : ℝ => ‖x‖ ^ 2 + 2 * inner ℝ x (b i) * t + t ^ 2) =
        fun t : ℝ => 2 * inner ℝ x (b i) + 2 * t := by
      funext t
      have h : HasDerivAt (fun s : ℝ => ‖x‖ ^ 2 + 2 * inner ℝ x (b i) * s + s ^ 2)
          (0 + 2 * inner ℝ x (b i) * 1 + 2 * t ^ (2 - 1)) t :=
        ((hasDerivAt_const t _).add ((hasDerivAt_id t).const_mul _)).add (hasDerivAt_pow 2 t)
      simpa using h.deriv
    rw [hd1]
    have hd2 : HasDerivAt (fun t : ℝ => 2 * inner ℝ x (b i) + 2 * t) (0 + 2 * 1) 0 :=
      (hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
    rw [hd2.deriv]
    ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private lemma harmonic_le_of_frontier_le (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U) (hne : U.Nonempty) (hb : Bornology.IsBounded U)
    (u : EuclideanSpace ℝ (Fin 3) → ℝ) (hc : ContinuousOn u (closure U))
    (hu : HarmonicOnNhd u U) (M : ℝ) (hM : ∀ x ∈ frontier U, u x ≤ M) :
    ∀ x ∈ closure U, u x ≤ M := by
  have hcomp : IsCompact (closure U) := hb.isCompact_closure
  rcases hb.subset_closedBall 0 with ⟨R, hR⟩
  have hR_cl : ∀ x ∈ closure U, ‖x‖ ≤ max R 0 := by
    intro x hx
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (max R 0) :=
      closure_minimal (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))
        Metric.isClosed_closedBall hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  let R' := max R 0
  have hR'_nonneg : 0 ≤ R' := le_max_right R 0
  have hle_eps : ∀ ε : ℝ, 0 < ε → ∀ x ∈ closure U, u x ≤ M + ε * R' ^ 2 := by
    intro ε hε x hx
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => u y + ε * ‖y‖ ^ 2
    have hw_cont : ContinuousOn w (closure U) :=
      hc.add (continuousOn_const.mul (continuous_norm.pow 2).continuousOn)
    rcases hcomp.exists_isMaxOn hne.closure hw_cont with ⟨x₀, hx₀_cl, hx₀_max⟩
    have hx₀_notU : x₀ ∉ U := by
      intro hx₀_U
      have hloc : IsLocalMax w x₀ :=
        hx₀_max.isLocalMax (Filter.mem_of_superset (hU.mem_nhds hx₀_U) subset_closure)
      have hu_cd : ContDiffAt ℝ 2 u x₀ := (hu x₀ hx₀_U).1
      have hns_cd : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) x₀ :=
        (contDiff_norm_sq ℝ).contDiffAt
      have hw_cd : ContDiffAt ℝ 2 w x₀ := hu_cd.add (contDiffAt_const.mul hns_cd)
      have hlap_le : Δ w x₀ ≤ 0 := laplacian_nonpos_of_isLocalMax hw_cd hloc
      have hlap_eq : Δ w x₀ = 6 * ε := by
        have h1 : Δ w x₀ = Δ u x₀ + Δ (fun y : EuclideanSpace ℝ (Fin 3) => ε * ‖y‖ ^ 2) x₀ :=
          hu_cd.laplacian_add (contDiffAt_const.mul hns_cd)
        have h2 : Δ (fun y : EuclideanSpace ℝ (Fin 3) => ε * ‖y‖ ^ 2) x₀ =
            ε * Δ (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖ ^ 2) x₀ :=
          laplacian_smul ε hns_cd
        have hu0 : Δ u x₀ = 0 := (hu x₀ hx₀_U).2.self_of_nhds
        rw [h1, h2, hu0, laplacian_norm_sq_three x₀]
        ring
      linarith
    have hx₀_fr : x₀ ∈ frontier U := ⟨hx₀_cl, by rwa [hU.interior_eq]⟩
    have hwx : w x ≤ w x₀ := hx₀_max hx
    have hnorm0 : ‖x₀‖ ^ 2 ≤ R' ^ 2 := by
      nlinarith [norm_nonneg x₀, hR_cl x₀ hx₀_cl]
    have hux : u x ≤ w x := by
      dsimp only [w]
      nlinarith [sq_nonneg ‖x‖]
    have hwx0 : w x₀ ≤ M + ε * R' ^ 2 := by
      dsimp only [w]
      nlinarith [hM x₀ hx₀_fr]
    linarith
  intro x hx
  by_contra hgt
  push Not at hgt
  let ε : ℝ := (u x - M) / (2 * (R' ^ 2 + 1))
  have hden : 0 < 2 * (R' ^ 2 + 1) := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hgt) hden
  have hbound := hle_eps ε hε x hx
  have hlt : ε * R' ^ 2 < u x - M := by
    have h1 : ε * (R' ^ 2 + 1) = (u x - M) / 2 := by
      dsimp only [ε]
      field_simp [hden.ne']
    nlinarith
  linarith

end Helpers

/-- Let `U ⊆ ℝ³`, with the Euclidean structure, be a nonempty bounded open set (the cavity), and let
`φ` be continuous on the closure of `U` and harmonic on `U` (`HarmonicOnNhd φ U`, so there is no
charge in the cavity). If `φ = V` is constant on the boundary `frontier U` (the inner surface of a
conductor in electrostatic equilibrium is an equipotential), then `φ = V` on the whole closure of
`U`, and the field `E = -∇φ`, with `∇φ = gradient φ`, vanishes on `U`.

No connectedness of `U` and no regularity of its boundary is needed; the conductor's outer surface
and any external charges enter only through the constant `V`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Section 5-10. -/
public theorem electricField_vanishes_in_emptyCavity (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U) (hne : U.Nonempty) (hb : Bornology.IsBounded U)
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (hc : ContinuousOn φ (closure U))
    (hφ : HarmonicOnNhd φ U) (V : ℝ) (hV : ∀ x ∈ frontier U, φ x = V) :
    (∀ x ∈ closure U, φ x = V) ∧ ∀ x ∈ U, -gradient φ x = 0 := by
  have hle : ∀ x ∈ closure U, φ x ≤ V :=
    harmonic_le_of_frontier_le U hU hne hb φ hc hφ V (fun x hx => (hV x hx).le)
  have hge : ∀ x ∈ closure U, V ≤ φ x := by
    have hneg := harmonic_le_of_frontier_le U hU hne hb (-φ) hc.neg hφ.neg (-V)
      (fun x hx => by simp [hV x hx])
    intro x hx
    have := hneg x hx
    simpa using this
  have hconst : ∀ x ∈ closure U, φ x = V := fun x hx => le_antisymm (hle x hx) (hge x hx)
  refine ⟨hconst, fun x hx => ?_⟩
  have hev : φ =ᶠ[𝓝 x] Function.const _ V := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hconst y (subset_closure hy)
  rw [hev.gradient_eq, gradient_const, neg_zero]

end WantedExt.Physics
