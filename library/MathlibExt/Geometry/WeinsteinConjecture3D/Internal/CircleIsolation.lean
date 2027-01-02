/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleIndexLower
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic

/-!
# Isolation of a critical circle

Use the imaginary part of the inner product with a fixed nonzero vector as a slice coordinate.
Adjoining this coordinate to the derivative makes its linearization injective.
-/

@[expose] public section

open Set Metric Filter Module
open scoped Topology ComplexConjugate ContDiff

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

private lemma isolated_in_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} {x : E} (hsm : ContDiffAt ℝ ∞ f x)
    (I : E →L[ℝ] ℝ) (hi : Function.Injective ((fderiv ℝ (fderiv ℝ f) x).prod I).toLinearMap) :
    ∀ᶠ y in 𝓝 x, fderiv ℝ f y = 0 → I y = 0 → y = x := by
  let D := fderiv ℝ (fderiv ℝ f) x
  let A := D.prod I
  obtain ⟨K, _, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hi
  have hD : HasFDerivAt (fderiv ℝ f) D x :=
    ((hsm.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).hasFDerivAt
  have hA : HasFDerivAt (fun y => (fderiv ℝ f y, I y)) A x := hD.prodMk I.hasFDerivAt
  have hh := hA.eventually_ne (c := (0, 0)) ⟨K, hK⟩
  rw [eventually_nhdsWithin_iff] at hh
  filter_upwards [hh] with y hy hd hI
  by_contra hn
  exact hy hn (Prod.ext hd hI)

/- At a critical point with nonzero second coordinate, assume the kernel of the Hessian is
contained in the tangent line to the circle orbit. If the invariant function is differentiable
and smooth near the point, every sufficiently close critical point at this level lies in the
same orbit. -/
private theorem critical_orbit_isolated {f : U × W → ℝ} {c : ℝ} {x : U × W}
    (hf : Differentiable ℝ f)
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    (hx : x ∈ critSet f c) (hsm : ContDiffAt ℝ ∞ f x) (hne : x.2 ≠ 0)
    (hker : ∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 → ∃ r : ℝ, v = r • ((0 : U), Complex.I • x.2)) :
    ∀ᶠ y in 𝓝 x, y ∈ critSet f c ↔ ∃ z : ℂ, ‖z‖ = 1 ∧ y = phaseMul z x := by
  suffices h : ∀ᶠ y in 𝓝 x, y ∈ critSet f c → ∃ z : ℂ, ‖z‖ = 1 ∧ y = phaseMul z x by
    filter_upwards [h] with y hy
    refine ⟨hy, ?_⟩
    rintro ⟨z, hz, rfl⟩
    exact phaseMul_mem_critSet hf hinv hz hx
  let L : U × W →L[ℝ] ℂ := ((innerSL ℂ x.2).restrictScalars ℝ).comp
    (ContinuousLinearMap.snd ℝ U W)
  have hL : L x = ((‖x.2‖ ^ 2 : ℝ) : ℂ) := by
    change inner ℂ x.2 x.2 = _
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hpos := sq_pos_of_pos (norm_pos_iff.mpr hne)
  let I := Complex.imCLM.comp L
  let D := fderiv ℝ (fderiv ℝ f) x
  let A := D.prod I
  have hi : Function.Injective A.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    obtain ⟨r, rfl⟩ := hker v (congrArg Prod.fst hv)
    have hh : I (r • ((0 : U), Complex.I • x.2)) = 0 := congrArg Prod.snd hv
    have hI : I (0, Complex.I • x.2) = ‖x.2‖ ^ 2 := by
      change (inner ℂ x.2 (Complex.I • x.2)).im = _
      rw [inner_smul_right]
      change (Complex.I * L x).im = _
      rw [hL, Complex.I_mul_im, Complex.ofReal_re]
    rw [map_smul, hI, smul_eq_mul] at hh
    rw [(mul_eq_zero.mp hh).resolve_right hpos.ne', zero_smul]
  have hrad := isolated_in_slice hsm I hi
  let p y := L y / (‖L y‖ : ℂ)
  have hn : L x ≠ 0 := by rw [hL]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have hp : ContinuousAt p x := L.continuous.continuousAt.div
    (Complex.continuous_ofReal.continuousAt.comp L.continuous.continuousAt.norm) (by simpa using hn)
  have hp1 : p x = 1 := by
    unfold p
    rw [hL, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      div_self (Complex.ofReal_ne_zero.mpr hpos.ne')]
  let y₀ y := phaseMul (conj (p y)) y
  have hy₀ : ContinuousAt y₀ x := continuousAt_fst.prodMk
    ((Complex.continuous_conj.continuousAt.comp hp).smul continuousAt_snd)
  have ht : Tendsto y₀ (𝓝 x) (𝓝 x) := by
    have hh : y₀ x = x := by simp [y₀, hp1, phaseMul]
    simpa only [hh] using (show Tendsto y₀ (𝓝 x) (𝓝 (y₀ x)) from hy₀)
  filter_upwards [L.continuous.continuousAt.eventually_ne hn, ht.eventually hrad] with y hny hy hc
  have hpy : ‖p y‖ = 1 := by simp [p, hny]
  have hyc : y₀ y ∈ critSet f c := phaseMul_mem_critSet hf hinv
    (by rw [RCLike.norm_conj, hpy]) hc
  have hIy : I (y₀ y) = 0 := by
    have he : L (y₀ y) = (‖L y‖ : ℂ) := by
      change inner ℂ x.2 (conj (p y) • y.2) = _
      rw [inner_smul_right]
      change conj (p y) * L y = _
      unfold p
      rw [map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
        div_eq_iff (by simpa using hny : (‖L y‖ : ℂ) ≠ 0), mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      ring
    change (L (y₀ y)).im = 0
    rw [he, Complex.ofReal_im]
  refine ⟨p y, hpy, ?_⟩
  have he := congrArg (phaseMul (p y)) (hy hyc.1 hIy)
  simpa only [y₀, phaseMul_phaseMul, mul_conj_self_of_norm hpy, phaseMul_one] using he

variable [MeasurableSpace U] [BorelSpace U]

/- To remove a transversely nondegenerate critical orbit it suffices to move the families
away from its centre. The separation from the other points of the orbit is automatic. -/
theorem removable_of_avoid_center {f : U × W → ℝ} {c H : ℝ} {k : ℕ} {x : U × W}
    (hf : Differentiable ℝ f)
    (hinv : ∀ u w, ∀ z : ℂ, ‖z‖ = 1 → f (u, z • w) = f (u, w))
    (hx : x ∈ critSet f c) (hsm : ContDiffAt ℝ ∞ f x) (hne : x.2 ≠ 0)
    (hker : ∀ v, fderiv ℝ (fderiv ℝ f) x v = 0 → ∃ r : ℝ, v = r • ((0 : U), Complex.I • x.2))
    (hmove : ∀ σ : ℝ, 0 < σ → ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ ε ∈ Ioo (0 : ℝ) δ, ∀ g : LevelFamily H k f (c + ε),
        ∃ h : LevelFamily H k f (c + 2 * ε),
          (∀ q ∈ h.P, ∃ p ∈ g.P, dist (h.g q) (g.g p) ≤ σ) ∧
          ∀ q ∈ h.P, ρ ≤ dist (h.g q) x) : LocallyRemovable H k f c x := by
  refine ⟨_, critical_orbit_isolated hf hinv hx hsm hne hker, ?_⟩
  intro σ hσ
  obtain ⟨ρ, hρ, δ, hδ, h⟩ := hmove σ hσ
  refine ⟨ρ, hρ, δ, hδ, ?_⟩
  intro ε hε g
  obtain ⟨a, ha, hsep⟩ := h ε hε g
  refine ⟨a, ha, ?_⟩
  rintro q hq y ⟨hy, hyc⟩
  obtain ⟨z, hz, rfl⟩ := hy.mp hyc
  have hz' : ‖conj z‖ = 1 := by rw [RCLike.norm_conj, hz]
  have h' := hsep _ (a.param.smul_mem q hq _ hz')
  rw [a.family.equivariant q hq _ hz'] at h'
  change ρ ≤ dist (phaseMul (conj z) (a.g q)) x at h'
  have he : phaseMul (conj z) (phaseMul z x) = x := by
    rw [phaseMul_phaseMul, conj_mul_self_of_norm hz, phaseMul_one]
  rw [← he, dist_eq_norm, phaseMul_sub, norm_phaseMul hz', ← dist_eq_norm] at h'
  exact h'

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
