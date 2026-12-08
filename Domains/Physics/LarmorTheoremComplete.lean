/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Larmor's theorem -/

open Set
open scoped Matrix InnerProductSpace

namespace WantedExt.Physics

/-- The rotation `x ↦ exp(t[ω]×) x` of Euclidean three-space, where `[ω]× y = ω × y`. -/
public noncomputable def larmorRotation (ω : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (NormedSpace.exp (t • LinearMap.toMatrix'
      (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) ω))) *ᵥ
        (EuclideanSpace.equiv (Fin 3) ℝ) x)

section Helpers

open scoped Matrix.Norms.Operator

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private noncomputable def crossE (x y : E3) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) x)
      ((EuclideanSpace.equiv (Fin 3) ℝ) y))

private noncomputable def skewMat (ω : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) ω))

private noncomputable def rotMat (ω : E3) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  NormedSpace.exp (t • skewMat ω)

private lemma skewMat_smul (c : ℝ) (ω : E3) : skewMat (c • ω) = c • skewMat ω := by
  simp only [skewMat, map_smul]

private lemma skewMat_mulVec (ω x : E3) :
    skewMat ω *ᵥ (EuclideanSpace.equiv (Fin 3) ℝ) x =
      (EuclideanSpace.equiv (Fin 3) ℝ) (crossE ω x) := by
  simp only [skewMat, crossE, LinearMap.toMatrix'_mulVec, ContinuousLinearEquiv.apply_symm_apply]

private lemma rotMat_smul (c t : ℝ) (ω : E3) : rotMat (c • ω) t = rotMat ω (t * c) := by
  simp only [rotMat, skewMat_smul, smul_smul]

private lemma larmorRotation_smul (c t : ℝ) (ω x : E3) :
    larmorRotation (c • ω) t x = larmorRotation ω (t * c) x := by
  simp only [larmorRotation]
  have h := rotMat_smul c t ω
  simpa only [rotMat, skewMat] using congrArg
    (fun M => (EuclideanSpace.equiv (Fin 3) ℝ).symm (M *ᵥ (EuclideanSpace.equiv (Fin 3) ℝ) x)) h

private lemma rotMat_add (ω : E3) (s t : ℝ) :
    rotMat ω (s + t) = rotMat ω s * rotMat ω t := by
  simp only [rotMat, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl (skewMat ω)).smul_left s).smul_right t)

private lemma rotMat_zero (ω : E3) : rotMat ω 0 = 1 := by
  simp only [rotMat, zero_smul, NormedSpace.exp_zero]

private lemma rotMat_mul_neg (ω : E3) (t : ℝ) : rotMat ω (-t) * rotMat ω t = 1 := by
  rw [← rotMat_add, neg_add_cancel, rotMat_zero]

private lemma rotMat_mulVec_injective (ω : E3) (t : ℝ) :
    Function.Injective (fun v : Fin 3 → ℝ => rotMat ω t *ᵥ v) := by
  intro u v huv
  have h := congrArg (fun w => rotMat ω (-t) *ᵥ w) huv
  simpa only [Matrix.mulVec_mulVec, rotMat_mul_neg, Matrix.one_mulVec] using h

private lemma commute_rotMat_skewMat (ω : E3) (t : ℝ) :
    Commute (rotMat ω t) (skewMat ω) := by
  have hcomm : Commute (t • skewMat ω) (skewMat ω) := Commute.smul_left rfl t
  exact hcomm.exp_left

private noncomputable def mulVecCLM :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
      map_add' := fun M N => by
        ext v i
        simp
      map_smul' := fun c M => by
        ext v i
        simp }

private lemma hasDerivAt_rotMat_mulVec (ω : E3) {u : ℝ → (Fin 3 → ℝ)} {u' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => rotMat ω s *ᵥ u s)
      (rotMat ω t *ᵥ (skewMat ω *ᵥ u t + u')) t := by
  have hM := mulVecCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const (skewMat ω) t)
  have h := hM.clm_apply hu
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, rotMat, Matrix.mulVec_add, Matrix.mulVec_mulVec]
    rfl

private lemma crossE_anticomm (x y : E3) : crossE x y = -crossE y x := by
  ext i
  fin_cases i <;>
    simp [crossE, crossProduct, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

private lemma crossE_smul_left (c : ℝ) (x y : E3) : crossE (c • x) y = c • crossE x y := by
  simp only [crossE, map_smul, LinearMap.smul_apply]

private lemma crossE_smul_right (c : ℝ) (x y : E3) : crossE x (c • y) = c • crossE x y := by
  simp only [crossE, map_smul]

private lemma crossE_zero_left (y : E3) : crossE 0 y = 0 := by
  simp only [crossE, map_zero, LinearMap.zero_apply]

private lemma crossE_bac_cab (a x : E3) :
    crossE a (crossE a x) = ⟪a, x⟫_ℝ • a - (‖a‖ ^ 2) • x := by
  ext i
  fin_cases i <;>
    simp [crossE, crossProduct, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ring

private lemma orthogonalProjectionOnto_span_singleton (B x : E3) (hB : B ≠ 0) :
    (Submodule.span ℝ {B}).orthogonalProjectionOnto x = (⟪B, x⟫_ℝ / ‖B‖ ^ 2) • B := by
  have hmem : (⟪B, x⟫_ℝ / ‖B‖ ^ 2) • B ∈ Submodule.span ℝ {B} :=
    Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have horth : x - (⟪B, x⟫_ℝ / ‖B‖ ^ 2) • B ∈ (Submodule.span ℝ {B})ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    rw [inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
      real_inner_self_eq_norm_sq]
    have hnorm : ‖B‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hB)
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hnorm]
    ring
  have hself : ((Submodule.span ℝ {B}).orthogonalProjectionOnto ((⟪B, x⟫_ℝ / ‖B‖ ^ 2) • B) : E3) =
      (⟪B, x⟫_ℝ / ‖B‖ ^ 2) • B :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨_, hmem⟩)
  have hzero : (Submodule.span ℝ {B}).orthogonalProjectionOnto
      (x - (⟪B, x⟫_ℝ / ‖B‖ ^ 2) • B) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr horth
  rw [map_sub, sub_eq_zero] at hzero
  rw [congrArg Subtype.val hzero, hself]

private lemma crossE_double_eq_perp (B x : E3) :
    crossE B (crossE B x) =
      (-(‖B‖ ^ 2)) • (x - (Submodule.span ℝ {B}).orthogonalProjectionOnto x) := by
  by_cases hB : B = 0
  · subst hB
    simp [crossE_zero_left]
  · rw [crossE_bac_cab, orthogonalProjectionOnto_span_singleton B x hB, smul_sub, smul_smul]
    have hnorm : ‖B‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hB)
    have hcoeff : -(‖B‖ ^ 2) * (⟪B, x⟫_ℝ / ‖B‖ ^ 2) = -⟪B, x⟫_ℝ := by
      field_simp [hnorm]
    rw [hcoeff, neg_smul, neg_smul, sub_neg_eq_add, add_comm, sub_eq_add_neg]

end Helpers

/-- Larmor's theorem for a nonzero charge `q` of positive mass `m` in a constant magnetic
field `B` and a continuous, axially equivariant force on an open rotation-invariant domain `U`.
The ambient function `F` is used only on `U`. Rotations about `B` are parametrized by
`exp(θ[B]×)`; for `B = 0` this family is the identity and imposes no symmetry restriction.

On any open time domain `I`, `rRot` and its first derivative are differentiable; continuity
of the second derivative is not assumed. Set `ωL = -(q / (2 * m)) • B` and
`r(t) = exp(t[ωL]×) rRot(t)`. The laboratory Lorentz equation holds if and only if the
rotating trajectory satisfies the field-free equation plus `m ωL × (ωL × rRot)`.

The correction is `-m ‖ωL‖² rRot⊥`, points toward the field axis, vanishes on that axis,
and has magnitude `q² ‖B‖² ‖rRot⊥‖ / (4m)`. Here the perpendicular component is the
orthogonal-projection remainder for `ℝ B`, so at zero field it is the entire vector.
The correction combines outward centrifugal force with the inward magnetic force on the
frame's velocity. Under `B ↦ ε B` it scales exactly as `ε²` and has zero derivative at
`ε = 0`: this is the first-order field-free interpretation, with the quadratic correction
retained in the exact equation. The rotation frequency is `|q| ‖B‖ / (2m)`; for an electron
with `q = -qe`, its angular velocity is `(qe / (2m)) • B`.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume II, New Millennium Edition, Basic Books (2010), Section 34-5, Eqs. (34.18)–(34.22),
https://www.feynmanlectures.caltech.edu/II_34.html. This section gives the weak-field
cancellation for a central force; it does not derive the exact quadratic remainder or state
the extension to an arbitrary axially equivariant force on an open domain. -/
public theorem larmor_theorem {q m : ℝ} (hq : q ≠ 0) (hm : 0 < m)
    (B : EuclideanSpace ℝ (Fin 3)) (U : Set (EuclideanSpace ℝ (Fin 3)))
    (hU : IsOpen U)
    (hUrot : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x ∈ U →
      larmorRotation B θ x ∈ U)
    (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hF : ContinuousOn F U)
    (hFrot : ∀ (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)), x ∈ U →
      F (larmorRotation B θ x) = larmorRotation B θ (F x))
    (I : Set ℝ) (hI : IsOpen I)
    (rRot : ℝ → EuclideanSpace ℝ (Fin 3)) (hrRot : MapsTo rRot I U)
    (hrDiff : DifferentiableOn ℝ rRot I)
    (hrDiff₂ : DifferentiableOn ℝ (deriv rRot) I) :
    let cross : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun x y =>
      (EuclideanSpace.equiv (Fin 3) ℝ).symm
        (crossProduct ((EuclideanSpace.equiv (Fin 3) ℝ) x)
          ((EuclideanSpace.equiv (Fin 3) ℝ) y))
    let ωL := -(q / (2 * m)) • B
    let r : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => larmorRotation ωL t (rRot t)
    let perp : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x =>
      x - (Submodule.span ℝ {B}).orthogonalProjectionOnto x
    let correction : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) := fun b x =>
      let ω := -(q / (2 * m)) • b
      m • cross ω (cross ω x)
    let centrifugal : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x => -(m • cross ωL (cross ωL x))
    let frameMagnetic : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun x => q • cross (cross ωL x) B
    MapsTo r I U ∧ DifferentiableOn ℝ r I ∧ DifferentiableOn ℝ (deriv r) I ∧
    (∀ t ∈ I,
      (m • deriv (deriv r) t = F (r t) + q • cross (deriv r t) B ↔
        m • deriv (deriv rRot) t = F (rRot t) + correction B (rRot t))) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      correction B x = (-m * ‖ωL‖ ^ 2) • perp x ∧
      ‖correction B x‖ = q ^ 2 * ‖B‖ ^ 2 * ‖perp x‖ / (4 * m) ∧
      ⟪correction B x, perp x⟫_ℝ ≤ 0 ∧
      (correction B x = 0 ↔ B = 0 ∨ x ∈ Submodule.span ℝ {B}) ∧
      centrifugal x = (m * ‖ωL‖ ^ 2) • perp x ∧
      frameMagnetic x = (-2 * m * ‖ωL‖ ^ 2) • perp x ∧
      correction B x = centrifugal x + frameMagnetic x) ∧
    (∀ (ε : ℝ) (x : EuclideanSpace ℝ (Fin 3)),
      correction (ε • B) x = ε ^ 2 • correction B x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), correction 0 x = 0 ∧
      HasDerivAt (fun ε : ℝ => correction (ε • B) x) 0 0) ∧
    ‖ωL‖ = |q| * ‖B‖ / (2 * m) ∧
    (∀ qe : ℝ, 0 < qe → q = -qe → ωL = (qe / (2 * m)) • B) := by
  let _ := hU
  let _ := hF
  intro cross ωL r perp correction centrifugal frameMagnetic
  set e : E3 ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  set c : ℝ := -(q / (2 * m))
  have hc_ne : c ≠ 0 := by
    simp only [c, neg_ne_zero]
    exact div_ne_zero hq (by linarith)
  have hMaps : MapsTo r I U := by
    intro t ht
    change larmorRotation (c • B) t (rRot t) ∈ U
    rw [larmorRotation_smul]
    exact hUrot (t * c) (rRot t) (hrRot ht)
  -- First derivative of `r` on `I`.
  have hr_hasDeriv : ∀ t ∈ I,
      HasDerivAt r (e.symm (rotMat ωL t *ᵥ
        (skewMat ωL *ᵥ e (rRot t) + e (deriv rRot t)))) t := by
    intro t ht
    have hu : HasDerivAt (fun s => e (rRot s)) (e (deriv rRot t)) t :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hrDiff.differentiableAt (hI.mem_nhds ht)).hasDerivAt
    exact e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_rotMat_mulVec ωL hu)
  have hr_diff : DifferentiableOn ℝ r I := fun t ht =>
    (hr_hasDeriv t ht).differentiableAt.differentiableWithinAt
  have hr_deriv_eq : ∀ t ∈ I,
      deriv r t = e.symm (rotMat ωL t *ᵥ
        (skewMat ωL *ᵥ e (rRot t) + e (deriv rRot t))) := fun t ht =>
    (hr_hasDeriv t ht).deriv
  -- Second derivative of `r` on `I`.
  have hr_hasDeriv2 : ∀ t ∈ I,
      HasDerivAt (deriv r)
        (e.symm (rotMat ωL t *ᵥ
          (skewMat ωL *ᵥ (skewMat ωL *ᵥ e (rRot t) + e (deriv rRot t)) +
            (skewMat ωL *ᵥ e (deriv rRot t) + e (deriv (deriv rRot) t))))) t := by
    intro t ht
    have hA_clm : HasDerivAt (fun s => skewMat ωL *ᵥ e (rRot s))
        (skewMat ωL *ᵥ e (deriv rRot t)) t := by
      have hu : HasDerivAt (fun s => e (rRot s)) (e (deriv rRot t)) t :=
        e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
          (hrDiff.differentiableAt (hI.mem_nhds ht)).hasDerivAt
      exact (LinearMap.toContinuousLinearMap
        (Matrix.mulVecLin (skewMat ωL))).hasFDerivAt.comp_hasDerivAt t hu
    have hu2 : HasDerivAt (fun s => e (deriv rRot s)) (e (deriv (deriv rRot) t)) t :=
      e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hrDiff₂.differentiableAt (hI.mem_nhds ht)).hasDerivAt
    have hmain := e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_rotMat_mulVec ωL (HasDerivAt.add hA_clm hu2))
    have hev : deriv r =ᶠ[nhds t]
        fun s => e.symm (rotMat ωL s *ᵥ (skewMat ωL *ᵥ e (rRot s) + e (deriv rRot s))) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact hr_deriv_eq s hs
    exact hmain.congr_of_eventuallyEq hev
  have hr_diff2 : DifferentiableOn ℝ (deriv r) I := fun t ht =>
    (hr_hasDeriv2 t ht).differentiableAt.differentiableWithinAt
  -- Equivalence of laboratory and rotating equations of motion.
  have hEOM : ∀ t ∈ I,
      (m • deriv (deriv r) t = F (r t) + q • cross (deriv r t) B ↔
        m • deriv (deriv rRot) t = F (rRot t) + correction B (rRot t)) := by
    intro t ht
    have hF_rot : F (r t) = e.symm (rotMat ωL t *ᵥ e (F (rRot t))) := by
      change F (larmorRotation (c • B) t (rRot t)) = _
      rw [larmorRotation_smul, hFrot (t * c) (rRot t) (hrRot ht), ← larmorRotation_smul]
      rfl
    have hcommB : Commute (rotMat ωL t) (skewMat B) := by
      have hcomm : Commute (t • skewMat ωL) (skewMat B) := by
        change Commute (t • skewMat (c • B)) (skewMat B)
        rw [skewMat_smul]
        exact Commute.smul_left (Commute.smul_left rfl c) t
      exact hcomm.exp_left
    have hqL : (-q) • skewMat B = (2 * m) • skewMat ωL := by
      change (-q) • skewMat B = (2 * m) • skewMat (c • B)
      rw [skewMat_smul, smul_smul]
      congr 1
      dsimp only [c]
      field_simp [hm.ne']
    have hlor : q • cross (deriv r t) B =
        e.symm (rotMat ωL t *ᵥ
          ((2 * m) • (skewMat ωL *ᵥ (skewMat ωL *ᵥ e (rRot t) + e (deriv rRot t))))) := by
      have hcross_eq : cross (deriv r t) B = -crossE B (deriv r t) := crossE_anticomm _ _
      rw [hcross_eq, smul_neg, ← neg_smul]
      have hBmul : crossE B (deriv r t) = e.symm (skewMat B *ᵥ e (deriv r t)) := by
        rw [skewMat_mulVec, ContinuousLinearEquiv.symm_apply_apply]
      rw [hBmul, ← map_smul, hr_deriv_eq t ht, ContinuousLinearEquiv.apply_symm_apply,
        Matrix.mulVec_mulVec, ← hcommB.eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul,
        ← Matrix.smul_mulVec, hqL, Matrix.smul_mulVec]
    have hlhs : m • deriv (deriv r) t =
        e.symm (rotMat ωL t *ᵥ
          (m • (skewMat ωL *ᵥ (skewMat ωL *ᵥ e (rRot t) + e (deriv rRot t)) +
            (skewMat ωL *ᵥ e (deriv rRot t) + e (deriv (deriv rRot) t))))) := by
      rw [(hr_hasDeriv2 t ht).deriv, ← map_smul, ← Matrix.mulVec_smul]
    have hcorr : correction B (rRot t) =
        e.symm (m • (skewMat ωL *ᵥ (skewMat ωL *ᵥ e (rRot t)))) := by
      change m • crossE ωL (crossE ωL (rRot t)) = _
      rw [skewMat_mulVec, skewMat_mulVec, ← map_smul, ContinuousLinearEquiv.symm_apply_apply]
    rw [hlhs, hF_rot, hlor, ← map_add, ← Matrix.mulVec_add]
    constructor <;> intro h
    · have h1 := rotMat_mulVec_injective ωL t (e.symm.injective h)
      have h2 : m • e (deriv (deriv rRot) t) =
          e (F (rRot t)) + m • (skewMat ωL *ᵥ (skewMat ωL *ᵥ e (rRot t))) := by
        ext i
        have hi := congrFun h1 i
        simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, smul_eq_mul] at hi ⊢
        linarith
      apply e.injective
      rw [map_add, map_smul, hcorr, ContinuousLinearEquiv.apply_symm_apply]
      exact h2
    · apply congrArg e.symm
      apply congrArg (rotMat ωL t *ᵥ ·)
      have h2 : m • e (deriv (deriv rRot) t) =
          e (F (rRot t)) + m • (skewMat ωL *ᵥ (skewMat ωL *ᵥ e (rRot t))) := by
        have h' := congrArg e h
        rw [map_add, map_smul, hcorr, ContinuousLinearEquiv.apply_symm_apply] at h'
        exact h'
      ext i
      have hi := congrFun h2 i
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_add, smul_eq_mul] at hi ⊢
      linarith
  -- Norm of `ωL`.
  have hωL_norm : ‖ωL‖ = |q| * ‖B‖ / (2 * m) := by
    change ‖(-(q / (2 * m))) • B‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by linarith : 0 < 2 * m),
      div_mul_eq_mul_div]
  have hωL_norm_sq : ‖ωL‖ ^ 2 = c ^ 2 * ‖B‖ ^ 2 := by
    rw [hωL_norm]
    dsimp only [c]
    rw [div_pow, mul_pow, sq_abs, neg_sq, div_pow]
    ring
  -- Properties of `correction`, `centrifugal`, `frameMagnetic`.
  have hCorrProps : ∀ x : E3,
      correction B x = (-m * ‖ωL‖ ^ 2) • perp x ∧
      ‖correction B x‖ = q ^ 2 * ‖B‖ ^ 2 * ‖perp x‖ / (4 * m) ∧
      ⟪correction B x, perp x⟫_ℝ ≤ 0 ∧
      (correction B x = 0 ↔ B = 0 ∨ x ∈ Submodule.span ℝ {B}) ∧
      centrifugal x = (m * ‖ωL‖ ^ 2) • perp x ∧
      frameMagnetic x = (-2 * m * ‖ωL‖ ^ 2) • perp x ∧
      correction B x = centrifugal x + frameMagnetic x := by
    intro x
    have hcross_ωL : crossE ωL (crossE ωL x) = (-(‖ωL‖ ^ 2)) • perp x := by
      change crossE (c • B) (crossE (c • B) x) = _
      rw [crossE_smul_left, crossE_smul_left, crossE_smul_right, smul_smul,
        crossE_double_eq_perp, smul_smul]
      congr 1
      rw [hωL_norm_sq]
      ring
    have hcorr_eq : correction B x = (-m * ‖ωL‖ ^ 2) • perp x := by
      change m • crossE ωL (crossE ωL x) = _
      rw [hcross_ωL, smul_smul]
      congr 1
      ring
    have hcorr_norm : ‖correction B x‖ = q ^ 2 * ‖B‖ ^ 2 * ‖perp x‖ / (4 * m) := by
      rw [hcorr_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hm,
        abs_of_nonneg (sq_nonneg ‖ωL‖), hωL_norm]
      have hm' : m ≠ 0 := hm.ne'
      field_simp [hm']
      simp [sq_abs]
      ring
    have hcorr_inner : ⟪correction B x, perp x⟫_ℝ ≤ 0 := by
      rw [hcorr_eq, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have h1 : 0 ≤ m * ‖ωL‖ ^ 2 * ‖perp x‖ ^ 2 := by positivity
      linarith
    have hcorr_zero : correction B x = 0 ↔ B = 0 ∨ x ∈ Submodule.span ℝ {B} := by
      rw [hcorr_eq, smul_eq_zero]
      have hcoeff : -m * ‖ωL‖ ^ 2 = 0 ↔ B = 0 := by
        rw [mul_eq_zero, neg_eq_zero, or_iff_right hm.ne', sq_eq_zero_iff, norm_eq_zero]
        change c • B = 0 ↔ B = 0
        rw [smul_eq_zero, or_iff_right hc_ne]
      have hperp : perp x = 0 ↔ x ∈ Submodule.span ℝ {B} := by
        dsimp only [perp]
        rw [sub_eq_zero]
        constructor
        · intro hx
          rw [hx]
          exact Submodule.coe_mem ((Submodule.span ℝ {B}).orthogonalProjectionOnto x)
        · intro hx
          exact (congrArg Subtype.val
            (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩)).symm
      rw [hcoeff, hperp]
    have hcent : centrifugal x = (m * ‖ωL‖ ^ 2) • perp x := by
      change -(m • crossE ωL (crossE ωL x)) = _
      rw [hcross_ωL, smul_smul, ← neg_smul]
      congr 1
      ring
    have hframe : frameMagnetic x = (-2 * m * ‖ωL‖ ^ 2) • perp x := by
      change q • crossE (crossE (c • B) x) B = _
      rw [crossE_anticomm, smul_neg, crossE_smul_left, crossE_smul_right,
        crossE_double_eq_perp, smul_smul, smul_smul, ← neg_smul]
      congr 1
      rw [hωL_norm_sq]
      dsimp only [c]
      have hm' : m ≠ 0 := hm.ne'
      field_simp [hm']
    have hsum : correction B x = centrifugal x + frameMagnetic x := by
      rw [hcorr_eq, hcent, hframe, ← add_smul]
      congr 1
      ring
    exact ⟨hcorr_eq, hcorr_norm, hcorr_inner, hcorr_zero, hcent, hframe, hsum⟩
  -- Scaling of `correction` under `B ↦ ε • B`.
  have hScale : ∀ (ε : ℝ) (x : E3), correction (ε • B) x = ε ^ 2 • correction B x := by
    intro ε x
    change m • crossE (c • (ε • B)) (crossE (c • (ε • B)) x) =
      ε ^ 2 • (m • crossE (c • B) (crossE (c • B) x))
    rw [smul_comm c ε B, crossE_smul_left ε (c • B), crossE_smul_left ε (c • B),
      crossE_smul_right ε (c • B), smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  -- Vanishing and zero derivative at `ε = 0`.
  have hDerivZero : ∀ x : E3, correction 0 x = 0 ∧
      HasDerivAt (fun ε : ℝ => correction (ε • B) x) 0 0 := by
    intro x
    refine ⟨?_, ?_⟩
    · change m • crossE (c • (0 : E3)) (crossE (c • (0 : E3)) x) = 0
      simp [crossE_zero_left]
    · have hfn : (fun ε : ℝ => correction (ε • B) x) = fun ε : ℝ => ε ^ 2 • correction B x :=
        funext fun ε => hScale ε x
      rw [hfn]
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (correction B x)
  -- Electron sign convention.
  have hElec : ∀ qe : ℝ, 0 < qe → q = -qe → ωL = (qe / (2 * m)) • B := by
    intro qe _ hqe
    subst hqe
    dsimp only [ωL]
    rw [neg_div, neg_neg]
  exact ⟨hMaps, hr_diff, hr_diff2, hEOM, hCorrProps, hScale, hDerivZero, hωL_norm, hElec⟩

end WantedExt.Physics
