/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# The angular form of a homogeneous complex graph

Let `η` map `ℝ ^ (n + 1)` to itself, be smooth off zero, and satisfy `η (r • x) = r • η x` for `r >
0` and `x ≠ 0`. Its value at zero is arbitrary. For `t > 0` and unit `θ`, the map `Φ(t, θ) = η(t θ)
+ i t θ` parametrizes the graph `{η(x) + i x : x ≠ 0}` in polar coordinates. The theorem says that
the pullback of the complex volume form by `Φ` is `t ^ n dt ∧ σ` with a continuous complex form `σ`
on the unit sphere, which has finite total variation.

The coefficient of `σ` at `θ` is the determinant of `Dη(θ) + i`. Indeed, `Dη` is constant on each
open ray, so the derivative of `Φ` at `(t, θ)` sends `(s, v)` to `(Dη(θ) + i) (s θ + t v)`. A
determinant of such vectors is the product of `det (Dη(θ) + i)` and the determinant of the vectors
`s θ + t v`. If the `v` are orthogonal to `θ`, the latter is `t ^ n` times the determinant of the
vectors `s θ + v`, since the linear map that fixes `θ` and multiplies its orthogonal complement by
`t` has determinant `t ^ n`. The coefficient is continuous on the compact sphere, hence integrable.
-/

public section

open MeasureTheory
open scoped ContDiff

namespace WantedExt.Combinatorics

/-- The matrix of the complex linear extension of `L + i` for a real linear map `L`. -/
private noncomputable def complexMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i k => (L (EuclideanSpace.single k 1) i : ℂ) + Complex.I * if i = k then 1 else 0

private theorem complexMatrix_mul {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (w : Fin n → EuclideanSpace ℝ (Fin n)) :
    (Matrix.of fun i j => (L (w j) i : ℂ) + Complex.I * (w j i : ℂ)) =
      complexMatrix L * (Matrix.of fun i j => w j i).map (fun x : ℝ => (x : ℂ)) := by
  ext i j
  have h : L (w j) i = ∑ k, L (EuclideanSpace.single k 1) i * w j k := by
    have h₁ : w j = ∑ k, w j k • EuclideanSpace.single k (1 : ℝ) := by
      ext l
      simp [Pi.single_apply]
    conv_lhs => rw [h₁]
    simp [map_sum, mul_comm]
  simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.map_apply, complexMatrix]
  rw [h]
  push_cast
  simp [add_mul, Finset.sum_add_distrib, mul_ite]

/-- If the vectors `v j` are orthogonal to the unit vector `θ`, then scaling them by `t ≠ 0` in
dimension `n + 1` multiplies the determinant of the vectors `s j • θ + v j` by `t ^ n`. -/
private theorem det_scale {n : ℕ} {t : ℝ} (ht : t ≠ 0) {θ : EuclideanSpace ℝ (Fin (n + 1))}
    (hθ : ‖θ‖ = 1) (s : Fin (n + 1) → ℝ) (v : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)))
    (hv : ∀ j, inner ℝ θ (v j) = 0) :
    (Matrix.of fun i j => (s j • θ + t • v j) i).det =
      t ^ n * (Matrix.of fun i j => (s j • θ + v j) i).det := by
  have hθ₂ : ∑ k, θ k * θ k = 1 := by
    have h := real_inner_self_eq_norm_sq θ
    rw [hθ, one_pow, PiLp.inner_apply] at h
    simpa [sq] using h
  have hv₂ (j : Fin (n + 1)) : ∑ k, θ k * v j k = 0 := by
    have h := hv j
    rw [PiLp.inner_apply] at h
    simpa [mul_comm] using h
  let T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    t • (1 + Matrix.replicateCol Unit (fun i => t⁻¹ * (1 - t) * θ i) *
      Matrix.replicateRow Unit fun k => θ k)
  have hT : T.det = t ^ n := by
    rw [Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow, Fintype.card_fin,
      dotProduct]
    have h : ∑ i, θ i * (t⁻¹ * (1 - t) * θ i) = t⁻¹ * (1 - t) := by
      calc _ = t⁻¹ * (1 - t) * ∑ i, θ i * θ i := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by rw [hθ₂, mul_one]
    rw [h, pow_succ]
    field_simp
    ring
  have hTW : (Matrix.of fun i j => (s j • θ + t • v j) i) =
      T * Matrix.of fun i j => (s j • θ + v j) i := by
    ext i j
    have h : ∑ k, θ k * (s j • θ + v j) k = s j := by
      calc _ = s j * ∑ k, θ k * θ k + ∑ k, θ k * v j k := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by
              rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              ring
        _ = s j := by rw [hθ₂, hv₂, mul_one, add_zero]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, Matrix.smul_apply,
      Matrix.add_apply, Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply]
    rw [h, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hTW, Matrix.det_mul, hT]

/-- In dimension `n + 1`, suppose `η` is smooth off zero and scales linearly under positive
real dilations there. Its value at zero is arbitrary. For `t > 0` and unit `θ`, the pullback
of the complex coordinate volume form by `Φ(t, θ) = η(tθ) + i tθ` is `t^n dt ∧ σ`, where
`σ` is a continuous complex `n`-form on the sphere with finite total variation.

We represent `σ` by its coefficient `a` relative to outward area, so finite variation means
integrability of `a` for spherical area measure. Both sides are evaluated on arbitrary
vectors `(s j, v j)` with `v j` tangent at `θ`. The complex determinant evaluates the pullback;
the real determinant with columns `s j • θ + v j` evaluates `dt` wedged with outward area
(normal first), including on the zero-dimensional sphere.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*,
expanded second edition (§11.3, proof of Lemma 11.37(i), authors' PDF p. 381)][pemantle2024acsv].
The source uses a finite angular measure on a cone; it does not prove the continuous-form
statement for arbitrary smooth homogeneous graphs. -/
theorem homogeneousGraph_polarFactorization (n : ℕ)
    (η : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (hsmooth : ContDiffOn ℝ ∞ η {0}ᶜ)
    (hhom : ∀ (r : ℝ), 0 < r → ∀ x, x ≠ 0 → η (r • x) = r • η x) :
    let E := EuclideanSpace ℝ (Fin (n + 1))
    let S := Metric.sphere (0 : E) 1
    let Φ : ℝ × E → Fin (n + 1) → ℂ := fun p i =>
      (η (p.1 • p.2) i : ℂ) + Complex.I * ((p.1 • p.2) i : ℂ)
    ∃ a : S → ℂ, Continuous a ∧ Integrable a volume.toSphere ∧
      ∀ (t : ℝ), 0 < t → ∀ (θ : S) (s : Fin (n + 1) → ℝ) (v : Fin (n + 1) → E),
        (∀ j, inner ℝ θ.val (v j) = 0) →
        (Matrix.of fun i j => fderiv ℝ Φ (t, θ.val) (s j, v j) i).det =
          (t : ℂ) ^ n * a θ * ((Matrix.of fun i j => (s j • θ.val + v j) i).det : ℝ) := by
  intro E S Φ
  have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hdiff {x : E} (hx : x ≠ 0) : HasFDerivAt η (fderiv ℝ η x) x :=
    ((hsmooth.contDiffAt (hopen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hcont : ContinuousOn (fderiv ℝ η) {0}ᶜ :=
    hsmooth.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hne (θ : S) : (θ : E) ≠ 0 := by
    intro h
    have := θ.2
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at this
    exact zero_ne_one this
  -- The derivative of `η` is constant on rays.
  have hray {t : ℝ} (ht : 0 < t) {x : E} (hx : x ≠ 0) (w : E) :
      fderiv ℝ η (t • x) w = fderiv ℝ η x w := by
    have h₁ : HasFDerivAt (fun y => η (t • y)) ((fderiv ℝ η (t • x)).comp
        (t • ContinuousLinearMap.id ℝ E)) x :=
      (hdiff (smul_ne_zero ht.ne' hx)).comp x ((hasFDerivAt_id x).const_smul t)
    have h₂ : HasFDerivAt (fun y => η (t • y)) (t • fderiv ℝ η x) x := by
      refine ((hdiff hx).const_smul t).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hx] with y hy
      exact hhom t ht y hy
    have h₃ := congrArg (fun L : E →L[ℝ] E => L w) (h₁.unique h₂)
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul] at h₃
    exact smul_right_injective E ht.ne' h₃
  have ha : Continuous fun θ : S => (complexMatrix (fderiv ℝ η θ)).det := by
    refine Continuous.matrix_det (continuous_matrix fun i k => ?_)
    have h₁ : Continuous fun θ : S => fderiv ℝ η (θ : E) :=
      hcont.comp_continuous continuous_subtype_val fun θ => hne θ
    have h₂ : Continuous fun θ : S => fderiv ℝ η (θ : E) (EuclideanSpace.single k 1) i :=
      (PiLp.continuous_apply 2 _ i).comp (h₁.clm_apply continuous_const)
    exact (Complex.continuous_ofReal.comp h₂).add continuous_const
  refine ⟨_, ha, ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun t ht θ s v hv => ?_⟩
  -- The derivative of `Φ`.
  have hΦ (j i : Fin (n + 1)) : fderiv ℝ Φ (t, θ.val) (s j, v j) i =
      (fderiv ℝ η (θ : E) (s j • (θ : E) + t • v j) i : ℂ) +
        Complex.I * ((s j • (θ : E) + t • v j) i : ℂ) := by
    have h₁ : HasFDerivAt (fun p : ℝ × E => p.1 • p.2)
        (t • ContinuousLinearMap.snd ℝ ℝ E + (ContinuousLinearMap.fst ℝ ℝ E).smulRight (θ : E))
        (t, θ.val) := by
      have h₂ : HasFDerivAt (Prod.fst : ℝ × E → ℝ) (ContinuousLinearMap.fst ℝ ℝ E) (t, θ.val) :=
        hasFDerivAt_fst
      have h₃ : HasFDerivAt (Prod.snd : ℝ × E → E) (ContinuousLinearMap.snd ℝ ℝ E) (t, θ.val) :=
        hasFDerivAt_snd
      exact h₂.fun_smul h₃
    have h₂ := (hdiff (smul_ne_zero ht.ne' (hne θ))).comp (t, θ.val) h₁
    have h₃ : HasFDerivAt Φ (ContinuousLinearMap.pi fun i =>
        Complex.ofRealCLM.comp ((EuclideanSpace.proj i).comp ((fderiv ℝ η (t • (θ : E))).comp
          (t • ContinuousLinearMap.snd ℝ ℝ E +
            (ContinuousLinearMap.fst ℝ ℝ E).smulRight (θ : E)))) +
        Complex.I • Complex.ofRealCLM.comp ((EuclideanSpace.proj i).comp
          (t • ContinuousLinearMap.snd ℝ ℝ E +
            (ContinuousLinearMap.fst ℝ ℝ E).smulRight (θ : E)))) (t, θ.val) := by
      refine hasFDerivAt_pi.2 fun i => ?_
      have h₄ := Complex.ofRealCLM.hasFDerivAt.comp (t, θ.val)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (t, θ.val) h₂)
      have h₅ := Complex.ofRealCLM.hasFDerivAt.comp (t, θ.val)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp (t, θ.val) h₁)
      exact h₄.add (h₅.const_smul Complex.I)
    rw [h₃.fderiv]
    have h₆ : (t • ContinuousLinearMap.snd ℝ ℝ E +
        (ContinuousLinearMap.fst ℝ ℝ E).smulRight (θ : E)) (s j, v j) =
          s j • (θ : E) + t • v j := by
      simp [add_comm]
    simp only [ContinuousLinearMap.pi_apply, add_apply,
      smul_apply, ContinuousLinearMap.comp_apply] at h₆ ⊢
    rw [h₆, hray ht (hne θ)]
    rfl
  have hM : (Matrix.of fun i j => fderiv ℝ Φ (t, θ.val) (s j, v j) i) =
      complexMatrix (fderiv ℝ η θ) *
        (Matrix.of fun i j => (s j • (θ : E) + t • v j) i).map (fun x : ℝ => (x : ℂ)) := by
    rw [← complexMatrix_mul]
    ext i j
    exact hΦ j i
  have hθ : ‖(θ : E)‖ = 1 := mem_sphere_zero_iff_norm.1 θ.2
  rw [hM, Matrix.det_mul]
  have hdet (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
      (A.map (fun x : ℝ => (x : ℂ))).det = (A.det : ℂ) :=
    (RingHom.map_det Complex.ofRealHom A).symm
  rw [hdet, det_scale ht.ne' hθ s v hv, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end WantedExt.Combinatorics
