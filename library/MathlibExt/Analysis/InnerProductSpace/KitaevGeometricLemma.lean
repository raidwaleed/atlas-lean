/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import MathlibExt.Analysis.InnerProductSpace.CourantFischer

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kitaev's geometric lemma

For nonnegative operators `A₁` and `A₂` whose null spaces meet only at
zero, and whose nonzero eigenvalues are all at least `v`, the smallest
eigenvalue of `A₁ + A₂` is bounded below by
`2 * v * sin² (ϑ / 2)`, where `ϑ` is the angle between the null spaces.

The angle is recorded through the operator norm of the composition of
the two orthogonal projections.  In finite dimensions this is the
maximum absolute inner product between unit vectors in the two
subspaces, with the value `0` when either subspace is zero.

Source: A. Yu. Kitaev, A. H. Shen, and M. N. Vyalyi, *Classical and
Quantum Computation*, American Mathematical Society, 2002, Lemma 14.4.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.KitaevGeometricLemma

open scoped _root_.InnerProductSpace

/-- The cosine of the angle between two subspaces, defined as the
operator norm of the composition of their orthogonal projections. -/
noncomputable def subspaceCos {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (L M : Submodule 𝕜 E) [L.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] : ℝ :=
  ‖L.starProjection ∘L M.starProjection‖

/-- The angle between two subspaces, with cosine `subspaceCos L M`. -/
noncomputable def subspaceAngle {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (L M : Submodule 𝕜 E) [L.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] : ℝ :=
  Real.arccos (subspaceCos L M)

/-- The subspace cosine is nonnegative. -/
theorem subspaceCos_nonneg {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (L M : Submodule 𝕜 E) [L.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] :
    0 ≤ subspaceCos L M :=
  norm_nonneg _

/-- The subspace cosine is at most one. -/
theorem subspaceCos_le_one {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (L M : Submodule 𝕜 E) [L.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] :
    subspaceCos L M ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_mul L.starProjection_norm_le M.starProjection_norm_le (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)

/-- Inner products across the two subspaces are bounded by their
subspace cosine. -/
theorem norm_inner_le_subspaceCos_mul_norm {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (L M : Submodule 𝕜 E) [L.HasOrthogonalProjection]
    [M.HasOrthogonalProjection] {x y : E} (hx : x ∈ L) (hy : y ∈ M) :
    ‖⟪x, y⟫_𝕜‖ ≤ subspaceCos L M * ‖x‖ * ‖y‖ := by
  have h : ⟪x, y⟫_𝕜 = ⟪x, (L.starProjection ∘L M.starProjection) y⟫_𝕜 := by
    rw [ContinuousLinearMap.comp_apply, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hx, Submodule.starProjection_eq_self_iff.2 hy]
  rw [h, mul_right_comm, mul_comm]
  exact (norm_inner_le_norm _ _).trans (by gcongr; exact ContinuousLinearMap.le_opNorm _ _)

/-- Squared norm of a star projection as a real inner product. -/
private theorem normSq_starProjection_eq_re_inner {𝕜 : Type*}
    [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (L : Submodule 𝕜 E)
    [L.HasOrthogonalProjection] (x : E) :
    ‖L.starProjection x‖ ^ 2 =
      RCLike.re ⟪L.starProjection x, x⟫_𝕜 := by
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (L.starProjection_apply_mem x)]

/-- The sum of the squared norms of the two orthogonal projections is
at most `1 + cos ϑ` times the squared norm of the vector.  This is
inequality (14.12) in the source proof, in quadratic-form form. -/
theorem norm_sq_starProjection_add_norm_sq_starProjection_le
    {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (L M : Submodule 𝕜 E)
    [L.HasOrthogonalProjection] [M.HasOrthogonalProjection] (x : E) :
    ‖L.starProjection x‖ ^ 2 + ‖M.starProjection x‖ ^ 2 ≤
      (1 + subspaceCos L M) * ‖x‖ ^ 2 := by
  have hc := subspaceCos_nonneg L M
  have hab := (RCLike.re_le_norm _).trans (norm_inner_le_subspaceCos_mul_norm L M
    (L.starProjection_apply_mem x) (M.starProjection_apply_mem x))
  have hS := re_inner_le_norm (𝕜 := 𝕜) (L.starProjection x + M.starProjection x) x
  rw [inner_add_left, map_add, ← normSq_starProjection_eq_re_inner,
    ← normSq_starProjection_eq_re_inner] at hS
  have hadd := norm_add_sq (𝕜 := 𝕜) (L.starProjection x) (M.starProjection x)
  set a := ‖L.starProjection x‖
  set b := ‖M.starProjection x‖
  have h2 : ‖L.starProjection x + M.starProjection x‖ ^ 2 ≤
      (1 + subspaceCos L M) * (a ^ 2 + b ^ 2) := by
    linarith only [hadd, hab, mul_nonneg hc (sq_nonneg (a - b))]
  rcases (by positivity : 0 ≤ a ^ 2 + b ^ 2).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc _ ≤ (‖L.starProjection x + M.starProjection x‖ * ‖x‖) ^ 2 := by
          rw [← sq]
          gcongr
      _ ≤ _ := by
          rw [mul_pow, mul_right_comm]
          gcongr

/-- A positive operator has Rayleigh form at least `v * ‖x‖²` on the
orthogonal complement of its kernel when every nonzero eigenvalue is
at least `v`. -/
theorem rayleighForm_ge_of_mem_ker_orthogonal {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} (hT : T.IsPositive)
    {v : ℝ}
    (hgap : ∀ μ : 𝕜, Module.End.HasEigenvalue T μ →
      μ = 0 ∨ v ≤ RCLike.re μ)
    {x : E} (hx : x ∈ (LinearMap.ker T)ᗮ) :
    v * ‖x‖ ^ 2 ≤
      MathlibExt.Analysis.InnerProductSpace.CourantFischer.rayleighForm T x := by
  have hSym : T.IsSymmetric := hT.1
  rw [CourantFischer.rayleighForm_eq_expansion hSym rfl,
    ← (hSym.eigenvectorBasis rfl).sum_sq_norm_inner_right x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases hgap _ (hSym.hasEigenvalue_eigenvalues rfl i) with h0 | h0
  · rw [Submodule.inner_right_of_mem_orthogonal (K := LinearMap.ker T) (by
      rw [LinearMap.mem_ker, hSym.apply_eigenvectorBasis, h0, zero_smul]) hx]
    simp
  · rw [RCLike.ofReal_re] at h0
    gcongr

/-- For a positive operator on a finite-dimensional real or complex inner product space,
if every nonzero eigenvalue has real part at least `v`, then the Rayleigh form at any `x`
is at least `v` times the squared distance from `x` to the kernel. -/
private theorem mul_sub_norm_sq_le_rayleighForm {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {T : E →ₗ[𝕜] E} (hT : T.IsPositive) {v : ℝ}
    (hgap : ∀ μ : 𝕜, Module.End.HasEigenvalue T μ → μ = 0 ∨ v ≤ RCLike.re μ) (x : E) :
    v * (‖x‖ ^ 2 - ‖(LinearMap.ker T).starProjection x‖ ^ 2) ≤
      CourantFischer.rayleighForm T x := by
  have h0 : T ((LinearMap.ker T).starProjection x) = 0 :=
    LinearMap.mem_ker.1 ((LinearMap.ker T).starProjection_apply_mem x)
  have h := rayleighForm_ge_of_mem_ker_orthogonal hT hgap
    ((LinearMap.ker T).sub_starProjection_mem_orthogonal x)
  rw [← Submodule.starProjection_orthogonal_val] at h
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection x (LinearMap.ker T), add_sub_cancel_left]
  refine h.trans_eq ?_
  rw [Submodule.starProjection_orthogonal_val, CourantFischer.rayleighForm,
    CourantFischer.rayleighForm, map_sub, h0, sub_zero, inner_sub_right,
    hT.1 x ((LinearMap.ker T).starProjection x), h0,
    inner_zero_right, sub_zero]

/-- **Kitaev's geometric lemma, quadratic-form version.** -/
theorem kitaev_geometric_quadratic {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {A B : E →ₗ[𝕜] E}
    (hA : A.IsPositive) (hB : B.IsPositive) {v : ℝ} (hv : 0 ≤ v)
    (hgapA : ∀ μ : 𝕜, Module.End.HasEigenvalue A μ →
      μ = 0 ∨ v ≤ RCLike.re μ)
    (hgapB : ∀ μ : 𝕜, Module.End.HasEigenvalue B μ →
      μ = 0 ∨ v ≤ RCLike.re μ)
    (x : E) :
    (2 * v * Real.sin
        (subspaceAngle (LinearMap.ker A) (LinearMap.ker B) / 2) ^ 2) *
        ‖x‖ ^ 2 ≤
      MathlibExt.Analysis.InnerProductSpace.CourantFischer.rayleighForm
        (A + B) x := by
  have hc := subspaceCos_nonneg (LinearMap.ker A) (LinearMap.ker B)
  have htrig : 2 * Real.sin (subspaceAngle (LinearMap.ker A) (LinearMap.ker B) / 2) ^ 2 =
      1 - subspaceCos (LinearMap.ker A) (LinearMap.ker B) := by
    unfold subspaceAngle
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ (two_ne_zero' ℝ),
      Real.cos_arccos (by linarith) (subspaceCos_le_one _ _)]
    linarith
  have hadd : CourantFischer.rayleighForm (A + B) x =
      CourantFischer.rayleighForm A x + CourantFischer.rayleighForm B x := by
    simp only [CourantFischer.rayleighForm, LinearMap.add_apply, inner_add_left, map_add]
  rw [mul_right_comm 2 v, htrig, hadd]
  have hproj := norm_sq_starProjection_add_norm_sq_starProjection_le
    (LinearMap.ker A) (LinearMap.ker B) x
  linarith only [mul_sub_norm_sq_le_rayleighForm hA hgapA x,
    mul_sub_norm_sq_le_rayleighForm hB hgapB x, mul_le_mul_of_nonneg_left hproj hv]

/-- **Kitaev's geometric lemma.**  In the Loewner order on operators,
`A + B` is at least `2 * v * sin² (ϑ / 2)` times the identity. -/
theorem kitaev_geometric_lemma {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {A B : E →ₗ[𝕜] E}
    (hA : A.IsPositive) (hB : B.IsPositive) {v : ℝ} (hv : 0 ≤ v)
    (hgapA : ∀ μ : 𝕜, Module.End.HasEigenvalue A μ →
      μ = 0 ∨ v ≤ RCLike.re μ)
    (hgapB : ∀ μ : 𝕜, Module.End.HasEigenvalue B μ →
      μ = 0 ∨ v ≤ RCLike.re μ)
    :
    (((2 * v * Real.sin
        (subspaceAngle (LinearMap.ker A) (LinearMap.ker B) / 2) ^ 2 : ℝ) :
        𝕜) • (1 : E →ₗ[𝕜] E)) ≤ A + B := by
  refine ⟨(hA.1.add hB.1).sub (LinearMap.IsSymmetric.smul (RCLike.conj_ofReal _)
    LinearMap.IsSymmetric.one), fun x => ?_⟩
  have h := kitaev_geometric_quadratic hA hB hv hgapA hgapB x
  rw [LinearMap.sub_apply, inner_sub_left, map_sub, LinearMap.smul_apply, one_apply_eq_self,
    inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
  exact sub_nonneg.2 h

/-- Eigenvalue form of Kitaev's geometric lemma: every eigenvalue of
`A + B` is at least the geometric bound. -/
theorem kitaev_geometric_eigenvalue_ge {𝕜 : Type*} [RCLike 𝕜]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {A B : E →ₗ[𝕜] E}
    (hA : A.IsPositive) (hB : B.IsPositive) {v : ℝ} (hv : 0 ≤ v)
    (hgapA : ∀ μ : 𝕜, Module.End.HasEigenvalue A μ →
      μ = 0 ∨ v ≤ RCLike.re μ)
    (hgapB : ∀ μ : 𝕜, Module.End.HasEigenvalue B μ →
      μ = 0 ∨ v ≤ RCLike.re μ)
    {μ : 𝕜} (hμ : Module.End.HasEigenvalue (A + B) μ) :
    2 * v * Real.sin
        (subspaceAngle (LinearMap.ker A) (LinearMap.ker B) / 2) ^ 2 ≤
      RCLike.re μ := by
  obtain ⟨x, hx⟩ := hμ.exists_hasEigenvector
  have h := kitaev_geometric_quadratic hA hB hv hgapA hgapB x
  have hr : CourantFischer.rayleighForm (A + B) x = RCLike.re μ * ‖x‖ ^ 2 := by
    rw [CourantFischer.rayleighForm, hx.apply_eq_smul, inner_smul_left,
      inner_self_eq_norm_sq_to_K]
    simp
  rw [hr] at h
  have hx_ne : x ≠ 0 := (Module.End.hasEigenvector_iff.mp hx).2
  exact le_of_mul_le_mul_right h (pow_pos (norm_pos_iff.2 hx_ne) 2)

/-- A common nonzero kernel vector rules out every positive scalar
lower bound, so the trivial-intersection hypothesis is necessary for a
positive conclusion. -/
theorem not_pos_smul_one_le_of_exists_mem_ker_inf {𝕜 : Type*}
    [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {A B : E →ₗ[𝕜] E}
    {c : ℝ} (hc : 0 < c)
    {x : E} (hx : x ≠ 0)
    (hxker : x ∈ LinearMap.ker A ⊓ LinearMap.ker B) :
    ¬ (((c : ℝ) : 𝕜) • (1 : E →ₗ[𝕜] E)) ≤ A + B := by
  intro hle
  have h := (LinearMap.le_def.1 hle).2 x
  have hA : A x = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hxker).1
  have hB : B x = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hxker).2
  have hpos : 0 < c * ‖x‖ ^ 2 := mul_pos hc (pow_pos (norm_pos_iff.2 hx) 2)
  have he : ⟪(A + B - (((c : ℝ) : 𝕜) • 1)) x, x⟫_𝕜 = -(((c * ‖x‖ ^ 2 : ℝ) : 𝕜)) := by
    simp [hA, hB, inner_smul_left, inner_self_eq_norm_sq_to_K]
  rw [he, map_neg, RCLike.ofReal_re] at h
  linarith

end MathlibExt.Analysis.InnerProductSpace.KitaevGeometricLemma
