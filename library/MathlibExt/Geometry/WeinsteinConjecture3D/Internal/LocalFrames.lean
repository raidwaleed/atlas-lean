/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.FormsFromPairings
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

import MathlibExt.Geometry.Manifold.Riemannian.MetricOfSmoothPairings
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Local contact frames adapted to a metric

Near every point of a contact three-manifold with a Riemannian metric there is a contact frame
whose two fields are orthogonal and have the same length.
-/

@[expose] public section

open Bundle Filter Module Set
open scoped Manifold ContDiff Topology Bundle

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {lam : OneForm I (M := M)} {dlam : TwoForm I (M := M)}

/- Two fields are orthogonal and of the same length on a set. -/
def IsConformalOn (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (W : Set M)
    (X₁ X₂ : SmoothVectorField I (M := M)) : Prop :=
  ∀ x ∈ W, g.inner x (X₁ x) (X₂ x) = 0 ∧ g.inner x (X₁ x) (X₁ x) = g.inner x (X₂ x) (X₂ x)

/- The product of a smooth function and a smooth vector field. -/
private noncomputable def smulField (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (X : SmoothVectorField I (M := M)) : SmoothVectorField I (M := M) :=
  ⟨f • ⇑X, hf.smul_section X.contMDiff⟩

/- **Local contact frames adapted to a metric.** Near every point of a contact manifold with a
smooth Reeb field there is a contact frame, given by two smooth vector fields on the manifold, that
satisfies `IsConformalOn` for the metric `g`. -/
theorem exists_local_contactFrame [T2Space M] {Rs : SmoothVectorField I (M := M)}
    (hc : IsContactForm3 I lam dlam) (hR : IsReebVectorField I lam dlam Rs)
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)) (x₀ : M) :
    ∃ W : Set M, x₀ ∈ W ∧ ∃ X₁ X₂ : SmoothVectorField I (M := M),
      IsContactFrameOn lam dlam W X₁ X₂ ∧ IsConformalOn g W X₁ X₂ := by
  -- two vectors in the contact plane, positively oriented
  obtain ⟨u, v, hu, hv, huv⟩ : ∃ u v : TangentSpace I x₀, lam x₀ u = 0 ∧ lam x₀ v = 0 ∧
      0 < dlam x₀ u v := by
    obtain ⟨-, u, v, hu, hv, huv⟩ := hc.2 x₀
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨v, u, hv, hu, by rw [apply_swap hc.1 x₀ v u]; linarith⟩
    · exact ⟨u, v, hu, hv, h⟩
  obtain ⟨U₁, hU₁⟩ := exists_smoothVectorField_eq (I := I) x₀ u
  obtain ⟨U₂, hU₂⟩ := exists_smoothVectorField_eq (I := I) x₀ v
  -- project them to the contact planes
  let pr : SmoothVectorField I (M := M) → SmoothVectorField I (M := M) := fun U ↦
    U - smulField _ (contMDiff_oneForm_apply lam U.contMDiff) Rs
  have hpr : ∀ U x, pr U x = U x - lam x (U x) • Rs x := fun U x ↦ rfl
  have hprk : ∀ U x, lam x (pr U x) = 0 := by
    intro U x
    rw [hpr, map_sub, map_smul, (hR x).1, smul_eq_mul, mul_one, sub_self]
  set V₁ := pr U₁ with hV₁
  set V₂ := pr U₂ with hV₂
  have e1 : V₁ x₀ = u := by rw [hV₁, hpr, hU₁, hu, zero_smul, sub_zero]
  have e2 : V₂ x₀ = v := by rw [hV₂, hpr, hU₂, hv, zero_smul, sub_zero]
  -- orthogonalize without dividing
  have sN := g.contMDiff_inner_apply V₁.contMDiff V₁.contMDiff
  have sP := g.contMDiff_inner_apply V₁.contMDiff V₂.contMDiff
  set N : M → ℝ := fun x ↦ g.inner x (V₁ x) (V₁ x) with hN
  set P : M → ℝ := fun x ↦ g.inner x (V₁ x) (V₂ x) with hP
  set Y : SmoothVectorField I (M := M) := smulField N sN V₂ - smulField P sP V₁ with hY
  have hYx : ∀ x, Y x = N x • V₂ x - P x • V₁ x := fun x ↦ rfl
  have sK := g.contMDiff_inner_apply Y.contMDiff Y.contMDiff
  set K : M → ℝ := fun x ↦ g.inner x (Y x) (Y x) with hK
  have sw := contMDiff_twoForm_apply dlam V₁.contMDiff V₂.contMDiff
  set w : M → ℝ := fun x ↦ dlam x (V₁ x) (V₂ x) with hw
  have horth : ∀ x, g.inner x (V₁ x) (Y x) = 0 := by
    intro x
    rw [hYx, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change N x * P x - P x * N x = 0
    ring
  have hYk : ∀ x, lam x (Y x) = 0 := by
    intro x
    rw [hYx, map_sub, map_smul, map_smul, hprk, hprk, smul_zero, smul_zero, sub_self]
  have hdY : ∀ x, dlam x (V₁ x) (Y x) = N x * w x := by
    intro x
    rw [hYx, map_sub, map_smul, map_smul, apply_self_eq_zero hc.1, smul_zero, sub_zero]
    rfl
  set W₀ : Set M := {x | 0 < w x} with hW₀
  have hW₀o : IsOpen W₀ := isOpen_lt continuous_const sw.continuous
  have hx₀W : x₀ ∈ W₀ := by
    change 0 < dlam x₀ (V₁ x₀) (V₂ x₀)
    rw [e1, e2]
    exact huv
  have hNpos : ∀ x ∈ W₀, 0 < N x := by
    intro x hx
    refine g.pos x _ fun h0 ↦ ?_
    have h1 : 0 < dlam x (V₁ x) (V₂ x) := hx
    rw [h0, map_zero, zero_apply] at h1
    exact lt_irrefl _ h1
  have hKpos : ∀ x ∈ W₀, 0 < K x := by
    intro x hx
    refine g.pos x _ fun h0 ↦ ?_
    have h1 := hdY x
    rw [h0, map_zero] at h1
    exact (mul_pos (hNpos x hx) hx).ne h1
  -- the scaling functions
  have hsqrt : ∀ {f : M → ℝ} {x : M}, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x → 0 < f x →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ √(f y)) x := fun hf hpos ↦
    (Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp _ hf
  have hinv : ∀ {f : M → ℝ} {x : M}, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x → f x ≠ 0 →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (f y)⁻¹) x := fun hf hne ↦
    (contDiffAt_inv ℝ hne).contMDiffAt.comp _ hf
  set c : M → ℝ := fun x ↦ √(2 * √(K x) * (√(N x) * w x)⁻¹) with hcdef
  have hcs : ∀ x ∈ W₀, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ c x := by
    intro x hx
    have h1 := hNpos x hx
    have h2 := hKpos x hx
    have h3 : 0 < w x := hx
    refine hsqrt ((contMDiffAt_const.mul (hsqrt (sK x) h2)).mul
      (hinv ((hsqrt (sN x) h1).mul (sw x)) (by positivity))) ?_
    positivity
  set α : M → ℝ := fun x ↦ c x * (√(N x))⁻¹ with hα
  set β : M → ℝ := fun x ↦ c x * (√(K x))⁻¹ with hβ
  have hαs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ α W₀ := fun x hx ↦
    ((hcs x hx).mul (hinv (hsqrt (sN x) (hNpos x hx))
      (Real.sqrt_pos.2 (hNpos x hx)).ne')).contMDiffWithinAt
  have hβs : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ β W₀ := fun x hx ↦
    ((hcs x hx).mul (hinv (hsqrt (sK x) (hKpos x hx))
      (Real.sqrt_pos.2 (hKpos x hx)).ne')).contMDiffWithinAt
  -- cut off
  obtain ⟨X₁, hX₁⟩ := exists_contMDiffSection_eventuallyEq (I := I) (n := ⊤) hW₀o
    (hαs.smul_section V₁.contMDiff.contMDiffOn) hx₀W
  obtain ⟨X₂, hX₂⟩ := exists_contMDiffSection_eventuallyEq (I := I) (n := ⊤) hW₀o
    (hβs.smul_section Y.contMDiff.contMDiffOn) hx₀W
  obtain ⟨W, hWsub, hWo, hxW⟩ := eventually_nhds_iff.1
    ((hX₁.and hX₂).and (hW₀o.mem_nhds hx₀W))
  have hval : ∀ x ∈ W, X₁ x = α x • V₁ x ∧ X₂ x = β x • Y x ∧ x ∈ W₀ := fun x hx ↦
    ⟨(hWsub x hx).1.1, (hWsub x hx).1.2, (hWsub x hx).2⟩
  refine ⟨W, hxW, X₁, X₂, ⟨hWo, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [(hval x hx).1, map_smul, hprk, smul_zero]
  · rw [(hval x hx).2.1, map_smul, hYk, smul_zero]
  · obtain ⟨h1, h2, h3⟩ := hval x hx
    have p1 := Real.sqrt_pos.2 (hNpos x h3)
    have p2 := Real.sqrt_pos.2 (hKpos x h3)
    have p3 : 0 < w x := h3
    have q1 : √(N x) * √(N x) = N x := Real.mul_self_sqrt (hNpos x h3).le
    have q3 : c x * c x = 2 * √(K x) * (√(N x) * w x)⁻¹ := Real.mul_self_sqrt (by positivity)
    rw [h1, h2, map_smul, map_smul, smul_apply, hdY, smul_eq_mul, smul_eq_mul]
    have : β x * (α x * (N x * w x)) = (c x * c x) * (√(N x) * √(N x) * w x) *
        ((√(N x))⁻¹ * (√(K x))⁻¹) := by
      rw [q1, hα, hβ]
      ring
    rw [this, q3]
    field_simp
  · obtain ⟨h1, h2, h3⟩ := hval x hx
    have p1 := Real.sqrt_pos.2 (hNpos x h3)
    have p2 := Real.sqrt_pos.2 (hKpos x h3)
    have q1 : √(N x) * √(N x) = N x := Real.mul_self_sqrt (hNpos x h3).le
    have q2 : √(K x) * √(K x) = K x := Real.mul_self_sqrt (hKpos x h3).le
    rw [h1, h2]
    simp only [map_smul, smul_apply, smul_eq_mul, horth, mul_zero, true_and]
    change α x * (α x * N x) = β x * (β x * K x)
    rw [← q1, ← q2, hα, hβ]
    field_simp

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
