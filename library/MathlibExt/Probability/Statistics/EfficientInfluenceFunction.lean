/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Probability.Moments.Variance
public import MathlibExt.Probability.Statistics.ParametricSubmodels

/-!
# The efficient influence function as an orthogonal projection

For a family `model` of probability laws, a true law `P₀ ∈ model` and a real functional `ψ` on
`model` that is pathwise differentiable at `P₀`, this file states that the orthogonal projection
of any influence function onto the tangent space is one and the same influence function, the
only influence function in the tangent space, and that it has the least variance among all
influence functions.

## Main statements

* `exists_efficientInfluenceFunction_eq_orthogonalProjection`: existence, uniqueness and
  projection characterisation of the efficient influence function, with the variance
  decomposition of every influence function.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open WantedExt.Economics.ParametricSubmodelsWanted

namespace WantedExt.Economics.EfficientInfluenceFunctionWanted

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

-- The variance of a function in `L²₀(P)` is the square of its `L²(P)` norm.
private theorem variance_eq_norm_sq {P : ProbabilityMeasure 𝓧} (φ : meanZeroL2 𝓧 P) :
    variance (φ : Lp ℝ 2 (P : Measure 𝓧)) (P : Measure 𝓧) = ‖φ‖ ^ 2 := by
  have h₀ := (mem_meanZeroL2_iff_integral_eq_zero (φ : Lp ℝ 2 (P : Measure 𝓧))).1 φ.2
  rw [variance_of_integral_eq_zero (Lp.aestronglyMeasurable _).aemeasurable h₀,
    ← real_inner_self_eq_norm_sq, Submodule.coe_inner, L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [sq]

-- The Hilbert-space content: `I` is the set of the vectors with prescribed inner products with the
-- elements of `A`, and `T` is the closed linear span of `A`.
private theorem exists_projection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : Submodule ℝ H) [T.HasOrthogonalProjection] {A : Set H}
    (hT : T = (Submodule.span ℝ A).topologicalClosure) (I : H → Prop)
    (hI : ∀ φ χ, I φ → (∀ s ∈ A, inner ℝ χ s = inner ℝ φ s) → I χ)
    (hI' : ∀ φ χ, I φ → I χ → ∀ s ∈ A, inner ℝ φ s = inner ℝ χ s) {φ₀ : H} (h₀ : I φ₀) :
    ∃ ψ : H, (ψ ∈ T ∧ I ψ ∧ ∀ χ : H, χ ∈ T → I χ → χ = ψ) ∧
      ∀ φ : H, I φ → (T.orthogonalProjectionOnto φ : H) = ψ ∧ φ - ψ ∈ Tᗮ ∧
        ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 + ‖φ - ψ‖ ^ 2 := by
  have hAT : A ⊆ T := by
    rw [hT]
    exact Submodule.subset_span.trans (Submodule.le_topologicalClosure _)
  have proj {φ : H} (hφ : I φ) : I (T.orthogonalProjectionOnto φ) := by
    refine hI φ _ hφ fun s hs => ?_
    have h := (Submodule.mem_orthogonal' _ _).1 (T.sub_starProjection_mem_orthogonal φ) s (hAT hs)
    rw [inner_sub_left, sub_eq_zero] at h
    exact h.symm
  have diff {φ χ : H} (hφ : I φ) (hχ : I χ) : φ - χ ∈ Tᗮ := by
    rw [hT, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
    intro s hs
    induction hs using Submodule.span_induction with
    | mem s hs => rw [inner_sub_left, hI' φ χ hφ hχ s hs, sub_self]
    | zero => exact inner_zero_right _
    | add s t _ _ hs ht => rw [inner_add_right, hs, ht, add_zero]
    | smul r s _ hs => rw [inner_smul_right, hs, mul_zero]
  have uniq {φ χ : H} (hφ : I φ) (hχ : I χ) (hφT : φ ∈ T) (hχT : χ ∈ T) : χ = φ := by
    have h := (Submodule.mem_orthogonal _ _).1 (diff hχ hφ) _ (T.sub_mem hχT hφT)
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h)
  refine ⟨T.orthogonalProjectionOnto φ₀, ⟨Submodule.coe_mem _, proj h₀,
    fun χ hχT hχ => uniq (proj h₀) hχ (Submodule.coe_mem _) hχT⟩, fun φ hφ =>
    ⟨uniq (proj h₀) (proj hφ) (Submodule.coe_mem _) (Submodule.coe_mem _), diff hφ (proj h₀), ?_⟩⟩
  have h := (Submodule.mem_orthogonal _ _).1 (diff hφ (proj h₀)) _
    (Submodule.coe_mem (T.orthogonalProjectionOnto φ₀))
  have hpyth := norm_add_sq_real (T.orthogonalProjectionOnto φ₀ : H)
    (φ - T.orthogonalProjectionOnto φ₀)
  rwa [h, add_sub_cancel, mul_zero, add_zero] at hpyth

/-- **Efficient influence function as the orthogonal projection onto the tangent space.**
Let `model` be a family of probability laws on `𝓧` and `P₀ ∈ model`, and let `S` be the data
of `semiparametricDifferentialStructure` (regular submodels, the tangent space `T`, the closed
linear span of the tangent set in `L²₀(P₀)`, and pathwise differentiability). Call
`φ ∈ L²₀(P₀)` an influence function of `ψ : model → ℝ` when, for every regular submodel `γ`
with score `s`, `η ↦ ψ (γ η)` has derivative `⟨φ, s⟩` at `0`. If `ψ` is pathwise
differentiable, there is an element `ψeff` of `L²₀(P₀)` (the efficient influence function, or
canonical gradient) such that:
1. `ψeff` lies in `T` and is an influence function of `ψ`, and every influence function of `ψ`
   lying in `T` equals `ψeff`;
2. for every influence function `φ` of `ψ`: the orthogonal projection of `φ` onto `T` is `ψeff`;
   `φ - ψeff` lies in the orthogonal complement of `T` in `L²₀(P₀)`;
   `Var_{P₀}(φ) = Var_{P₀}(ψeff) + Var_{P₀}(φ - ψeff)`; `Var_{P₀}(ψeff) ≤ Var_{P₀}(φ)`; and
   `Var_{P₀}(φ) = Var_{P₀}(ψeff)` if and only if `φ = ψeff` `P₀`-almost everywhere.

The orthogonal projection is Mathlib's `Submodule.orthogonalProjectionOnto` in `L²₀(P₀)`, with
the `L²(P₀)` inner product, and each variance is that of a representative of the `L²` class
(this statement's convention).

Sources: [A. W. van der Vaart, *Asymptotic Statistics* (Chapter 25, Lemma 25.19,
p. 363)][vandervaart1998asymptotic] (not read; unverified), for the result;
[W. K. Newey, *Semiparametric efficiency bounds* (§2, Theorem 2.1,
pp. 103–105)][newey1990semiparametric] (not read; unverified), for the result. -/
theorem exists_efficientInfluenceFunction_eq_orthogonalProjection
    (𝓧 : Type*) [MeasurableSpace 𝓧] (model : Set (ProbabilityMeasure 𝓧)) (P₀ : model)
    (ψ : model → ℝ)
    (hψ : (semiparametricDifferentialStructure 𝓧 model P₀).pathwiseDifferentiable ψ) :
    let S := semiparametricDifferentialStructure 𝓧 model P₀
    let IsInfluenceFunction : meanZeroL2 𝓧 P₀.1 → Prop := fun φ =>
      ∀ (γ : ℝ → model) (s : meanZeroL2 𝓧 P₀.1), S.regular γ s →
        HasDerivAt (fun η => ψ (γ η)) (inner ℝ φ s) 0
    ∃ ψeff : meanZeroL2 𝓧 P₀.1,
      (ψeff ∈ S.tangentSpace ∧ IsInfluenceFunction ψeff ∧
        ∀ χ : meanZeroL2 𝓧 P₀.1, χ ∈ S.tangentSpace → IsInfluenceFunction χ → χ = ψeff) ∧
      ∀ φ : meanZeroL2 𝓧 P₀.1, IsInfluenceFunction φ →
        (S.tangentSpace.orthogonalProjectionOnto φ : meanZeroL2 𝓧 P₀.1) = ψeff ∧
        φ - ψeff ∈ S.tangentSpaceᗮ ∧
        variance (φ : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) =
          variance (ψeff : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) +
            variance ((φ - ψeff : meanZeroL2 𝓧 P₀.1) : Lp ℝ 2 (P₀.1 : Measure 𝓧))
              (P₀.1 : Measure 𝓧) ∧
        variance (ψeff : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) ≤
          variance (φ : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) ∧
        (variance (φ : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) =
            variance (ψeff : Lp ℝ 2 (P₀.1 : Measure 𝓧)) (P₀.1 : Measure 𝓧) ↔
          (φ : Lp ℝ 2 (P₀.1 : Measure 𝓧)) =ᵐ[(P₀.1 : Measure 𝓧)]
            (ψeff : Lp ℝ 2 (P₀.1 : Measure 𝓧))) := by
  intro S IsInfluenceFunction
  obtain ⟨φ₀, hφ₀⟩ := (S.pathwiseDifferentiable_iff ψ).1 hψ
  obtain ⟨ψeff, h, h'⟩ := exists_projection S.tangentSpace S.tangentSpace_eq IsInfluenceFunction
    (fun φ χ hφ hs γ s h => hs s ((S.mem_tangentSet_iff s).2 ⟨γ, h⟩) ▸ hφ γ s h)
    (fun φ χ hφ hχ s hs => by
      obtain ⟨γ, h⟩ := (S.mem_tangentSet_iff s).1 hs
      exact (hφ γ s h).unique (hχ γ s h)) hφ₀
  refine ⟨ψeff, h, fun φ hφ => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := h' φ hφ
  have hnorm := variance_eq_norm_sq φ
  have hnorm' := variance_eq_norm_sq ψeff
  have hnorm'' := variance_eq_norm_sq (φ - ψeff)
  refine ⟨h₁, h₂, by rw [hnorm, hnorm', hnorm'', h₃], ?_, ?_⟩
  · rw [hnorm, hnorm', h₃]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [hnorm, hnorm', h₃, add_eq_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero, ← Lp.ext_iff,
      Subtype.coe_inj]

end WantedExt.Economics.EfficientInfluenceFunctionWanted
