/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Self-adjoint operators and an orthogonal complex structure

Let `J` be an injective skew-adjoint operator on a real inner product space and `A`, `B`
self-adjoint. Then `⟪J A x, B x⟫ = 0` for all `x` if and only if `J A` and `J B` commute.
The case of an orthogonal complex structure (`J² = -1`, which makes `J` injective) is a
special case.

## Main declarations

* `LinearMap.inner_comp_eq_zero_iff_commute_of_complexStructure`
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace LinearMap

/-- In a real inner product space, for an injective skew-adjoint `J` and self-adjoint `A`, `B`,
`⟪J (A x), B x⟫ = 0` for all `x` iff `(J ∘ A) ∘ (J ∘ B) = (J ∘ B) ∘ (J ∘ A)`. A complex
structure `J` (`J ∘ J = -1`) is injective, so the complex-structure case is a special case. -/
theorem inner_comp_eq_zero_iff_commute_of_complexStructure
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J A B : E →ₗ[ℝ] E)
    (hJ : ∀ x y : E, inner ℝ (J x) y = -(inner ℝ x (J y)))
    (hJ2 : Function.Injective J)
    (hA : ∀ x y : E, inner ℝ (A x) y = inner ℝ x (A y))
    (hB : ∀ x y : E, inner ℝ (B x) y = inner ℝ x (B y)) :
    (∀ x : E, inner ℝ (J (A x)) (B x) = 0) ↔
      (J.comp A).comp (J.comp B) = (J.comp B).comp (J.comp A) := by
  constructor
  · intro hq
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply]
    apply congrArg (fun z : E => J z)
    have hcross (u v : E) :
        inner ℝ (J (A v)) (B u) + inner ℝ (J (A u)) (B v) = 0 := by
      have h := hq (u + v)
      simpa only [map_add, inner_add_left, inner_add_right, hq u, hq v,
        zero_add, add_zero] using h
    have hd (y : E) :
        inner ℝ (A (J (B x)) - B (J (A x))) y = 0 := by
      rw [inner_sub_left, hA (J (B x)) y, hB (J (A x)) y,
        hJ (B x) (A y)]
      have hs :
          inner ℝ (B x) (J (A y)) =
            inner ℝ (J (A y)) (B x) := by
        exact real_inner_comm (J (A y)) (B x)
      rw [hs]
      linarith [hcross x y]
    have hzero :
        A (J (B x)) - B (J (A x)) = 0 :=
      inner_self_eq_zero.mp
        (hd (A (J (B x)) - B (J (A x))))
    exact sub_eq_zero.mp hzero
  · intro hcomm x
    have hc :=
      congrArg (fun T : E →ₗ[ℝ] E => T x) hcomm
    simp only [LinearMap.comp_apply] at hc
    have hab : A (J (B x)) = B (J (A x)) := hJ2 hc
    have hs :
        inner ℝ x (B (J (A x))) =
          inner ℝ (B (J (A x))) x := by
      exact real_inner_comm (B (J (A x))) x
    have hneg :
        inner ℝ (J (A x)) (B x) = -(inner ℝ (J (A x)) (B x)) := by
      calc
        inner ℝ (J (A x)) (B x) = -(inner ℝ (A x) (J (B x))) :=
          hJ (A x) (B x)
        _ = -(inner ℝ x (A (J (B x)))) := by
          rw [hA x (J (B x))]
        _ = -(inner ℝ x (B (J (A x)))) := by
          rw [hab]
        _ = -(inner ℝ (B (J (A x))) x) := by
          rw [hs]
        _ = -(inner ℝ (J (A x)) (B x)) := by
          rw [hB (J (A x)) x]
    linarith

end LinearMap
