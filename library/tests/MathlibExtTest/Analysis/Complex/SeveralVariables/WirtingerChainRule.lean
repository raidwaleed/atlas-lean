/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.SeveralVariables.WirtingerChainRule

/-!
# Tests for the Wirtinger chain rule

* For `f (z) = z̄` and `g (w) = w̄` in one variable, `g ∘ f` is the identity. The first sum of the
  rule for its holomorphic derivative is `0` and the second one is `1`.
* The hypothesis that `g` is real differentiable cannot be dropped: for `f (z) = (z, z)` and the
  function `g` with `g (w) = w₀` if `w₀ = w₁` and `g (w) = 0` otherwise, the holomorphic derivative
  of `g ∘ f` at `0` is `1` and the right-hand side is `0`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Complex.SeveralVariables.WirtingerChainRule

open Physlib.Wirtinger

example (z : Fin 1 → ℂ) :
    let f : (Fin 1 → ℂ) → Fin 1 → ℂ := fun z => star z
    let g : (Fin 1 → ℂ) → ℂ := fun w => star (w 0)
    dWirtingerCoord (g ∘ f) 0 z = 1 ∧
      dWirtingerCoord g 0 (f z) * dWirtingerCoord (fun u => f u 0) 0 z = 0 ∧
      dWirtingerAntiCoord g 0 (f z) * dWirtingerCoord (fun u => star (f u 0)) 0 z = 1 := by
  intro f g
  have hcomp : g ∘ f = fun z => z 0 := funext fun z => star_star _
  have hf : (fun u => star (f u 0)) = fun u => u 0 := funext fun u => star_star _
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomp]
    simp
  · rw [show g = fun w => star (w 0) from rfl, dWirtingerCoord_conjCoord]
    simp
  · rw [hf, show g = fun w => star (w 0) from rfl, dWirtingerAntiCoord_conjCoord]
    simp

-- The function that is `w₀` on the diagonal of `ℂ²` and `0` elsewhere.
private noncomputable def onDiagonal (w : Fin 2 → ℂ) : ℂ := if w 0 = w 1 then w 0 else 0

private lemma not_differentiableAt_onDiagonal : ¬ DifferentiableAt ℝ onDiagonal 0 := by
  intro h
  have hd (v : Fin 2 → ℂ) (c : ℂ) (hc : ∀ t : ℝ, onDiagonal (t • v) = t • c) :
      fderiv ℝ onDiagonal 0 v = c := by
    have h₁ : HasDerivAt (fun t : ℝ => onDiagonal (t • v)) (fderiv ℝ onDiagonal 0 v) 0 := by
      have h₂ : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using h.hasFDerivAt) h₂
    have h₃ : HasDerivAt (fun t : ℝ => onDiagonal (t • v)) c 0 := by
      simp only [hc]
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const c
    exact h₁.unique h₃
  have h₀ := hd (Pi.single 0 1) 0 fun t => by
    by_cases ht : t = 0 <;> simp [onDiagonal, ht]
  have h₁ := hd (Pi.single 1 1) 0 fun t => by simp [onDiagonal]
  have h₂ := hd (Pi.single 0 1 + Pi.single 1 1) 1 fun t => by simp [onDiagonal]
  rw [map_add, h₀, h₁, add_zero] at h₂
  exact zero_ne_one h₂

example :
    let f : (Fin 1 → ℂ) → Fin 2 → ℂ := fun z _ => z 0
    dWirtingerCoord (onDiagonal ∘ f) 0 0 = 1 ∧
      ∑ k : Fin 2, (dWirtingerCoord onDiagonal k (f 0) * dWirtingerCoord (fun u => f u k) 0 0 +
        dWirtingerAntiCoord onDiagonal k (f 0) *
          dWirtingerCoord (fun u => star (f u k)) 0 0) = 0 := by
  intro f
  have hcomp : onDiagonal ∘ f = fun z => z 0 := funext fun z => by simp [onDiagonal, f]
  have hg : fderiv ℝ onDiagonal (f 0) = 0 :=
    fderiv_zero_of_not_differentiableAt (by
      simpa [show f 0 = 0 from rfl] using not_differentiableAt_onDiagonal)
  constructor
  · rw [hcomp]
    simp
  · simp [dWirtingerCoord_apply (f := onDiagonal), dWirtingerAntiCoord_apply (f := onDiagonal), hg]

end MathlibExtTest.Analysis.Complex.SeveralVariables.WirtingerChainRule
