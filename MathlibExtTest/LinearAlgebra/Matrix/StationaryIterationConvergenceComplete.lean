/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.StationaryIterationConvergenceComplete

/-!
# Tests for `MathlibExt.LinearAlgebra.Matrix.StationaryIterationConvergenceComplete`

Includes:
- Positive nonzero test at $G = [[1/2]] \in M_1(\mathbb{C})$ exercising the `AlgebraNorm`
  bound, spectral radius $< 1$, invertibility of $I - G$, unique fixed point $x^* = [2]$ for
  $f = [1]$, convergence from $x_0 = [0]$, the exact error identity at $k = 2$, and the
  splitting criterion for $A = [[1]] = [[2]] - [[1]]$.
- Genuine negative boundary test at $G = [[1]]$ (where $\rho(G) = 1$, violating $\rho(G) < 1$):
  $I - G$ is singular and the iterates from $x_0 = [0]$ with $f = [1]$ diverge.
-/

@[expose] public section

namespace MathlibExtTest.LinearAlgebra.Matrix.StationaryIterationConvergenceComplete

open Filter WantedExt.Analysis.StationaryIterationConvergenceWanted
open scoped Matrix.Norms.Operator Topology

private noncomputable def opAlgNorm : AlgebraNorm ℂ (Matrix (Fin 1) (Fin 1) ℂ) where
  toFun M := ‖M‖
  map_zero' := norm_zero
  add_le' := norm_add_le
  neg' := norm_neg
  smul' := norm_smul
  mul_le' := Matrix.linfty_opNorm_mul
  eq_zero_of_map_eq_zero' _ h := norm_eq_zero.mp h

/-- Positive nonzero test: for $G = [[1/2]] \in M_1(\mathbb{C})$, the operator `AlgebraNorm`
gives $p(G) = 1/2 < 1$, whence $\rho(G) < 1$, $I - G$ is invertible, $x^* = [2]$ is the unique
fixed point for $f = [1]$, iterates from $x_0 = [0]$ converge to $[2]$ with exact error
propagation, and the splitting $[[1]] = [[2]] - [[1]]$ converges for all $b, x_0$. -/
theorem stationary_iteration_half_positive :
    let G : Matrix (Fin 1) (Fin 1) ℂ := !![(1 / 2 : ℂ)]
    let A : Matrix (Fin 1) (Fin 1) ℂ := !![(1 : ℂ)]
    let s : Matrix.Splitting A := {
      left := !![(2 : ℂ)]
      right := !![(1 : ℂ)]
      sub_eq := by ext i j; fin_cases i; fin_cases j; norm_num [A]
      isUnit_left_det := by simp
    }
    spectralRadius ℂ G < 1 ∧
    IsUnit (1 - G).det ∧
    Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + ![1])^[k] ![0]) atTop (𝓝 ![2]) ∧
    (fun x ↦ G.mulVec x + ![1])^[2] ![0] - ![2] = (G ^ 2).mulVec (![0] - ![2]) ∧
    (∀ b x₀ : Fin 1 → ℂ, ∃ l : Fin 1 → ℂ,
      Tendsto (fun k : ℕ ↦ (s.step b)^[k] x₀) atTop (𝓝 l)) := by
  intro G A s
  obtain ⟨hfwd, _, hsplit, _, hnorm⟩ := stationary_iteration_convergence G
  have hpG : opAlgNorm G < 1 := by
    show ‖G‖ < 1
    rw [Matrix.linfty_opNorm_def]
    simp [G]
    norm_num
  have hρ : spectralRadius ℂ G < 1 := hnorm ⟨opAlgNorm, hpG⟩
  obtain ⟨hdet, hsol⟩ := hfwd hρ
  obtain ⟨xstar, ⟨hfix, huniq⟩, hiter⟩ := hsol ![1]
  have hxstar : xstar = ![2] := by
    refine (huniq ![2] ?_).symm
    ext i
    fin_cases i
    simp [G]
    norm_num
  subst hxstar
  have hs_iter : s.iterationMatrix = G := by
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.Splitting.iterationMatrix, s, G]
  have hs_conv : ∀ b x₀ : Fin 1 → ℂ, ∃ l : Fin 1 → ℂ,
      Tendsto (fun k : ℕ ↦ (s.step b)^[k] x₀) atTop (𝓝 l) := by
    refine (hsplit A s).mpr ?_
    rwa [hs_iter]
  exact ⟨hρ, hdet, (hiter ![0]).1, (hiter ![0]).2 2, hs_conv⟩

/-- Genuine negative boundary test: for $G = [[1]] \in M_1(\mathbb{C})$ (where $\rho(G) = 1$,
violating $\rho(G) < 1$), $I - G$ is singular and the iterates for $f = [1], x_0 = [0]$
diverge. -/
theorem stationary_iteration_one_diverges :
    let G : Matrix (Fin 1) (Fin 1) ℂ := !![(1 : ℂ)]
    ¬ IsUnit (1 - G).det ∧
    ¬ (∃ l : Fin 1 → ℂ,
        Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + ![1])^[k] ![0]) atTop (𝓝 l)) := by
  intro G
  constructor
  · have h0 : (1 - G).det = 0 := by simp [G]
    rw [h0]
    exact not_isUnit_zero
  · rintro ⟨l, hl⟩
    have hstep : ∀ x : Fin 1 → ℂ, (G.mulVec x + (![1] : Fin 1 → ℂ)) 0 = x 0 + 1 := fun x ↦ by
      simp [G]; rfl
    have hiter : ∀ k : ℕ, ((fun x ↦ G.mulVec x + ![1])^[k] ![0]) 0 = (k : ℂ) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', hstep, ih, Nat.cast_add, Nat.cast_one]
    have h0 : Tendsto (fun k : ℕ ↦ (k : ℂ)) atTop (𝓝 (l 0)) :=
      (((continuous_apply 0).tendsto l).comp hl).congr fun k ↦ hiter k
    have hnorm : Tendsto (fun k : ℕ ↦ (k : ℝ)) atTop (𝓝 ‖l 0‖) := by
      simpa using h0.norm
    have hlt := hnorm.eventually (gt_mem_nhds (lt_add_one ‖l 0‖))
    obtain ⟨k, hk1, hk2⟩ := (hlt.and (eventually_ge_atTop (Nat.ceil (‖l 0‖ + 1)))).exists
    have hle : ‖l 0‖ + 1 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hk2)
    linarith

end MathlibExtTest.LinearAlgebra.Matrix.StationaryIterationConvergenceComplete
