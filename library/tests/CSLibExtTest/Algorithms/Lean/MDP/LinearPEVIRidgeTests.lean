/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearPEVIRidge
import Mathlib.Tactic

/-!
# Tests for the ridge updates of pessimistic value iteration

With no data, the ridge matrix is $\lambda I$ and the fitted weight is $0$. With one trajectory, one
state, one action, constant feature $1$, reward $1$, next value $0$ and $\lambda=1$, the fitted
weight is $1/2$. With the same feature, one state, one action and two stages, for arbitrary data and
real $\lambda,\beta$, every run has estimates in $[0, 2]$ at the first stage and in $[0, 1]$ at the
second, and a run exists.
-/

open Matrix Set
open Cslib.Algorithms.Lean.MarkovDecision.LinearPEVI

namespace CSLibExtTest.Algorithms.Lean.MDP.LinearPEVIRidgeTests

/-- **With no data ($K = 0$), for any states, actions, finite index set, feature map, rewards,
stage, next value and ridge parameter $\lambda$, the ridge matrix is $\lambda I$ and the fitted
weight is $0$.** -/
example {S A ι : Type} [Fintype ι] [DecidableEq ι] {H : ℕ} (φ : S × A → EuclideanSpace ℝ ι)
    (x : Fin 0 → Fin (H + 1) → S) (a : Fin 0 → Fin H → A) (r : Fin 0 → Fin H → ℝ) (lam : ℝ)
    (h : Fin H) (f : S → ℝ) :
    ridgeMatrix φ x a lam h = lam • 1 ∧ fittedWeight φ x a r lam h f = 0 := by
  constructor
  · ext i j; simp [ridgeMatrix, design]
  · ext i
    simp [fittedWeight, Cslib.MachineLearning.LeastSquares.ridgeEstimate, mulVec, dotProduct]

/-- **The constant feature $1$ in $\mathbb{R}^1$ on one state and one action.** -/
noncomputable def one : Unit × Unit → EuclideanSpace ℝ (Fin 1) := fun _ => WithLp.toLp 2 fun _ => 1

/-- **With one trajectory on one state and one action, the constant feature $1$, reward $1$, the
next value $0$ and $\lambda = 1$, the fitted weight minimizes $(1 - w)^2 + w^2$, and it is
$1/2$.** -/
example (x : Fin 1 → Fin 2 → Unit) (a : Fin 1 → Fin 1 → Unit) :
    fittedWeight one x a (fun _ _ => 1) 1 0 (fun _ => 0) = fun _ => 2⁻¹ := by
  obtain ⟨-, huniq⟩ := fittedWeight_spec one x a (fun _ _ => 1) one_pos 0 (fun _ => 0)
  refine (huniq _ ?_).symm
  simp only [one, dotProduct, Finset.univ_unique, Finset.sum_singleton]
  nlinarith [sq_nonneg (fittedWeight one x a (fun _ _ => 1) 1 0 (fun _ => 0) default - 2⁻¹)]

/-- **On one state and one action with two stages, for any dataset and any real $\lambda$ and
$\beta$, a run exists, and the estimates of every run lie in $[0, 2]$ at the first stage and in
$[0, 1]$ at the second.** -/
example {K : ℕ} (x : Fin K → Fin 3 → Unit) (a : Fin K → Fin 2 → Unit) (r : Fin K → Fin 2 → ℝ)
    (lam β : ℝ) :
    (∃ V Q π, IsLinearPEVIRun one x a r lam β V Q π) ∧
      ∀ V Q π, IsLinearPEVIRun one x a r lam β V Q π →
        V 0 () ∈ Icc (0 : ℝ) 2 ∧ V 1 () ∈ Icc (0 : ℝ) 1 := by
  refine ⟨exists_isLinearPEVIRun one x a r lam β, fun V Q π hrun => ⟨?_, ?_⟩⟩
  · simpa using value_mem_Icc hrun 0 ()
  · have := value_mem_Icc hrun 1 ()
    norm_num at this ⊢
    exact this

end CSLibExtTest.Algorithms.Lean.MDP.LinearPEVIRidgeTests
