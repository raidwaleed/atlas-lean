/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.MetricSpace.Lipschitz
public import PhyslibExt.Circuits.IndexOneDuhamel

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import MathlibExt.Analysis.ODE.ExplicitEuler
import MathlibExt.Analysis.ODE.OneStepStability

/-!
# Explicit Euler error for an index-one linear descriptor system

## i. Overview

Let `A`, `B`, `C` and `D` be constant real matrices of compatible shapes on finite index types,
with `D` invertible, and let the forcing vectors `f` and `g` be `C²` in time. On a finite horizon
`[t₀, T]` with `t₀ < T`, consider the descriptor system `x' = A x + B y + f t`,
`0 = C x + D y + g t` with an initial pair `(x₀, y₀)` that is consistent at `t₀`, meaning
`C x₀ + D y₀ + g t₀ = 0`. Eliminating `y` gives the reduced equation
`x' = (A - B D⁻¹ C) x + (f t - B D⁻¹ g t)`, whose right-hand side is `C²` and globally Lipschitz
in the state with constant `L`, the operator norm of `A - B D⁻¹ C`.

Explicit Euler is applied to the reduced equation, `X (k + 1) = X k + h F (t₀ + k h) (X k)`, from
an arbitrary starting value `X 0`, and the algebraic vector is reconstructed from `X k` at the same
time sample, `Y k = -D⁻¹ (C X k + g (t₀ + k h))`. Then there is a constant `K ≥ 0`, independent of
the step `h`, of `X 0` and of the solution, such that for every step `h ∈ (0, T - t₀]` and every
`k` with `k h ≤ T - t₀`,

  `‖X k - x (t₀ + k h)‖ ≤ exp (L (T - t₀)) ‖X 0 - x₀‖ + K h`,

and the reconstructed algebraic error is at most `‖D⁻¹ C‖` times the same bound. The initial
mismatch `X 0 - x₀` enters through the factor `exp (L (T - t₀))`; the `O(h)` part comes from the
first-order convergence of explicit Euler for a `C²` right-hand side. Norms are the sup norms of
`n → ℝ` and `m → ℝ` in the given coordinates, so state and time scales are fixed by the choice of
coordinates: a positive diagonal rescaling is another instance of the same theorem, with its own
`L`, `‖D⁻¹ C‖` and `K`.

The proof feeds the reduced field to
`MathlibExt.Analysis.ODE.ExplicitEulerWanted.explicit_euler_first_order_convergence`, which also
supplies a solution on the horizon. Uniqueness of solutions of Lipschitz equations identifies every
horizon solution through `x₀` with that one, the one-step stability estimate
`MathlibExt.Analysis.ODE.OneStepMethod.norm_sub_le_of_lipschitzWith` propagates the initial
mismatch, and the reconstruction map, affine with linear part `-D⁻¹ C`, transfers the state bound
to the algebraic component. Existence on the horizon only needs continuous forcing: it restricts
the global solution of
`PhyslibExt.Circuits.IndexOneDuhamel.descriptor_existsUnique_of_consistentPair`.

## ii. Key results

- `solvesDescriptorOn_iff`: on the horizon, a pair solves the descriptor system exactly when its
  state solves the reduced equation and its algebraic component is the reconstruction.
- `exists_solvesDescriptorOn`: with continuous forcing, a consistent initial pair is reached by a
  solution on every horizon.
- `norm_sub_le_of_isReducedEulerSequence`: Euler sequences of the reduced field separate at most by
  the factor `exp (L k h)`.
- `indexOneEuler_error`: existence on the horizon, and the state and reconstructed algebraic error
  bounds of explicit Euler, including the initial error.
- `scalarEuler_twoStepSizes`, `not_forall_le_of_not_consistentPair`: a scalar fixture with two step
  sizes and a nonzero initial mismatch, and an inconsistent algebraic value that inherits no `O(h)`
  bound.

## iii. Table of contents

- A. Reduced field, constants, horizon solutions and Euler iterates
- B. Provider hypotheses and the reduction on the horizon
- C. Error propagation and the error bound
- D. Validation

## iv. References

- E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd ed., Springer Series in Computational Mathematics 8, Springer, 1993,
  Section I.7: convergence of Euler polygons with an error bound of the form
  `exp (L (T - t₀))` times the initial error plus a term of order `h`.
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd ed., Springer Series in Computational Mathematics 14,
  Springer, 1996, Section VI.1: index-one problems solved through the reduced (state space) form.
- P. Kunkel and V. Mehrmann, *Differential-Algebraic Equations: Analysis and Numerical Solution*,
  EMS Textbooks in Mathematics, European Mathematical Society, 2006: consistent initial values and
  index-one reduction of linear descriptor systems with constant coefficients.

## A. Reduced field, constants, horizon solutions and Euler iterates
-/

@[expose] public section

open Matrix MathlibExt.LinearAlgebra.Matrix.BlockSolutionEquiv
open PhyslibExt.Circuits.IndexOneElimination PhyslibExt.Circuits.IndexOneDuhamel

namespace PhyslibExt.Circuits.IndexOneEulerBridge

/-- The reduced vector field of the index-one system,
`(t, v) ↦ (A - B D⁻¹ C) v + (f t - B D⁻¹ g t)`. -/
noncomputable def reducedField {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) [Invertible D]
    (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) : ℝ → (n → ℝ) → (n → ℝ) :=
  fun t v => schur A B C D *ᵥ v + reducedForcingPath B D f g t

/-- The Lipschitz constant of the reduced field in the state: the operator norm of the reduced
operator on `n → ℝ` with its sup norm. -/
noncomputable def reducedLipschitzConstant {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) [Invertible D] : NNReal :=
  ‖reducedOperator A B C D‖₊

/-- The reconstruction gain `‖D⁻¹ * C‖`: the operator norm of `v ↦ (D⁻¹ * C) *ᵥ v` from the
state space `n → ℝ` to the algebraic space `m → ℝ`, both with their sup norms. -/
noncomputable def reconstructionGain {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (C : Matrix m n ℝ) (D : Matrix m m ℝ) [Invertible D] : ℝ :=
  ‖LinearMap.toContinuousLinearMap (Matrix.toLin' (D⁻¹ * C))‖

/-- A trajectory pair solves the descriptor system on the horizon `[t₀, T]`: at every time of the
horizon, `x` has derivative `A x + B y + f t` and the algebraic equation holds. No regularity is
required of `y`. -/
def SolvesDescriptorOn {n m : Type*} [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) (t₀ T : ℝ) (x : ℝ → n → ℝ) (y : ℝ → m → ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ T,
    HasDerivAt x (A *ᵥ x t + B *ᵥ y t + f t) t ∧ C *ᵥ x t + D *ᵥ y t + g t = 0

/-- `X` is an explicit-Euler sequence for the reduced field with step `h` from time `t₀`, in the
exact recursion form of the explicit-Euler provider. The initial value `X 0` is free, so an
initial mismatch is allowed. -/
def IsReducedEulerSequence {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) [Invertible D]
    (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) (t₀ h : ℝ) (X : ℕ → n → ℝ) : Prop :=
  ∀ k : ℕ, X (k + 1) = X k + h • reducedField A B C D f g (t₀ + (k : ℝ) * h) (X k)

/-- The algebraic iterates reconstructed from the Euler state iterates at the same time samples
`t₀ + k h`. -/
noncomputable def reconstructedAlgebraic {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (C : Matrix m n ℝ) (D : Matrix m m ℝ) [Invertible D] (g : ℝ → m → ℝ) (t₀ h : ℝ)
    (X : ℕ → n → ℝ) : ℕ → m → ℝ :=
  fun k => algebraicReconstruction D C (X k) (g (t₀ + (k : ℝ) * h))

/-! ### B. Provider hypotheses and the reduction on the horizon -/

/-- **C² hypothesis of the provider.** `C²` forcing gives a `C²` reduced field. -/
lemma contDiff_reducedField {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) [Invertible D]
    (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (Function.uncurry (reducedField A B C D f g)) := by
  have hfun : Function.uncurry (reducedField A B C D f g) =
      fun p : ℝ × (n → ℝ) => (schur A B C D).mulVecLin.toContinuousLinearMap p.2
        + reducedForcingPath B D f g p.1 := by
    funext ⟨t, v⟩
    simp [reducedField]
  rw [hfun]
  exact ((schur A B C D).mulVecLin.toContinuousLinearMap.contDiff.comp contDiff_snd).add
    ((hf.sub (B.mulVecLin.toContinuousLinearMap.contDiff.comp
      (D⁻¹.mulVecLin.toContinuousLinearMap.contDiff.comp hg))).comp contDiff_fst)

/-- **Lipschitz hypothesis of the provider.** At every time the reduced field is Lipschitz in
the state with constant `reducedLipschitzConstant`. -/
lemma lipschitzWith_reducedField {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    [Invertible D] (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) (t : ℝ) :
    LipschitzWith (reducedLipschitzConstant A B C D) (reducedField A B C D f g t) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [reducedField, ← reducedOperator_apply, dist_add_right]
  exact (reducedOperator A B C D).lipschitzWith.dist_le_mul x y

/-- Pointwise index-one elimination: with `y` the algebraic reconstruction, the right-hand side of
the differential equation is the reduced field. -/
private lemma descriptorRHS_eq_reducedField {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    [Invertible D] (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) (t : ℝ) (x : n → ℝ) (y : m → ℝ)
    (hy : y = algebraicReconstruction D C x (g t)) :
    A *ᵥ x + B *ᵥ y + f t = reducedField A B C D f g t x := by
  rw [hy]
  simp only [reducedField, reducedForcingPath, algebraicReconstruction, schur, reducedForcing,
    Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_neg, Matrix.mulVec_add,
    Matrix.mul_assoc]
  abel

/-- **Index-one reduction on the horizon.** With invertible `D`, a pair solves the descriptor
system on `[t₀, T]` exactly when `x` solves the reduced equation there and `y` is the algebraic
reconstruction at every time of the horizon. -/
theorem solvesDescriptorOn_iff {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) [Invertible D]
    (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) (t₀ T : ℝ) (x : ℝ → n → ℝ) (y : ℝ → m → ℝ) :
    SolvesDescriptorOn A B C D f g t₀ T x y ↔
      (∀ t ∈ Set.Icc t₀ T, HasDerivAt x (reducedField A B C D f g t (x t)) t) ∧
        ∀ t ∈ Set.Icc t₀ T, y t = algebraicReconstruction D C (x t) (g t) := by
  rw [← forall₂_and]
  refine forall₂_congr fun t _ => ?_
  have halg : C *ᵥ x t + D *ᵥ y t + g t = 0 ↔ y t = algebraicReconstruction D C (x t) (g t) :=
    ⟨eq_algebraicReconstruction_of_algebraicEquation C D _ _ _,
      algebraicEquation_of_eq_algebraicReconstruction C D _ _ _⟩
  rw [halg]
  exact and_congr_left fun hy => by rw [descriptorRHS_eq_reducedField A B C D f g t _ _ hy]

/-- **Existence on the horizon.** With continuous forcing and a consistent initial pair, the
descriptor system has a solution on `[t₀, T]` through `(x₀, y₀)`, for every horizon: the global
solution of `PhyslibExt.Circuits.IndexOneDuhamel.descriptor_existsUnique_of_consistentPair`
restricted to it. -/
theorem exists_solvesDescriptorOn {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) [Invertible D]
    (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) (hf : Continuous f) (hg : Continuous g) (t₀ T : ℝ)
    (x₀ : n → ℝ) (y₀ : m → ℝ) (hcons : consistentPair C D (g t₀) x₀ y₀) :
    ∃ x : ℝ → n → ℝ, ∃ y : ℝ → m → ℝ,
      x t₀ = x₀ ∧ y t₀ = y₀ ∧ SolvesDescriptorOn A B C D f g t₀ T x y := by
  classical
  obtain ⟨x, y, ⟨hd, hde, halg⟩, hx0, hy0, -⟩ :=
    descriptor_existsUnique_of_consistentPair A B C D f g hf hg t₀ x₀ y₀ hcons
  exact ⟨x, y, hx0, hy0, fun t _ => ⟨hde t ▸ (hd t).hasDerivAt, halg t⟩⟩

/-! ### C. Error propagation and the error bound -/

/-- **Initial-error propagation.** Two reduced Euler sequences with the same nonnegative step
differ, after `k` steps, by at most `exp (L k h)` times their initial difference, where `L` is
the reduced Lipschitz constant. This is the one-step stability estimate
`MathlibExt.Analysis.ODE.OneStepMethod.norm_sub_le_of_lipschitzWith` on the grid `t₀ + j h`, with
no perturbation. -/
lemma norm_sub_le_of_isReducedEulerSequence {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ)
    (D : Matrix m m ℝ) [Invertible D] (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) (t₀ h : ℝ) (hh : 0 ≤ h)
    (X X' : ℕ → n → ℝ) (hX : IsReducedEulerSequence A B C D f g t₀ h X)
    (hX' : IsReducedEulerSequence A B C D f g t₀ h X') (k : ℕ) :
    ‖X k - X' k‖ ≤
      Real.exp ((reducedLipschitzConstant A B C D : ℝ) * ((k : ℝ) * h)) * ‖X 0 - X' 0‖ := by
  have hstep : ∀ j : ℕ, (t₀ + ((j + 1 : ℕ) : ℝ) * h) - (t₀ + (j : ℝ) * h) = h := fun j => by
    push_cast
    ring
  have key := MathlibExt.Analysis.ODE.OneStepMethod.norm_sub_le_of_lipschitzWith
    (Φ := fun s v _ => reducedField A B C D f g s v) (t := fun j : ℕ => t₀ + (j : ℝ) * h)
    (δ := 0) (J := k) (fun j _ => by linarith [hstep j])
    (fun j _ => lipschitzWith_reducedField A B C D f g _)
    (fun j _ => by simpa only [hstep j] using hX j)
    (fun j _ => by simpa only [hstep j, Pi.zero_apply, add_zero] using hX' j) k le_rfl
  simpa using key

/-- **Reconstruction error at a common time sample.** Reconstructing two states with the same
algebraic forcing value gives algebraic values at distance at most `‖D⁻¹ * C‖` times the state
distance. -/
lemma norm_algebraicReconstruction_sub_le {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] (C : Matrix m n ℝ) (D : Matrix m m ℝ) [Invertible D]
    (u w : n → ℝ) (g₀ : m → ℝ) :
    ‖algebraicReconstruction D C u g₀ - algebraicReconstruction D C w g₀‖ ≤
      reconstructionGain C D * ‖u - w‖ := by
  have hdiff : algebraicReconstruction D C u g₀ - algebraicReconstruction D C w g₀ =
      -((LinearMap.toContinuousLinearMap (Matrix.toLin' (D⁻¹ * C))) (u - w)) := by
    simp only [algebraicReconstruction, sub_neg_eq_add, Matrix.mulVec_add, Matrix.mulVec_sub,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    abel
  rw [hdiff, norm_neg]
  exact ContinuousLinearMap.le_opNorm _ _

/-- **Explicit Euler for the index-one system (headline).** Let `D` be invertible, the forcing
`f, g` be `C²`, `t₀ < T`, and `(x₀, y₀)` be consistent at `t₀`. Then (1) the descriptor system has
a solution on `[t₀, T]` through `(x₀, y₀)`; and (2) there is a constant `K ≥ 0` such that, for
every solution `(x, y)` on `[t₀, T]` with `x t₀ = x₀`, every step `h ∈ (0, T - t₀]`, every
explicit-Euler sequence `X` of the reduced field with step `h` (any initial value `X 0`) and every
`k` with `k h ≤ T - t₀`, the state error at `t₀ + k h` is at most
`exp (L (T - t₀)) ‖X 0 - x₀‖ + K h`, and the error of the algebraic value reconstructed at the
same time sample is at most `‖D⁻¹ * C‖` times that bound. -/
theorem indexOneEuler_error {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [DecidableEq m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ)
    [Invertible D] (f : ℝ → n → ℝ) (g : ℝ → m → ℝ) (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (t₀ T : ℝ) (hT : t₀ < T) (x₀ : n → ℝ) (y₀ : m → ℝ)
    (hcons : consistentPair C D (g t₀) x₀ y₀) :
    (∃ x : ℝ → n → ℝ, ∃ y : ℝ → m → ℝ,
        x t₀ = x₀ ∧ y t₀ = y₀ ∧ SolvesDescriptorOn A B C D f g t₀ T x y) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        ∀ (x : ℝ → n → ℝ) (y : ℝ → m → ℝ), x t₀ = x₀ →
          SolvesDescriptorOn A B C D f g t₀ T x y →
          ∀ h ∈ Set.Ioc 0 (T - t₀), ∀ X : ℕ → n → ℝ,
            IsReducedEulerSequence A B C D f g t₀ h X →
            ∀ k : ℕ, (k : ℝ) * h ≤ T - t₀ →
              ‖X k - x (t₀ + (k : ℝ) * h)‖ ≤
                  Real.exp ((reducedLipschitzConstant A B C D : ℝ) * (T - t₀)) *
                    ‖X 0 - x₀‖ + K * h ∧
                ‖reconstructedAlgebraic C D g t₀ h X k - y (t₀ + (k : ℝ) * h)‖ ≤
                  reconstructionGain C D *
                    (Real.exp ((reducedLipschitzConstant A B C D : ℝ) * (T - t₀)) *
                      ‖X 0 - x₀‖ + K * h) := by
  obtain ⟨xE, hxE0, hxE, CE, hC⟩ :=
    MathlibExt.Analysis.ODE.ExplicitEulerWanted.explicit_euler_first_order_convergence
      (reducedField A B C D f g) t₀ T x₀ (reducedLipschitzConstant A B C D) hT
      (contDiff_reducedField A B C D f g hf hg)
      fun t _ => lipschitzWith_reducedField A B C D f g t
  refine ⟨exists_solvesDescriptorOn A B C D f g hf.continuous hg.continuous t₀ T x₀ y₀ hcons,
    max CE 0, le_max_right _ _, ?_⟩
  intro x y hx0 hsol h hh X hX k hkh
  obtain ⟨hxred, hyrec⟩ := (solvesDescriptorOn_iff A B C D f g t₀ T x y).1 hsol
  have hunique : Set.EqOn x xE (Set.Icc t₀ T) :=
    ODE_solution_unique_of_mem_Icc_right (v := reducedField A B C D f g) (s := fun _ => Set.univ)
      (fun t _ => (lipschitzWith_reducedField A B C D f g t).lipschitzOnWith)
      (HasDerivAt.continuousOn hxred)
      (fun t ht => (hxred t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun _ _ => Set.mem_univ _) (HasDerivAt.continuousOn hxE)
      (fun t ht => (hxE t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (fun _ _ => Set.mem_univ _) (hx0.trans hxE0.symm)
  let X' : ℕ → n → ℝ := Nat.rec x₀
    fun k Xk => Xk + h • reducedField A B C D f g (t₀ + (k : ℝ) * h) Xk
  have hmem : t₀ + (k : ℝ) * h ∈ Set.Icc t₀ T :=
    ⟨le_add_of_nonneg_right (mul_nonneg k.cast_nonneg hh.1.le), by linarith⟩
  have hstab : ‖X k - X' k‖ ≤
      Real.exp ((reducedLipschitzConstant A B C D : ℝ) * (T - t₀)) * ‖X 0 - x₀‖ :=
    (norm_sub_le_of_isReducedEulerSequence A B C D f g t₀ h hh.1.le X X' hX
      (fun _ => rfl) k).trans (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hkh (by positivity))) (norm_nonneg _))
  have hprov : ‖X' k - x (t₀ + (k : ℝ) * h)‖ ≤ max CE 0 * h := by
    rw [hunique hmem]
    exact (hC h hh X' rfl (fun _ => rfl) k hkh).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hh.1.le)
  have hstate := (norm_sub_le_norm_sub_add_norm_sub (X k) (X' k) (x (t₀ + (k : ℝ) * h))).trans
    (add_le_add hstab hprov)
  refine ⟨hstate, ?_⟩
  rw [reconstructedAlgebraic, hyrec _ hmem]
  exact (norm_algebraicReconstruction_sub_le C D _ _ _).trans
    (mul_le_mul_of_nonneg_left hstate (norm_nonneg _))

/-! ### D. Validation -/

-- The scalar fixture below uses `D = 1`; its invertibility is a local instance only.
attribute [local instance] invertibleOne

/-- Scalar fixture: `x' = y`, `0 = x + y` (so `y = -x` and the reduced equation is `x' = -x`),
with zero forcing. The iterates `X k = (11/10) (1 - h)^k` start with initial mismatch `1/10`
against the exact initial state `1`. -/
noncomputable def scalarEulerIterates (h : ℝ) : ℕ → Fin 1 → ℝ :=
  fun k _ => (11 / 10 : ℝ) * (1 - h) ^ k

/-- **Two step sizes and a nonzero initial mismatch.** For every real step size `h` (no
restriction `h ∈ {1/2, 1/4}` is needed), the scalar iterates are a reduced Euler sequence of the
fixture with initial mismatch `1/10`, the reconstructed algebraic iterates are their negatives, and
`(e^{-t}, -e^{-t})` is a solution on `[0, 1]` through the consistent pair `(1, -1)`; at the horizon
`T = 1` the iterates take the values `11/40` (two steps of `1/2`) and `891/2560` (four steps of
`1/4`). -/
lemma scalarEuler_twoStepSizes (h : ℝ) :
    IsReducedEulerSequence (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ => 0) (fun _ _ => 0)
        0 h (scalarEulerIterates h) ∧
      scalarEulerIterates h 0 - (fun _ => 1) = (fun _ => 1 / 10) ∧
      (∀ k, reconstructedAlgebraic (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ _ => 0) 0 h
          (scalarEulerIterates h) k = -scalarEulerIterates h k) ∧
      consistentPair (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (fun _ => 0) (fun _ => 1) (fun _ => -1) ∧
      SolvesDescriptorOn (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ _ => 0) (fun _ _ => 0)
        0 1 (fun t _ => Real.exp (-t)) (fun t _ => -Real.exp (-t)) ∧
      scalarEulerIterates (1 / 2) 2 = (fun _ => 11 / 40) ∧
      scalarEulerIterates (1 / 4) 4 = (fun _ => 891 / 2560) := by
  refine ⟨fun k => ?_, ?_, fun k => ?_, ?_, fun t _ => ⟨?_, ?_⟩, ?_, ?_⟩
  · ext i
    simp [scalarEulerIterates, reducedField, reducedForcingPath, reducedForcing, schur,
      Matrix.neg_mulVec, pow_succ]
    ring
  · ext i
    norm_num [scalarEulerIterates]
  · ext i
    simp [reconstructedAlgebraic, algebraicReconstruction]
  · ext i
    simp
  · convert (hasDerivAt_neg t).exp.smul_const (fun _ : Fin 1 => (1 : ℝ)) using 1 <;>
      ext <;> simp
  · ext i
    simp
  · ext i
    norm_num [scalarEulerIterates]
  · ext i
    norm_num [scalarEulerIterates]

/-- **An inconsistent algebraic reconstruction does not inherit the error bound.** If `y₀'` is
not consistent with `x₀` at `t₀`, then even with zero state error its distance to the exact
algebraic value at `t₀` is a positive constant, so it is bounded by `K h` for no constant `K` and
all steps `h ∈ (0, T - t₀]`. -/
lemma not_forall_le_of_not_consistentPair {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq m] (C : Matrix m n ℝ) (D : Matrix m m ℝ) [Invertible D] (g : ℝ → m → ℝ)
    (t₀ T : ℝ) (hT : t₀ < T) (x₀ : n → ℝ) (y₀' : m → ℝ)
    (hbad : ¬ consistentPair C D (g t₀) x₀ y₀') (K : ℝ) :
    ¬ ∀ h ∈ Set.Ioc 0 (T - t₀),
      ‖y₀' - algebraicReconstruction D C x₀ (g t₀)‖ ≤ K * h := by
  intro hall
  have hpos : 0 < ‖y₀' - algebraicReconstruction D C x₀ (g t₀)‖ :=
    norm_pos_iff.2 (sub_ne_zero.2
      (mt (consistentPair_iff_eq_algebraicReconstruction C D _ _ _).2 hbad))
  have h0 : Filter.Tendsto (fun h => K * h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using ((continuous_const_mul K).tendsto 0).mono_left nhdsWithin_le_nhds
  exact hpos.not_ge (ge_of_tendsto h0
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT (sub_pos.2 hT)) hall))


end PhyslibExt.Circuits.IndexOneEulerBridge
