/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace WantedExt.Biology.EclipsePhaseIdentifiabilityWanted

/-- **Global identifiability in the eclipse-phase model from viral load.**
Consider the eclipse-phase system with positive parameters, nonnegative states on
$[0,\infty)$, and output $V$. Outside a Lebesgue-null set of choices of the six
parameters and the four initial state values, every other solution with the same
$V(t)$ for all $t \ge 0$ has the same values of $\beta$, $k$, $c$,
$\delta/K_\delta$, and $K_\delta\pi$. The alternative need not have the same
unobserved initial values or satisfy a genericity condition.

Source: Y. R. Liyanage, N. Heitzman-Breen, N. Tuncer and S. M. Ciupe,
“Identifiability investigation of within-host models of acute virus infection,”
Mathematical Biosciences and Engineering 21 (2024), Proposition 3,
doi:10.3934/mbe.2024325. -/
theorem_wanted globallyIdentifiableFromV :
    let time := Set.Ici (0 : ℝ)
    let solves (β k c δ Kδ πv : ℝ) (T I₁ I₂ V : ℝ → ℝ) : Prop :=
      0 < β ∧ 0 < k ∧ 0 < c ∧ 0 < δ ∧ 0 < Kδ ∧ 0 < πv ∧
      ∀ t ∈ time,
        0 ≤ T t ∧ 0 ≤ I₁ t ∧ 0 ≤ I₂ t ∧ 0 ≤ V t ∧
        HasDerivWithinAt T (-(β * T t * V t)) time t ∧
        HasDerivWithinAt I₁ (β * T t * V t - k * I₁ t) time t ∧
        HasDerivWithinAt I₂ (k * I₁ t - δ * I₂ t / (Kδ + I₂ t)) time t ∧
        HasDerivWithinAt V (πv * I₂ t - c * V t) time t
    ∃ N : Set (Fin 10 → ℝ), MeasureTheory.volume N = 0 ∧
      ∀ (β k c δ Kδ πv β' k' c' δ' Kδ' πv' : ℝ)
        (T I₁ I₂ V T' I₁' I₂' V' : ℝ → ℝ)
        (_htrue : solves β k c δ Kδ πv T I₁ I₂ V)
        (_halt : solves β' k' c' δ' Kδ' πv' T' I₁' I₂' V')
        (_hgeneric : ![β, k, c, δ, Kδ, πv, T 0, I₁ 0, I₂ 0, V 0] ∉ N)
        (_houtput : Set.EqOn V V' time),
        β = β' ∧ k = k' ∧ c = c' ∧
          δ / Kδ = δ' / Kδ' ∧ Kδ * πv = Kδ' * πv'

end WantedExt.Biology.EclipsePhaseIdentifiabilityWanted
