/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Logistic growth with Laplace dispersal: cycle points, linearization and limiting systems

The logistic growth function and the two points of its period-two orbit, convolution of
complex profiles with the Laplace kernel, the linearization of the twice-iterated map at a
two-cycle, and the constant-coefficient systems that the eigenvalue equation of that
linearization approaches at the two ends of the line, with their exponents.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.LogisticLaplaceTwoCycle

noncomputable section

/-- **Logistic growth.** For a real rate $ρ$ and a real population $u$,
$F(u)=(1+ρ)u-ρu^2$.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§1) (not read; unverified)][church2026spatial]. -/
def logistic (ρ u : ℝ) : ℝ :=
  (1 + ρ) * u - ρ * u ^ 2

/-- **Lower point of the logistic two-cycle.** For a real rate $ρ$,
$n_-=(ρ+2-\sqrt{ρ^2-4})/(2ρ)$. For $ρ>2$ it is the smaller point of the period-two orbit of
logistic growth; for other $ρ$ it has no such meaning (for $|ρ|<2$ the radicand is negative and
its real square root is taken to be $0$).

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§1) (not read; unverified)][church2026spatial]. -/
def cycleLow (ρ : ℝ) : ℝ :=
  (ρ + 2 - Real.sqrt (ρ ^ 2 - 4)) / (2 * ρ)

/-- **Upper point of the logistic two-cycle.** For a real rate $ρ$,
$n_+=(ρ+2+\sqrt{ρ^2-4})/(2ρ)$. For $ρ>2$ it is the larger point of the period-two orbit of
logistic growth; for other $ρ$ it has no such meaning (for $|ρ|<2$ the radicand is negative and
its real square root is taken to be $0$).

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§1) (not read; unverified)][church2026spatial]. -/
def cycleHigh (ρ : ℝ) : ℝ :=
  (ρ + 2 + Real.sqrt (ρ ^ 2 - 4)) / (2 * ρ)

/-- **Laplace convolution of a complex profile.** For a real parameter $σ$ and a complex-valued
function $g$ on the line, $(K*g)(x)=\int (σ/2)e^{-σ|x-y|}g(y)\,dy$, the Bochner integral over
the real line (which is $0$ where the integrand is not integrable). -/
def laplaceConv (σ : ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y, ((σ / 2 * Real.exp (-σ * |x - y|) : ℝ) : ℂ) * g y

/-- **Linearization of the twice-iterated map at a two-cycle.** For a real function $F'$ (the
derivative of the growth function) and real profiles $N_0,N_1$, the operator taking a
complex-valued function $h$ to $K*\big(F'(N_1)\,K*(F'(N_0)h)\big)$, with $K$ the Laplace kernel
for $σ=1$. When $N_1=Q[N_0]$ and $F'$ is the derivative of $F$, this is the derivative at $N_0$
of $Q\circ Q$ by the chain rule, extended to complex-valued functions.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§1, Theorem 1.2) (not read; unverified)][church2026spatial]. -/
def twoCycleLinearization (F' : ℝ → ℝ) (N₀ N₁ : ℝ → ℝ) (h : ℝ → ℂ) : ℝ → ℂ :=
  laplaceConv 1 fun y => (F' (N₁ y) : ℂ) * laplaceConv 1 (fun z => (F' (N₀ z) : ℂ) * h z) y

/-- **Limiting first-order system.** For a complex $λ$ and real coefficients $a,b$, the matrix
of the system $h'=h_1$, $h_1'=h-(a/λ)v$, $v'=v_1$, $v_1'=v-bh$ in the coordinates
$(h,h_1,v,v_1)$, which for $λ\ne0$ is the first-order form of $λh''=λh-av$, $v''=v-bh$.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§1, Theorem 1.2) (not read; unverified)][church2026spatial]. -/
def limitMatrix (lam : ℂ) (a b : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 1, 0, 0;
     1, 0, -(a : ℂ) / lam, 0;
     0, 0, 0, 1;
     -(b : ℂ), 0, 1, 0]

/-- **Exponents of the limiting systems.** For a complex $λ$, a real $P$ and $j,k\in\{0,1\}$,
$ξ_{j,k}=(-1)^j\sqrt{1+(-1)^k\sqrt{P/λ}}$, with the principal complex square root
$z\mapsto z^{1/2}$.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§1, Theorem 1.2) (not read; unverified)][church2026spatial]. -/
def limitExponent (lam : ℂ) (P : ℝ) (j k : Fin 2) : ℂ :=
  (-1) ^ (j : ℕ) * (1 + (-1) ^ (k : ℕ) * ((P : ℂ) / lam) ^ (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)

end

end Domains.Biology.Dynamics.LogisticLaplaceTwoCycle
