/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace WantedExt.Biology.FiniteNJointDistanceLawWanted

/-- **Finite-$N$ joint law of inter-particle distances.**
Let $N\ge 2$. On a common probability space, let the initial locations be independent
and identically distributed, independently of all subsequent draws. At each step,
independently of the past, draw a uniform ordered pair of distinct particles $(i,j)$
and an independent offset $\Delta$ with symmetric centered probability law $\nu$ and
finite variance $\sigma^2>0$. Replace $X_i$ by $X_j+\Delta$ and leave the other locations
unchanged. The positions and draws are measurable.

Write $\bar X_i^n=(X_i^n-\langle X^n\rangle)/\sqrt N$ and
$D_{1j}^n=\bar X_1^n-\bar X_j^n$. For each $1\le k<N$, the law of
$(D_{12}^n,\ldots,D_{1,k+1}^n)$ converges weakly to a probability measure with
characteristic function $\psi_N^k$. Put $\psi_N^0=1$,
$\phi_N(t)=\mathbb E[\exp(\mathrm i t\Delta/\sqrt N)]$, and $S=\sum_{i=1}^k s_i$.
Let $s^{\setminus i}$ be $s$ with coordinate $i$ deleted, and let $e_j$ be the
$j$th unit vector in the shortened list. Then
$$
\psi_N^k(s)=
\frac{\sum_{i=1}^k\left[
  (\phi_N(S)+\phi_N(s_i))\psi_N^{k-1}(s^{\setminus i})
  +\phi_N(s_i)\sum_{j=1}^{k-1}\psi_N^{k-1}(s^{\setminus i}+s_i e_j)
\right]}
{(k+1)(N-1)-(N-k-1)\left(\phi_N(S)+\sum_{i=1}^k\phi_N(s_i)\right)}.
$$

Source: Cecilia González-Tokman and Dietmar B. Oelz, “Asymptotic limits of transient
patterns in a continuous-space interacting particle system”, Theorem 5.1 in
arXiv:2409.19175v1; initial locations in arXiv:2409.19175v1, §1, and rescaling in §2. -/
theorem_wanted joint_distance_law_tendsto_and_recursion
    {N : ℕ} (_hN : 2 ≤ N)
    {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (X : ℕ → Ω → Fin N → ℝ) (Z : ℕ → Ω → (Fin N × Fin N) × ℝ)
    (_hX : ∀ n, Measurable (X n)) (_hZ : ∀ n, Measurable (Z n))
    (_hInitIndep : iIndepFun (fun (i : Fin N) (ω : Ω) => X 0 ω i) P)
    (_hInitLaw : ∀ i j : Fin N,
      Measure.map (fun ω => X 0 ω i) P = Measure.map (fun ω => X 0 ω j) P)
    (_hInitDraws : IndepFun (X 0) (fun (ω : Ω) (n : ℕ) => Z n ω) P)
    (_hDraws : iIndepFun Z P)
    (ν : Measure ℝ) [_hν : IsProbabilityMeasure ν] (σ : ℝ)
    (_hSymm : Measure.map (fun z : ℝ => -z) ν = ν)
    (_hCentered : (∫ z : ℝ, z ∂ν) = 0)
    (_hSecond : Integrable (fun z : ℝ => z ^ 2) ν)
    (_hVar : (∫ z : ℝ, z ^ 2 ∂ν) = σ ^ 2) (_hPositive : 0 < σ ^ 2)
    (_hDrawLaw : ∀ (n : ℕ) (i j : Fin N) (B : Set ℝ), MeasurableSet B →
      P {ω | (Z n ω).1 = (i, j) ∧ (Z n ω).2 ∈ B} =
        (if i = j then 0 else ν B / ((N * (N - 1) : ℕ) : ℝ≥0∞)))
    (_hUpdate : ∀ n : ℕ, ∀ᵐ ω ∂P, ∀ a : Fin N,
      X (n + 1) ω a =
        if a = (Z n ω).1.1 then X n ω ((Z n ω).1.2) + (Z n ω).2
        else X n ω a) :
    let Y (n : ℕ) (ω : Ω) (i : Fin N) : ℝ :=
      (X n ω i - (∑ a : Fin N, X n ω a) / (N : ℝ)) / Real.sqrt (N : ℝ)
    let D (k : ℕ) (hk : k < N) (n : ℕ) (ω : Ω) (l : Fin k) : ℝ :=
      Y n ω (Fin.castLE hk (0 : Fin (k + 1))) - Y n ω (Fin.castLE hk l.succ)
    let φ (t : ℝ) : ℂ :=
      ∫ z : ℝ, Complex.exp (Complex.I * Complex.ofReal (t * z / Real.sqrt (N : ℝ))) ∂ν
    ∃ μ : (k : ℕ) → k < N → ProbabilityMeasure (Fin k → ℝ),
      let ψ (k : ℕ) (hk : k < N) (s : Fin k → ℝ) : ℂ :=
        ∫ x : (Fin k → ℝ),
          Complex.exp (Complex.I * Complex.ofReal (∑ j : Fin k, s j * x j))
            ∂(μ k hk : Measure (Fin k → ℝ))
      (∀ (k : ℕ) (hk : k < N), 1 ≤ k →
        ∀ f : BoundedContinuousFunction (Fin k → ℝ) ℝ,
          Tendsto (fun n => ∫ ω, f (D k hk n ω) ∂P) atTop
            (𝓝 (∫ x, f x ∂(μ k hk : Measure (Fin k → ℝ))))) ∧
      (∀ (h0 : 0 < N) (s : Fin 0 → ℝ), ψ 0 h0 s = 1) ∧
      ∀ (r : ℕ) (hr : r < N) (hk : r + 1 < N) (s : Fin (r + 1) → ℝ),
        let S := ∑ i : Fin (r + 1), s i
        let prev := ψ r hr
        ψ (r + 1) hk s =
          (∑ i : Fin (r + 1),
            ((φ S + φ (s i)) * prev (fun l => s (i.succAbove l)) +
              φ (s i) * (∑ j : Fin r, prev (fun l =>
                s (i.succAbove l) + (if l = j then s i else 0))))) /
          (((r : ℂ) + 2) * ((N : ℂ) - 1) -
            ((N : ℂ) - ((r : ℂ) + 2)) * (φ S + ∑ i : Fin (r + 1), φ (s i)))

end WantedExt.Biology.FiniteNJointDistanceLawWanted
