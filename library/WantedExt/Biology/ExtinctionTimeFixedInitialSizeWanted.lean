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

namespace WantedExt.Biology.ExtinctionTimeFixedInitialSizeWanted

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology

/-- **Extinction time from a fixed initial size.** Start with a fixed population
$m\ge 1$, per-capita birth rate $\lambda\ge 0$, and natural death rate $\mu>0$.
On a probability space $(\Omega,\mathcal F,\mathbb P)$, use mutually independent,
measurable, mean-one exponential spacings for three clocks at each state $i$.
Run the clocks in calendar time at speeds $i\lambda$, $i\mu$, and
$i(i-1)\theta$, using the same spacings for every $\theta\ge 0$. A clock of
speed zero never rings. The population at each fixed time is a random variable.
While at $i$, it waits for the next ring of a clock at $i$, then increases by
one for a birth or decreases by one for either death. At a tie one of the
ringing clocks is used.

Write $\tau_\theta$ for the first time the population is zero, with value
$\infty$ if it never reaches zero. For each $\theta>0$, almost surely
$X_\theta(t)\le X_0(t)$ for all $t\ge 0$ and $\tau_\theta<\infty$.
As $\theta\downarrow 0$, if $\lambda\le\mu$ then $\tau_\theta\to\tau_0$
almost surely. If $\lambda>\mu$, the same convergence holds almost surely on
$\{\tau_0<\infty\}$. The survival event $\{\tau_0=\infty\}$ then has positive
probability, and for every $x\ge 0$,
$\mathbb P(\tau_\theta>x c_1\sqrt{\theta}\exp(c_2/\theta)\mid\tau_0=\infty)
\to\exp(-x)$, where
$c_1=(\lambda/(\lambda-\mu)^2)\sqrt{2\pi/\mu}$ and
$c_2=\lambda-\mu-\mu\ln(\lambda/\mu)$.

Source: Serik Sagitov and Altynay Shaimerdenova, “Extinction times for a
birth-death process with weak competition”, arXiv:1209.5182v3 (2015),
model (3), Section 3, Theorem 4.1 and equation (12). -/
theorem_wanted extinctionTime_asymptotics_of_fixed_initial_size
    {Ω : Type*} [_mΩ : MeasurableSpace Ω] (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (m : ℕ) (_hm : 0 < m) (lam mu : ℝ) (_hlam : 0 ≤ lam) (_hmu : 0 < mu)
    (E : (Fin 3 × ℕ × ℕ) → Ω → ℝ)
    (_hEmeas : ∀ a, Measurable (E a))
    (_hEind : iIndepFun E P)
    (_hExp : ∀ a (u : ℝ), 0 ≤ u →
      (P {ω | u < E a ω}).toReal = Real.exp (-u))
    (X : ℝ≥0 → ℝ≥0 → Ω → ℕ)
    (_hXmeas : ∀ θ t, Measurable (X θ t)) :
    let rate (θ : ℝ≥0) (i : ℕ) (j : Fin 3) : ℝ :=
      (i : ℝ) * (if j = 0 then lam else if j = 1 then mu
        else ((i - 1 : ℕ) : ℝ) * (θ : ℝ))
    let rings (θ : ℝ≥0) (i : ℕ) (j : Fin 3) (t : ℝ≥0) (ω : Ω) : Prop :=
      0 < rate θ i j ∧ ∃ n : ℕ,
        rate θ i j * (t : ℝ) = ∑ k ∈ Finset.range (n + 1), E (j, i, k) ω
    let followsClocks (ω : Ω) : Prop :=
      ∀ θ : ℝ≥0, X θ 0 ω = m ∧
        ∀ s t : ℝ≥0, s < t →
          let i := X θ s ω
          (∀ u : ℝ≥0, s < u → u < t → ∀ j : Fin 3, ¬ rings θ i j u ω) →
            ((∀ j : Fin 3, ¬ rings θ i j t ω) ∧ X θ t ω = i) ∨
            (∃ j : Fin 3, rings θ i j t ω ∧
              X θ t ω = (if j = 0 then i + 1 else i - 1))
    let τ (θ : ℝ≥0) (ω : Ω) : ℝ≥0∞ :=
      sInf {v : ℝ≥0∞ | ∃ t : ℝ≥0, X θ t ω = 0 ∧ v = (t : ℝ≥0∞)}
    let S : Set Ω := {ω | τ 0 ω = ⊤}
    let small := 𝓝[>] (0 : ℝ≥0)
    let converges (ω : Ω) : Prop :=
      Tendsto (fun θ => τ θ ω) small (𝓝 (τ 0 ω))
    let c₁ := lam / (lam - mu) ^ 2 * Real.sqrt (2 * Real.pi / mu)
    let c₂ := lam - mu - mu * Real.log (lam / mu)
    (∀ᵐ ω ∂P, followsClocks ω) →
      (∀ θ : ℝ≥0, 0 < θ → ∀ᵐ ω ∂P,
        (∀ t : ℝ≥0, X θ t ω ≤ X 0 t ω) ∧ τ θ ω < ⊤) ∧
      (lam ≤ mu → ∀ᵐ ω ∂P, converges ω) ∧
      (mu < lam →
        (∀ᵐ ω ∂P, τ 0 ω < ⊤ → converges ω) ∧
        0 < P S ∧
        ∀ x : ℝ, 0 ≤ x →
          Tendsto (fun θ : ℝ≥0 =>
            (P (S ∩ {ω | ENNReal.ofReal
              (x * c₁ * Real.sqrt (θ : ℝ) * Real.exp (c₂ / (θ : ℝ))) < τ θ ω})).toReal /
              (P S).toReal) small (𝓝 (Real.exp (-x))))

end WantedExt.Biology.ExtinctionTimeFixedInitialSizeWanted
