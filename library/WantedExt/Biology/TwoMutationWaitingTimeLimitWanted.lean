/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.SuccessiveNeutralMutationMoran
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section

namespace WantedExt.Biology.TwoMutationWaitingTimeLimitWanted

open Filter MeasureTheory ProbabilityTheory
open WantedExt.Biology.SuccessiveNeutralMutationMoranWanted
open scoped ENNReal NNReal Topology

/-- **Stochastic tunneling limit of the waiting time for two mutations.** In a neutral Moran
population of $N$ individuals, all initially of type zero, let $\tau_2$ be the first time a
type-two individual appears. Let the successive mutation rates $u_1(N)$ and $u_2(N)$ be
positive. Suppose that, as $N\to\infty$, $N u_1(N)\to\lambda$ for some
$\lambda\in[0,\infty)$, $u_2(N)\to 0$, and $N\sqrt{u_2(N)}\to\infty$.

Then $\tau_2 N u_1(N)\sqrt{u_2(N)}$ converges in distribution to a probability law on
$[0,\infty)$. For $\lambda>0$ its density at $t\ge 0$ is
$h(t)\exp\!\left(-\int_0^t h(s)\,ds\right)$, where
$h(s)=\frac{1-\exp(-2s/\lambda)}{1+\exp(-2s/\lambda)}$.
For $\lambda=0$ it is the rate-one exponential law, with density $\exp(-t)$ at $t\ge 0$.

Source: R. Durrett, D. Schmidt and J. Schweinsberg, “A waiting time problem arising from the
study of multi-stage carcinogenesis,” Ann. Appl. Probab. 19 (2009), 676–718, §1, Theorem 1
and equation (1.1); electronic reprint arXiv:0707.2057v3. -/
theorem_wanted tendsto_scaledWaitingTime_two
    (u : ℕ+ → Fin 2 → ℝ) (hu : ∀ N j, 0 < u N j)
    (lam : ℝ) (_hlam : 0 ≤ lam)
    (_hfirst : Tendsto (fun N : ℕ+ => (N.1 : ℝ) * u N 0) atTop (𝓝 lam))
    (_hsecond : Tendsto (fun N => u N 1) atTop (𝓝 0))
    (_htunnel : Tendsto (fun N : ℕ+ => (N.1 : ℝ) * Real.sqrt (u N 1)) atTop atTop) :
    let ν : Measure ℝ :=
      if lam = 0 then expMeasure 1 else
        let h : ℝ → ℝ := fun s =>
          (1 - Real.exp (-(2 * s) / lam)) / (1 + Real.exp (-(2 * s) / lam))
        (volume.restrict (Set.Ici (0 : ℝ))).withDensity
          (fun t => ENNReal.ofReal (h t * Real.exp (-(∫ s in (0 : ℝ)..t, h s))))
    IsProbabilityMeasure ν ∧
      ∀ t : ℝ≥0,
        Tendsto (fun N : ℕ+ =>
          let μ := (successiveNeutralMutationMoran N.1 2 (u N) N.2 (Nat.le_succ 1) (hu N)).1
          let a := (N.1 : ℝ) * u N 0 * Real.sqrt (u N 1)
          μ.real {p | waitingTime N.1 2 p * ENNReal.ofReal a ≤ (t : ℝ≥0∞)})
          atTop (𝓝 (ν.real (Set.Iic (t : ℝ))))

end WantedExt.Biology.TwoMutationWaitingTimeLimitWanted
