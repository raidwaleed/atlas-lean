/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ExtinctionTimeContinuity
public import Domains.Biology.Epidemiology.PrunedCMJ
public import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Quantile convergence of the extinction time of a vaccinated branching-process epidemic

For the Crump–Mode–Jagers epidemic pruned by a vaccination function, the module states the
convergence of the quantiles of the extinction time recorded on the repository page, under
uniform convergence of the vaccination functions on $[0, \infty)$.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ExtinctionQuantileConvergenceWanted

open Filter Topology MeasureTheory
open scoped NNReal ENNReal

/-- **Quantile convergence of the extinction time.** Let $Z$ be a non-explosive
Crump–Mode–Jagers branching process started from one infective, whose life histories
$(I, \xi)$, an infectious period $I$ and a point process $\xi$ of contact times, are independent
and identically distributed, and let a vaccination function $\alpha : [0, \infty) \to [0, 1]$
delete each birth at time $s$, together with all its descendants, with probability $\alpha(s)$.
Let $T_\alpha$ be the extinction time of the vaccinated process, the first time with no
infective, $v_\alpha(t) = \mathbb{P}(T_\alpha \leq t)$ its distribution function and
$t_{\alpha, p} = \inf\{t : v_\alpha(t) \geq p\}$ its quantile of order $p \in (0, 1)$, with
$t_{\alpha, p} = \infty$ when $v_\alpha(t) < p$ for all $t$. If vaccination functions $\alpha_n$
converge to $\alpha$ uniformly on $[0, \infty)$, $t_{\alpha, p} < \infty$ and $v_\alpha$ is
continuous and strictly increasing at $t_{\alpha, p}$, then $t_{\alpha_n, p} \to t_{\alpha, p}$.
Realizing the process as a random family tree whose birth times and infectious periods come
almost surely from the life histories, with the deletions decided by independent marks uniform on
$[0, 1]$, the source's coupling construction; taking each infectious period finite, with contacts
producing infectives only during it, its end included; counting an infective from its birth up to
but not including the end of its infectious period; requiring the vaccination functions to be
measurable, which the page leaves implicit and which the vaccinated processes need to be random
objects; and reading "strictly increasing at $t$" as $v_\alpha(s) < v_\alpha(t)$ for all $s < t$
and $v_\alpha(t) < v_\alpha(s')$ for all finite $s' > t$ are introduced here.

Source: as stated on the repository page `graph/roadmap/Biology/epidemiology/`
`stochastic-epidemic-models/time-varying-vaccination-of-branching-process-epidemics/`
`quantile-convergence-of-the-extinction-time.md`, which credits [Frank Ball, Miguel González,
Rodrigo Martínez and Maroussia Slavtchova-Bojkova, *Stochastic monotonicity and continuity
properties of functions defined on Crump-Mode-Jagers branching processes, with application to
vaccination in epidemic modelling* (arXiv (2014), Section 2 (model and coupling construction),
Corollary 3.3(b))][ball2014stochasticarxiv] (not read; unverified); [published as *Bernoulli* 20(4)
(2014), 2076–2101][ball2014stochastic] (not read; unverified). -/
theorem_wanted tendsto_extinctionQuantile {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    (L : Pruned.Law Ω U) (ν : Measure Pruned.CMJ.History)
    (X : Ω → List ℕ → Pruned.CMJ.History) (hX_meas : ∀ a, Measurable fun ω => X ω a)
    (hX_indep : ProbabilityTheory.iIndepFun (fun a ω => X ω a) L.μ)
    (hX_law : ∀ a, L.μ.map (fun ω => X ω a) = ν)
    (hX_tree : ∀ᵐ ω ∂L.μ, (L.tree ω).birth = Pruned.CMJ.birthTime (X ω) ∧
      ∀ a, (L.tree ω).life a = ((X ω a).1 : ℝ≥0∞))
    (α : Pruned.Program) (hα_meas : Measurable α) (αs : ℕ → Pruned.Program)
    (hαs_meas : ∀ n, Measurable (αs n)) (hα : TendstoUniformly αs α atTop)
    (p : ℝ≥0∞) (hp : p ∈ Set.Ioo 0 1) (hfin : Pruned.quant L Pruned.extinct α p < ∞)
    (hcont : ContinuousAt (Pruned.cdf L Pruned.extinct α) (Pruned.quant L Pruned.extinct α p))
    (hstrict_left : ∀ x, x < Pruned.quant L Pruned.extinct α p →
      Pruned.cdf L Pruned.extinct α x <
        Pruned.cdf L Pruned.extinct α (Pruned.quant L Pruned.extinct α p))
    (hstrict_right : ∀ x, Pruned.quant L Pruned.extinct α p < x → x < ∞ →
      Pruned.cdf L Pruned.extinct α (Pruned.quant L Pruned.extinct α p) <
        Pruned.cdf L Pruned.extinct α x) :
    Tendsto (fun n => Pruned.quant L Pruned.extinct (αs n) p) atTop
      (𝓝 (Pruned.quant L Pruned.extinct α p))

end WantedExt.Biology.Epidemiology.ExtinctionQuantileConvergenceWanted
