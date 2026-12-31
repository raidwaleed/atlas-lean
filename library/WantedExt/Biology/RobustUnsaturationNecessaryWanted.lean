/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib
public import Domains.Biology.Ecology.StructuredEcologicalMaps

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology
open Domains.Biology.Ecology.StructuredEcologicalMaps

namespace WantedExt.Biology.RobustUnsaturationNecessaryWanted

variable {m : ℕ}

variable {n : Fin m → ℕ}

/-- **Necessary condition for robust unsaturation.** Consider a positive finite
number of species, each with a positive finite number of classes, satisfying
the continuous-block, primitive-pattern and dissipativity conditions with
absorbing set $S_A$. Let $M$ be a compact isolated invariant set relative to
$S_0$, and suppose $\Phi_A$ is twice continuously differentiable on the
population cone in real coordinates. Let $\mu$ be an invariant ergodic
probability measure with $\mu(M)=1$. If $r_i(\mu)\leq 0$ for each species
whose abundance vanishes $\mu$-almost everywhere, then $M$ is not robustly
unsaturated. For every $\delta>0$ there is a $\delta$-perturbation $B$ and a
point $x\in S_B\setminus S_0$ with $\omega_B(x)\subseteq M$.

Source: G. Roth, P. L. Salceanu and S. J. Schreiber, “Robust permanence for
ecological maps”, arXiv:1603.05004 (2016), Proposition 3.4 (locations in
arXiv:1603.05004v1). -/
theorem_wanted not_robustlyUnsaturated_of_absent_growth_nonpos
    (m : ℕ) (n : Fin m → ℕ) (_hm : 0 < m) (_hn : ∀ i, 0 < n i)
    (A : Blocks n) (S M : Set (ClassArray n ℝ≥0))
    (_hA : IsModel A S)
    (_hiso : ∃ N, Isolates (step A) (extinction n) N M)
    (_hC2 : ∃ F : ClassArray n ℝ → ClassArray n ℝ,
      ContDiffOn ℝ 2 F {z | ∀ i j, 0 ≤ z i j} ∧
      ∀ x : ClassArray n ℝ≥0,
        F (fun i j => (x i j : ℝ)) = (fun i j => (step A x i j : ℝ)))
    (μ : Measure (ClassArray n ℝ≥0)) [_hprob : IsProbabilityMeasure μ]
    (_herg : Ergodic (step A) μ) (_hfull : μ M = 1)
    (_hr : ∀ i : Fin m, (∀ᵐ x ∂μ, (∑ j, x i j) = 0) → growthRate A μ i ≤ 0) :
    (¬ RobustlyUnsaturated A S M) ∧
    ∀ δ : ℝ, 0 < δ → ∃ (B : Blocks n) (T : Set (ClassArray n ℝ≥0)),
      IsPerturbation A S δ B T ∧ ∃ x ∈ T \ extinction n,
        {y | MapClusterPt y atTop (fun t : ℕ => ((step B)^[t]) x)} ⊆ M

end WantedExt.Biology.RobustUnsaturationNecessaryWanted
