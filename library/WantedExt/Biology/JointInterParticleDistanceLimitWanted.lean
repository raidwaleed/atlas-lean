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

open Filter MeasureTheory
open scoped BigOperators Topology

namespace WantedExt.Biology.JointInterParticleDistanceLimitWanted

/-- **Large-$N$ limit of joint inter-particle distances.** For $N \ge 2$, let the
position laws evolve by choosing an ordered pair of distinct particles uniformly
and replacing the first position by the second plus an independent offset. The
offset law is fixed, symmetric about zero, and centered, with finite second
moment $v=\sigma^2>0$. For each $N$, the initial positions are independent and
identically distributed (locations in arXiv:2409.19175v1, §1), and the initial
configuration is independent of the subsequent pair and offset draws.
For $1\le k<N$, let $\psi_N^k$ be the characteristic
function of the long-time weak limit of the first $k$ distances from particle
one, signed from the other particle toward particle one and scaled by $1/\sqrt{N}$.

For each $k\ge 1$, the pointwise limit $\psi_\infty^k$ exists as $N\to\infty$.
It satisfies $\psi_\infty^1(t)=2/(2+v t^2)$ and, for $k\ge 2$,
$$
\psi_\infty^k(s)=
\frac{2\sum_i\psi_\infty^{k-1}(s_{\widehat i})
      +\sum_{i\ne j}\psi_\infty^{k-1}(s^{i\to j})}
     {k(k+1)+\frac{v}{2}\bigl(\sum_i s_i^2+(\sum_i s_i)^2\bigr)}.
$$
Here $s_{\widehat i}$ drops entry $i$, and $s^{i\to j}$ additionally replaces
the surviving entry $s_j$ by $s_j+s_i$. The second sum is over ordered pairs.

Cecilia González-Tokman and Dietmar B. Oelz, “Asymptotic limits of transient
patterns in a continuous-space interacting particle system”, arXiv:2409.19175v1,
Sections 1–2 and Theorem 6.1. -/
theorem_wanted exists_jointDistanceCharFun_limit
    (ν : ProbabilityMeasure ℝ) (v : ℝ) (_hv : 0 < v)
    (_hsymm : Measure.map (fun z : ℝ => -z) (ν : Measure ℝ) = (ν : Measure ℝ))
    (_hmean : (∫ z : ℝ, z ∂(ν : Measure ℝ)) = 0)
    (_hsecondFinite : Integrable (fun z : ℝ => z ^ 2) (ν : Measure ℝ))
    (_hsecond : (∫ z : ℝ, z ^ 2 ∂(ν : Measure ℝ)) = v)
    (P : (a : ℕ) → ℕ → ProbabilityMeasure (Fin (a + 2) → ℝ))
    (_hinitIID : ∀ a : ℕ, ∃ μ : ProbabilityMeasure ℝ,
      (P a 0 : Measure (Fin (a + 2) → ℝ)) =
        Measure.pi (fun _ : Fin (a + 2) => (μ : Measure ℝ)))
    (_hstep : ∀ (a n : ℕ) (f : BoundedContinuousFunction (Fin (a + 2) → ℝ) ℝ),
      (∫ x, f x ∂(P a (n + 1) : Measure (Fin (a + 2) → ℝ))) =
        (∑ i : Fin (a + 2), ∑ j ∈ Finset.univ.erase i,
          ∫ x : Fin (a + 2) → ℝ,
            (∫ z : ℝ, f (Function.update x i (x j + z)) ∂(ν : Measure ℝ))
              ∂(P a n : Measure (Fin (a + 2) → ℝ))) /
          (((a : ℝ) + 2) * ((a : ℝ) + 1)))
    (L : (r : ℕ) → {a : ℕ // r + 2 ≤ a + 2} →
      ProbabilityMeasure (Fin (r + 1) → ℝ))
    (_hlong : ∀ (r : ℕ) (a : {a : ℕ // r + 2 ≤ a + 2})
        (f : BoundedContinuousFunction (Fin (r + 1) → ℝ) ℝ),
      Tendsto
        (fun n =>
          ∫ x : Fin (a.1 + 2) → ℝ,
            (let mean := (∑ j : Fin (a.1 + 2), x j) / ((a.1 : ℝ) + 2)
             let y := fun j : Fin (a.1 + 2) =>
               (x j - mean) / Real.sqrt ((a.1 : ℝ) + 2)
             f (fun i => y 0 - y (Fin.castLE a.2 i.succ)))
              ∂(P a.1 n : Measure (Fin (a.1 + 2) → ℝ)))
        atTop (𝓝 (∫ d, f d ∂(L r a : Measure (Fin (r + 1) → ℝ))))) :
    ∃ ψ : (r : ℕ) → (Fin (r + 1) → ℝ) → ℂ,
      (∀ (r : ℕ) (s : Fin (r + 1) → ℝ),
        Tendsto
          (fun a : {a : ℕ // r + 2 ≤ a + 2} =>
            ∫ d : Fin (r + 1) → ℝ,
              Complex.exp (Complex.I * Complex.ofReal (∑ i, s i * d i))
                ∂(L r a : Measure (Fin (r + 1) → ℝ)))
          atTop (𝓝 (ψ r s))) ∧
      (∀ t : ℝ, ψ 0 (fun _ => t) = 2 / Complex.ofReal (2 + v * t ^ 2)) ∧
      (∀ (r : ℕ) (s : Fin (r + 2) → ℝ),
        ψ (r + 1) s =
          (2 * (∑ i : Fin (r + 2), ψ r (fun l => s (i.succAbove l))) +
            ∑ i : Fin (r + 2), ∑ j ∈ Finset.univ.erase i,
              ψ r (fun l =>
                if i.succAbove l = j then s j + s i else s (i.succAbove l))) /
          Complex.ofReal
            ((((r : ℝ) + 2) * ((r : ℝ) + 3)) +
              (v / 2) * ((∑ i, (s i) ^ 2) + (∑ i, s i) ^ 2)))

end WantedExt.Biology.JointInterParticleDistanceLimitWanted
