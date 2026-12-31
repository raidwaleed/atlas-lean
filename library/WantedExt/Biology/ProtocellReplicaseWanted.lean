/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Domains.Biology.Dynamics.Quasispecies
public import Domains.Biology.Dynamics.ProtocellReplicase

/-!
# Error threshold for the commensal replicase $R_1$ in protocells

The mutation–selection–cell-division model of Bianconi, Zhao, Chen and Nowak (2013): protocells
hold replicase sequences $A$ and inactive sequences $B$; for the replicase $R_1$ every sequence in
a cell containing an $A$ replicates at rate $a > 1$, every sequence in a cell without $A$ at rate
$1$. We state that the replicase is maintained iff $a Q > 1$, for every maximum cell size and
every division rule.

## References

* G. Bianconi, K. Zhao, I. A. Chen and M. A. Nowak, *Selection for replicases in protocells*,
  PLoS Computational Biology 9 (2013), e1003051, Results (replicase $R_1$) and Materials and
  Methods ("The error threshold for replicase").
-/

@[expose] public section

open Filter Topology

open MathlibExt.Biology.Dynamics.Quasispecies (masterEquilibrium)
open Domains.Biology.Dynamics.ProtocellReplicase

namespace WantedExt.Biology.ProtocellReplicaseWanted

/-- **Error threshold for the commensal replicase $R_1$.** Let $a > 1$, let $0 < \mu < 1$ be the
per-base error rate, $L$ the number of sites that must stay unchanged, and $Q = (1 - \mu)^L$. Let
$M \ge 2$ be the maximum cell size, and let the division rule give non-negative expected numbers
of daughter cells, each with between $1$ and $M - 1$ sequences, that together hold exactly the
full cell's replicase and non-replicase sequences. The source's random binary division is such a
rule: a full cell $(k, l)$ with $k + l = M$ leaves
$$D_{(k,l)}(i, j) = \frac{\binom{k}{i} \binom{l}{j}}{2^{(M-1)} - 1}$$
expected daughter cells of composition $(i, j)$ when $0 \le i \le k$, $0 \le j \le l$ and
$0 < i + j < M$, and none otherwise; division into $M$ cells of one sequence each is another.
Let the cell numbers $n_{c}(t)$ solve the protocell dynamics for $t \ge 0$, starting
non-negative with at least one replicase present. Then the replicase is maintained iff
the classical single-peak error threshold holds with $a$ in place of the master's fitness
advantage, that is iff the single-peak interior equilibrium $(a Q - 1)/(a - 1)$ is positive,
iff $a Q > 1$, iff
$$L < \frac{\log a}{-\log(1 - \mu)},$$
whatever $M$ and the division rule. For fixed $a$ this exact threshold is asymptotic to
$(\log a)/\mu$ for small error rates:
$$\frac{\log a}{-\log(1 - \nu)} \Big/ \frac{\log a}{\nu} \to 1 \quad (\nu \to 0^{+}).$$
The bounds on $\mu$ and $M$, the non-negative start and an initial replicase are the source's
standing setting.
(Bianconi, Zhao, Chen and Nowak 2013, PLoS Comput. Biol. 9, e1003051, Results, replicase
$R_1$, and Materials and Methods, "The error threshold for replicase".) -/
theorem_wanted replicaseMaintained_iff {a μ : ℝ} {L M : ℕ} {D : ℕ × ℕ → ℕ × ℕ → ℝ}
    {n : ℝ → ℕ × ℕ → ℝ} (_ha : 1 < a) (_hμ0 : 0 < μ) (_hμ1 : μ < 1) (_hM : 2 ≤ M)
    (_hD : ∀ e : ℕ × ℕ, e.1 + e.2 = M → ∀ c ∈ compositions M, 0 ≤ D e c)
    (_hDA : ∀ e : ℕ × ℕ, e.1 + e.2 = M →
      ∑ c ∈ compositions M, D e c * (c.1 : ℝ) = (e.1 : ℝ))
    (_hDB : ∀ e : ℕ × ℕ, e.1 + e.2 = M →
      ∑ c ∈ compositions M, D e c * (c.2 : ℝ) = (e.2 : ℝ))
    (_hn : ∀ c ∈ compositions M, ∀ t : ℝ, 0 ≤ t →
      HasDerivAt (fun s ↦ n s c) (protocellField a ((1 - μ) ^ L) M D (n t) c) t)
    (_hn0 : ∀ c ∈ compositions M, 0 ≤ n 0 c)
    (_hA : ∃ c ∈ compositions M, 0 < c.1 ∧ 0 < n 0 c) :
    (ReplicaseMaintained M n ↔ 0 < masterEquilibrium a ((1 - μ) ^ L)) ∧
      (ReplicaseMaintained M n ↔ 1 < a * (1 - μ) ^ L) ∧
      (ReplicaseMaintained M n ↔ (L : ℝ) < Real.log a / (-Real.log (1 - μ))) ∧
      Tendsto (fun ν : ℝ ↦ Real.log a / (-Real.log (1 - ν)) / (Real.log a / ν))
        (𝓝[>] 0) (𝓝 1)

end WantedExt.Biology.ProtocellReplicaseWanted
