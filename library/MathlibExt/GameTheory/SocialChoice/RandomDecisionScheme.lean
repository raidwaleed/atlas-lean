/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.Matching.RandomAssignment
public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Random decision schemes and strategy-proofness in the stochastic dominance sense

A random decision scheme maps the agents' rankings of the alternatives to a lottery over them.
It is strategy-proof in the stochastic dominance sense when no agent, by misreporting, can raise the
probability of any upper set of its true ranking. This module sets up the notions of Gibbard's
random dictatorship theorem.

* Rankings are `MathlibExt.Order.StrictTotalOrder`; the top alternative of a ranking of a finite
  nonempty set is `MetricDistortionBounds.firstChoice`, the top-ranked alternative of
  `GibbardSatterthwaiteWanted.IsTopRanked`, and the upper set $U(a, P)$, which consists of $a$ and
  the alternatives ranked strictly above it, is `Matching.RandomAssignment.upperContour`.
* `DecisionScheme`: maps from profiles of rankings to probability distributions (`PMF`).
* `IsSDStrategyProof`, `IsExPostEfficient`, `IsRandomDictatorship`: strategy-proofness in the
  stochastic dominance sense, ex post efficiency and random dictatorship; a random dictatorship
  draws an agent and chooses its top alternative (`isRandomDictatorship_iff_map`).

**Reading.** For a ranking $P$, $b\,P\,a$ (`P.lt b a`) says that $P$ ranks $b$ strictly above $a$.
The probabilities are those of `PMF`, in `ℝ≥0∞`, and the weights of a random dictatorship are a
probability distribution on the agents.

## References

* A. Gibbard, Manipulation of Schemes that Mix Voting with Chance, Econometrica 45(3) (1977)
  665–681.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.RandomDecisionScheme

open Finset
open MathlibExt.Order (StrictTotalOrder)
open MathlibExt.GameTheory.Matching.RandomAssignment (upperContour)
open MathlibExt.GameTheory.SocialChoice.MetricDistortionBounds (firstChoice)
open scoped ENNReal

variable {A N : Type*}

/-! ### Decision schemes -/

/-- **A decision scheme for a set $N$ of agents and a set $A$ of alternatives is a map $d$ from the
profiles of rankings, one ranking of $A$ for each agent, to the probability distributions on $A$;**
$d(P)(a)$ is the probability of $a$ at the profile $P$.

Source: in substance, A. Gibbard, Manipulation of Schemes that Mix Voting with Chance, Econometrica
45(3) (1977) 665–681, Section 4. Introduced here as notation. -/
abbrev DecisionScheme (N A : Type*) := (N → StrictTotalOrder A) → PMF A

/-- **A decision scheme $d$ on a finite set of alternatives is strategy-proof in the stochastic
dominance sense if, for every agent $i$, all profiles $P$, every ranking $P'_i$ and every
alternative $a$, $\sum_{b \in U(a, P_i)} d(P)(b) \ge \sum_{b \in U(a, P_i)} d(P'_i, P_{-i})(b)$,
where $U(a, P_i)$ consists of $a$ and the alternatives that $P_i$ ranks strictly above $a$.**

Source: in substance, A. Gibbard, Manipulation of Schemes that Mix Voting with Chance, Econometrica
45(3) (1977) 665–681, Section 4. Introduced here as notation. -/
def IsSDStrategyProof [Fintype A] [DecidableEq N] (d : DecisionScheme N A) : Prop :=
  ∀ (i : N) (P : N → StrictTotalOrder A) (Q : StrictTotalOrder A) (a : A),
    ∑ b ∈ upperContour (P i) a, d (Function.update P i Q) b ≤ ∑ b ∈ upperContour (P i) a, d P b

/-- **A decision scheme $d$ is ex post efficient if $d(P)(a) = 0$ whenever some alternative $b$
satisfies $b\,P_i\,a$ for every agent $i$.**

Source: in substance, A. Gibbard, Manipulation of Schemes that Mix Voting with Chance, Econometrica
45(3) (1977) 665–681, Section 5, Definition 12. Introduced here as notation. -/
def IsExPostEfficient (d : DecisionScheme N A) : Prop :=
  ∀ (P : N → StrictTotalOrder A) (a : A), (∃ b, ∀ i, (P i).lt b a) → d P a = 0

open Classical in
/-- **A decision scheme $d$ for finitely many agents and a finite nonempty set of alternatives is a
random dictatorship if there are weights $\lambda_i \ge 0$ with $\sum_i \lambda_i = 1$ such that
$d(P)(a) = \sum_{i : t(P_i) = a} \lambda_i$ for every profile $P$ and every alternative $a$, where
$t(P_i)$, the top alternative of $P_i$, is the alternative that $P_i$ ranks strictly above every
other alternative.** The weights are a probability distribution on the agents.

Source: in substance, A. Gibbard, Manipulation of Schemes that Mix Voting with Chance, Econometrica
45(3) (1977) 665–681, Section 5. Introduced here as notation. -/
def IsRandomDictatorship [Fintype N] [Finite A] [Nonempty A] (d : DecisionScheme N A) : Prop :=
  ∃ w : PMF N, ∀ (P : N → StrictTotalOrder A) (a : A),
    d P a = ∑ i ∈ univ.filter fun i => firstChoice (P i) = a, w i

/-- **A decision scheme $d$ for finitely many agents and a finite nonempty set of alternatives is a
random dictatorship if and only if some probability distribution $\lambda$ on the agents has $d(P)$,
at every profile $P$, equal to the image of $\lambda$ under the map $i \mapsto t(P_i)$, where
$t(P_i)$ is the alternative that $P_i$ ranks strictly above every other alternative:** draw an agent
from $\lambda$, and choose that agent's top alternative.

Source: derived here. -/
theorem isRandomDictatorship_iff_map [Fintype N] [Finite A] [Nonempty A]
    (d : DecisionScheme N A) :
    IsRandomDictatorship d ↔ ∃ w : PMF N, ∀ P, d P = w.map fun i => firstChoice (P i) := by
  classical
  have key : ∀ (w : PMF N) (P : N → StrictTotalOrder A) (a : A),
      (w.map fun i => firstChoice (P i)) a =
        ∑ i ∈ univ.filter fun i => firstChoice (P i) = a, w i := by
    intro w P a
    rw [PMF.map_apply, tsum_fintype, sum_filter]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp_all [eq_comm]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, fun P => PMF.ext fun a => by rw [hw, key]⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, fun P a => by rw [hw, key]⟩

end MathlibExt.GameTheory.SocialChoice.RandomDecisionScheme
