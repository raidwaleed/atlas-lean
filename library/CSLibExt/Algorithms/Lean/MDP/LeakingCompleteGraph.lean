/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic

/-!
# Leaking complete graph processes

A family of episodic decision processes on a complete graph, in which every move leaks to a
terminal state with probability at least one half and one special action $a^\ast$ pays off. The
states are $1, \dots, m$ and a terminal state $f$, the actions are $1, \dots, m$, and the
transition probabilities between states come from unit vectors $v(1), \dots, v(m) \in \mathbb{R}^e$
with small inner products: $p(i, j) = \frac13 + \langle v(i), v(j) \rangle$.

* `IsFrame`: the conditions on the vectors: unit vectors with
  $|\langle v(i), v(j) \rangle| \le \frac16$ for $i \ne j$, and $v(1)$ orthogonal to the others.
* `edgeProb`, `edgeProb_mem_Icc`: the number $p(i, j)$, which lies in $[\frac16, \frac12]$ for
  $i \ne j$.
* `mdp`, `mdp_stochastic`: the transitions and the rewards of the stages before the last one, a
  stochastic decision process for vectors that satisfy the conditions.
* `lastReward`: the rewards of the last stage.
* `feature`: the feature map, with values in $\mathbb{R} \times \mathbb{R}^e$; it does not depend
  on $a^\ast$.
* `mdp_reward_eq_of_ne`, `mdp_prob_eq_of_ne`: at a state $i \le m$, the transitions and the
  rewards of the stages before the last one depend on $a^\ast$ only for the action $a^\ast$.

**Reading.** In the process $M_{a^\ast}$ with horizon $H$, every episode starts in the state $1$.
At a state $i \le m$, an action $j \notin \{i, a^\ast\}$ moves to $j$ with probability $p(i, j)$
and costs $\frac13 p(i, j)$; the action $a^\ast$ ends the episode with the reward $p(i, a^\ast)$,
and the action $i$ with the reward $\frac18$. At the last stage the action $j \ne i$ has the
reward $p(i, j) \langle v(j), v(a^\ast) \rangle$ instead.

The state $1$ is the index $0$ of `Fin m`, the terminal state $f$ is `none` and the state $i$ is
`some i`; the action $1$ is the index $0$.

## References

* Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable MDP with
  Constant Suboptimality Gap*, NeurIPS 2021.
-/

@[expose] public section

open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision.LeakingCompleteGraph

variable {m e : ℕ}

/-- **Frames for leaking complete graph processes: for integers $m \ge 1$ and $e$, unit vectors
$v(1), \dots, v(m) \in \mathbb{R}^e$ with $|\langle v(i), v(j) \rangle| \le \frac16$ for
$i \ne j$ and $\langle v(1), v(j) \rangle = 0$ for $j \ge 2$.** The vector $v(1)$ is indexed by
$0$.

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance; the orthogonality of the first
vector to the others is added here. -/
def IsFrame [NeZero m] (v : Fin m → EuclideanSpace ℝ (Fin e)) : Prop :=
  (∀ i, ‖v i‖ = 1) ∧ (∀ i j, i ≠ j → |⟪v i, v j⟫_ℝ| ≤ 1 / 6) ∧ ∀ j, j ≠ 0 → ⟪v 0, v j⟫_ℝ = 0

/-- **The edge probability: for vectors $v(1), \dots, v(m) \in \mathbb{R}^e$ and indices $i, j$,
the number $p(i, j) = \frac13 + \langle v(i), v(j) \rangle$.** For a frame and $i \ne j$ it lies in
$[\frac16, \frac12]$; in general it is only a real number.

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance. -/
noncomputable def edgeProb (v : Fin m → EuclideanSpace ℝ (Fin e)) (i j : Fin m) : ℝ :=
  1 / 3 + ⟪v i, v j⟫_ℝ

/-- **The leaking complete graph process before the last stage: for $m \ge 1$, vectors
$v(1), \dots, v(m) \in \mathbb{R}^e$ and an action $a^\ast$, the decision process with the states
$1, \dots, m$ and a terminal state $f$, the actions $1, \dots, m$, and with
$p(i, j) = \frac13 + \langle v(i), v(j) \rangle$: in the state $i$, an action
$j \notin \{i, a^\ast\}$ moves to $j$ with probability $p(i, j)$ and to $f$ otherwise and has the
reward $-\frac13 p(i, j)$; the action $a^\ast$, for $a^\ast \ne i$, moves to $f$ with the reward
$p(i, a^\ast)$; the action $i$ moves to $f$ with the reward $\frac18$; in $f$, every action stays in
$f$, with the reward $0$ for the action $1$ and $-1$ for the others.** For vectors that are not a
frame the transition numbers need not be probabilities.

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance; the rewards and the leakage are
written here. -/
noncomputable def mdp [NeZero m] (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m) :
    MDP (Option (Fin m)) (Fin m) ℝ where
  reward
    | some i, j => if j = i then 1 / 8 else if j = astar then edgeProb v i astar
        else -(edgeProb v i j / 3)
    | none, j => if j = 0 then 0 else -1
  prob
    | some i, j, s' => if j = i ∨ j = astar then (if s' = none then 1 else 0)
        else if s' = some j then edgeProb v i j
        else if s' = none then 1 - edgeProb v i j else 0
    | none, _, s' => if s' = none then 1 else 0

/-- **The rewards of the last stage of a leaking complete graph process: for $m \ge 1$, vectors
$v(1), \dots, v(m) \in \mathbb{R}^e$ and an action $a^\ast$, in the state $i$ the action $j \ne i$
has the reward $p(i, j) \langle v(j), v(a^\ast) \rangle$ and the action $i$ the reward $\frac18$;
in the terminal state the action $1$ has the reward $0$ and the others $-1$; here
$p(i, j) = \frac13 + \langle v(i), v(j) \rangle$.**

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance. -/
noncomputable def lastReward [NeZero m] (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m) :
    Option (Fin m) → Fin m → ℝ
  | some i, j => if j = i then 1 / 8 else edgeProb v i j * ⟪v j, v astar⟫_ℝ
  | none, j => if j = 0 then 0 else -1

/-- **The feature map of leaking complete graph processes: for $m \ge 1$ and vectors
$v(1), \dots, v(m) \in \mathbb{R}^e$, the map to $\mathbb{R} \times \mathbb{R}^e$, with the
Euclidean inner product, with $\phi(i, j) = (0, p(i, j) v(j))$ for $j \ne i$,
$\phi(i, i) = (\frac18, 0)$, $\phi(f, 1) = 0$ and $\phi(f, j) = (-1, 0)$ for $j \ge 2$; here
$p(i, j) = \frac13 + \langle v(i), v(j) \rangle$.** It does not depend on the action $a^\ast$.

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance. -/
noncomputable def feature [NeZero m] (v : Fin m → EuclideanSpace ℝ (Fin e)) :
    Option (Fin m) → Fin m → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin e))
  | some i, j => if j = i then WithLp.toLp 2 (1 / 8, 0)
      else WithLp.toLp 2 (0, edgeProb v i j • v j)
  | none, j => if j = 0 then 0 else WithLp.toLp 2 (-1, 0)

variable [NeZero m] {v : Fin m → EuclideanSpace ℝ (Fin e)}

/-- **For $m \ge 1$, a frame $v(1), \dots, v(m) \in \mathbb{R}^e$ and indices $i \ne j$, the edge
probability
$p(i, j) = \frac13 + \langle v(i), v(j) \rangle$ lies in $[\frac16, \frac12]$.**

Source: derived here. -/
theorem edgeProb_mem_Icc (hv : IsFrame v) {i j : Fin m} (hij : i ≠ j) :
    edgeProb v i j ∈ Set.Icc (1 / 6 : ℝ) (1 / 2) := by
  have h := abs_le.1 (hv.2.1 i j hij)
  constructor <;> simp only [edgeProb] <;> linarith [h.1, h.2]

/-- **For $m \ge 1$, a frame $v(1), \dots, v(m) \in \mathbb{R}^e$ and an action $a^\ast$, the
leaking complete graph process before the last stage is stochastic: its transition numbers are
nonnegative and sum to $1$ over the next states.**

Source: derived here. -/
theorem mdp_stochastic (hv : IsFrame v) (astar : Fin m) : (mdp v astar).Stochastic := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i) j s'
    · simp only [mdp]
      split_ifs <;> norm_num
    · have h : ∀ {j}, j ≠ i → edgeProb v i j ∈ Set.Icc (1 / 6 : ℝ) (1 / 2) := fun hj =>
        edgeProb_mem_Icc hv (Ne.symm hj)
      simp only [mdp]
      split_ifs with h1 h2 h3 <;> try norm_num
      · exact le_trans (by norm_num) (h (fun hji => h1 (Or.inl hji))).1
      · linarith [(h (fun hji => h1 (Or.inl hji))).2]
  · rintro (_ | i) j
    · simp [mdp]
    · simp only [mdp]
      split_ifs with h1
      · simp
      · rw [Fintype.sum_option]
        simp only [reduceCtorEq, ite_false, ite_true, Option.some.injEq]
        rw [Finset.sum_ite_eq' Finset.univ j]
        simp

/-- **For $m \ge 1$, vectors $v(1), \dots, v(m) \in \mathbb{R}^e$, actions $a^\ast$ and $b^\ast$, a
state $i \le m$ and an action $j \notin \{a^\ast, b^\ast\}$, the leaking complete graph processes
for $a^\ast$ and for $b^\ast$ before the last stage give the same reward at $(i, j)$.**

Source: derived here. -/
theorem mdp_reward_eq_of_ne (astar bstar : Fin m) (i : Fin m) {j : Fin m} (ha : j ≠ astar)
    (hb : j ≠ bstar) : (mdp v astar).reward (some i) j = (mdp v bstar).reward (some i) j := by
  simp [mdp, ha, hb]

/-- **For $m \ge 1$, vectors $v(1), \dots, v(m) \in \mathbb{R}^e$, actions $a^\ast$ and $b^\ast$, a
state $i \le m$ and an action $j \notin \{a^\ast, b^\ast\}$, the leaking complete graph processes
for $a^\ast$ and for $b^\ast$ before the last stage give the same transitions at $(i, j)$.**

Source: derived here. -/
theorem mdp_prob_eq_of_ne (astar bstar : Fin m) (i : Fin m) {j : Fin m} (ha : j ≠ astar)
    (hb : j ≠ bstar) : (mdp v astar).prob (some i) j = (mdp v bstar).prob (some i) j := by
  funext s'
  simp [mdp, ha, hb]

end Cslib.Algorithms.Lean.MarkovDecision.LeakingCompleteGraph
