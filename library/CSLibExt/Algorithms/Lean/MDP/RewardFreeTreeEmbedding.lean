/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.RewardFreeSingleState

/-!
# The binary-tree embedding for reward-free exploration

The lower bound for reward-free exploration places $n = 2^d$ copies of the single-state hard
family at the leaves of a complete binary tree of depth $d$. The episode starts at the root; at a
vertex above the leaves the first action goes to the left child and every other action to the
right child; at the leaf $x$ the action $a$ leads to the absorbing state $s \in \{1, \dots, 2n\}$
with probability $q_x(s, a)$. All leaves share the $2n$ absorbing states. The reward $r_{x, \nu}$
pays $1$ at the leaf $x$, $\nu_s$ at the absorbing state $s$ and $0$ at every other vertex.

In Lean a vertex is a depth $k \le d$ with an index $i < 2^k$, the children of $(k, i)$ are
$(k + 1, 2i)$ and $(k + 1, 2i + 1)$, the leaves are the vertices of depth $d$, labelled by their
index $x < 2^d$, the absorbing states are `Fin (2 * 2 ^ d)`, and the first action is `0 : Fin A`.

* `Cslib.Algorithms.Lean.MarkovDecision.RewardFreeTreeEmbedding.treeMDP`: the episodic decision
  process, the same at every stage.
* `Cslib.Algorithms.Lean.MarkovDecision.RewardFreeTreeEmbedding.IsTreeHardFamily`: every leaf
  carries transitions of the single-state hard family with parameter $1/(4H)$.

## References

* C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for Reinforcement
  Learning*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020),
  PMLR 119, <https://proceedings.mlr.press/v119/jin20d.html>.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RewardFreeTreeEmbedding

open RewardFreeSingleState

variable {A : ℕ}

/-- **States of the binary-tree embedding. For a natural number $d$, the states are the vertices
$(k, i)$ of the complete binary tree of depth $d$, with depth $k \le d$ and index $i < 2^k$, and
$2 \cdot 2^d$ absorbing states.**

Source: introduced here, as notation. -/
abbrev TreeState (d : ℕ) : Type :=
  (Σ k : Fin (d + 1), Fin (2 ^ (k : ℕ))) ⊕ Fin (2 * 2 ^ d)

/-- **Transitions of the binary-tree embedding. For natural numbers $d$ and $A$, and transition
probabilities $q_x(\cdot, a)$ on the $2 \cdot 2^d$ absorbing states for each leaf $x < 2^d$ and each
action $a$ among $A$ actions: at a vertex $(k, i)$ with $k < d$, the first action leads to the left
child $(k + 1, 2i)$ and every other action to the right child $(k + 1, 2i + 1)$; at the leaf
$(d, x)$ the action $a$ leads to the absorbing state $s$ with probability $q_x(s, a)$; every
absorbing state moves to itself with probability one under every action.**

The first action is the action of index $0$; with $A = 1$ every move at a vertex that is not a leaf
goes left. The leaf $x \in \{1, \dots, n\}$ of the planned text is the index $x - 1$, and its
absorbing state $s \in \{1, \dots, 2n\}$ is the index $s - 1$.

Source: C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for
Reinforcement Learning*, ICML 2020, PMLR 119, Section 4.2, in substance. -/
noncomputable def treeTrans {d : ℕ} (q : Fin (2 ^ d) → Fin A → PMF (Fin (2 * 2 ^ d))) :
    TreeState d → Fin A → PMF (TreeState d)
  | .inl ⟨k, i⟩, a =>
    if hk : (k : ℕ) < d then
      PMF.pure (.inl ⟨⟨k + 1, by omega⟩,
        ⟨2 * i + if (a : ℕ) = 0 then 0 else 1, by
          have := i.isLt
          simp only [pow_succ]
          split_ifs <;> omega⟩⟩)
    else
      (q (Fin.cast (congrArg (2 ^ ·) (by omega)) i) a).map Sum.inr
  | .inr s, _ => PMF.pure (.inr s)

/-- **Rewards of the binary-tree embedding. For natural numbers $d$ and $A$, a leaf $x < 2^d$ and a
vector $\nu$ indexed by the $2 \cdot 2^d$ absorbing states, the reward $r_{x, \nu}$ pays $1$ at the
leaf $(d, x)$, $\nu_s$ at the absorbing state $s$ and $0$ at every other vertex, whatever the
action.**

Source: C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for
Reinforcement Learning*, ICML 2020, PMLR 119, Section 4.2, in substance. -/
def treeReward {d : ℕ} (x : Fin (2 ^ d)) (ν : Fin (2 * 2 ^ d) → ℝ) :
    TreeState d → Fin A → ℝ
  | .inl ⟨k, i⟩, _ => if (k : ℕ) = d ∧ (i : ℕ) = x then 1 else 0
  | .inr s, _ => ν s

/-- **The binary-tree embedding for reward-free exploration. For natural numbers $d$, $A$ and $H$,
transition probabilities $q_x(\cdot, a)$ on $2n$ absorbing states, $n = 2^d$, for each leaf
$x < n$ and each action $a$ among $A$ actions, a leaf $x$ and $\nu \in [0, 1]^{2n}$, the episodic
decision process with horizon $H$ on the vertices $(k, i)$, $k \le d$, $i < 2^k$, of the complete
binary tree of depth $d$ and the $2n$ absorbing states has at every stage the transitions that
lead from $(k, i)$, $k < d$, under the first action to the left child $(k + 1, 2i)$ and under every
other action to the right child $(k + 1, 2i + 1)$, from the leaf $(d, x')$ under the action $a$ to
the absorbing state $s$ with probability $q_{x'}(s, a)$, and keep every absorbing state in place,
and the reward $r_{x, \nu}$: $1$ at the leaf $(d, x)$, $\nu_s$ at the absorbing state $s$, $0$
elsewhere, whatever the action.**

That the episodes start at the root $(0, 0)$ is a convention: the decision process itself carries no
initial state. The constructor takes arbitrary transition probabilities $q_x(\cdot, a)$; the bound
of the family is imposed separately, by the condition that the leaves carry the single-state hard
family. The planned text takes $A \ge 2$ and $H \ge d + 2$; the definition needs neither: with
$A = 1$ every move goes left, and $H$ is only the horizon. For $d = 0$ the root is the only leaf.

Source: C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for
Reinforcement Learning*, ICML 2020, PMLR 119, Section 4.2, in substance. -/
noncomputable def treeMDP (d H : ℕ) (q : Fin (2 ^ d) → Fin A → PMF (Fin (2 * 2 ^ d)))
    (x : Fin (2 ^ d)) (ν : Fin (2 * 2 ^ d) → ℝ) (hν : ∀ s, ν s ∈ Set.Icc (0 : ℝ) 1) :
    CountableEpisodicMDP (TreeState d) (Fin A) H where
  reward _ := treeReward x ν
  reward_mem_Icc _ y _ := by
    rcases y with ⟨k, i⟩ | s
    · simp only [treeReward]
      split_ifs <;> simp
    · exact hν s
  trans _ := treeTrans q

/-- **The leaves carry the single-state hard family. For natural numbers $d$, $A$ and $H$ and
transition probabilities $q_x(\cdot, a)$ on $2n$ absorbing states, $n = 2^d$, for each leaf $x < n$
and each action $a$ among $A$ actions, every leaf carries transitions of the single-state hard
family with parameter $\eta = 1/(4H)$: $\lvert q_x(s, a) - 1/(2n) \rvert \le \eta/(2n)$ for every
leaf $x$, absorbing state $s$ and action $a$.**

For $H = 0$, $1/(4H)$ is $0$ in Lean, so the condition asks for the exactly uniform law.

Source: C. Jin, A. Krishnamurthy, M. Simchowitz and T. Yu, *Reward-Free Exploration for
Reinforcement Learning*, ICML 2020, PMLR 119, Section 4.2, in substance. -/
def IsTreeHardFamily (d H : ℕ) (q : Fin (2 ^ d) → Fin A → PMF (Fin (2 * 2 ^ d))) : Prop :=
  ∀ x, IsHardFamily (2 ^ d) (1 / (4 * H)) (q x)

end Cslib.Algorithms.Lean.MarkovDecision.RewardFreeTreeEmbedding
