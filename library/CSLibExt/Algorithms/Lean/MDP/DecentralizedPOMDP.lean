/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.PartiallyObservable
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Decentralized POMDPs and the value of a joint policy

A decentralized POMDP models a team of agents that act on a common environment and are rewarded
together, each agent acting on its own observations only. The agents observe neither the state,
nor the actions and observations of the others, nor the rewards. With joint actions and joint
observations the model is a POMDP of `PartiallyObservable`, and a joint policy is a policy of that
POMDP in which each agent's action depends only on its own observation history.

* `DecPOMDP`, `DecPOMDP.Stochastic`: the model and its probability conditions.
* `DecPOMDP.toPOMDP`, `DecPOMDP.ofPOMDP`, `DecPOMDP.ofPOMDP_stochastic`: the POMDP of joint actions
  and joint observations, and the decentralized POMDP of one agent of a POMDP.
* `DecPOMDP.LocalPolicy`, `DecPOMDP.JointPolicy`: deterministic local policies for a horizon $h$,
  maps from the observation sequences of length at most $h - 1$ to actions, and their tuples.
* `DecPOMDP.ownObs`, `DecPOMDP.JointPolicy.jointAction`, `DecPOMDP.JointPolicy.toObsPolicy`: the
  observation history of an agent, the joint action of a joint policy
  (`DecPOMDP.JointPolicy.jointAction_of_lt`), and the policy of the POMDP it gives; each agent's
  action depends only on its own history (`DecPOMDP.JointPolicy.jointAction_eq_of_ownObs_eq`).
* `DecPOMDP.value`: the value of a joint policy, the expected total reward over the $h$ stages.

**Reading.** Agents number $0, \dots, n - 1$, and stages $0, \dots, h - 1$; the observation
history of agent $i$ at stage $t$ is $(o_{i,1}, \dots, o_{i,t})$. The horizon is a parameter of
the policies, with $h \ge 1$ as an instance argument.

## References

* F. A. Oliehoek and C. Amato, A Concise Introduction to Decentralized POMDPs, Springer (2016).
* D. S. Bernstein, R. Givan, N. Immerman and S. Zilberstein, The complexity of decentralized
  control of Markov decision processes, Mathematics of Operations Research 27(4) (2002) 819–840.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

universe u

open Finset

/-- **A decentralized POMDP of $n$ agents consists of a set $S$ of states, for each agent $i$ a set
$A_i$ of actions and a set $O_i$ of observations, transition probabilities $T(s' \mid s, a)$ and
observation probabilities $Z(o \mid a, s')$ for the joint actions
$a \in A_1 \times \dots \times A_n$ and the joint observations $o \in O_1 \times \dots \times O_n$,
a reward $R(s, a)$ shared by all agents, and an initial distribution $b_0$ on $S$.** Finiteness and
stochasticity are hypotheses of the definitions and results that use them.

Source: in substance, F. A. Oliehoek and C. Amato, A Concise Introduction to Decentralized POMDPs,
Springer (2016), Section 2.2, Definition 2; D. S. Bernstein, R. Givan, N. Immerman and S.
Zilberstein, The complexity of decentralized control of Markov decision processes, Mathematics of
Operations Research 27(4) (2002) 819–840, Section 4. Introduced here as notation. -/
structure DecPOMDP (n : ℕ) (S : Type u) (A O : Fin n → Type u) where
  /-- The probability $T(s' \mid s, a)$ of the next state $s'$ after the joint action $a$ in the
  state $s$. -/
  trans : S → ((i : Fin n) → A i) → S → ℝ
  /-- The probability $Z(o \mid a, s')$ of the joint observation $o$ after the joint action $a$
  leads to the state $s'$. -/
  obs : ((i : Fin n) → A i) → S → ((i : Fin n) → O i) → ℝ
  /-- The reward $R(s, a)$ shared by the agents. -/
  reward : S → ((i : Fin n) → A i) → ℝ
  /-- The initial distribution $b_0$ on the states. -/
  init : S → ℝ

namespace DecPOMDP

variable {n : ℕ} {S : Type u} {A O : Fin n → Type u}

/-- **The POMDP of the joint actions and joint observations of a decentralized POMDP has the states
of the decentralized POMDP, the joint actions as actions and the joint observations as observations,
with its transition probabilities, observation probabilities and reward.**

Source: introduced here as notation. -/
def toPOMDP (M : DecPOMDP n S A O) : POMDP S ((i : Fin n) → A i) ((i : Fin n) → O i) ℝ where
  reward := M.reward
  prob := M.trans
  obs := M.obs

/-- **A decentralized POMDP with finitely many states and observations is stochastic when its
transition probabilities $T(\cdot \mid s, a)$ and its observation probabilities
$Z(\cdot \mid a, s')$ are probability distributions for every state and joint action, and its
initial distribution $b_0$ is a probability distribution on the states.**

Source: in substance, F. A. Oliehoek and C. Amato, A Concise Introduction to Decentralized POMDPs,
Springer (2016), Section 2.2, Definition 2. Introduced here as notation. -/
def Stochastic [Fintype S] [∀ i, Fintype (O i)] (M : DecPOMDP n S A O) : Prop :=
  M.toPOMDP.Stochastic ∧ (∀ s, 0 ≤ M.init s) ∧ ∑ s, M.init s = 1

/-- **For a horizon $h$, a deterministic local policy of an agent with observations $O_i$ and
actions $A_i$ maps each sequence over $O_i$ of length $t \le h - 1$ to an action in $A_i$:** written
out, it is a policy tree with $h$ levels whose nodes are these sequences.

Source: in substance, F. A. Oliehoek and C. Amato, A Concise Introduction to Decentralized POMDPs,
Springer (2016), Section 3.2, Definition 17; D. S. Bernstein, R. Givan, N. Immerman and S.
Zilberstein, The complexity of decentralized control of Markov decision processes, Mathematics of
Operations Research 27(4) (2002) 819–840, Section 4. Introduced here as notation. -/
abbrev LocalPolicy (h : ℕ) (Oi Ai : Type u) : Type u :=
  (t : Fin h) → (Fin t → Oi) → Ai

/-- **For a horizon $h$, a joint policy of a decentralized POMDP is a tuple
$\pi = (\pi_1, \dots, \pi_n)$ of local policies, one for each agent.**

Source: in substance, F. A. Oliehoek and C. Amato, A Concise Introduction to Decentralized POMDPs,
Springer (2016), Section 3.2, Definition 17. Introduced here as notation. -/
abbrev JointPolicy (h : ℕ) (A O : Fin n → Type u) : Type u :=
  (i : Fin n) → LocalPolicy h (O i) (A i)

/-- **The observation history of agent $i$ in a joint action-observation history with $t$ steps is
the sequence $(o_{i,1}, \dots, o_{i,t})$ of the components of agent $i$ of the joint observations,
the empty sequence for $t = 0$.**

Source: in substance, F. A. Oliehoek and C. Amato, A Concise Introduction to Decentralized POMDPs,
Springer (2016), Section 3.2, Definition 15. Introduced here as notation. -/
def ownObs (i : Fin n) : (t : ℕ) →
    ObsHistory ((j : Fin n) → A j) ((j : Fin n) → O j) t → Fin t → O i
  | 0, _ => Fin.elim0
  | t + 1, x => Fin.snoc (ownObs i t x.1) (x.2.2 i)

/-- **For a horizon $h \ge 1$, the joint action of a joint policy $\pi$ at a joint
action-observation history with $t$ steps is $(\pi_1(\bar o_{1,t}), \dots, \pi_n(\bar o_{n,t}))$ for
$t < h$, from the observation histories of the agents; for $t \ge h$, where no reward is counted,
each agent uses the first $h - 1$ observations of its history.**

Source: in substance, F. A. Oliehoek and C. Amato, A Concise Introduction to Decentralized POMDPs,
Springer (2016), Section 3.2. Introduced here as notation. -/
def JointPolicy.jointAction {h : ℕ} [NeZero h] (π : JointPolicy h A O) (t : ℕ)
    (x : ObsHistory ((j : Fin n) → A j) ((j : Fin n) → O j) t) : (i : Fin n) → A i :=
  fun i => π i ⟨min t (h - 1), by have := NeZero.pos h; omega⟩
    fun k => ownObs i t x (Fin.castLE (min_le_left t (h - 1)) k)

/-- **For a horizon $h \ge 1$, the policy of the POMDP of joint actions of a joint policy $\pi$ puts
mass $1$ on the joint action of $\pi$ at every joint action-observation history.**

Source: introduced here as notation. -/
noncomputable def JointPolicy.toObsPolicy {h : ℕ} [NeZero h] (π : JointPolicy h A O) :
    ObsPolicy ((i : Fin n) → A i) ((i : Fin n) → O i) :=
  ⟨fun t x => PMF.pure (π.jointAction t x)⟩

/-- **For a decentralized POMDP, a horizon $h \ge 1$ and a joint policy $\pi$, at every joint
action-observation history with $t < h$ steps the action of agent $i$ is $\pi_i(\bar o_{i,t})$, the
action its local policy assigns to its own observation history.**

Source: derived here. -/
theorem JointPolicy.jointAction_of_lt {h : ℕ} [NeZero h] (π : JointPolicy h A O) {t : ℕ}
    (ht : t < h) (x : ObsHistory ((j : Fin n) → A j) ((j : Fin n) → O j) t) (i : Fin n) :
    π.jointAction t x i = π i ⟨t, ht⟩ (ownObs i t x) := by
  have hmin : min t (h - 1) = t := min_eq_left (by omega)
  simp only [jointAction]
  congr 1
  · exact Fin.ext hmin
  · exact Function.hfunext (by rw [hmin]) fun k k' hk => by
      congr 1
      exact Fin.ext (by simpa using (Fin.heq_ext_iff (by rw [hmin])).1 hk)

/-- **For a decentralized POMDP, a horizon $h \ge 1$ and a joint policy, the action of agent $i$ at
two joint action-observation histories with the same observation history of agent $i$ is the same:**
each agent's action depends only on its own history.

Source: derived here. -/
theorem JointPolicy.jointAction_eq_of_ownObs_eq {h : ℕ} [NeZero h] (π : JointPolicy h A O)
    {t : ℕ} {x y : ObsHistory ((j : Fin n) → A j) ((j : Fin n) → O j) t} {i : Fin n}
    (hxy : ownObs i t x = ownObs i t y) : π.jointAction t x i = π.jointAction t y i := by
  simp only [jointAction, hxy]

/-- **The decentralized POMDP of one agent of a POMDP with an initial distribution $b_0$ has its
states, its actions and observations as those of the single agent, and its transition probabilities,
observation probabilities and reward.**

Source: in substance, F. A. Oliehoek and C. Amato, A Concise Introduction to Decentralized POMDPs,
Springer (2016), Section 2.2. Introduced here as notation. -/
def ofPOMDP {S' A' O' : Type u} (M : POMDP S' A' O' ℝ) (b₀ : S' → ℝ) :
    DecPOMDP 1 S' (fun _ => A') (fun _ => O') where
  trans s a s' := M.prob s (a 0) s'
  obs a s' o := M.obs (a 0) s' (o 0)
  reward s a := M.reward s (a 0)
  init := b₀

/-- **For a stochastic POMDP with finitely many states and observations and a belief $b_0$, a
nonnegative vector on the states with $\sum_s b_0(s) = 1$, the decentralized POMDP of one agent is
stochastic.**

Source: derived here. -/
theorem ofPOMDP_stochastic {S' A' O' : Type u} [Fintype S'] [Fintype O'] {M : POMDP S' A' O' ℝ}
    (hM : M.Stochastic) {b₀ : S' → ℝ} (hb₀ : ∀ s, 0 ≤ b₀ s) (hb₁ : ∑ s, b₀ s = 1) :
    (ofPOMDP M b₀).Stochastic := by
  refine ⟨⟨⟨fun s a s' => hM.1.1 s (a 0) s', fun s a => hM.1.2 s (a 0)⟩,
    fun a s' o => hM.2.1 (a 0) s' (o 0), fun a s' => ?_⟩, hb₀, hb₁⟩
  change ∑ o : Fin 1 → O', M.obs (a 0) s' (o 0) = 1
  rw [← hM.2.2 (a 0) s']
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) O') _ _ fun o => rfl

variable [Fintype S] [∀ i, Fintype (A i)] [∀ i, Fintype (O i)]

/-- **For a stochastic decentralized POMDP with finitely many states, actions and observations, a
horizon $h \ge 1$ and a joint policy $\pi$, the value of $\pi$ is the expected total reward
$V(\pi) = \mathbb E[\sum_{t=0}^{h-1} R(s_t, a_t) \mid b_0, \pi]$ over the $h$ stages when every
agent follows its local policy, starting from $s_0 \sim b_0$:** the $h$-step value of the policy of
$\pi$ in the POMDP of joint actions. Without the probability conditions of a stochastic
decentralized POMDP, it is the same sum over the trajectories, each weighted by the product of its
initial, policy, transition and observation numbers.

Source: in substance, F. A. Oliehoek and C. Amato, A Concise Introduction to Decentralized POMDPs,
Springer (2016), Section 3.4, Definition 18. Introduced here as notation. -/
noncomputable def value {h : ℕ} [NeZero h] (M : DecPOMDP n S A O) (π : JointPolicy h A O) : ℝ :=
  M.toPOMDP.finiteHorizonValue M.init π.toObsPolicy h

end DecPOMDP

end Cslib.Algorithms.Lean.MarkovDecision
