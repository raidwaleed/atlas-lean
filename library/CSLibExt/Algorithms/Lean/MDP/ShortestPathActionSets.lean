/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.StochasticShortestPath
public import CSLibExt.Algorithms.Lean.MDP.DiscountedPolicySwitches

/-!
# Stochastic shortest paths with state-dependent action sets

The stochastic shortest path problems of `StochasticShortestPath` allow every action in every
state. A problem with finite sets $U(s)$ of available actions becomes one of them by letting an
unavailable action copy an available one $a_0(s)$: its reward and its transition probabilities.
This extension by copies changes neither the proper policies, nor their values, nor the optimal
value, and its Bellman operator is the maximum over the available actions.

* `copyAction`, `MDP.extendByCopies`: the copy of an action and the extension by copies.
* `extendByCopies_spec`: the extension is substochastic and has the same proper policies, values
  and optimal value.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset

variable {S A : Type*} [DecidableEq A]

/-- **Copy of an action. For sets $U(s)$ of actions, with decidable equality of actions, and an
action $a_0(s)$ at each state $s$: the copy of an action $a$ at $s$ is $a$ itself when
$a \in U(s)$, and $a_0(s)$ otherwise.**

Source: introduced here, as notation. -/
def copyAction (U : S → Finset A) (a₀ : S → A) (s : S) (a : A) : A :=
  if a ∈ U s then a else a₀ s

/-- **Extension by copies. For a Markov decision process $M$ with real rewards, sets $U(s)$ of
actions, with decidable equality of actions, and an action $a_0(s)$ at each state: the Markov
decision process with every action allowed whose reward and transition probabilities at
$(s, a)$ are those of $M$ at $(s, \operatorname{copy}(s, a))$, so an unavailable action copies
$a_0(s)$ and an available action keeps its own.**

Source: introduced here, as notation. -/
def MDP.extendByCopies (M : MDP S A ℝ) (U : S → Finset A) (a₀ : S → A) : MDP S A ℝ :=
  ⟨fun s a ↦ M.reward s (copyAction U a₀ s a), fun s a ↦ M.prob s (copyAction U a₀ s a)⟩

/-- **Extension by copies is the copied model of nonempty action sets. Let $S$ be a set of states,
$M$ a Markov decision process on $S$ with real rewards and actions with decidable equality,
$A(s)$ a nonempty finite set of actions at every state $s$, and $a_0(s)$ an action at every state.
Then the extension of $M$ by copies of $a_0$ with the sets $A(s)$ is the copied model of $M$ for the
sets $A(s)$ and $a_0$.**

Source: derived here. -/
theorem extendByCopies_eq_withCopies (M : MDP S A ℝ) (P : UCT.Menu S A) (a₀ : S → A) :
    M.extendByCopies P.actions a₀ = withCopies M P a₀ :=
  rfl

variable {U : S → Finset A} {a₀ : S → A}

-- a copied action is available
private theorem copyAction_mem (ha₀ : ∀ s, a₀ s ∈ U s) (s : S) (a : A) :
    copyAction U a₀ s a ∈ U s := by
  unfold copyAction
  split_ifs with h
  · exact h
  · exact ha₀ s

-- an available action is its own copy
private theorem copyAction_of_mem {s : S} {a : A} (h : a ∈ U s) : copyAction U a₀ s a = a := by
  simp [copyAction, h]

variable [Fintype S] [DecidableEq S] {M : MDP S A ℝ}

omit [DecidableEq S] in
-- the policy of the extension acts as the policy of copied actions
private theorem policyBellman_extendByCopies (μ : S → A) :
    policyBellman (M.extendByCopies U a₀) 1 μ =
      policyBellman M 1 (fun s ↦ copyAction U a₀ s (μ s)) := rfl

/-- **The extension by copies has the same proper policies, values and optimal value. Let $M$
be a Markov decision process with a finite set of nonterminal states with decidable equality and
real rewards, $U(s)$ sets of actions, with decidable equality of actions, and $a_0(s) \in U(s)$;
suppose that the transition probabilities of the pairs with $a \in U(s)$ are nonnegative with row
sums at most $1$. Then the extension by copies $M'$ is substochastic, and: (1) a stationary policy
$\mu$ is proper in $M'$ if and only if the policy $\hat\mu(s) = \operatorname{copy}(s, \mu(s))$,
whose actions are available, is proper in $M$, and the two have the same value; (2) a policy with
$\mu(s) \in U(s)$ for every state is its own copy; (3) when the set of actions is finite and
nonempty and every $U(s)$ is nonempty, the Bellman operator of $M'$ is
$(T'V)(s) = \max_{a \in U(s)} (r(s, a) + \sum_{s'} p(s, a, s') V(s'))$; (4) the values of the
proper policies of $M'$ are the values of the proper policies of $M$ whose actions are available,
so the two problems have the same optimal value.**

Source: derived here. -/
theorem extendByCopies_spec (ha₀ : ∀ s, a₀ s ∈ U s)
    (hp0 : ∀ s a s', a ∈ U s → 0 ≤ M.prob s a s') (hp1 : ∀ s a, a ∈ U s → ∑ s', M.prob s a s' ≤ 1) :
    (M.extendByCopies U a₀).Substochastic ∧
    (∀ μ : S → A, ((M.extendByCopies U a₀).Proper μ ↔
        M.Proper fun s ↦ copyAction U a₀ s (μ s)) ∧
      sspValue (M.extendByCopies U a₀) μ = sspValue M fun s ↦ copyAction U a₀ s (μ s)) ∧
    (∀ μ : S → A, (∀ s, μ s ∈ U s) → (fun s ↦ copyAction U a₀ s (μ s)) = μ) ∧
    (∀ [Fintype A] [Nonempty A] (hU : ∀ s, (U s).Nonempty) (V : S → ℝ) (s : S),
      bellman (M.extendByCopies U a₀) 1 V s = (U s).sup' (hU s) (qValue M 1 V s)) ∧
    sspValue (M.extendByCopies U a₀) '' {μ | (M.extendByCopies U a₀).Proper μ} =
      sspValue M '' {μ | (∀ s, μ s ∈ U s) ∧ M.Proper μ} := by
  have hown : ∀ μ : S → A, (∀ s, μ s ∈ U s) → (fun s ↦ copyAction U a₀ s (μ s)) = μ :=
    fun μ hμ ↦ funext fun s ↦ copyAction_of_mem (hμ s)
  have hpol : ∀ μ : S → A, ((M.extendByCopies U a₀).Proper μ ↔
      M.Proper fun s ↦ copyAction U a₀ s (μ s)) ∧
      sspValue (M.extendByCopies U a₀) μ = sspValue M fun s ↦ copyAction U a₀ s (μ s) :=
    fun μ ↦ ⟨Iff.rfl, by unfold sspValue; rw [policyBellman_extendByCopies]⟩
  refine ⟨⟨fun s a s' ↦ hp0 s _ s' (copyAction_mem ha₀ s a),
    fun s a ↦ hp1 s _ (copyAction_mem ha₀ s a)⟩, hpol, hown, ?_, ?_⟩
  · intro _ _ hU V s
    unfold bellman
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun a _ ↦
        Finset.le_sup' (qValue M 1 V s) (copyAction_mem ha₀ s a)
    · refine Finset.sup'_le _ _ fun a ha ↦ ?_
      have h := Finset.le_sup' (qValue (M.extendByCopies U a₀) 1 V s) (Finset.mem_univ a)
      have e : qValue (M.extendByCopies U a₀) 1 V s a = qValue M 1 V s a := by
        simp only [qValue, MDP.extendByCopies, copyAction_of_mem ha]
      rwa [e] at h
  · ext V
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact ⟨_, ⟨fun s ↦ copyAction_mem ha₀ s (μ s), (hpol μ).1.1 hμ⟩, (hpol μ).2.symm⟩
    · rintro ⟨μ, ⟨hμU, hμ⟩, rfl⟩
      refine ⟨μ, ?_, ?_⟩
      · change (M.extendByCopies U a₀).Proper μ
        rw [(hpol μ).1, hown μ hμU]
        exact hμ
      · rw [(hpol μ).2, hown μ hμU]

end Cslib.Algorithms.Lean.MarkovDecision
