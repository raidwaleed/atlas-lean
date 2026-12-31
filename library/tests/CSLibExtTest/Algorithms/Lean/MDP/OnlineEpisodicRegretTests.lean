/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.OnlineEpisodicRegret
import Mathlib.Tactic

/-!
# Online episodic learning and regret: tests

For an episodic Markov decision process $M$ with finitely many states $S$ and actions $A$ and
rewards in $[0, 1]$:

* with horizon $H = 2$, every $3$ deterministic Markov policies and $3$ initial states have regret
  at most $6 = HK$;
* with at least one action, for each sequence of $K$ initial states, law $\mu$ and
  $\varepsilon\ge0$, there exists a policy that, repeated for those starts, has zero regret and is
  $\varepsilon$-optimal under $\mu$;
* for all $K,H$, there are $KH$ episode-stage pairs. At a successful prescribed budget $K$ in
  the stochastic-start protocol the least successful budget is at most $K$.
-/

open Cslib.Algorithms.Lean.MarkovDecision CSLibExt.Algorithms.Lean.MDP.OnlineEpisodicRegret

variable {S A : Type*} [Fintype S] [Finite A]

example (M : CountableEpisodicMDP S A 2) (π : Fin 3 → Fin 2 → S → A) (x : Fin 3 → S) :
    regret M π x ≤ 6 := by
  have h := (regret_mem_Icc M π x).2
  norm_num at h
  exact h

example {H K : ℕ} [Nonempty A] (M : CountableEpisodicMDP S A H) (x : Fin K → S) (μ : PMF S)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ π : Fin H → S → A, regret M (fun _ => π) x = 0 ∧ IsEpsOptimal M μ ε π := by
  obtain ⟨π, hπ⟩ := M.exists_value_eq_optimalValue
  refine ⟨π, by simp [regret, hπ], ?_⟩
  simp [IsEpsOptimal, averageGap, hπ, hε]

-- The transition slots of a K-episode record are indexed by episode and stage.
example (K H : ℕ) : Fintype.card (Fin K × Fin H) = K * H := by
  simp [Fintype.card_prod]

-- A prescribed successful budget is an upper bound on the least such budget.
example {H K : ℕ} {Ω : Type*} (M : CountableEpisodicMDP S A H) (L : Learner S A H Ω)
    (ρ : PMF Ω) (μ : PMF S)
    (out : (n : ℕ) → (Fin n → Episode S A H) → (Fin n → Ω) → Fin H → S → A)
    (ε δ : ℝ) (hok : IsPACAfter M L ρ μ out ε δ K) :
    sampleComplexity M L ρ μ out ε δ ≤ (K : ℕ∞) := by
  unfold sampleComplexity
  exact iInf_le_of_le K (iInf_le_of_le hok le_rfl)
