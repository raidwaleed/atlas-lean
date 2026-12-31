/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ExtensiveFormGame.AverageBehaviorStrategy
public import MathlibExt.GameTheory.ExtensiveFormGame.OverallRegret
import Mathlib.Tactic

/-!
# Low overall regret gives an approximate Nash equilibrium

Fix a finite extensive-form game with finite nonempty action sets and behavior profiles
$\sigma^1, \dots, \sigma^T$ played in $T \ge 1$ rounds. The average overall regret of a player
$i$ is $R_i^T = \frac{1}{T} \sup_{\tau} \sum_{t=1}^T (u_i(\tau, \sigma^t_{-i}) - u_i(\sigma^t))$,
the supremum running over the behavior strategies $\tau$ of $i$, with $u_i$ the expected
terminal payoff of $i$ and $\sigma^t_{-i}$ the strategies of the other players in round $t$. The
realization-weighted average strategy $\bar\sigma_j^T$ of a player $j$ plays at each information
set the mean of the distributions of the rounds, weighted by the probabilities with which the
strategies of $j$ in the rounds choose the own moves of $j$ before it, and a fixed fallback
strategy where all these weights vanish. If both
players of a two-player zero-sum game have small average overall regret, is the profile of their
average strategies an approximate equilibrium?

* `expectedPayoff_update_averageBehaviorStrategy`: with finite nonempty action sets, if player $j$
  has perfect recall, then against any fixed strategies of the other players, the expected payoff
  of any player when $j$ plays the realization-weighted average strategy $\bar\sigma_j^T$ is the
  mean over the rounds of the expected payoffs when $j$ plays $\sigma_j^t$.
* `expectedPayoff_update_averageBehaviorStrategy_le`: in a two-player game with finite nonempty
  action sets, perfect recall of both players and opposite payoffs at every terminal history, if
  both average overall regrets are at most $\varepsilon$, then for each player $i$ and every
  behavior strategy $\tau_i$, $u_i(\tau_i, \bar\sigma_{-i}^T) \le u_i(\bar\sigma^T) + 2\varepsilon$:
  the profile of the average strategies is a $2\varepsilon$-Nash equilibrium.

**Reading.** Under perfect recall the realization-weighted average plays each own sequence with the
mean of the probabilities of the rounds, so against fixed opponents its payoff is the mean payoff;
low regret then bounds both the gains from deviations and the payoff of the average profile around
the mean payoff of the rounds.

## Conventions

The rounds are indexed by `Fin T`, the two players by `Fin 2`.

## References

* M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
  incomplete information*, Advances in Neural Information Processing Systems 20 (2007).
-/

@[expose] public section

namespace MathlibExt.GameTheory

namespace ExtensiveFormGame

open Finset
open scoped ENNReal

universe u v w

variable {ι : Type u} {I : ι → Type v} {A : ∀ i, I i → Type w} [DecidableEq ι]

-- The average strategy plays every own sequence of a terminal history with the mean of the
-- probabilities of the rounds.
private theorem ownReach_averageBehaviorStrategy_take [∀ i h, Nonempty (A i h)]
    {t : ExtensiveFormGame ι I A} {j : ι} (hr : t.PerfectRecall j) {T : ℕ} (hT : 0 < T)
    (σs : Fin T → ∀ i, BehaviorStrategy A i) (ν : BehaviorStrategy A j) (l : t.Leaf) :
    ∀ n, (ownReach (t.averageBehaviorStrategy j σs ν) ((t.trace j l).take n)).toReal =
      (∑ s, (ownReach (σs s j) ((t.trace j l).take n)).toReal) / T
  | 0 => by
    have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp [hT']
  | n + 1 => by
    have ih := ownReach_averageBehaviorStrategy_take hr hT σs ν l n
    by_cases hn : n < (t.trace j l).length
    · set x := (t.trace j l)[n] with hx
      have htake : (t.trace j l).take (n + 1) = (t.trace j l).take n ++ [x] :=
        List.take_succ_eq_append_getElem hn
      have htr :
          t.trace j l = (t.trace j l).take n ++ ⟨x.1, x.2⟩ :: (t.trace j l).drop (n + 1) := by
        change t.trace j l = (t.trace j l).take n ++ x :: (t.trace j l).drop (n + 1)
        rw [hx, ← List.drop_eq_getElem_cons hn, List.take_append_drop]
      have hpre : t.ownPrefix j x.1 = (t.trace j l).take n := hr.ownPrefix_eq htr
      have hw : ∀ s, t.infoSetOwnReach j (σs s) x.1 = ownReach (σs s j) ((t.trace j l).take n) :=
        fun s ↦ by rw [infoSetOwnReach, hpre]
      simp only [htake, ownReach_append, ownReach_cons, ownReach_nil, mul_one,
        ENNReal.toReal_mul]
      rw [ih]
      rcases (sum_nonneg fun s (_ : s ∈ univ) ↦
          (ENNReal.toReal_nonneg : 0 ≤ (ownReach (σs s j) ((t.trace j l).take n)).toReal)).eq_or_lt
        with h0 | hpos
      · have hz : ∀ s, (ownReach (σs s j) ((t.trace j l).take n)).toReal = 0 := fun s ↦
          (sum_eq_zero_iff_of_nonneg fun s _ ↦ ENNReal.toReal_nonneg).1 h0.symm s (mem_univ s)
        simp [hz]
      · rw [averageBehaviorStrategy_apply t j σs ν x.1 x.2 (by simpa only [hw] using hpos)]
        simp only [hw]
        field_simp
    · have hle : (t.trace j l).length ≤ n := not_lt.1 hn
      simp only [List.take_of_length_le hle,
        List.take_of_length_le (by omega : (t.trace j l).length ≤ n + 1)] at ih ⊢
      exact ih

/-- **In a finite extensive-form game with finite nonempty action sets, for a player $j$ with
perfect recall and behavior profiles $\sigma^1, \dots, \sigma^T$ with $T \ge 1$, the expected
payoff of every player when $j$ plays its realization-weighted average strategy, with any
fallback, and the others play fixed behavior strategies, is the mean over the rounds of the
expected payoffs when $j$ plays its strategy of the round against the same strategies.** In
symbols, let $\nu$ be a behavior strategy of $j$ and $\bar\sigma_j^T$ the realization-weighted
average strategy of $j$ with fallback $\nu$, which plays at each information set of $j$ the mean
of the distributions $\sigma_j^t$ weighted by the probabilities with which $\sigma_j^t$ chooses
the own moves of $j$ before it, and $\nu$ where all these weights vanish. Then for every behavior
profile $\rho$ and every player $k$,

$$
u_k(\bar\sigma_j^T, \rho_{-j}) = \frac{1}{T} \sum_{t=1}^T u_k(\sigma_j^t, \rho_{-j}),
$$

where $u_k$ is the expected terminal payoff of $k$ and $\rho_{-j}$ the strategies of the players
other than $j$ in $\rho$.

Source: M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
incomplete information*, Advances in Neural Information Processing Systems 20 (2007), in
substance. -/
theorem expectedPayoff_update_averageBehaviorStrategy [∀ i h, Fintype (A i h)]
    [∀ i h, Nonempty (A i h)] {t : ExtensiveFormGame ι I A} {j : ι} (hr : t.PerfectRecall j)
    {T : ℕ} (hT : 0 < T) (σs : Fin T → ∀ i, BehaviorStrategy A i) (ν : BehaviorStrategy A j)
    (ρ : ∀ i, BehaviorStrategy A i) (k : ι) :
    t.expectedPayoff (t.behaviorDistribution
        (Function.update ρ j (t.averageBehaviorStrategy j σs ν))) k =
      (∑ s, t.expectedPayoff (t.behaviorDistribution (Function.update ρ j (σs s j))) k) / T := by
  have hreach : ∀ (β : BehaviorStrategy A j) (l : t.Leaf),
      (t.behaviorDistribution (Function.update ρ j β) l).toReal =
        (t.otherReach j ρ l).toReal * (ownReach β (t.trace j l)).toReal := fun β l ↦ by
    rw [behaviorDistribution_apply, reach_eq_otherReach_mul_ownReach j _ t l,
      otherReach_congr j (fun i hi ↦ Function.update_of_ne hi β ρ) t l, Function.update_self,
      ENNReal.toReal_mul]
  simp only [expectedPayoff, hreach]
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun l _ ↦ ?_
  have h := ownReach_averageBehaviorStrategy_take hr hT σs ν l (t.trace j l).length
  rw [List.take_length] at h
  rw [h, ← sum_mul, ← mul_sum]
  ring

variable {I : Fin 2 → Type v} {A : ∀ i, I i → Type w}

/-- **In a finite two-player extensive-form game with finite nonempty action sets in which both
players have perfect recall and the payoffs of the two players add up to $0$ at every terminal
history, if the average overall regret of each player over behavior profiles
$\sigma^1, \dots, \sigma^T$ with $T \ge 1$ is at most $\varepsilon$, then the profile of the
realization-weighted average strategies of the two players, with any fallback strategies, is a
$2\varepsilon$-Nash equilibrium: no player gains more than $2\varepsilon$ in expected payoff by
deviating from it.** In symbols, let
$R_i^T = \frac{1}{T} \sup_{\tau} \sum_{t=1}^T (u_i(\tau, \sigma^t_{-i}) - u_i(\sigma^t))$ be the
average overall regret of player $i$, with $u_i$ the expected terminal payoff of $i$, and let
$\bar\sigma^T$ be the profile of the realization-weighted average strategies, which play at each
information set the mean of the distributions of the rounds weighted by the probabilities with
which the strategies of the rounds choose the own moves before it. If $R_i^T \le \varepsilon$ for
both players, then for each player $i$ and every behavior strategy $\tau_i$ of $i$,

$$
u_i(\tau_i, \bar\sigma_{-i}^T) \le u_i(\bar\sigma^T) + 2\varepsilon,
$$

where $u_i$ is the expected terminal payoff of $i$: the profile $\bar\sigma^T$ is a
$2\varepsilon$-Nash equilibrium.

Source: M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, *Regret minimization in games with
incomplete information*, Advances in Neural Information Processing Systems 20 (2007), in
substance. -/
theorem expectedPayoff_update_averageBehaviorStrategy_le [∀ i h, Fintype (A i h)]
    [∀ i h, Nonempty (A i h)] {t : ExtensiveFormGame (Fin 2) I A} (hr : ∀ i, t.PerfectRecall i)
    (hzero : ∀ l, t.leafPayoff l 0 + t.leafPayoff l 1 = 0) {T : ℕ} (hT : 1 ≤ T)
    (σs : Fin T → ∀ i, BehaviorStrategy A i) (ν : ∀ i, BehaviorStrategy A i) {ε : ℝ}
    (hR : ∀ i, t.overallRegret i σs ≤ ε) (i : Fin 2) (τ : BehaviorStrategy A i) :
    t.expectedPayoff (t.behaviorDistribution (Function.update
        (fun j ↦ t.averageBehaviorStrategy j σs (ν j)) i τ)) i ≤
      t.expectedPayoff (t.behaviorDistribution
        (fun j ↦ t.averageBehaviorStrategy j σs (ν j))) i + 2 * ε := by
  set σb : ∀ j, BehaviorStrategy A j := fun j ↦ t.averageBehaviorStrategy j σs (ν j) with hσb
  have hT0 : 0 < T := hT
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT0
  set U : (∀ j, BehaviorStrategy A j) → ℝ := fun σ ↦ t.expectedPayoff (t.behaviorDistribution σ) 0
  have hU1 : ∀ σ, t.expectedPayoff (t.behaviorDistribution σ) 1 = -U σ := fun σ ↦ by
    simp only [U, expectedPayoff, ← sum_neg_distrib]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [show t.leafPayoff l 1 = -t.leafPayoff l 0 by linarith [hzero l]]
    ring
  set vbar := (∑ s, U (σs s)) / T
  have hext : ∀ σ σ' : ∀ j, BehaviorStrategy A j, σ 0 = σ' 0 → σ 1 = σ' 1 → σ = σ' := by
    intro σ σ' h0 h1
    funext k
    fin_cases k
    · exact h0
    · exact h1
  -- against the average strategy of one player, the payoff is the mean over the rounds
  have hmean0 : ∀ τ₀ : BehaviorStrategy A 0, U (Function.update σb 0 τ₀) =
      (∑ s, U (Function.update (σs s) 0 τ₀)) / T := by
    intro τ₀
    have h := expectedPayoff_update_averageBehaviorStrategy (hr 1) hT0 σs (ν 1)
      (Function.update σb 0 τ₀) 0
    rw [show Function.update (Function.update σb 0 τ₀) 1 (t.averageBehaviorStrategy 1 σs (ν 1)) =
        Function.update σb 0 τ₀ from hext _ _ (by simp)
          (by simp [σb])] at h
    simp only [U]
    rw [h]
    congr 1
    refine sum_congr rfl fun s _ ↦ ?_
    rw [hext (Function.update (Function.update σb 0 τ₀) 1 (σs s 1)) (Function.update (σs s) 0 τ₀)
      (by simp) (by simp)]
  have hmean1 : ∀ τ₁ : BehaviorStrategy A 1, U (Function.update σb 1 τ₁) =
      (∑ s, U (Function.update (σs s) 1 τ₁)) / T := by
    intro τ₁
    have h := expectedPayoff_update_averageBehaviorStrategy (hr 0) hT0 σs (ν 0)
      (Function.update σb 1 τ₁) 0
    rw [show Function.update (Function.update σb 1 τ₁) 0 (t.averageBehaviorStrategy 0 σs (ν 0)) =
        Function.update σb 1 τ₁ from hext _ _ (by simp [σb])
          (by simp)] at h
    simp only [U]
    rw [h]
    congr 1
    refine sum_congr rfl fun s _ ↦ ?_
    rw [hext (Function.update (Function.update σb 1 τ₁) 0 (σs s 0)) (Function.update (σs s) 1 τ₁)
      (by simp) (by simp)]
  -- the regrets of the two players
  have hreg0 : ∀ τ₀ : BehaviorStrategy A 0, U (Function.update σb 0 τ₀) ≤ vbar + ε := by
    intro τ₀
    have h := (t.deviationGain_le_mul_overallRegret 0 σs τ₀).trans
      (mul_le_mul_of_nonneg_left (hR 0) hT'.le)
    simp only [deviationGain, sum_sub_distrib] at h
    rw [hmean0, div_le_iff₀ hT']
    simp only [vbar, U] at h ⊢
    rw [add_mul, div_mul_cancel₀ _ hT'.ne']
    linarith
  have hreg1 : ∀ τ₁ : BehaviorStrategy A 1, vbar - ε ≤ U (Function.update σb 1 τ₁) := by
    intro τ₁
    have h := (t.deviationGain_le_mul_overallRegret 1 σs τ₁).trans
      (mul_le_mul_of_nonneg_left (hR 1) hT'.le)
    simp only [deviationGain, sum_sub_distrib, hU1, sum_neg_distrib] at h
    rw [hmean1, le_div_iff₀ hT']
    simp only [vbar, U] at h ⊢
    rw [sub_mul, div_mul_cancel₀ _ hT'.ne']
    linarith
  have hσ0 : U σb ≤ vbar + ε := by
    have := hreg0 (σb 0)
    rwa [Function.update_eq_self] at this
  have hσ1 : vbar - ε ≤ U σb := by
    have := hreg1 (σb 1)
    rwa [Function.update_eq_self] at this
  fin_cases i
  · change U (Function.update σb 0 τ) ≤ U σb + 2 * ε
    linarith [hreg0 τ]
  · change t.expectedPayoff (t.behaviorDistribution (Function.update σb 1 τ)) 1 ≤
      t.expectedPayoff (t.behaviorDistribution σb) 1 + 2 * ε
    rw [hU1, hU1]
    linarith [hreg1 τ]

end ExtensiveFormGame

end MathlibExt.GameTheory
