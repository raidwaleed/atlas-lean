/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.OnlineEpisodicLearning
public import CSLibExt.Algorithms.Lean.MDP.LeakingCompleteGraphValues
import CSLibExt.MachineLearning.LSVIUCB
import CSLibExt.MachineLearning.StrictSignPacking
import MathlibExt.Probability.FiniteProbability
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Exponential online lower bound under linear realizability and a constant gap

Linear realizability of the optimal action values, together with a constant minimum gap, does not
suffice for online learning with few episodes: for all $d, H \ge 1200$ there is a feature map
$\phi$ to $\mathbb{R}^d$ such that every online algorithm that plays at most
$2^{\min(d, H) / 288}$ episodes fails on some process with these features: it outputs a
$\frac1{20}$-optimal policy with probability at most $\frac1{10}$, although
$Q^\ast_h = \langle \phi, \theta_h \rangle$ with $\lVert \theta_h \rVert \le 2$,
$\lVert \phi \rVert \le 1$ and every positive gap is at least $\frac1{24}$.

* `exists_online_lower_bound`: the lower bound, with $m = \lfloor e^{(d - 2) / 144} \rfloor + 1$
  states before the terminal state and $m$ actions.
* `exists_algorithm_optimal_half`: for $d = H = 1$, an algorithm that plays no episode and guesses
  the sign of $\theta$ outputs an optimal policy with probability at least $\frac12$, so the
  thresholds on $d$ and $H$ cannot be dropped.

**Reading.** The processes are the leaking complete graph processes $M_{a^\ast}$ over a frame of
$m$ unit vectors of $\mathbb{R}^{d-1}$, the first orthogonal to the others and the others nearly
orthogonal, with the features in $\mathbb{R}^d$. Compare $M_{a^\ast}$ with a reference process
that has no special action. A step is bad if it is outside the terminal state and either plays
$a^\ast$ or is at the last stage; the two processes give the same law to every sequence of
observations without a bad step. Under the reference process, staying outside the terminal state
until the last stage of an episode has probability at most $2^{-(H-1)}$, so for most $a^\ast$ a
bad step is unlikely. A $\frac1{20}$-optimal output must play $a^\ast$ first with probability more
than $\frac12$, which holds for at most one $a^\ast$; so the probabilities of good outputs, summed
over the special actions before one of them is chosen, are small, and one of them is at most
$\frac1{10}$. The number of actions, $m$, is exponential in $d$.

The terminal state is `none`, and the state and the action $1$ are the index $0$. The stages are
indexed from $0$: the stages $1, \dots, H$ of the episodes are $0, \dots, H - 1$ here.

## References

* Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable MDP with
  Constant Suboptimality Gap*, NeurIPS 2021.
-/

@[expose] public section

open Finset
open scoped ENNReal InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision.LeakingCompleteGraph

open OnlineEpisodic

variable {m e : ℕ} [NeZero m]

-- The rewards of the stages of a leaking complete graph process with horizon `H`: those of
-- `mdp` before the last stage and `lastReward` at the last one.
private noncomputable def stageReward (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m)
    (H h : ℕ) : Option (Fin m) → Fin m → ℝ :=
  if h + 1 < H then (mdp v astar).reward else lastReward v astar

-- Replacing the reward of `mdp` by its own reward gives `mdp`.
private theorem withReward_mdp_reward (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m) :
    OptimalPolicySets.withReward (mdp v astar) (mdp v astar).reward = mdp v astar := rfl

-- The optimal values to go are those of the values module.
private theorem optimalValueToGo_stage (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m)
    (H : ℕ) : ∀ k, 1 ≤ k → k ≤ H →
      optimalValueToGo (mdp v astar) (stageReward v astar H) H k =
        valueIteration (mdp v astar) 1 (k - 1)
          (bellman (OptimalPolicySets.withReward (mdp v astar) (lastReward v astar)) 1
            fun _ => 0)
  | 0, h1, _ => absurd h1 (by norm_num)
  | 1, _, hH => by
    have hr : stageReward v astar H (H - 1) = lastReward v astar := by
      have h' : ¬ (H - 1 + 1 < H) := by omega
      simp only [stageReward, h', ↓reduceIte]
    simp only [optimalValueToGo, hr]
    rfl
  | k + 2, _, hH => by
    have hr : stageReward v astar H (H - (k + 2)) = (mdp v astar).reward := by
      have h' : H - (k + 2) + 1 < H := by omega
      simp only [stageReward, h', ↓reduceIte]
    rw [optimalValueToGo, hr, withReward_mdp_reward,
      optimalValueToGo_stage v astar H (k + 1) (by omega) (by omega)]
    simp only [show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega, valueIteration,
      Function.iterate_succ_apply']

-- The optimal values of the stages are those of the values module.
private theorem optimalValue_stage (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m)
    {H h : ℕ} (hh : h < H) :
    OnlineEpisodic.optimalValue (mdp v astar) (stageReward v astar H) H h =
      LeakingCompleteGraph.optimalValue v astar H (h + 1) := by
  rw [OnlineEpisodic.optimalValue, optimalValueToGo_stage v astar H (H - h) (by omega) (by omega),
    LeakingCompleteGraph.optimalValue]
  congr 1

-- The optimal action values of the stages are those of the values module.
private theorem optimalQ_stage (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m)
    {H h : ℕ} (hh : h < H) (s : Option (Fin m)) (a : Fin m) :
    OnlineEpisodic.optimalQ (mdp v astar) (stageReward v astar H) H h s a =
      LeakingCompleteGraph.optimalQ v astar H (h + 1) s a := by
  rw [OnlineEpisodic.optimalQ, LeakingCompleteGraph.optimalQ]
  by_cases h1 : h + 1 < H
  · simp only [h1, ↓reduceIte]
    rw [optimalValue_stage v astar h1]
    have hr : stageReward v astar H h = (mdp v astar).reward := by
      simp only [stageReward, h1, ↓reduceIte]
    rw [hr, withReward_mdp_reward]
  · simp only [h1, ↓reduceIte]
    have hH : h + 1 = H := by omega
    have hr : stageReward v astar H h = lastReward v astar := by
      simp only [stageReward, h1, ↓reduceIte]
    have hz : OnlineEpisodic.optimalValue (mdp v astar) (stageReward v astar H) H (h + 1) =
        fun _ => 0 := by
      rw [OnlineEpisodic.optimalValue, hH, Nat.sub_self]
      rfl
    rw [hr, hz]

-- The reference process: the leaking complete graph process without a special action. In the
-- state `i`, every action `j ≠ i` moves to `j` with probability `p(i, j)` and costs `p(i, j) / 3`.
private noncomputable def refMDP (v : Fin m → EuclideanSpace ℝ (Fin e)) :
    MDP (Option (Fin m)) (Fin m) ℝ where
  reward
    | some i, j => if j = i then 1 / 8 else -(edgeProb v i j / 3)
    | none, j => if j = 0 then 0 else -1
  prob
    | some i, j, s' => if j = i then (if s' = none then 1 else 0)
        else if s' = some j then edgeProb v i j
        else if s' = none then 1 - edgeProb v i j else 0
    | none, _, s' => if s' = none then 1 else 0

-- The rewards of the stages of the reference process; at the last stage they are `0` outside
-- the terminal state.
private noncomputable def refReward (v : Fin m → EuclideanSpace ℝ (Fin e)) (H h : ℕ) :
    Option (Fin m) → Fin m → ℝ :=
  if h + 1 < H then (refMDP v).reward
  else fun s j => match s with
    | some _ => 0
    | none => if j = 0 then 0 else -1

-- The reference process is stochastic.
private theorem refMDP_stochastic {v : Fin m → EuclideanSpace ℝ (Fin e)} (hv : IsFrame v) :
    (refMDP v).Stochastic := by
  refine ⟨?_, ?_⟩
  · rintro (_ | i) j s'
    · simp only [refMDP]
      split_ifs <;> norm_num
    · simp only [refMDP]
      split_ifs with h1 h2 h3 <;> try norm_num
      · exact le_trans (by norm_num) (edgeProb_mem_Icc hv (Ne.symm h1)).1
      · linarith [(edgeProb_mem_Icc hv (Ne.symm h1)).2]
  · rintro (_ | i) j
    · simp [refMDP]
    · simp only [refMDP]
      split_ifs with h1
      · simp
      · rw [Fintype.sum_option]
        simp only [reduceCtorEq, ite_false, ite_true, Option.some.injEq]
        rw [Finset.sum_ite_eq' Finset.univ j]
        simp

-- The bad steps for the special action `a*`: a step outside the terminal state that is at the
-- last stage or plays `a*`.
private def badStep (astar : Fin m) (H t : ℕ) (s : Option (Fin m)) (a : Fin m) : Prop :=
  s ≠ none ∧ (t % H + 1 = H ∨ a = astar)

-- Away from the bad steps the process for `a*` and the reference process give the same rewards.
private theorem stageReward_eq_refReward (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m)
    {H : ℕ} (hH : 1 ≤ H) (t : ℕ) (s : Option (Fin m)) (a : Fin m)
    (hb : ¬ badStep astar H t s a) :
    stageReward v astar H (t % H) s a = refReward v H (t % H) s a := by
  have hlt := Nat.mod_lt t (by omega : 0 < H)
  rcases s with _ | i
  · by_cases h1 : t % H + 1 < H
    · simp [stageReward, refReward, h1, mdp, refMDP]
    · simp [stageReward, refReward, h1, lastReward]
  · simp only [badStep, ne_eq, reduceCtorEq, not_false_eq_true, true_and, not_or] at hb
    have h1 : t % H + 1 < H := by omega
    simp [stageReward, refReward, h1, mdp, refMDP, hb.2]

-- Away from the bad steps the process for `a*` and the reference process have the same
-- transitions.
private theorem mdp_prob_eq_refMDP (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m)
    {H : ℕ} (t : ℕ) (s : Option (Fin m)) (a : Fin m) (hb : ¬ badStep astar H t s a) :
    (mdp v astar).prob s a = (refMDP v).prob s a := by
  funext s'
  rcases s with _ | i
  · simp [mdp, refMDP]
  · simp only [badStep, ne_eq, reduceCtorEq, not_false_eq_true, true_and, not_or] at hb
    simp [mdp, refMDP, hb.2]

-- From a state of the reference process the probability of not reaching the terminal state is
-- at most `1/2`, and from the terminal state it is `0`.
private theorem refMDP_leak {v : Fin m → EuclideanSpace ℝ (Fin e)} (hv : IsFrame v)
    (s : Option (Fin m)) (a : Fin m) :
    (nextStateLaw (refMDP v) (refMDP_stochastic hv) s a).toOuterMeasure {s' | s' ≠ none} ≤
      if s = none then 0 else 2⁻¹ := by
  classical
  rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_option]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, ne_eq, not_true_eq_false, ↓reduceIte,
    reduceCtorEq, not_false_eq_true, zero_add]
  simp only [nextStateLaw, PMF.ofFintype_apply]
  rcases s with _ | i
  · simp [refMDP]
  · simp only [reduceCtorEq, ↓reduceIte]
    by_cases hai : a = i
    · simp [refMDP, hai]
    · have hp := edgeProb_mem_Icc hv (Ne.symm hai)
      simp only [refMDP, hai, ↓reduceIte, Option.some.injEq, reduceCtorEq]
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
      simp only [↓reduceIte]
      calc ENNReal.ofReal (edgeProb v i a) ≤ ENNReal.ofReal (1 / 2) := ENNReal.ofReal_le_ofReal hp.2
        _ = 2⁻¹ := by
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]

-- Under the reference process, the state of the step `t` is not terminal with probability at
-- most `2^(-(t mod H))`.
private theorem ref_leak {v : Fin m → EuclideanSpace ℝ (Fin e)} (hv : IsFrame v) {H : ℕ}
    (act : (t : ℕ) → (Fin t → Option (Fin m) × Fin m × ℝ × Option (Fin m)) → Option (Fin m) →
      PMF (Fin m))
    (t : ℕ) :
    (transcriptLaw (refMDP v) (refMDP_stochastic hv) (refReward v H) H (some 0) act
      (t + 1)).toOuterMeasure {x | (x (Fin.last t)).1 ∈ {s' : Option (Fin m) | s' ≠ none}} ≤
      2⁻¹ ^ (t % H) := by
  refine toOuterMeasure_state_mem_le _ _ (fun s hs a => ?_) (fun s hs a => ?_) t
  · have h := refMDP_leak hv s a
    simp only [Set.mem_ofPred_eq, ne_eq, not_not] at hs
    subst hs
    simp only [↓reduceIte] at h
    exact le_antisymm h bot_le
  · have h := refMDP_leak hv s a
    simp only [Set.mem_ofPred_eq] at hs
    simpa only [hs, ↓reduceIte] using h

-- Under the reference process, summed over the special actions `a* ≠ 1`, the probability that
-- the step `t` is bad is at most the probability that its state is not terminal, times `m - 1`
-- at the last stage.
private theorem sum_bad_step_le {v : Fin m → EuclideanSpace ℝ (Fin e)} (hv : IsFrame v) {H : ℕ}
    (act : (t : ℕ) → (Fin t → Option (Fin m) × Fin m × ℝ × Option (Fin m)) → Option (Fin m) →
      PMF (Fin m))
    (t : ℕ) :
    ∑ astar ∈ univ.erase (0 : Fin m),
      (transcriptLaw (refMDP v) (refMDP_stochastic hv) (refReward v H) H (some 0) act
        (t + 1)).toOuterMeasure
          {x | badStep astar H t (x (Fin.last t)).1 (x (Fin.last t)).2.1} ≤
      (if t % H + 1 = H then ((m - 1 : ℕ) : ℝ≥0∞) else 1) *
        (transcriptLaw (refMDP v) (refMDP_stochastic hv) (refReward v H) H (some 0) act
          (t + 1)).toOuterMeasure
            {x | (x (Fin.last t)).1 ∈ {s' : Option (Fin m) | s' ≠ none}} := by
  classical
  set μ := transcriptLaw (refMDP v) (refMDP_stochastic hv) (refReward v H) H (some 0) act (t + 1)
  by_cases hl : t % H + 1 = H
  · have hset : ∀ astar : Fin m,
        {x : Fin (t + 1) → Option (Fin m) × Fin m × ℝ × Option (Fin m) |
          badStep astar H t (x (Fin.last t)).1 (x (Fin.last t)).2.1} =
        {x | (x (Fin.last t)).1 ∈ {s' : Option (Fin m) | s' ≠ none}} := fun astar => by
      ext x
      simp [badStep, hl]
    simp only [hset, sum_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      nsmul_eq_mul, hl, ↓reduceIte]
    exact le_rfl
  · simp only [hl, ↓reduceIte, one_mul]
    simp only [PMF.toOuterMeasure_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    refine tsum_le_tsum fun x => ?_
    by_cases hx : (x (Fin.last t)).1 = none
    · have : ∀ astar : Fin m, x ∉ {x : Fin (t + 1) → Option (Fin m) × Fin m × ℝ × Option (Fin m) |
          badStep astar H t (x (Fin.last t)).1 (x (Fin.last t)).2.1} := fun astar hb => hb.1 hx
      simp [Set.indicator_of_notMem (this _)]
    · have hmem : x ∈ {x : Fin (t + 1) → Option (Fin m) × Fin m × ℝ × Option (Fin m) |
          (x (Fin.last t)).1 ∈ {s' : Option (Fin m) | s' ≠ none}} := hx
      rw [Set.indicator_of_mem hmem]
      calc ∑ astar ∈ univ.erase (0 : Fin m), Set.indicator
            {x : Fin (t + 1) → Option (Fin m) × Fin m × ℝ × Option (Fin m) |
              badStep astar H t (x (Fin.last t)).1 (x (Fin.last t)).2.1} μ x
          ≤ ∑ astar ∈ univ.erase (0 : Fin m),
            if (x (Fin.last t)).2.1 = astar then μ x else 0 := by
            refine sum_le_sum fun astar _ => ?_
            by_cases ha : (x (Fin.last t)).2.1 = astar
            · simp only [ha, ↓reduceIte]
              exact Set.indicator_le_self _ _ _
            · rw [Set.indicator_of_notMem]
              · exact bot_le
              · rintro ⟨-, h | h⟩
                · exact hl h
                · exact ha h
        _ ≤ μ x := by
            rw [sum_ite_eq]
            split_ifs <;> simp

-- A sum over the steps of `n` episodes of a function of the stage is `n` times its sum over the
-- stages.
private theorem sum_range_mul_mod (f : ℕ → ℝ≥0∞) {H : ℕ} (hH : 1 ≤ H) :
    ∀ n : ℕ, ∑ t ∈ range (n * H), f (t % H) = n * ∑ h ∈ range H, f h
  | 0 => by simp
  | n + 1 => by
    rw [add_mul, one_mul, sum_range_add, sum_range_mul_mod f hH n]
    have h : ∀ x ∈ range H, f ((n * H + x) % H) = f x := fun x hx => by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (mem_range.1 hx)]
    rw [sum_congr rfl h]
    push_cast
    ring

-- Under the reference process, summed over the special actions `a* ≠ 1`, the probability that
-- one of the steps of `n` episodes is bad is at most `n (2 + (m - 1) 2^(-(H - 1)))`.
private theorem sum_bad_le {v : Fin m → EuclideanSpace ℝ (Fin e)} (hv : IsFrame v) {H : ℕ}
    (hH : 1 ≤ H)
    (act : (t : ℕ) → (Fin t → Option (Fin m) × Fin m × ℝ × Option (Fin m)) → Option (Fin m) →
      PMF (Fin m))
    (n : ℕ) :
    ∑ astar ∈ univ.erase (0 : Fin m),
      (transcriptLaw (refMDP v) (refMDP_stochastic hv) (refReward v H) H (some 0) act
        (n * H)).toOuterMeasure
          {x | ∃ i : Fin (n * H), badStep astar H i (x i).1 (x i).2.1} ≤
      n * (2 + ((m - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (H - 1)) := by
  set c : ℕ → ℝ≥0∞ := fun h => (if h + 1 = H then ((m - 1 : ℕ) : ℝ≥0∞) else 1) * 2⁻¹ ^ h
    with hc
  calc _ ≤ ∑ astar ∈ univ.erase (0 : Fin m), ∑ t ∈ range (n * H),
        (transcriptLaw (refMDP v) (refMDP_stochastic hv) (refReward v H) H (some 0) act
          (t + 1)).toOuterMeasure
            {x | badStep astar H t (x (Fin.last t)).1 (x (Fin.last t)).2.1} :=
        sum_le_sum fun astar _ => toOuterMeasure_exists_bad_le _ _
    _ = ∑ t ∈ range (n * H), ∑ astar ∈ univ.erase (0 : Fin m),
        (transcriptLaw (refMDP v) (refMDP_stochastic hv) (refReward v H) H (some 0) act
          (t + 1)).toOuterMeasure
            {x | badStep astar H t (x (Fin.last t)).1 (x (Fin.last t)).2.1} := sum_comm
    _ ≤ ∑ t ∈ range (n * H), c (t % H) := by
        refine sum_le_sum fun t _ => (sum_bad_step_le hv act t).trans ?_
        simp only [hc]
        gcongr
        exact ref_leak hv act t
    _ = n * ∑ h ∈ range H, c h := sum_range_mul_mod c hH n
    _ ≤ n * (2 + ((m - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (H - 1)) := by
        gcongr
        obtain ⟨H', rfl⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
        rw [sum_range_succ, Nat.add_sub_cancel]
        have h1 : ∑ h ∈ range H', c h ≤ 2 := by
          calc ∑ h ∈ range H', c h = ∑ h ∈ range H', (2⁻¹ : ℝ≥0∞) ^ h :=
                sum_congr rfl fun h hh => by
                  have : h ≠ H' := by have := mem_range.1 hh; omega
                  simp [hc, this]
            _ ≤ ∑' h : ℕ, (2⁻¹ : ℝ≥0∞) ^ h := sum_le_tsum _
            _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        have h2 : c H' = ((m - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ H' := by simp [hc]
        rw [h2]
        gcongr

-- The good outputs for `a*`: the policies whose value is at least the optimal value minus `1/20`.
private def goodSet (v : Fin m → EuclideanSpace ℝ (Fin e)) (hv : IsFrame v) (astar : Fin m)
    (H : ℕ) : Set (StagePolicy (Option (Fin m)) (Fin m) H) :=
  {π | OnlineEpisodic.optimalValue (mdp v astar) (stageReward v astar H) H 0 (some 0) - 1 / 20 ≤
    OnlineEpisodic.policyValue (mdp v astar) (mdp_stochastic hv astar) (stageReward v astar H) H
      (some 0) π.toPolicy}

-- The good outputs form a measurable set.
private theorem measurableSet_goodSet (v : Fin m → EuclideanSpace ℝ (Fin e)) (hv : IsFrame v)
    (astar : Fin m) (H : ℕ) : MeasurableSet (goodSet v hv astar H) :=
  measurableSet_le measurable_const (measurable_policyValue _ _ _ H _)

-- A good output for `a*` plays `a*` in the state `1` at the first stage with probability more
-- than `1/2`.
private theorem half_lt_of_mem_goodSet {v : Fin m → EuclideanSpace ℝ (Fin e)} (hv : IsFrame v)
    {astar : Fin m} (hastar : astar ≠ 0) {H : ℕ} (hH : 1 ≤ H)
    {π : StagePolicy (Option (Fin m)) (Fin m) H}
    (hπ : π ∈ goodSet v hv astar H) : 1 / 2 < (π.toPolicy.actionLaw 0 (some 0) astar).toReal := by
  have hle := policyValue_le_sum_optimalQ (mdp v astar) (mdp_stochastic hv astar)
    (stageReward v astar H) hH (some 0) π.toPolicy
  have hV : OnlineEpisodic.optimalValue (mdp v astar) (stageReward v astar H) H 0 (some 0) =
      1 / 3 := by
    rw [optimalValue_stage v astar (by omega : 0 < H), optimalValue_initial hv hastar]
  have hQ : ∀ a, OnlineEpisodic.optimalQ (mdp v astar) (stageReward v astar H) H 0 (some 0) a ≤
      1 / 3 - 5 / 24 + 5 / 24 * (if a = astar then 1 else 0) := by
    intro a
    by_cases ha : a = astar
    · subst ha
      have h1 := Finset.le_sup' (OnlineEpisodic.optimalQ (mdp v a) (stageReward v a H) H 0
        (some 0)) (mem_univ a)
      rw [← OnlineEpisodic.optimalValue_eq_sup _ _ (by omega : 0 < H), hV] at h1
      simp only [↓reduceIte]
      linarith
    · have h1 := le_optimalValue_sub_optimalQ_initial hv hastar H 1 ha
      rw [optimalValue_initial hv hastar, ← optimalQ_stage v astar (by omega : 0 < H)] at h1
      simp only [ha, ↓reduceIte]
      linarith
  have hsum := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one
    (π.toPolicy.actionLaw 0 (some 0))
  have hbound : ∑ a, (π.toPolicy.actionLaw 0 (some 0) a).toReal *
      OnlineEpisodic.optimalQ (mdp v astar) (stageReward v astar H) H 0 (some 0) a ≤
      1 / 3 - 5 / 24 + 5 / 24 * (π.toPolicy.actionLaw 0 (some 0) astar).toReal := by
    calc _ ≤ ∑ a, (π.toPolicy.actionLaw 0 (some 0) a).toReal *
          (1 / 3 - 5 / 24 + 5 / 24 * (if a = astar then 1 else 0)) :=
          sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hQ a) ENNReal.toReal_nonneg
      _ = _ := by
          simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, mul_ite, mul_one, mul_zero,
            sum_ite_eq', mem_univ, ↓reduceIte]
          ring
  have hgood : _ ≤ _ := hπ
  rw [hV] at hgood
  linarith

-- At most one special action has a given policy among its good outputs, so the probabilities of
-- the good outputs sum to at most `1`.
private theorem sum_goodSet_le_one {v : Fin m → EuclideanSpace ℝ (Fin e)} (hv : IsFrame v)
    {H : ℕ} (hH : 1 ≤ H) (q : MeasureTheory.Measure (StagePolicy (Option (Fin m)) (Fin m) H))
    [MeasureTheory.IsProbabilityMeasure q] :
    ∑ astar ∈ univ.erase (0 : Fin m), q (goodSet v hv astar H) ≤ 1 := by
  have hdisj : Set.PairwiseDisjoint (↑(univ.erase (0 : Fin m))) (fun a => goodSet v hv a H) := by
    intro a ha b hb hab
    refine Set.disjoint_left.2 fun π hπa hπb => ?_
    have h1 := half_lt_of_mem_goodSet hv (mem_erase.1 ha).1 hH hπa
    have h2 := half_lt_of_mem_goodSet hv (mem_erase.1 hb).1 hH hπb
    have hsum := MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one
      (π.toPolicy.actionLaw 0 (some 0))
    have hpair : (π.toPolicy.actionLaw 0 (some 0) a).toReal +
        (π.toPolicy.actionLaw 0 (some 0) b).toReal ≤
          ∑ c, (π.toPolicy.actionLaw 0 (some 0) c).toReal := by
      rw [← sum_pair (f := fun c => (π.toPolicy.actionLaw 0 (some 0) c).toReal) hab]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ENNReal.toReal_nonneg
    linarith
  rw [← MeasureTheory.measure_biUnion_finset hdisj
    fun a _ => measurableSet_goodSet v hv a H]
  exact MeasureTheory.prob_le_one

-- Summed over the special actions `a* ≠ 1`, before any of them is chosen, the probabilities that
-- an online algorithm of `n` episodes outputs a good policy for `a*` in the process for `a*` are
-- at most `1 + n (2 + (m - 1) 2^(-(H - 1)))`.
private theorem sum_goodSet_prob_le {v : Fin m → EuclideanSpace ℝ (Fin e)} (hv : IsFrame v)
    {H n : ℕ} (hH : 1 ≤ H) (alg : OnlineAlgorithm (Option (Fin m)) (Fin m) n H) :
    ∑ astar ∈ univ.erase (0 : Fin m),
      ∑' x, transcriptLaw (mdp v astar) (mdp_stochastic hv astar) (stageReward v astar H) H
        (some 0) alg.act (n * H) x * alg.out x (goodSet v hv astar H) ≤
      1 + n * (2 + ((m - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (H - 1)) := by
  have hprob := alg.isProbabilityMeasure_out
  set μ₀ := transcriptLaw (refMDP v) (refMDP_stochastic hv) (refReward v H) H (some 0) alg.act
    (n * H)
  set E := univ.erase (0 : Fin m)
  -- each good probability is at most the reference one plus the probability of a bad step
  have hcmp : ∀ astar : Fin m,
      ∑' x, transcriptLaw (mdp v astar) (mdp_stochastic hv astar) (stageReward v astar H) H
        (some 0) alg.act (n * H) x * alg.out x (goodSet v hv astar H) ≤
      ∑' x, μ₀ x * alg.out x (goodSet v hv astar H) +
        μ₀.toOuterMeasure {x | ∃ i : Fin (n * H), badStep astar H i (x i).1 (x i).2.1} :=
    fun astar => tsum_transcriptLaw_mul_le (badStep astar H)
      (fun t s a hb => stageReward_eq_refReward v astar hH t s a hb)
      (fun t s a hb => mdp_prob_eq_refMDP v astar t s a hb) (n * H)
      (fun x => alg.out x (goodSet v hv astar H)) (fun x => MeasureTheory.prob_le_one)
  calc _ ≤ ∑ astar ∈ E, (∑' x, μ₀ x * alg.out x (goodSet v hv astar H) +
        μ₀.toOuterMeasure {x | ∃ i : Fin (n * H), badStep astar H i (x i).1 (x i).2.1}) :=
        sum_le_sum fun astar _ => hcmp astar
    _ = ∑' x, μ₀ x * ∑ astar ∈ E, alg.out x (goodSet v hv astar H) +
        ∑ astar ∈ E, μ₀.toOuterMeasure
          {x | ∃ i : Fin (n * H), badStep astar H i (x i).1 (x i).2.1} := by
        rw [sum_add_distrib, ← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        congr 1
        refine tsum_congr fun x => ?_
        rw [mul_sum]
    _ ≤ 1 + n * (2 + ((m - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (H - 1)) := by
        gcongr
        · calc ∑' x, μ₀ x * ∑ astar ∈ E, alg.out x (goodSet v hv astar H)
              ≤ ∑' x, μ₀ x * 1 := tsum_le_tsum fun x => by
                gcongr
                exact sum_goodSet_le_one hv hH (alg.out x)
            _ = 1 := by simp
        · exact sum_bad_le hv hH alg.act n

-- For every online algorithm of `n` episodes there is a special action `a* ≠ 1` for which the
-- algorithm outputs a good policy with probability at most `1/10`, as soon as
-- `1 + n (2 + (m - 1) 2^(-(H - 1))) ≤ (m - 1) / 10`.
private theorem exists_astar_goodSet_le {v : Fin m → EuclideanSpace ℝ (Fin e)}
    (hv : IsFrame v) (hm : 2 ≤ m) {H n : ℕ} (hH : 1 ≤ H)
    (alg : OnlineAlgorithm (Option (Fin m)) (Fin m) n H)
    (hbound : 1 + n * (2 + ((m - 1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (H - 1)) ≤
      ((m - 1 : ℕ) : ℝ≥0∞) * 10⁻¹) :
    ∃ astar : Fin m, astar ≠ 0 ∧
      ∑' x, transcriptLaw (mdp v astar) (mdp_stochastic hv astar) (stageReward v astar H) H
        (some 0) alg.act (n * H) x * alg.out x (goodSet v hv astar H) ≤ 10⁻¹ := by
  by_contra hcon
  push Not at hcon
  set E := univ.erase (0 : Fin m)
  have hcard : (E.card : ℝ≥0∞) = ((m - 1 : ℕ) : ℝ≥0∞) := by
    simp [E, card_erase_of_mem (mem_univ _)]
  have hne : E.Nonempty := ⟨⟨1, by omega⟩, by simp [E, Fin.ext_iff]⟩
  have hlt : ((m - 1 : ℕ) : ℝ≥0∞) * 10⁻¹ < ∑ astar ∈ E,
      ∑' x, transcriptLaw (mdp v astar) (mdp_stochastic hv astar) (stageReward v astar H) H
        (some 0) alg.act (n * H) x * alg.out x (goodSet v hv astar H) := by
    rw [← hcard, ← nsmul_eq_mul, ← sum_const]
    exact ENNReal.sum_lt_sum_of_nonempty hne fun astar ha => hcon astar (mem_erase.1 ha).1
  exact absurd (hlt.trans_le ((sum_goodSet_prob_le hv hH alg).trans hbound)) (lt_irrefl _)

-- The vector `(c, x)` of `ℝ^(n + 1)`.
private noncomputable def consVec {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons c fun i => x i)

-- The inner product of two vectors `(c, x)` and `(c', x')`.
private theorem inner_consVec {n : ℕ} (c c' : ℝ) (x x' : EuclideanSpace ℝ (Fin n)) :
    ⟪consVec c x, consVec c' x'⟫_ℝ = c * c' + ⟪x, x'⟫_ℝ := by
  simp only [consVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  ring

-- The squared norm of a vector `(c, x)`.
private theorem norm_consVec_sq {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖consVec c x‖ ^ 2 = c ^ 2 + ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_consVec, real_inner_self_eq_norm_sq]
  ring

-- A frame from a packing: the first vector `(1, 0)` and the vectors `(0, w a)`.
private noncomputable def frameOfPacking {n k : ℕ} (w : Fin k → EuclideanSpace ℝ (Fin n)) :
    Fin (k + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Fin.cons (consVec 1 0) fun a => consVec 0 (w a)

-- Unit vectors with pairwise inner products of absolute value less than `1/6` give a frame.
private theorem isFrame_frameOfPacking {n k : ℕ} {w : Fin k → EuclideanSpace ℝ (Fin n)}
    (hw1 : ∀ a, ‖w a‖ = 1) (hw2 : ∀ a b, a ≠ b → |⟪w a, w b⟫_ℝ| < 1 / 6) :
    IsFrame (frameOfPacking w) := by
  have hnorm : ∀ i, ‖frameOfPacking w i‖ = 1 := by
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · have h := norm_consVec_sq (1 : ℝ) (0 : EuclideanSpace ℝ (Fin n))
      simp only [frameOfPacking, Fin.cons_zero]
      rw [norm_zero] at h
      nlinarith [norm_nonneg (consVec (1 : ℝ) (0 : EuclideanSpace ℝ (Fin n)))]
    · have h := norm_consVec_sq (0 : ℝ) (w a)
      simp only [frameOfPacking, Fin.cons_succ]
      rw [hw1 a] at h
      nlinarith [norm_nonneg (consVec (0 : ℝ) (w a))]
  have h0 : ∀ b : Fin k, ⟪frameOfPacking w 0, frameOfPacking w b.succ⟫_ℝ = 0 := fun b => by
    simp [frameOfPacking, inner_consVec]
  refine ⟨hnorm, fun i j hij => ?_, fun j hj => ?_⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ b => rw [h0 b]; norm_num
    | succ a =>
      induction j using Fin.cases with
      | zero => rw [real_inner_comm, h0 a]; norm_num
      | succ b =>
        simp only [frameOfPacking, Fin.cons_succ, inner_consVec, zero_mul, zero_add]
        exact (hw2 a b fun h => hij (by rw [h])).le
  · obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 hj
    exact h0 b

-- The rewards of the stages lie in `[-1, 1]`.
private theorem stageReward_mem_Icc {v : Fin m → EuclideanSpace ℝ (Fin e)} (hv : IsFrame v)
    (astar : Fin m) (H h : ℕ) (s : Option (Fin m)) (a : Fin m) :
    stageReward v astar H h s a ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [stageReward]
  split_ifs
  · rcases s with _ | i
    · simp only [mdp]
      split_ifs <;> norm_num
    · simp only [mdp]
      split_ifs with h1 h2
      · norm_num
      · have hp := edgeProb_mem_Icc hv (Ne.symm h1)
        subst h2
        constructor <;> linarith [hp.1, hp.2]
      · have hp := edgeProb_mem_Icc hv (Ne.symm h1)
        constructor <;> linarith [hp.1, hp.2]
  · rcases s with _ | i
    · simp only [lastReward]
      split_ifs <;> norm_num
    · simp only [lastReward]
      split_ifs with h1
      · norm_num
      · have hp := edgeProb_mem_Icc hv (Ne.symm h1)
        have hc : |⟪v a, v astar⟫_ℝ| ≤ 1 := by
          have := abs_real_inner_le_norm (v a) (v astar)
          rwa [hv.1 a, hv.1 astar, one_mul] at this
        have hpos : 0 ≤ edgeProb v i a := by linarith [hp.1]
        have := abs_le.1 hc
        constructor <;> nlinarith [hp.2]

-- The numbers of the bound: for `d, H ≥ 1200`, `n ≤ 2^(min d H / 288)` and
-- `k ≥ exp((d - 2) / 144) - 1`, `1 + n (2 + k 2^(-(H - 1))) ≤ k / 10`.
private theorem bound_numbers {d H n k : ℕ} (hd : 1200 ≤ d) (hH : 1200 ≤ H)
    (hn : (n : ℝ) ≤ 2 ^ ((1 / 288 : ℝ) * min d H))
    (hk : Real.exp (((d : ℝ) - 2) / 144) - 1 ≤ k) :
    (1 : ℝ) + n * (2 + k * (1 / 2) ^ (H - 1)) ≤ k * (1 / 10) := by
  have hd' : (1200 : ℝ) ≤ d := by exact_mod_cast hd
  have hH' : (1200 : ℝ) ≤ H := by exact_mod_cast hH
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [Nat.cast_min] at hn
  -- `n ≤ exp(d / 288)`
  have hnd : (n : ℝ) ≤ Real.exp (d / 288) := by
    refine hn.trans ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.2 ?_
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hmin : ((1 / 288 : ℝ) * min (d : ℝ) H) ≤ d / 288 := by
      have := min_le_left (d : ℝ) H
      linarith
    have hpos : 0 ≤ (1 / 288 : ℝ) * min (d : ℝ) H := by positivity
    calc Real.log 2 * ((1 / 288 : ℝ) * min (d : ℝ) H) ≤ 1 * ((1 / 288 : ℝ) * min (d : ℝ) H) :=
          mul_le_mul_of_nonneg_right hl hpos
      _ ≤ d / 288 := by linarith
  -- `n 2^(-(H - 1)) ≤ 1 / 20`
  have hnH : (n : ℝ) * (1 / 2) ^ (H - 1) ≤ 1 / 20 := by
    have h1 : (n : ℝ) ≤ 2 ^ ((H : ℝ) / 288) := by
      refine hn.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
      have := min_le_right (d : ℝ) H
      linarith
    have h2 : ((1 / 2 : ℝ)) ^ (H - 1) = 2 ^ (-((H : ℝ) - 1)) := by
      rw [Real.rpow_neg (by norm_num), ← Real.rpow_natCast, Nat.cast_sub (by omega),
        Nat.cast_one, one_div, Real.inv_rpow (by norm_num)]
    rw [h2]
    calc (n : ℝ) * 2 ^ (-((H : ℝ) - 1)) ≤ 2 ^ ((H : ℝ) / 288) * 2 ^ (-((H : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 ^ ((H : ℝ) / 288 - ((H : ℝ) - 1)) := by
          rw [← Real.rpow_add (by norm_num)]
          ring_nf
      _ ≤ 2 ^ (-5 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ ≤ 1 / 20 := by
          rw [Real.rpow_neg (by norm_num)]
          norm_num
  -- `20 (1 + 2 n) ≤ k`
  have hy : Real.exp 4 ≤ Real.exp (d / 288) := Real.exp_le_exp.2 (by linarith)
  have he4 : (54 : ℝ) ≤ Real.exp 4 := by
    have h := Real.exp_one_gt_d9
    have : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [this]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) h.le 4]
  set y := Real.exp (d / 288) with hydef
  have hsq : Real.exp (((d : ℝ) - 2) / 144) = y ^ 2 * Real.exp (-(1 / 72)) := by
    rw [hydef, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  have he72 : 1 - 1 / 72 ≤ Real.exp (-(1 / 72)) := by
    have := Real.add_one_le_exp (-(1 / 72) : ℝ)
    linarith
  have hk' : 20 * (1 + 2 * (n : ℝ)) ≤ k := by
    have hy54 : 54 ≤ y := le_trans he4 hy
    have : y ^ 2 * (1 - 1 / 72) - 1 ≤ k := by
      refine le_trans ?_ hk
      rw [hsq]
      have : 0 ≤ y ^ 2 := sq_nonneg y
      nlinarith
    nlinarith
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  nlinarith

-- The real bound in extended nonnegative numbers.
private theorem bound_numbers_ennreal {n k H : ℕ}
    (h : (1 : ℝ) + n * (2 + k * (1 / 2) ^ (H - 1)) ≤ k * (1 / 10)) :
    (1 : ℝ≥0∞) + n * (2 + (k : ℝ≥0∞) * 2⁻¹ ^ (H - 1)) ≤ (k : ℝ≥0∞) * 10⁻¹ := by
  have h1 : (1 : ℝ≥0∞) + n * (2 + (k : ℝ≥0∞) * 2⁻¹ ^ (H - 1)) =
      ENNReal.ofReal ((1 : ℝ) + n * (2 + k * (1 / 2) ^ (H - 1))) := by
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (k : ℝ≥0∞) * 10⁻¹ = ENNReal.ofReal (k * (1 / 10)) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, one_div,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal h

/-- **Exponential online lower bound under linear realizability and a constant gap: for all
integers $d, H \ge 1200$, with $m = \lfloor e^{(d - 2) / 144} \rfloor + 1$, the states
$1, \dots, m$ and a terminal state, the actions $1, \dots, m$ and the initial state $1$, there is a
feature map $\phi$ to $\mathbb{R}^d$ with the following property. For every $n \in \mathbb{N}$
with $n \le 2^{\min(d, H) / 288}$ and every online algorithm that plays $n$ episodes of horizon $H$,
with action laws given its earlier observations and the current state and, as the law of its output
policy given all its observations, any probability measure for the $\sigma$-algebra generated by
the probabilities of the actions at the stages $t < H$, there are stochastic transition
probabilities
$P$, the same at all stages, and rewards $r_h(s, a) \in [-1, 1]$ at the stages $h < H$, such that
$\lVert \phi(s, a) \rVert \le 1$ for all $(s, a)$; for every stage $h < H$ there is
$\theta_h \in \mathbb{R}^d$ with $\lVert \theta_h \rVert \le 2$ and
$Q^\ast_h(s, a) = \langle \phi(s, a), \theta_h \rangle$ for all $(s, a)$; every positive
$\Delta_h(s, a) = V^\ast_h(s) - Q^\ast_h(s, a)$, $h < H$, is at least $\frac1{24}$; and the
probability that the algorithm outputs a policy $\pi$ with
$V^\pi(1) \ge V^\ast_0(1) - \frac1{20}$, the mean over its observations of the probability of
these policies under its output law, is at most $\frac1{10}$.**

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance; the constants and the proof are
derived here. -/
theorem exists_online_lower_bound (d H : ℕ) (hd : 1200 ≤ d) (hH : 1200 ≤ H) :
    ∃ φ : Option (Fin (⌊Real.exp (((d : ℝ) - 2) / 144)⌋₊ + 1)) →
        Fin (⌊Real.exp (((d : ℝ) - 2) / 144)⌋₊ + 1) → EuclideanSpace ℝ (Fin d),
      ∀ n : ℕ, (n : ℝ) ≤ 2 ^ ((1 / 288 : ℝ) * min d H) →
      ∀ alg : OnlineAlgorithm (Option (Fin (⌊Real.exp (((d : ℝ) - 2) / 144)⌋₊ + 1)))
          (Fin (⌊Real.exp (((d : ℝ) - 2) / 144)⌋₊ + 1)) n H,
        ∃ (P : MDP (Option (Fin (⌊Real.exp (((d : ℝ) - 2) / 144)⌋₊ + 1)))
            (Fin (⌊Real.exp (((d : ℝ) - 2) / 144)⌋₊ + 1)) ℝ) (hP : P.Stochastic)
          (r : ℕ → Option (Fin (⌊Real.exp (((d : ℝ) - 2) / 144)⌋₊ + 1)) →
            Fin (⌊Real.exp (((d : ℝ) - 2) / 144)⌋₊ + 1) → ℝ),
          (∀ h s a, r h s a ∈ Set.Icc (-1 : ℝ) 1) ∧ (∀ s a, ‖φ s a‖ ≤ 1) ∧
          (∀ h < H, ∃ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ 2 ∧
            ∀ s a, OnlineEpisodic.optimalQ P r H h s a = ⟪φ s a, θ⟫_ℝ) ∧
          (∀ h < H, ∀ s a, 0 < OnlineEpisodic.optimalValue P r H h s -
              OnlineEpisodic.optimalQ P r H h s a →
            1 / 24 ≤ OnlineEpisodic.optimalValue P r H h s -
              OnlineEpisodic.optimalQ P r H h s a) ∧
          ∑' x, transcriptLaw P hP r H (some 0) alg.act (n * H) x *
            alg.out x {π | OnlineEpisodic.optimalValue P r H 0 (some 0) - 1 / 20 ≤
              OnlineEpisodic.policyValue P hP r H (some 0) π.toPolicy} ≤ 10⁻¹ := by
  obtain ⟨n₀, rfl⟩ : ∃ n₀, d = n₀ + 2 := ⟨d - 2, by omega⟩
  set k := ⌊Real.exp ((((n₀ + 2 : ℕ) : ℝ) - 2) / 144)⌋₊ with hkdef
  -- a packing of `k` unit vectors of `ℝ^n₀` with pairwise absolute inner products less than `1/6`
  have hkeq : ⌊Real.exp (((n₀ : ℝ)) * (1 / 6) ^ 2 / 4)⌋₊ = k := by
    rw [hkdef]
    congr 2
    push_cast
    ring
  have hpack := Cslib.MachineLearning.Rademacher.exists_normalized_sign_vectors_abs_inner_lt_floor
    (n := n₀) (by omega) (by norm_num : (0 : ℝ) < 1 / 6)
  rw [hkeq] at hpack
  obtain ⟨w₀, hw1, hw2, -, -⟩ := hpack
  set v := frameOfPacking w₀ with hvdef
  have hv : IsFrame v := isFrame_frameOfPacking hw1 hw2
  -- the features in `ℝ^(n₀ + 2)`
  refine ⟨fun s a => consVec (feature v s a).fst (feature v s a).snd, fun n hn alg => ?_⟩
  have hk : Real.exp ((((n₀ + 2 : ℕ) : ℝ) - 2) / 144) - 1 ≤ k := by
    have := Nat.lt_floor_add_one (Real.exp ((((n₀ + 2 : ℕ) : ℝ) - 2) / 144))
    rw [← hkdef] at this
    linarith
  have hnum := bound_numbers hd hH hn hk
  have hk1 : 1 ≤ k := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) * (2 + k * (1 / 2) ^ (H - 1)) := by positivity
    have h1 : (1 : ℝ) ≤ k := by linarith
    exact Nat.one_le_cast.1 h1
  have hbound := bound_numbers_ennreal hnum
  have hsub : (k + 1 - 1 : ℕ) = k := Nat.add_sub_cancel k 1
  obtain ⟨astar, hastar, hgood⟩ := exists_astar_goodSet_le hv (by omega)
    (by omega : 1 ≤ H) alg (by simpa only [hsub] using hbound)
  refine ⟨mdp v astar, mdp_stochastic hv astar, stageReward v astar H,
    stageReward_mem_Icc hv astar H, fun s a => ?_, fun h hh => ?_, fun h hh s a hpos => ?_, hgood⟩
  · have h1 := norm_consVec_sq (feature v s a).fst (feature v s a).snd
    have h2 := WithLp.prod_norm_sq_eq_of_L2 (feature v s a)
    have h3 := norm_feature_le_one hv s a
    have h5 : ‖consVec (feature v s a).fst (feature v s a).snd‖ ^ 2 = ‖feature v s a‖ ^ 2 := by
      rw [h1, h2, Real.norm_eq_abs, sq_abs]
    have h4 : ‖feature v s a‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h3
    rw [← h5] at h4
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h4
  · refine ⟨consVec 1 (v astar), ?_, fun s a => ?_⟩
    · have h1 := norm_consVec_sq (1 : ℝ) (v astar)
      rw [hv.1 astar] at h1
      have h2 : ‖consVec (1 : ℝ) (v astar)‖ ^ 2 ≤ 2 ^ 2 := by
        rw [h1]
        norm_num
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).1 h2
    · rw [optimalQ_stage v astar hh, optimalQ_eq_inner hv, inner_consVec,
        WithLp.prod_inner_apply]
      simp [mul_comm]
  · rw [optimalValue_stage v astar hh, optimalQ_stage v astar hh] at hpos ⊢
    exact le_optimalValue_sub_optimalQ hv H (h + 1) s a hpos

end Cslib.Algorithms.Lean.MarkovDecision.LeakingCompleteGraph

namespace Cslib.Algorithms.Lean.MarkovDecision.OnlineEpisodic

universe u

variable {S A : Type u} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]

open Cslib.MachineLearning.LSVIUCB renaming greedy → argmaxAction, le_greedy → le_argmaxAction

-- The deterministic policy that plays the greedy action of `g s` in every history ending at `s`.
private noncomputable def argmaxPolicy (g : S → A → ℝ) :
    HistoryPolicy (fun _ : S => (Set.univ : Set A)) where
  actionLaw t h := PMF.pure (argmaxAction (g (History.last t h)))
  available_mass _ _ _ ha := absurd (Set.mem_univ _) ha

-- With horizon `1`, the value of `argmaxPolicy g` is the reward of its action at `s₁`.
private theorem policyValue_argmaxPolicy (P : MDP S A ℝ) (hP : P.Stochastic)
    (r : ℕ → S → A → ℝ) (s₁ : S) (g : S → A → ℝ) :
    policyValue P hP r 1 s₁ (argmaxPolicy g) = r 0 s₁ (argmaxAction (g s₁)) := by
  classical
  rw [policyValue, sum_range_one]
  change ∑ p : S × (A × S), _ = _
  rw [Fintype.sum_prod_type]
  have hlaw : ∀ (s : S) (a : A) (s' : S),
      (HistoryPolicy.law P hP (argmaxPolicy g) s₁ 1 (s, a, s')).toReal =
        (if s = s₁ then 1 else 0) * (if a = argmaxAction (g s) then 1 else 0) * P.prob s a s' := by
    intro s a s'
    rw [HistoryPolicy.law_toReal_apply_succ, HistoryPolicy.law_toReal_apply]
    by_cases hs : s = s₁
    · subst hs
      by_cases ha : a = argmaxAction (g s) <;>
        simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, argmaxPolicy,
          History.last, ha, PMF.pure_apply]
    · simp [HistoryPolicy.weight, HistoryPolicy.factors, History.origin, hs]
  simp only [hlaw]
  rw [sum_eq_single s₁ (fun s _ hs => by simp [hs]) (by simp)]
  rw [Fintype.sum_prod_type, sum_eq_single (argmaxAction (g s₁)) (fun a _ ha => by simp [ha])
    (by simp)]
  simp only [↓reduceIte, one_mul, History.last]
  rw [← sum_mul, hP.2, one_mul]

/-- **The thresholds on $d$ and $H$ are needed: for finitely many states (decidable equality) and
actions (nonempty), an initial state $s_1$ and a feature map $\phi$ to $\mathbb{R}^1$, there is an
online algorithm that plays no episode and has the horizon $1$ such that, for every stochastic
transition probabilities $P$ and rewards $r$ with
$Q^\ast_0(s, a) = \langle \phi(s, a), \theta \rangle$ for some $\theta \in \mathbb{R}^1$ and
all $(s, a)$, the algorithm outputs with
probability at least $\frac12$ a policy $\pi$ with $V^\pi(s_1) \ge V^\ast_0(s_1)$.** It uses a fair
coin to choose between the greedy policies for $\phi$ and for $-\phi$, which may coincide.

Source: derived here. -/
theorem exists_algorithm_optimal_half (s₁ : S) (φ : S → A → EuclideanSpace ℝ (Fin 1)) :
    ∃ alg : OnlineAlgorithm S A 0 1, ∀ (P : MDP S A ℝ) (hP : P.Stochastic) (r : ℕ → S → A → ℝ),
      (∃ θ : EuclideanSpace ℝ (Fin 1), ∀ s a, optimalQ P r 1 0 s a = ⟪φ s a, θ⟫_ℝ) →
      2⁻¹ ≤ ∑' x, transcriptLaw P hP r 1 s₁ alg.act (0 * 1) x *
        alg.out x {π | optimalValue P r 1 0 s₁ ≤ policyValue P hP r 1 s₁ π.toPolicy} := by
  classical
  set πp := argmaxPolicy (fun s a => φ s a 0)
  set πm := argmaxPolicy (fun s a => -φ s a 0)
  set ν : MeasureTheory.Measure (StagePolicy S A 1) :=
    (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac ⟨πp⟩ +
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac ⟨πm⟩ with hν
  have hνprob : MeasureTheory.IsProbabilityMeasure ν := ⟨by
    simp only [hν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      MeasureTheory.measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  refine ⟨⟨fun _ _ _ => PMF.pure (Classical.arbitrary A), fun _ => ν, fun _ => hνprob⟩,
    fun P hP r ⟨θ, hθ⟩ => ?_⟩
  -- the optimal value at `s₁` is the maximum of the rewards, and the rewards are `θ φ`
  have hQ : ∀ a, optimalQ P r 1 0 s₁ a = r 0 s₁ a := fun a => by
    simp [optimalQ, optimalValue, optimalValueToGo, qValue, OptimalPolicySets.withReward]
  have hV : optimalValue P r 1 0 s₁ = univ.sup' univ_nonempty (fun a => r 0 s₁ a) := by
    rw [optimalValue_eq_sup P r (by norm_num : 0 < 1)]
    simp only [hQ]
  have hr : ∀ a, r 0 s₁ a = φ s₁ a 0 * θ 0 := fun a => by
    rw [← hQ, hθ]
    simp [PiLp.inner_apply, mul_comm]
  -- the policy for the sign of `θ` is optimal
  obtain ⟨b, hb⟩ : ∃ b : Bool, optimalValue P r 1 0 s₁ ≤
      policyValue P hP r 1 s₁ (if b then πp else πm) := by
    rcases le_or_gt 0 (θ 0) with h0 | h0
    · refine ⟨true, ?_⟩
      simp only [↓reduceIte, πp, policyValue_argmaxPolicy, hV]
      refine Finset.sup'_le _ _ fun a _ => ?_
      rw [hr, hr]
      exact mul_le_mul_of_nonneg_right (le_argmaxAction (fun a => φ s₁ a 0) a) h0
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, πm, policyValue_argmaxPolicy, hV]
      refine Finset.sup'_le _ _ fun a _ => ?_
      rw [hr, hr]
      have := le_argmaxAction (fun a => -φ s₁ a 0) a
      simp only at this
      nlinarith
  change 2⁻¹ ≤ ∑' x, transcriptLaw P hP r 1 s₁ (fun _ _ _ => PMF.pure (Classical.arbitrary A)) 0 x *
    ν {π | optimalValue P r 1 0 s₁ ≤ policyValue P hP r 1 s₁ π.toPolicy}
  rw [transcriptLaw, tsum_eq_single Fin.elim0 fun x hx => by
    rw [PMF.pure_apply, ite_eq_right_of_eq_false _ _ (eq_false hx), zero_mul], PMF.pure_apply,
    ite_eq_left_of_eq_true _ _ (eq_true rfl), one_mul]
  have hmem : (⟨if b then πp else πm⟩ : StagePolicy S A 1) ∈
      {π : StagePolicy S A 1 | optimalValue P r 1 0 s₁ ≤ policyValue P hP r 1 s₁ π.toPolicy} := hb
  simp only [hν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  cases b
  · calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := by
          rw [← MeasureTheory.Measure.dirac_apply_of_mem hmem]
          exact le_add_self
  · calc (2⁻¹ : ℝ≥0∞) = 2⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := by
          rw [← MeasureTheory.Measure.dirac_apply_of_mem hmem]
          exact le_self_add

end Cslib.Algorithms.Lean.MarkovDecision.OnlineEpisodic
