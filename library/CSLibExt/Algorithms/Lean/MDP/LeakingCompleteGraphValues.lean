/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LeakingCompleteGraph
public import CSLibExt.Algorithms.Lean.MDP.OptimalPolicySets
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicy
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import MathlibExt.Probability.FiniteProbability
import Mathlib.Tactic

/-!
# Realizability, gap and leakage of leaking complete graph processes

In a leaking complete graph process $M_{a^\ast}$ with horizon $H$, the optimal action values are
linear in the features with one parameter $\theta^\ast = (1, v(a^\ast))$ at every stage, every
positive suboptimality gap is at least $\frac1{24}$, the special action is the only good one in the
initial state, and every policy leaves the terminal state with probability at most $2^{-(h-1)}$ at
the stage $h$.

* `optimalValue`, `optimalQ`: the optimal values $V^\ast_h$ and $Q^\ast_h$ of the stages
  $h = 1, \dots, H$, by the Bellman optimality recursion from $V^\ast_{H+1} = 0$.
* `optimalQ_eq_inner`, `norm_theta`, `norm_feature_le_one`: for a frame,
  $Q^\ast_h(s, a) = \langle \phi(s, a), \theta^\ast \rangle$ for all $h$, $s$ and $a$,
  $\lVert \theta^\ast \rVert = \sqrt 2$ and $\lVert \phi(s, a) \rVert \le 1$.
* `le_optimalValue_sub_optimalQ`: for a frame, every positive gap
  $\Delta_h(s, a) = V^\ast_h(s) - Q^\ast_h(s, a)$ is at least $\frac1{24}$.
* `optimalValue_initial`, `le_optimalValue_sub_optimalQ_initial`: for a frame and $a^\ast \ne 1$,
  $V^\ast_h(1) = \frac13$, and $\Delta_h(1, a) \ge \frac5{24}$ for $a \ne a^\ast$.
* `sum_law_ne_terminal_le`: for a frame, under every history-dependent randomized policy from the
  state $1$, the probability that the state after $t$ transitions is not $f$ is at most $2^{-t}$.

**Reading.** At every stage, $V^\ast_h(i) = p(i, a^\ast)$ for $i \ne a^\ast$,
$V^\ast_h(a^\ast) = \frac18$ and $V^\ast_h(f) = 0$, which makes the action values of all stages
equal to the rewards of the last one. The gap comes from $p(i, j) \le \frac12$,
$|\langle v(j), v(a^\ast) \rangle| \le \frac16$ and $p(i, a^\ast) \ge \frac16 > \frac18$; the
leakage from $p(i, j) \le \frac12$.

The stages are indexed by natural numbers; for $h \ge H$ the definitions give the values of the
last stage. The values are optimal because the iterate $T^N V$ of the Bellman operator is the
greatest $N$-stage value of a Markov policy with terminal value $V$ (`isGreatest_nStageValue`).

## References

* Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable MDP with
  Constant Suboptimality Gap*, NeurIPS 2021.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision.LeakingCompleteGraph

variable {m e : ℕ} [NeZero m]

/-- **The optimal values of a leaking complete graph process: for $m \ge 1$, vectors
$v(1), \dots, v(m) \in \mathbb{R}^e$, an action $a^\ast$, a horizon $H$ and a stage $h \le H$, the
function $V^\ast_h$ on the states given by the Bellman optimality recursion: $V^\ast_H(s)$ is the
maximum over the actions of the rewards of the last stage at $s$, and for $h < H$,
$V^\ast_h(s) = \max_a (r(s, a) + \sum_{s'} P(s' \mid s, a) V^\ast_{h+1}(s'))$, with the rewards
and transitions of the stages before the last one.** For $h > H$ it is $V^\ast_H$. For a
stochastic process and a discount $\gamma \ge 0$, the $N$-th iterate of the Bellman operator on a
terminal value $V$ is the greatest $N$-stage value with terminal value $V$ of a Markov policy, which
is why these values are called optimal.

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance; written here with the Bellman
operator. -/
noncomputable def optimalValue (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m)
    (H h : ℕ) : Option (Fin m) → ℝ :=
  valueIteration (mdp v astar) 1 (H - h)
    (bellman (OptimalPolicySets.withReward (mdp v astar) (lastReward v astar)) 1 fun _ => 0)

/-- **The optimal action values of a leaking complete graph process: for $m \ge 1$, vectors
$v(1), \dots, v(m) \in \mathbb{R}^e$, an action $a^\ast$, a horizon $H$, a stage $h$, a state $s$
and an action $a$: for $h < H$, the number
$Q^\ast_h(s, a) = r(s, a) + \sum_{s'} P(s' \mid s, a) V^\ast_{h+1}(s')$, with the rewards and
transitions of the stages before the last one and the optimal values $V^\ast_{h+1}$; for
$h \ge H$, the reward of the last stage at $(s, a)$.**

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance; written here with the Bellman
operator. -/
noncomputable def optimalQ (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m) (H h : ℕ)
    (s : Option (Fin m)) (a : Fin m) : ℝ :=
  if h < H then qValue (mdp v astar) 1 (optimalValue v astar H (h + 1)) s a
  else qValue (OptimalPolicySets.withReward (mdp v astar) (lastReward v astar)) 1 (fun _ => 0) s a

variable {v : Fin m → EuclideanSpace ℝ (Fin e)} {astar : Fin m}

-- The optimal values of every stage: `p(i, a*)` at `i ≠ a*`, `1/8` at `a*` and `0` at `f`.
private noncomputable def vstar (v : Fin m → EuclideanSpace ℝ (Fin e)) (astar : Fin m) :
    Option (Fin m) → ℝ
  | none => 0
  | some i => if i = astar then 1 / 8 else edgeProb v i astar

-- The inner product of two pairs.
private theorem inner_toLp_pair (a b : ℝ) (x y : EuclideanSpace ℝ (Fin e)) :
    ⟪(WithLp.toLp 2 (a, x) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin e))), WithLp.toLp 2 (b, y)⟫_ℝ =
      a * b + ⟪x, y⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  simp [mul_comm]

-- The rewards of the last stage are linear in the features with the parameter `(1, v a*)`.
private theorem lastReward_eq_inner (s : Option (Fin m)) (a : Fin m) :
    lastReward v astar s a = ⟪feature v s a, WithLp.toLp 2 (1, v astar)⟫_ℝ := by
  rcases s with _ | i
  · simp only [lastReward, feature]
    split_ifs
    · simp
    · rw [inner_toLp_pair]
      simp
  · simp only [lastReward, feature]
    split_ifs
    · rw [inner_toLp_pair]
      simp
    · rw [inner_toLp_pair, inner_smul_left]
      simp

-- For `i ≠ j` and `j ≠ k`, `|p(i, j) ⟨v j, v k⟩| ≤ 1/12`.
private theorem abs_edgeProb_mul_inner_le (hv : IsFrame v) {i j k : Fin m} (hij : i ≠ j)
    (hjk : j ≠ k) : |edgeProb v i j * ⟪v j, v k⟫_ℝ| ≤ 1 / 12 := by
  have hp := edgeProb_mem_Icc hv hij
  have hq := hv.2.1 j k hjk
  rw [abs_mul, abs_of_pos (by linarith [hp.1])]
  nlinarith [hp.1, hp.2, abs_nonneg ⟪v j, v k⟫_ℝ]

-- The inner product of a unit vector with itself is `1`.
private theorem inner_self_v (hv : IsFrame v) (i : Fin m) : ⟪v i, v i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hv.1 i, one_pow]

-- The action values of the last stage are its rewards.
private theorem qValue_last (s : Option (Fin m)) (a : Fin m) :
    qValue (OptimalPolicySets.withReward (mdp v astar) (lastReward v astar)) 1 (fun _ => 0) s a =
      lastReward v astar s a := by
  simp [qValue, OptimalPolicySets.withReward]

-- Against `vstar`, the action values of the stages before the last one are the rewards of the
-- last stage.
private theorem qValue_vstar (hv : IsFrame v) (s : Option (Fin m)) (a : Fin m) :
    qValue (mdp v astar) 1 (vstar v astar) s a = lastReward v astar s a := by
  rcases s with _ | i
  · simp [qValue, mdp, lastReward, vstar]
  · rw [qValue, Fintype.sum_option, one_mul]
    by_cases hai : a = i
    · subst hai
      simp [mdp, lastReward, vstar]
    · by_cases haa : a = astar
      · subst haa
        simp [mdp, lastReward, vstar, hai, hv.1 a]
      · have hsum : ∑ b : Fin m, (mdp v astar).prob (some i) a (some b) *
            vstar v astar (some b) = edgeProb v i a * edgeProb v a astar := by
          rw [Finset.sum_eq_single a]
          · simp [mdp, hai, haa, vstar]
          · intro b _ hb
            simp [mdp, hai, haa, hb]
          · simp
        rw [hsum]
        have hr : (mdp v astar).reward (some i) a = -(edgeProb v i a / 3) := by
          simp [mdp, hai, haa]
        have hl : lastReward v astar (some i) a = edgeProb v i a * ⟪v a, v astar⟫_ℝ := by
          simp [lastReward, hai]
        have hz : vstar v astar none = 0 := rfl
        rw [hr, hl, hz, mul_zero, zero_add]
        simp only [edgeProb]
        ring

-- The maximum of the rewards of the last stage at a state is `vstar`.
private theorem sup_lastReward (hv : IsFrame v) (s : Option (Fin m)) :
    univ.sup' univ_nonempty (lastReward v astar s) = vstar v astar s := by
  refine le_antisymm (Finset.sup'_le _ _ fun a _ => ?_) ?_
  · rcases s with _ | i
    · simp only [lastReward, vstar]
      split_ifs <;> norm_num
    · simp only [lastReward, vstar]
      by_cases hia : i = astar
      · subst hia
        simp only [ite_true]
        split_ifs with hai
        · exact le_rfl
        · have := abs_le.1 (abs_edgeProb_mul_inner_le hv (Ne.symm hai) hai)
          linarith [this.2]
      · simp only [hia, ite_false]
        have hp := edgeProb_mem_Icc hv hia
        split_ifs with hai
        · linarith [hp.1]
        · by_cases haa : a = astar
          · subst haa
            rw [inner_self_v hv, mul_one]
          · have := abs_le.1 (abs_edgeProb_mul_inner_le hv (Ne.symm hai) haa)
            linarith [this.2, hp.1]
  · refine le_trans ?_ (Finset.le_sup' _ (mem_univ (match s with | none => 0 | some _ => astar)))
    rcases s with _ | i
    · simp [lastReward, vstar]
    · simp only [lastReward, vstar]
      by_cases hia : i = astar
      · subst hia
        simp
      · simp [hia, Ne.symm hia, hv.1 astar]

-- Every stage has the optimal values `vstar`.
private theorem valueIteration_eq_vstar (hv : IsFrame v) (k : ℕ) :
    valueIteration (mdp v astar) 1 k
      (bellman (OptimalPolicySets.withReward (mdp v astar) (lastReward v astar)) 1 fun _ => 0) =
      vstar v astar := by
  induction k with
  | zero =>
    funext s
    simp only [valueIteration, Function.iterate_zero, id, bellman, qValue_last]
    exact sup_lastReward hv s
  | succ k ih =>
    funext s
    rw [valueIteration, Function.iterate_succ_apply', ← valueIteration, ih]
    simp only [bellman, qValue_vstar hv]
    exact sup_lastReward hv s

-- The optimal values and action values of every stage.
private theorem optimalValue_eq (hv : IsFrame v) (H h : ℕ) :
    optimalValue v astar H h = vstar v astar :=
  valueIteration_eq_vstar hv _

-- The optimal action values of every stage are the rewards of the last stage.
private theorem optimalQ_eq (hv : IsFrame v) (H h : ℕ) (s : Option (Fin m)) (a : Fin m) :
    optimalQ v astar H h s a = lastReward v astar s a := by
  unfold optimalQ
  split_ifs
  · rw [optimalValue_eq hv, qValue_vstar hv]
  · exact qValue_last s a

/-- **Realizability of leaking complete graph processes: for $m \ge 1$, a frame
$v(1), \dots, v(m) \in \mathbb{R}^e$ (unit vectors, $|\langle v(i), v(j) \rangle| \le \frac16$ for
$i \ne j$, $v(1)$ orthogonal to the others), an action $a^\ast$, a horizon $H$, every stage $h$,
state $s$ and action $a$: $Q^\ast_h(s, a) = \langle \phi(s, a), \theta^\ast \rangle$ with
$\theta^\ast = (1, v(a^\ast))$ and the feature map $\phi$.**

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance; the proof is derived here. -/
theorem optimalQ_eq_inner (hv : IsFrame v) (H h : ℕ) (s : Option (Fin m)) (a : Fin m) :
    optimalQ v astar H h s a = ⟪feature v s a, WithLp.toLp 2 (1, v astar)⟫_ℝ := by
  rw [optimalQ_eq hv, lastReward_eq_inner]

/-- **For $m \ge 1$, a frame $v(1), \dots, v(m) \in \mathbb{R}^e$ (unit vectors,
$|\langle v(i), v(j) \rangle| \le \frac16$ for $i \ne j$, $v(1)$ orthogonal to the others) and an
action $a^\ast$, the parameter $\theta^\ast = (1, v(a^\ast)) \in \mathbb{R} \times \mathbb{R}^e$ has
norm $\sqrt 2$.**

Source: derived here. -/
theorem norm_theta (hv : IsFrame v) (astar : Fin m) :
    ‖(WithLp.toLp 2 (1, v astar) : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin e)))‖ = √2 := by
  rw [WithLp.prod_norm_eq_of_L2]
  simp [hv.1 astar]
  norm_num

/-- **For $m \ge 1$, a frame $v(1), \dots, v(m) \in \mathbb{R}^e$ (unit vectors,
$|\langle v(i), v(j) \rangle| \le \frac16$ for $i \ne j$, $v(1)$ orthogonal to the others), every
state $s$ and action $a$, the feature $\phi(s, a) \in \mathbb{R} \times \mathbb{R}^e$ has norm at
most $1$.**

Source: derived here. -/
theorem norm_feature_le_one (hv : IsFrame v) (s : Option (Fin m)) (a : Fin m) :
    ‖feature v s a‖ ≤ 1 := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_one]
  rcases s with _ | i
  · simp only [feature]
    split_ifs <;> simp
  · simp only [feature]
    split_ifs with hai
    · simp
      norm_num
    · have hp := edgeProb_mem_Icc hv (Ne.symm hai)
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, norm_smul, hv.1 a, mul_one,
        Real.norm_eq_abs, abs_of_pos (by linarith [hp.1] : (0 : ℝ) < edgeProb v i a)]
      nlinarith [hp.1, hp.2]

/-- **Gap of leaking complete graph processes: for $m \ge 1$, a frame
$v(1), \dots, v(m) \in \mathbb{R}^e$ (unit vectors, $|\langle v(i), v(j) \rangle| \le \frac16$ for
$i \ne j$, $v(1)$ orthogonal to the others), an action $a^\ast$, a horizon $H$, every stage $h$,
state $s$ and action $a$: if $\Delta_h(s, a) = V^\ast_h(s) - Q^\ast_h(s, a)$ is positive, then it is
at least $\frac1{24}$.**

Source: Y. Wang, R. Wang and S. M. Kakade, *An Exponential Lower Bound for Linearly Realizable
MDP with Constant Suboptimality Gap*, NeurIPS 2021, in substance; the proof is derived here. -/
theorem le_optimalValue_sub_optimalQ (hv : IsFrame v) (H h : ℕ) (s : Option (Fin m))
    (a : Fin m) (hpos : 0 < optimalValue v astar H h s - optimalQ v astar H h s a) :
    1 / 24 ≤ optimalValue v astar H h s - optimalQ v astar H h s a := by
  rw [optimalValue_eq hv, optimalQ_eq hv] at hpos ⊢
  rcases s with _ | i
  · simp only [vstar, lastReward] at hpos ⊢
    split_ifs at hpos ⊢ <;> linarith
  · simp only [vstar, lastReward] at hpos ⊢
    by_cases hia : i = astar
    · subst hia
      by_cases hai : a = i
      · subst hai
        simp at hpos
      · simp only [ite_true, hai, ite_false] at hpos ⊢
        have := abs_le.1 (abs_edgeProb_mul_inner_le hv (Ne.symm hai) hai)
        linarith [this.2]
    · have hp := edgeProb_mem_Icc hv hia
      simp only [hia, ite_false] at hpos ⊢
      by_cases hai : a = i
      · simp only [hai, ite_true] at hpos ⊢
        linarith [hp.1]
      · simp only [hai, ite_false] at hpos ⊢
        by_cases haa : a = astar
        · subst haa
          rw [inner_self_v hv, mul_one] at hpos
          simp at hpos
        · have := abs_le.1 (abs_edgeProb_mul_inner_le hv (Ne.symm hai) haa)
          linarith [this.2, hp.1]

/-- **The initial state of leaking complete graph processes: for $m \ge 1$, a frame
$v(1), \dots, v(m) \in \mathbb{R}^e$ (unit vectors, $|\langle v(i), v(j) \rangle| \le \frac16$ for
$i \ne j$, $v(1)$ orthogonal to the others), an action $a^\ast \ne 1$, a horizon $H$ and every
stage $h$: $V^\ast_h(1) = \frac13$.**

Source: derived here. -/
theorem optimalValue_initial (hv : IsFrame v) (hastar : astar ≠ 0) (H h : ℕ) :
    optimalValue v astar H h (some 0) = 1 / 3 := by
  rw [optimalValue_eq hv]
  simp [vstar, Ne.symm hastar, edgeProb, hv.2.2 astar hastar]

/-- **Gap at the initial state of leaking complete graph processes: for $m \ge 1$, a frame
$v(1), \dots, v(m) \in \mathbb{R}^e$ (unit vectors, $|\langle v(i), v(j) \rangle| \le \frac16$ for
$i \ne j$, $v(1)$ orthogonal to the others), an action $a^\ast \ne 1$, a horizon $H$, every stage
$h$ and every action $a \ne a^\ast$:
$\Delta_h(1, a) = V^\ast_h(1) - Q^\ast_h(1, a) \ge \frac5{24}$.**

Source: derived here. -/
theorem le_optimalValue_sub_optimalQ_initial (hv : IsFrame v) (hastar : astar ≠ 0) (H h : ℕ)
    {a : Fin m} (ha : a ≠ astar) :
    5 / 24 ≤ optimalValue v astar H h (some 0) - optimalQ v astar H h (some 0) a := by
  rw [optimalValue_initial hv hastar, optimalQ_eq hv]
  simp only [lastReward]
  split_ifs with ha0
  · norm_num
  · have := abs_le.1 (abs_edgeProb_mul_inner_le hv (Ne.symm ha0) ha)
    linarith [this.2]

-- From the terminal state no transition leaves it.
private theorem prob_none_some (a j : Fin m) : (mdp v astar).prob none a (some j) = 0 := by
  simp [mdp]

-- From a state `i ≤ m`, the probability of not reaching the terminal state is at most `1/2`.
private theorem sum_prob_some_le (hv : IsFrame v) (i a : Fin m) :
    ∑ j, (mdp v astar).prob (some i) a (some j) ≤ 1 / 2 := by
  by_cases h : a = i ∨ a = astar
  · simp [mdp, h]
  · have hai : a ≠ i := fun h' => h (Or.inl h')
    have hp := edgeProb_mem_Icc hv (Ne.symm hai)
    simp only [mdp, h, Option.some.injEq, reduceCtorEq, ite_false]
    rw [Finset.sum_ite_eq' Finset.univ a]
    simpa using hp.2

/-- **Leakage of leaking complete graph processes: for $m \ge 1$, a frame
$v(1), \dots, v(m) \in \mathbb{R}^e$ (unit vectors, $|\langle v(i), v(j) \rangle| \le \frac16$ for
$i \ne j$, $v(1)$ orthogonal to the others), an action $a^\ast$, every history-dependent randomized
policy $\pi$ over all actions and every $t \in \mathbb{N}$: under the law of the histories of $\pi$
with $t$ transitions from the state $1$ in the process before the last stage, the probability that
the last state is not the terminal state is at most $2^{-t}$.**

Source: derived here. -/
theorem sum_law_ne_terminal_le (hv : IsFrame v) (astar : Fin m)
    (π : HistoryPolicy (fun _ : Option (Fin m) => (Set.univ : Set (Fin m)))) (t : ℕ) :
    ∑ h ∈ univ.filter (fun h : History (Option (Fin m)) (Fin m) t => History.last t h ≠ none),
      (HistoryPolicy.law (mdp v astar) (mdp_stochastic hv astar) π (some 0) t h).toReal ≤
      (1 / 2) ^ t := by
  classical
  set M := mdp v astar with hMdef
  have hM : M.Stochastic := mdp_stochastic hv astar
  have key : ∀ t, ∑ h : History (Option (Fin m)) (Fin m) t,
      (if History.last t h ≠ none then (HistoryPolicy.law M hM π (some 0) t h).toReal else 0) ≤
        (1 / 2) ^ t := by
    intro t
    induction t with
    | zero =>
      calc _ ≤ ∑ h : History (Option (Fin m)) (Fin m) 0,
            (HistoryPolicy.law M hM π (some 0) 0 h).toReal :=
            sum_le_sum fun h _ => by split_ifs <;> simp
        _ = 1 := by
          have h1 : ∑ h, HistoryPolicy.law M hM π (some 0) 0 h = 1 :=
            (tsum_fintype (fun h => HistoryPolicy.law M hM π (some 0) 0 h)).symm.trans
              (PMF.tsum_coe _)
          rw [← ENNReal.toReal_sum fun h _ => PMF.apply_ne_top _ h, h1, ENNReal.toReal_one]
        _ = (1 / 2) ^ 0 := by norm_num
    | succ t ih =>
      change ∑ p : History (Option (Fin m)) (Fin m) t × (Fin m × Option (Fin m)),
        (if p.2.2 ≠ none then (HistoryPolicy.law M hM π (some 0) (t + 1)
          (p.1, p.2.1, p.2.2)).toReal else 0) ≤ _
      rw [Fintype.sum_prod_type]
      calc _ ≤ ∑ h : History (Option (Fin m)) (Fin m) t, 1 / 2 *
            (if History.last t h ≠ none then (HistoryPolicy.law M hM π (some 0) t h).toReal
              else 0) := by
            refine sum_le_sum fun h _ => ?_
            have hlaw := fun a s => HistoryPolicy.law_toReal_apply_succ M hM π (some 0) t h a s
            simp only [hlaw]
            rw [Fintype.sum_prod_type]
            have hL : 0 ≤ (HistoryPolicy.law M hM π (some 0) t h).toReal := ENNReal.toReal_nonneg
            rcases hlast : History.last t h with _ | i
            · refine le_of_eq ?_
              simp only [ne_eq, not_true_eq_false, ite_false, mul_zero]
              refine sum_eq_zero fun a _ => sum_eq_zero fun s _ => ?_
              rcases s with _ | j
              · simp
              · simp [hMdef, prob_none_some]
            · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
              have hinner : ∀ a, ∑ s : Option (Fin m), (if s ≠ none then
                  (HistoryPolicy.law M hM π (some 0) t h).toReal * (π.actionLaw t h a).toReal *
                    M.prob (some i) a s else 0) =
                  (HistoryPolicy.law M hM π (some 0) t h).toReal * (π.actionLaw t h a).toReal *
                    ∑ j, M.prob (some i) a (some j) := fun a => by
                rw [Fintype.sum_option, mul_sum]
                simp
              simp only [ne_eq] at hinner
              simp only [hinner]
              calc ∑ a, (HistoryPolicy.law M hM π (some 0) t h).toReal *
                    (π.actionLaw t h a).toReal * ∑ j, M.prob (some i) a (some j)
                  ≤ ∑ a, (HistoryPolicy.law M hM π (some 0) t h).toReal *
                    (π.actionLaw t h a).toReal * (1 / 2) :=
                    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sum_prob_some_le hv i a)
                      (mul_nonneg hL ENNReal.toReal_nonneg)
                _ = 1 / 2 * (HistoryPolicy.law M hM π (some 0) t h).toReal := by
                    rw [← sum_mul, ← mul_sum,
                      MathlibExt.Probability.FiniteProbability.sum_toReal_eq_one]
                    ring
        _ = 1 / 2 * ∑ h : History (Option (Fin m)) (Fin m) t,
            (if History.last t h ≠ none then (HistoryPolicy.law M hM π (some 0) t h).toReal
              else 0) := by rw [mul_sum]
        _ ≤ 1 / 2 * (1 / 2) ^ t := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2) ^ (t + 1) := by ring
  rw [sum_filter]
  exact key t

end Cslib.Algorithms.Lean.MarkovDecision.LeakingCompleteGraph
