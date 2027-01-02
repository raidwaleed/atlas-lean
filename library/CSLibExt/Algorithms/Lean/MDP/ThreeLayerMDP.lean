/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Three-layer decision processes with self-loops and their optimal action values

Fix positive integers $K$ and $L$. A three-layer process has $K$ states $x$ in its first layer, each
with $L$ actions $a$, and for every pair $z = (x, a)$ two more states: $y_z$ in the second layer and
$b_z$ in the third. The pair $(x, a)$ pays $0$ and leads to $y_z$; the state $y_z$ pays $1$ and
stays with probability $u_z$, and otherwise moves to $b_z$, which pays $0$ and never moves. The
states of the second and third layers have one action. With discount $0 \le \gamma < 1$ the optimal
action value of $(x, a)$ is $\gamma / (1 - \gamma u_z)$. For $0 < \gamma < 1$ and $\varepsilon > 0$,
raising one self-loop probability from $u_z = p$ to $p + \alpha$ with
$\alpha = 2 (1 - \gamma p)^2 \varepsilon / \gamma^2$ and $p + \alpha \le 1$ raises it by more than
$2\varepsilon$.

**Setting.** The states form the type `ThreeLayerState K L`, the actions are `Fin L` with $L \ge 1$,
and the single action of the second and third layers is the action $0$. The available pairs are the
$3KL$ pairs of `pairs K L`. The process is an `MDP` on all pairs: at a state of the second or third
layer the rules above do not depend on the action, so every action acts as the single one there. The
self-loop probabilities $u_z \in [0, 1]$ may differ from branch to branch; a common parameter $u$ is
the constant family.

* `ThreeLayerState`, `pairs`, `threeLayerMDP`: the states, the available pairs and the process.
* `card_threeLayerState`, `card_pairs`, `layerOne_mem_pairs`, `layerTwo_mem_pairs_iff`,
  `layerThree_mem_pairs_iff`: there are $K + 2KL$ states and, for $L \ge 1$, $3KL$ available pairs:
  all first-layer pairs and the pairs of the action $0$ elsewhere.
* `stochastic`: the transition probabilities are nonnegative with sum $1$.
* `optimalValue_layerTwo`, `optimalValue_layerThree`, `optimalValue_layerOne`: for $L \ge 1$ and
  $0 \le \gamma < 1$ the optimal values are $1/(1 - \gamma u_z)$ at $y_z$, $0$ at $b_z$ and the
  largest of $\gamma/(1 - \gamma u_{(x, a)})$ over the actions $a$ at $x$.
* `qValue_optimalValue_layerOne`: for $L \ge 1$ and $0 \le \gamma < 1$,
  $Q^*(x, a) = \gamma V^*(y_z) = \gamma/(1 - \gamma u_z)$ for $z = (x, a)$.
* `two_mul_lt_qValue_sub`: for $L \ge 1$, $0 < \gamma < 1$, $\varepsilon > 0$ and two families whose
  parameters at $z$ are $p$ and $p + 2 (1 - \gamma p)^2 \varepsilon / \gamma^2$, the optimal action
  values at $z$ differ by more than $2\varepsilon$.

**Reading.** With $\gamma = 1/2$ and $u_z = 1/2$ the optimal action value of $z$ is $2/3$; with
$\gamma = 1/2$, $p = 1/2$ and $\varepsilon = 1/32$ the perturbation is $\alpha = 9/64$, and the
values $2/3$ and $64/87$ differ by $2/29 > 1/16$ (tests).

## References

* M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
  reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349.
-/

@[expose] public section

open Finset Cslib.Algorithms.Lean.MarkovDecision

namespace CSLibExt.Algorithms.Lean.MDP.ThreeLayerMDP

/-- **The states of a three-layer process: for natural numbers $K$ and $L$, a state $x$ of the first
layer for each $x \in \{0, \dots, K - 1\}$ and, for each pair $z = (x, a)$ with
$a \in \{0, \dots, L - 1\}$, a state $y_z$ of the second layer and a state $b_z$ of the third, all
distinct.**

Source: in substance, M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample
complexity of reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349,
§4.2 and Figure 1; written here as an inductive type. -/
inductive ThreeLayerState (K L : ℕ) where
  /-- The state $x$ of the first layer. -/
  | layerOne (x : Fin K)
  /-- The state $y_z$ of the second layer, reached from the pair $z$. -/
  | layerTwo (z : Fin K × Fin L)
  /-- The third-layer state $b_z$ of the pair $z$, reached when the process leaves $y_z$. -/
  | layerThree (z : Fin K × Fin L)
  deriving DecidableEq, Fintype

namespace ThreeLayerState

-- The states as a sum of three finite types.
private def equivSum (K L : ℕ) :
    ThreeLayerState K L ≃ Fin K ⊕ (Fin K × Fin L) ⊕ (Fin K × Fin L) where
  toFun
    | layerOne x => .inl x
    | layerTwo z => .inr (.inl z)
    | layerThree z => .inr (.inr z)
  invFun
    | .inl x => layerOne x
    | .inr (.inl z) => layerTwo z
    | .inr (.inr z) => layerThree z
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with x | z | z <;> rfl

end ThreeLayerState

open ThreeLayerState

variable {K L : ℕ}

/-- **For natural numbers $K$ and $L$, a three-layer process has $K + 2KL$ states:** $K$ in the
first layer and $KL$ in each of the other two.

Source: in substance, M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample
complexity of reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349,
§4.2 and Figure 1. -/
theorem card_threeLayerState : Fintype.card (ThreeLayerState K L) = K + 2 * K * L := by
  rw [Fintype.card_congr (equivSum K L)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The available pairs of a three-layer process with $K$ first-layer states and $L \ge 1$
actions: every pair $(x, a)$ of a first-layer state and an action, and the pairs $(y_z, 0)$ and
$(b_z, 0)$ of the states of the second and third layers, where the action $0$ stands for their
single action.**

Source: M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349, §4.2 and
Figure 1; written here with the action $0$ as the single action. -/
def pairs (K L : ℕ) [NeZero L] : Finset (ThreeLayerState K L × Fin L) :=
  univ.image (fun z : Fin K × Fin L => (layerOne z.1, z.2)) ∪
    univ.image (fun z : Fin K × Fin L => (layerTwo z, 0)) ∪
    univ.image (fun z : Fin K × Fin L => (layerThree z, 0))

variable [NeZero L]

/-- **For natural numbers $K$ and $L \ge 1$, every pair $(x, a)$ of a first-layer state of a
three-layer process and an action is available.**

Source: derived here. -/
@[simp]
theorem layerOne_mem_pairs (x : Fin K) (a : Fin L) : (layerOne x, a) ∈ pairs K L := by
  simp [pairs]

/-- **For natural numbers $K$ and $L \ge 1$, a second-layer state $y_z$ of a three-layer process and
an action $a$ form an available pair if and only if $a = 0$.**

Source: derived here. -/
@[simp]
theorem layerTwo_mem_pairs_iff (z : Fin K × Fin L) (a : Fin L) :
    (layerTwo z, a) ∈ pairs K L ↔ a = 0 := by
  simp [pairs, eq_comm]

/-- **For natural numbers $K$ and $L \ge 1$, a third-layer state $b_z$ of a three-layer process and
an action $a$ form an available pair if and only if $a = 0$.**

Source: derived here. -/
@[simp]
theorem layerThree_mem_pairs_iff (z : Fin K × Fin L) (a : Fin L) :
    (layerThree z, a) ∈ pairs K L ↔ a = 0 := by
  simp [pairs, eq_comm]

/-- **For natural numbers $K$ and $L \ge 1$, a three-layer process has $N = 3KL$ available pairs.**

Source: in substance, M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample
complexity of reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349,
§4.2. -/
theorem card_pairs : (pairs K L).card = 3 * K * L := by
  have hinj₁ : Function.Injective fun z : Fin K × Fin L => ((layerOne z.1, z.2) :
      ThreeLayerState K L × Fin L) := by
    intro z z' h
    simp only [Prod.mk.injEq, layerOne.injEq] at h
    exact Prod.ext h.1 h.2
  have hinj₂ : Function.Injective fun z : Fin K × Fin L => ((layerTwo z, 0) :
      ThreeLayerState K L × Fin L) := fun z z' h => by simpa using h
  have hinj₃ : Function.Injective fun z : Fin K × Fin L => ((layerThree z, 0) :
      ThreeLayerState K L × Fin L) := fun z z' h => by simpa using h
  rw [pairs, card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective _ hinj₁,
    card_image_of_injective _ hinj₂, card_image_of_injective _ hinj₃]
  · simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    ring
  · simp only [disjoint_left, mem_image, mem_univ, true_and]
    rintro _ ⟨z, rfl⟩ ⟨z', h⟩
    simp at h
  · simp only [disjoint_left, mem_union, mem_image, mem_univ, true_and]
    rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩) ⟨z', h⟩ <;> simp at h

/-- **The three-layer process with self-loop probabilities $u$: for natural numbers $K$ and $L$ and
a probability $u_z \in [0, 1]$ for each pair $z = (x, a)$, the decision process on the states of the
three layers in which, under every action, the pair $(x, a)$ pays $0$ and leads to $y_z$, the state
$y_z$ pays $1$ and moves to $y_z$ with probability $u_z$ and to $b_z$ with probability $1 - u_z$,
and the state $b_z$ pays $0$ and stays.** At the second and third layers these rules do not depend
on the action. A common parameter $u$ is the family with $u_z = u$ for every $z$.

Source: M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349, §4.2, Figure 1
and the definition of the class of processes, for a common parameter; written here with a parameter
for each pair. -/
noncomputable def threeLayerMDP (u : Fin K × Fin L → unitInterval) :
    MDP (ThreeLayerState K L) (Fin L) ℝ where
  reward s _ := match s with
    | layerOne _ => 0
    | layerTwo _ => 1
    | layerThree _ => 0
  prob s a s' := match s with
    | layerOne x => if s' = layerTwo (x, a) then 1 else 0
    | layerTwo z => if s' = layerTwo z then (u z : ℝ) else if s' = layerThree z then 1 - u z
        else 0
    | layerThree z => if s' = layerThree z then 1 else 0

variable (u : Fin K × Fin L → unitInterval)

omit [NeZero L] in
/-- **For natural numbers $K$ and $L$ and self-loop probabilities $u_z \in [0, 1]$, the three-layer
process is stochastic: its transition probabilities are nonnegative and sum to $1$ from every state
under every action.**

Source: derived here. -/
theorem stochastic : (threeLayerMDP u).Stochastic := by
  refine ⟨fun s a s' => ?_, fun s a => ?_⟩
  · cases s with
    | layerOne x => simp only [threeLayerMDP]; split_ifs <;> norm_num
    | layerTwo z =>
      have := (u z).2.1
      have := (u z).2.2
      simp only [threeLayerMDP]
      split_ifs <;> linarith
    | layerThree z => simp only [threeLayerMDP]; split_ifs <;> norm_num
  · cases s with
    | layerOne x => simp [threeLayerMDP]
    | layerTwo z =>
      simp only [threeLayerMDP]
      rw [Fintype.sum_eq_add (layerTwo z) (layerThree z) (by simp)
        (fun s' hs' => by simp [hs'.1, hs'.2])]
      simp
    | layerThree z => simp [threeLayerMDP]

variable {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)

-- The candidate optimal values.
private noncomputable def candidate (γ : ℝ) : ThreeLayerState K L → ℝ
  | layerOne x => univ.sup' univ_nonempty fun a => γ / (1 - γ * u (x, a))
  | layerTwo z => 1 / (1 - γ * u z)
  | layerThree _ => 0

include hγ0 hγ1 in
-- The candidate solves the Bellman optimality equation.
private theorem bellman_candidate :
    bellman (threeLayerMDP u) γ (candidate u γ) = candidate u γ := by
  funext s
  cases s with
  | layerOne x =>
    have hq : qValue (threeLayerMDP u) γ (candidate u γ) (layerOne x) =
        fun a => γ / (1 - γ * u (x, a)) := by
      funext a
      simp [qValue, threeLayerMDP, candidate, div_eq_mul_inv]
    simp only [bellman, hq]
    rfl
  | layerTwo z =>
    have h : 0 < 1 - γ * u z := sub_pos.2 ((mul_le_of_le_one_right hγ0 (u z).2.2).trans_lt hγ1)
    have hq : qValue (threeLayerMDP u) γ (candidate u γ) (layerTwo z) =
        fun _ => 1 / (1 - γ * u z) := by
      funext a
      simp only [qValue, threeLayerMDP]
      rw [Fintype.sum_eq_add (layerTwo z) (layerThree z) (by simp)
        (fun s' hs' => by simp [hs'.1, hs'.2])]
      simp only [candidate, ↓reduceIte, reduceCtorEq, mul_zero, add_zero]
      field_simp
      ring
    simp only [bellman, hq, sup'_const]
    rfl
  | layerThree z =>
    have hq : qValue (threeLayerMDP u) γ (candidate u γ) (layerThree z) = fun _ => 0 := by
      funext a
      simp [qValue, threeLayerMDP, candidate]
    simp only [bellman, hq, sup'_const]
    rfl

include hγ0 hγ1 in
-- The optimal value is the candidate.
private theorem optimalValue_eq_candidate :
    optimalValue (threeLayerMDP u) γ (stochastic u) hγ0 hγ1 = candidate u γ :=
  (eq_optimalValue_of_bellman_eq (stochastic u) hγ0 hγ1 (bellman_candidate u hγ0 hγ1)).symm

/-- **For $K$ first-layer states, $L \ge 1$ actions, self-loop probabilities $u_z \in [0, 1]$ and a
discount $0 \le \gamma < 1$, the second-layer state $y_z$ of a three-layer process has optimal value
$1/(1 - \gamma u_z)$.**

Source: M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349, §4.2, Figure 1
and the first display on p. 343, for a common parameter. -/
theorem optimalValue_layerTwo (z : Fin K × Fin L) :
    optimalValue (threeLayerMDP u) γ (stochastic u) hγ0 hγ1 (layerTwo z) = 1 / (1 - γ * u z) := by
  rw [optimalValue_eq_candidate]
  rfl

/-- **For $K$ first-layer states, $L \ge 1$ actions, self-loop probabilities $u_z \in [0, 1]$ and a
discount $0 \le \gamma < 1$, the third-layer state $b_z$ of a three-layer process has optimal value
$0$.**

Source: derived here. -/
theorem optimalValue_layerThree (z : Fin K × Fin L) :
    optimalValue (threeLayerMDP u) γ (stochastic u) hγ0 hγ1 (layerThree z) = 0 := by
  rw [optimalValue_eq_candidate]
  rfl

/-- **For $K$ first-layer states, $L \ge 1$ actions, self-loop probabilities $u_z \in [0, 1]$ and a
discount $0 \le \gamma < 1$, a first-layer state $x$ of a three-layer process has as optimal value
the largest of $\gamma / (1 - \gamma u_{(x, a)})$ over the actions $a$.**

Source: derived here. -/
theorem optimalValue_layerOne (x : Fin K) :
    optimalValue (threeLayerMDP u) γ (stochastic u) hγ0 hγ1 (layerOne x) =
      univ.sup' univ_nonempty fun a => γ / (1 - γ * u (x, a)) := by
  rw [optimalValue_eq_candidate]
  rfl

/-- **For $K$ first-layer states, $L \ge 1$ actions, self-loop probabilities $u_z \in [0, 1]$ and a
discount $0 \le \gamma < 1$, the action value
$Q^*(x, a) = r(x, a) + \gamma \sum_y P(y \mid x, a) V^*(y)$ of a first-layer pair of a three-layer
process against its optimal value $V^*$ is $\gamma V^*(y_z) = \gamma / (1 - \gamma u_z)$, with
$z = (x, a)$.**

Source: M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample complexity of
reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349, §4.2, Figure 1
and the first display on p. 343, for a common parameter. -/
theorem qValue_optimalValue_layerOne (x : Fin K) (a : Fin L) :
    qValue (threeLayerMDP u) γ (optimalValue (threeLayerMDP u) γ (stochastic u) hγ0 hγ1)
        (layerOne x) a =
      γ * optimalValue (threeLayerMDP u) γ (stochastic u) hγ0 hγ1 (layerTwo (x, a)) ∧
    qValue (threeLayerMDP u) γ (optimalValue (threeLayerMDP u) γ (stochastic u) hγ0 hγ1)
        (layerOne x) a = γ / (1 - γ * u (x, a)) := by
  have h : qValue (threeLayerMDP u) γ (optimalValue (threeLayerMDP u) γ (stochastic u) hγ0 hγ1)
      (layerOne x) a =
      γ * optimalValue (threeLayerMDP u) γ (stochastic u) hγ0 hγ1 (layerTwo (x, a)) := by
    simp [qValue, threeLayerMDP]
  refine ⟨h, ?_⟩
  rw [h, optimalValue_layerTwo, mul_one_div]

/-- **For $K$ first-layer states, $L \ge 1$ actions, a discount $0 < \gamma < 1$, $\varepsilon > 0$
and two families $u$ and $u'$ of self-loop probabilities in $[0, 1]$ with $u_z = p$ and
$u'_z = p + \alpha$ at a first-layer pair $z = (x, a)$, where
$\alpha = 2 (1 - \gamma p)^2 \varepsilon / \gamma^2$, the optimal action values $Q_0^*$ and $Q_1^*$
of the two three-layer processes satisfy $Q_1^*(x, a) - Q_0^*(x, a) > 2\varepsilon$.** In particular
$p + \alpha \le 1$, as $u'_z \le 1$.

Source: in substance, M. G. Azar, R. Munos and H. J. Kappen, *Minimax PAC bounds on the sample
complexity of reinforcement learning with a generative model*, Machine Learning 91 (2013), 325–349,
§4.2 and the proof of Lemma 17, for a common parameter. -/
theorem two_mul_lt_qValue_sub {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {u u' : Fin K × Fin L → unitInterval} {x : Fin K} {a : Fin L} {p ε : ℝ} (hε : 0 < ε)
    (hu : (u (x, a) : ℝ) = p) (hu' : (u' (x, a) : ℝ) = p + 2 * (1 - γ * p) ^ 2 * ε / γ ^ 2) :
    2 * ε < qValue (threeLayerMDP u') γ
        (optimalValue (threeLayerMDP u') γ (stochastic u') hγ0.le hγ1) (layerOne x) a -
      qValue (threeLayerMDP u) γ
        (optimalValue (threeLayerMDP u) γ (stochastic u) hγ0.le hγ1) (layerOne x) a := by
  rw [(qValue_optimalValue_layerOne u hγ0.le hγ1 x a).2,
    (qValue_optimalValue_layerOne u' hγ0.le hγ1 x a).2, hu, hu']
  have ha : 0 < 1 - γ * p :=
    hu ▸ sub_pos.2 ((mul_le_of_le_one_right hγ0.le (u (x, a)).2.2).trans_lt hγ1)
  have hb : 0 < 1 - γ * (p + 2 * (1 - γ * p) ^ 2 * ε / γ ^ 2) :=
    hu' ▸ sub_pos.2 ((mul_le_of_le_one_right hγ0.le (u' (x, a)).2.2).trans_lt hγ1)
  set α := 2 * (1 - γ * p) ^ 2 * ε / γ ^ 2 with hα
  have hαpos : 0 < α := by positivity
  have hab : 1 - γ * (p + α) < 1 - γ * p := by nlinarith
  have hkey : γ ^ 2 * α / (1 - γ * p) ^ 2 = 2 * ε := by
    rw [hα]
    field_simp
  have hdiff : γ / (1 - γ * (p + α)) - γ / (1 - γ * p) =
      γ ^ 2 * α / ((1 - γ * (p + α)) * (1 - γ * p)) := by
    field_simp
    ring
  rw [hdiff, ← hkey, sq (1 - γ * p)]
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (mul_lt_mul_of_pos_right hab ha)

end CSLibExt.Algorithms.Lean.MDP.ThreeLayerMDP
