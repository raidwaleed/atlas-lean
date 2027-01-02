/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.GittinsIndex

/-!
# Rested Markov bandits

A gambler plays one of $k$ arms in each round. Each arm is a finite Markov chain with a reward for
each state; it moves only when it is played, and the others keep their states. Which policies
maximize the discounted reward? This module sets up the model; the Gittins index policies it
defines are those that play an arm of largest index.

* `mdp`: the rested Markov bandit with finite Markov arms $(S_i, P_i, r_i)$, as a Markov decision
  process on the joint states with the arms as actions.
* `mdp_prob_eq`: the transition probability is that of the played arm when every other arm keeps
  its state, and $0$ otherwise.
* `mdp_stochastic`: for finite Markov arms, the bandit is a stochastic Markov decision process.
* `Policy`: the policies of the bandit, history-dependent and randomized.
* `value`: the discounted value $V^\pi(x) = \sum_t \alpha^t \mathbb{E}^\pi_x[r_{a_t}(x_t(a_t))]$.
* `summable_abs_value`: for $0 \le \alpha < 1$, the series of the value converges absolutely.
* `maxIndexArms`: the arms whose Gittins index in the current joint state is the largest one.
* `IsGittinsIndexPolicy`: the policies that play, after every history of positive probability, an
  arm of largest index.
* `exists_isGittinsIndexPolicy`: for $k \ge 1$, a deterministic Gittins index policy exists.

**Reading.** The arms are `MarkovArm`s, whose state sets are finite sets (in `Type`), and the
Gittins index of an arm is the ratio form `MarkovArm.gittinsIndex`. Rounds are numbered from $0$. A
history of $t$ rounds lists the joint states and the arms played; the value of round $t$ is an
expectation under the law of the histories of $t + 1$ rounds.

## References

* T. Lattimore and Cs. Szepesvári, *Bandit Algorithms*, Cambridge University Press (2020),
  Section 35.4.2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision.RestedMarkovBandit

open Finset

variable {k : ℕ} {S : Fin k → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
  (X : (i : Fin k) → MarkovArm (S i))

/-- **The rested Markov bandit with finite Markov arms $(S_i, P_i, r_i)$, $i < k$, is the Markov
decision process with the joint states $x \in \prod_i S_i$ as states and the arms as actions, in
which playing arm $a$ in the joint state $x$ yields the reward $r_a(x(a))$ and moves to the joint
state $y$ with probability $P_a(x(a), y(a)) \prod_{b \ne a} \mathbf{1}\{y(b) = x(b)\}$:** the played
arm moves by its own transition matrix and every other arm keeps its state. Every arm is available
in every joint state, and the state sets $S_i$ are finite.

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2. Introduced here as notation. -/
def mdp : MDP ((i : Fin k) → S i) (Fin k) ℝ where
  reward x a := (X a).r (x a)
  prob x a y := (X a).P (x a) (y a) * ∏ b ∈ univ.erase a, if y b = x b then 1 else 0

/-- **For finite Markov arms, the transition probability of the rested Markov bandit from $x$ to
$y$ under arm $a$ is $P_a(x(a), y(a))$ when $y$ is $x$ with the state of arm $a$ replaced by $y(a)$,
and $0$ otherwise.**

Source: derived here. -/
theorem mdp_prob_eq (x : (i : Fin k) → S i) (a : Fin k) (y : (i : Fin k) → S i) :
    (mdp X).prob x a y = if y = Function.update x a (y a) then (X a).P (x a) (y a) else 0 := by
  change (X a).P (x a) (y a) * ∏ b ∈ univ.erase a, (if y b = x b then (1 : ℝ) else 0) = _
  by_cases h : ∀ b, b ≠ a → y b = x b
  · have hy : y = Function.update x a (y a) := by
      funext b
      by_cases hb : b = a
      · subst hb; simp
      · rw [Function.update_of_ne hb]; exact h b hb
    rw [ite_eq_left hy,
      Finset.prod_eq_one fun b hb => ite_eq_left (h b (Finset.ne_of_mem_erase hb)), mul_one]
  · push Not at h
    obtain ⟨b, hb, hyb⟩ := h
    have hy : y ≠ Function.update x a (y a) := fun hy =>
      hyb (by rw [hy, Function.update_of_ne hb])
    rw [ite_eq_right hy, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hb, Finset.mem_univ b⟩)
      (ite_eq_right hyb), mul_zero]

/-- **For finite Markov arms, the rested Markov bandit is a stochastic Markov decision process:**
its transition probabilities are nonnegative and sum to $1$ over the next joint states.

Source: derived here. -/
theorem mdp_stochastic : (mdp X).Stochastic := by
  refine ⟨fun x a y => ?_, fun x a => ?_⟩
  · rw [mdp_prob_eq]
    split_ifs
    · exact Matrix.nonneg_of_mem_rowStochastic (X a).P_mem
    · exact le_rfl
  · simp_rw [mdp_prob_eq]
    have key : ∀ y : (i : Fin k) → S i,
        (if y = Function.update x a (y a) then (X a).P (x a) (y a) else 0) =
          ∑ s : S a, if y = Function.update x a s then (X a).P (x a) s else 0 := by
      intro y
      rw [Finset.sum_eq_single (y a)]
      · intro s _ hs
        rw [ite_eq_right]
        rintro rfl
        exact hs (by simp)
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [key]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Matrix.sum_row_of_mem_rowStochastic (X a).P_mem (x a)

/-- **A policy for a rested Markov bandit with $k$ arms is a history-dependent randomized policy of
the bandit, with every arm available:** after each history $(x_0, a_0, \dots, x_t)$ of joint states
and arms it gives a probability distribution on the arms. With a joint state $x_0$ it determines the
law of the histories of every length. For $k = 0$ there is no distribution on the arms, so no
policy.

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2. Introduced here as notation. -/
abbrev Policy (S : Fin k → Type) : Type :=
  HistoryPolicy (fun _ : ((i : Fin k) → S i) => (Set.univ : Set (Fin k)))

/-- **The discounted value of a policy $\pi$ from a joint state $x$ for a discount $\alpha$ is
$V^\pi(x) = \sum_{t \ge 0} \alpha^t\, \mathbb{E}^\pi_x[r_{a_t}(x_t(a_t))]$,** where the term of
round $t$ is the expectation under the law of the histories $(x_0, a_0, \dots, x_t, a_t, x_{t+1})$
of $\pi$ from $x_0 = x$. The series converges for $0 \le \alpha < 1$; for a discount at which it
does not converge absolutely, the value is $0$.

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2. Introduced here as notation. -/
noncomputable def value (π : Policy S) (α : ℝ) (x : (i : Fin k) → S i) : ℝ :=
  HistoryPolicy.discountedValue (mdp X) (mdp_stochastic X) π x α

/-- **For finite Markov arms, a discount $0 \le \alpha < 1$, a history-dependent randomized policy
$\pi$ and a joint state $x$, the series of the discounted value $V^\pi(x)$ converges absolutely.**

Source: derived here. -/
theorem summable_abs_value {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (π : Policy S)
    (x : (i : Fin k) → S i) :
    Summable fun t : ℕ => |α ^ t * HistoryPolicy.expectedReward (mdp X) (mdp_stochastic X) π x t| :=
  HistoryPolicy.summable_abs_discountedReward (mdp X) (mdp_stochastic X) π x hα0 hα1
    (C := ∑ a, ∑ s, |(X a).r s|) fun y a =>
      (Finset.single_le_sum (f := fun s => |(X a).r s|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (y a))).trans
      (Finset.single_le_sum (f := fun a => ∑ s, |(X a).r s|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a))

/-- **The arms of largest index in a joint state $y$, for a discount $\alpha$, are the arms $a$ with
$g_a(y(a)) \ge g_i(y(i))$ for every arm $i$,** where $g_i$ is the Gittins index of the arm
$(S_i, P_i, r_i)$ for the discount $\alpha$. For $k \ge 1$ these are the arms whose index is the
largest one.

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2. Introduced here as notation. -/
def maxIndexArms (α : ℝ) (y : (i : Fin k) → S i) : Set (Fin k) :=
  {a | ∀ i, (X i).gittinsIndex α (y i) ≤ (X a).gittinsIndex α (y a)}

/-- **A policy $\pi$ is a Gittins index policy from the joint state $x$ for the discount $\alpha$
when, after every history $h_t = (x_0, a_0, \dots, x_t)$ of positive probability under the law of
$\pi$ from $x$, the distribution $\pi(\cdot \mid h_t)$ is carried by the arms of largest index in
$x_t$.** When several arms have the largest index, the distribution may split its mass among them in
any way, and the split may use the whole history.

Source: in substance, T. Lattimore and Cs. Szepesvári, Bandit Algorithms, Cambridge University Press
(2020), Section 35.4.2. Introduced here as notation. -/
def IsGittinsIndexPolicy (α : ℝ) (π : Policy S) (x : (i : Fin k) → S i) : Prop :=
  ∀ (t : ℕ) (h : History ((i : Fin k) → S i) (Fin k) t),
    HistoryPolicy.law (mdp X) (mdp_stochastic X) π x t h ≠ 0 →
      (π.actionLaw t h).support ⊆ maxIndexArms X α (History.last t h)

/-- **For finite Markov arms, at least one arm and any discount $\alpha$, every joint state has a
Gittins index policy from it:** the deterministic policy that plays, after every history, a fixed
arm of largest index in the last joint state.

Source: derived here. -/
theorem exists_isGittinsIndexPolicy [NeZero k] (α : ℝ) (x : (i : Fin k) → S i) :
    ∃ π : Policy S, IsGittinsIndexPolicy X α π x := by
  have hmax : ∀ y : (i : Fin k) → S i, ∃ a, a ∈ maxIndexArms X α y := fun y =>
    Finite.exists_max fun i => (X i).gittinsIndex α (y i)
  refine ⟨⟨fun t h => PMF.pure (hmax (History.last t h)).choose, fun _ _ _ ha =>
    (ha (Set.mem_univ _)).elim⟩, fun t h _ => ?_⟩
  intro a ha
  rw [PMF.support_pure, Set.mem_singleton_iff] at ha
  rw [ha]
  exact (hmax (History.last t h)).choose_spec

end Cslib.Algorithms.Lean.MarkovDecision.RestedMarkovBandit
