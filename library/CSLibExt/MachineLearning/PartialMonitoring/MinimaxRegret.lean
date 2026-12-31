/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Bandit.ObliviousAdversarial

/-!
# Minimax regret in a finite partial-monitoring game

In a partial-monitoring game the learner pays a loss that its signal need not reveal: in each
round it picks one of $k$ actions, the adversary's hidden outcome fixes the loss, and the learner
receives only a signal. How small can the regret against the best fixed action be made, for the
worst sequence of outcomes?

* `Game`: a game with $k$ actions and $d$ outcomes, given by its loss table $L$ and its feedback
  table $\Phi$ with entries in a signal alphabet.
* `Game.signals`: the signals that the actions would receive against a sequence of outcomes, the
  feedback table on which a policy plays.
* `Game.regret`: the expected regret $R_n(\pi, i_{1:n}, G)$ of a policy against a sequence of
  outcomes fixed before play.
* `Game.minimaxRegret`: its minimax value $R_n^*(G)$, the infimum over the policies of the
  maximum over the sequences of outcomes.
* `Game.neg_le_regret`: with losses in $[m, M]$, the regret is at least $-n(M - m)$, so the
  infimum is over a set bounded below.
* `Game.minimaxRegret_nonneg`, `Game.minimaxRegret_eq_zero`: the minimax regret is nonnegative,
  and it is $0$ when some action has the least loss at every outcome.

**Reading.** The adversary may repeat one outcome, against which no policy beats the best action,
so the minimax regret is nonnegative; an action best at every outcome, played every round,
reaches $0$.

## Conventions

Actions, outcomes and rounds are counted from $0$: action $a \in \{1, \dots, k\}$ of the source is
$a - 1$ here, and round $t \in \{1, \dots, n\}$ is $t - 1$. A policy is the policy of an oblivious
adversarial bandit whose feedback is the signal: for each round and each history of the earlier
actions and signals it gives a law of the next action. The horizon $n = 0$ is allowed, with regret
$0$.

## References

* [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.1, §37.2)][lattimore2020banditonline],
  authors’ free online edition.
-/

@[expose] public section

namespace Cslib.MachineLearning.PartialMonitoring

open Finset Cslib.MachineLearning.Bandit.Adversarial

/-- **A finite partial-monitoring game with $k$ actions, $d$ outcomes and a signal alphabet
$\Sigma$: a loss table $L \in \mathbb R^{k \times d}$, whose entry $L_{a i}$ is the loss of action
$a$ at outcome $i$, and a feedback table $\Phi \in \Sigma^{k \times d}$, whose entry $\Phi_{a i}$ is
the signal that action $a$ receives at outcome $i$.** The learner knows both tables. The row
$\ell_a$ of $L$ is the loss row of action $a$. The source asks $k \ge 1$, $d \ge 1$ and a finite
nonempty alphabet; the regret asks $k \ge 1$ and the minimax regret also $d \ge 1$, while the
alphabet may be any type, since no definition uses its size.

Source: introduced here as notation, following
[T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.1)][lattimore2020banditonline]. -/
structure Game (k d : ℕ) (Sig : Type) where
  /-- The loss table: its entry $L_{a i}$ is the loss of action $a$ at outcome $i$. -/
  loss : Fin k → Fin d → ℝ
  /-- The feedback table: its entry $\Phi_{a i}$ is the signal of action $a$ at outcome $i$. -/
  feedback : Fin k → Fin d → Sig

namespace Game

variable {k d n : ℕ} {Sig : Type}

/-- **The signals of a game against a sequence of outcomes: for a game with $k$ actions, $d$
outcomes and feedback table $\Phi$, and a sequence $i_{1:n}$ of outcomes, the table whose entry at
round $t$ and action $a$ is the signal $\Phi_{a i_t}$.** A policy that plays action $A_t$ in round
$t$ receives the entry $\Phi_{A_t i_t}$ of this table and nothing else.

Source: introduced here as notation. -/
def signals (G : Game k d Sig) (i : Fin n → Fin d) : Fin n → Fin k → Sig :=
  fun t a ↦ G.feedback a (i t)

/-- **The expected regret of a policy in a partial-monitoring game: for a game $G$ with $k \ge 1$
actions, $d$ outcomes, loss table $L$ and feedback table $\Phi$, a horizon $n$, a sequence
$i_{1:n}$ of outcomes fixed before play and a policy $\pi$, which gives for each round and each
history of the earlier actions and signals a law of the next action,
$R_n(\pi, i_{1:n}, G) = \max_{a} \mathbb E_\pi\big[\sum_{t=1}^n (L_{A_t i_t} - L_{a i_t})\big]$,
where in round $t$ the action $A_t$ is drawn from the law that $\pi$ gives at the history of the
earlier actions and their signals $\Phi_{A_s i_s}$.** The expectation is over the choices of the
learner. The regret against a given sequence can be negative.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.1)][lattimore2020banditonline]. -/
noncomputable def regret [NeZero k] (G : Game k d Sig) (π : Policy k Sig)
    (i : Fin n → Fin d) : ℝ :=
  univ.sup' univ_nonempty fun a ↦
    (actionLaw π (G.signals i)).expect fun A ↦ ∑ t, (G.loss (A t) (i t) - G.loss a (i t))

/-- **The minimax regret of a partial-monitoring game: for a game $G$ with $k \ge 1$ actions and
$d \ge 1$ outcomes and a horizon $n$, $R_n^*(G) = \inf_\pi \max_{i_{1:n}} R_n(\pi, i_{1:n}, G)$,
the infimum over all policies $\pi$ of the largest expected regret over the sequences $i_{1:n}$ of
outcomes.** The infimum is the real infimum. The set it ranges over is bounded below, by $0$
and already, sequence by sequence, by $-n(\max L - \min L)$, as the two theorems below prove, so
it is a true infimum and not the value $0$ that the real infimum gives to a set unbounded below.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.2)][lattimore2020banditonline]. -/
noncomputable def minimaxRegret [NeZero k] [NeZero d] (G : Game k d Sig) (n : ℕ) : ℝ :=
  ⨅ π : Policy k Sig, univ.sup' univ_nonempty fun i : Fin n → Fin d ↦ G.regret π i

/-- **In a partial-monitoring game with $k \ge 1$ actions and losses in $[m, M]$, the expected
regret of every policy against every sequence of $n$ outcomes is at least $-n(M - m)$.** Each
round contributes $L_{A_t i_t} - L_{a i_t} \ge m - M$. A game with $d \ge 1$ outcomes has losses
in $[\min L, \max L]$.

Source: derived here. -/
theorem neg_le_regret [NeZero k] (G : Game k d Sig) {m M : ℝ} (hm : ∀ a i, m ≤ G.loss a i)
    (hM : ∀ a i, G.loss a i ≤ M) (π : Policy k Sig) (i : Fin n → Fin d) :
    -(n * (M - m)) ≤ G.regret π i := by
  have a₀ : Fin k := ⟨0, Nat.pos_of_neZero k⟩
  refine le_trans ?_ (le_sup' _ (mem_univ a₀))
  have hc : (actionLaw π (G.signals i)).expect (fun _ ↦ ∑ _t : Fin n, (m - M)) =
      -(n * (M - m)) := by
    rw [PMF.expect_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← hc]
  exact PMF.expect_le_expect fun A ↦ sum_le_sum fun t _ ↦ by linarith [hm (A t) (i t), hM a₀ (i t)]

-- Against an outcome repeated in every round, the regret of every policy is nonnegative.
private theorem regret_const_nonneg [NeZero k] (G : Game k d Sig) (π : Policy k Sig) (j : Fin d) :
    0 ≤ G.regret π (fun _ : Fin n ↦ j) := by
  obtain ⟨a, -, ha⟩ := exists_min_image univ (fun a ↦ G.loss a j) univ_nonempty
  refine le_trans ?_ (le_sup' _ (mem_univ a))
  exact PMF.expect_nonneg fun A ↦ sum_nonneg fun t _ ↦ sub_nonneg.2 (ha (A t) (mem_univ _))

/-- **The minimax regret of every partial-monitoring game with $k \ge 1$ actions and $d \ge 1$
outcomes is nonnegative at every horizon $n$: $R_n^*(G) \ge 0$.** Against the sequence that repeats
one outcome $j$, the action with the least loss at $j$ has total loss at most that of every
policy.

Source: derived here. -/
theorem minimaxRegret_nonneg [NeZero k] [NeZero d] (G : Game k d Sig) (n : ℕ) :
    0 ≤ G.minimaxRegret n := by
  have j : Fin d := ⟨0, Nat.pos_of_neZero d⟩
  have : Nonempty (Policy k Sig) := ⟨fun _ _ ↦ PMF.pure ⟨0, Nat.pos_of_neZero k⟩⟩
  exact le_ciInf fun π ↦ (G.regret_const_nonneg π j).trans (le_sup' _ (mem_univ _))

-- The policy that plays one action in every round plays the constant sequence of that action.
private theorem actionLaw_const (a₀ : Fin k) :
    ∀ {n : ℕ} (x : Fin n → Fin k → Sig),
      actionLaw (fun _ _ ↦ PMF.pure a₀ : Policy k Sig) x = PMF.pure fun _ ↦ a₀
  | 0, x => by
    rw [actionLaw_zero]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | n + 1, x => by
    rw [actionLaw_succ, actionLaw_const a₀ (Fin.init x), PMF.pure_bind, PMF.pure_map]
    refine congrArg PMF.pure (funext fun t ↦ ?_)
    refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · rw [Fin.snoc_last]
    · rw [Fin.snoc_castSucc]

/-- **In a partial-monitoring game with $k \ge 1$ actions and $d \ge 1$ outcomes, if some action
$a_0$ has the least loss at every outcome, $L_{a_0 i} \le L_{b i}$ for every action $b$ and every
outcome $i$, then the minimax regret is $0$ at every horizon $n$: $R_n^*(G) = 0$.** Playing $a_0$
in every round has regret at most $0$ against every sequence of outcomes.

Source: [T. Lattimore and C. Szepesvári, *Bandit Algorithms* (§37.8, proof of Theorem
37.22)][lattimore2020banditonline], in substance. -/
theorem minimaxRegret_eq_zero [NeZero k] [NeZero d] (G : Game k d Sig) (n : ℕ) (a₀ : Fin k)
    (ha₀ : ∀ b i, G.loss a₀ i ≤ G.loss b i) : G.minimaxRegret n = 0 := by
  classical
  refine le_antisymm ?_ (G.minimaxRegret_nonneg n)
  have hbdd : BddBelow (Set.range fun π : Policy k Sig ↦
      univ.sup' univ_nonempty fun i : Fin n → Fin d ↦ G.regret π i) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨π, rfl⟩
    exact (G.regret_const_nonneg π ⟨0, Nat.pos_of_neZero d⟩).trans (le_sup' _ (mem_univ _))
  refine (ciInf_le hbdd fun _ _ ↦ PMF.pure a₀).trans
    (sup'_le _ _ fun i _ ↦ sup'_le _ _ fun a _ ↦ ?_)
  rw [actionLaw_const, PMF.expect_eq_sum, sum_eq_single fun _ ↦ a₀]
  · rw [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    exact sum_nonpos fun t _ ↦ sub_nonpos.2 (ha₀ a (i t))
  · intro A _ hA
    rw [PMF.pure_apply_of_ne _ _ hA, ENNReal.toReal_zero, zero_mul]
  · simp

end Game

end Cslib.MachineLearning.PartialMonitoring
