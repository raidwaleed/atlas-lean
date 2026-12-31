/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.BatchTemporalDifference

/-!
# Tabular TD(0) and zero-discount error correction

Tabular TD(0) keeps one real value estimate per state and, after each transition from a state
$S_t$ with reward $R_{t+1}$ to a state $S_{t+1}$, moves the entry of $S_t$ towards the target
$R_{t+1} + \gamma V(S_{t+1})$. What does one step change, and what does the entry of a state become
when the discount is $0$ and every transition out of that state pays the same reward?

**Setting.** The states form a set with decidable equality; $\alpha$ is the step size and
$\gamma$ the discount, meant to satisfy $0 < \alpha \le 1$ and $0 \le \gamma \le 1$; the statements
hold for all real $\alpha$ and $\gamma$.

* `TabularTemporalDifference.tdUpdate`: one step of tabular TD(0), the table equal to $V$ except at
  $S_t$, where it is $V(S_t) + \alpha (R_{t+1} + \gamma V(S_{t+1}) - V(S_t))$.
* `TabularTemporalDifference.tdUpdate_apply_self`,
  `TabularTemporalDifference.tdUpdate_apply_of_ne`: the new entry of $S_t$, and every other entry is
  unchanged, so a terminal entry $0$ stays $0$ when $S_t$ is not terminal.
* `TabularTemporalDifference.tdRun`: the tables after the first $t$ transitions of a sequence of
  transitions.
* `TabularTemporalDifference.tdRun_apply_eq_iterate`: with $\gamma = 0$ and the reward $\lambda$ on
  every transition out of a state $s$, each update of the entry of $s$ gives
  $v_{n+1} = v_n + \alpha (\lambda - v_n)$, and the entry after $n$ updates is the $n$-th iterate of
  this map from the initial entry $v_0$.

**Reading.** One step of TD(0) is a batch of one transition in batch TD(0). With $\gamma = 0$ the
target is the reward alone, so the entry of $s$ follows the single-cue error-correction update
$v \mapsto v + \alpha (\lambda - v)$. Nothing is claimed about convergence or about policies.

## References

* [R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction* (second edition,
  Section 6.1)][sutton2018reinforcement]
-/

@[expose] public section

open Finset

namespace Cslib.Algorithms.Lean.MarkovDecision.TabularTemporalDifference

variable {S : Type*} [DecidableEq S]

/-- **One step of tabular TD(0): for a set of states with decidable equality, reals
$\alpha$ and $\gamma$, a table $V$ of real values on the states, a state $s$, a reward $r$ and a
state $s'$, the table equal to $V$ at every state other than $s$ and equal to
$V(s) + \alpha (r + \gamma V(s') - V(s))$ at $s$, both values taken from $V$: the sweep of batch
TD(0) over the single transition $(s, r, s')$.**

For a step size $0 < \alpha \le 1$, a discount $0 \le \gamma \le 1$ and a transition from a
nonterminal state $s$ with reward $r$ to the successor $s'$, it is the TD(0) update of the table;
the formula is the same for all real $\alpha$ and $\gamma$.

Source: the tabular TD(0) update of [R. S. Sutton and A. G. Barto, *Reinforcement Learning: An
Introduction* (second edition, Section 6.1, equation (6.2))][sutton2018reinforcement]. -/
noncomputable def tdUpdate (α γ : ℝ) (V : S → ℝ) (s : S) (r : ℝ) (s' : S) : S → ℝ :=
  BatchTemporalDifference.tdStep (fun _ : Unit => s) (fun _ => r) (fun _ => s') γ α V

/-- **The updated entry: for a set of states with decidable equality, reals $\alpha$ and
$\gamma$, a table $V$, a state $s$, a reward $r$ and a state $s'$, one step of tabular TD(0) at the
transition $(s, r, s')$ gives the entry $V(s) + \alpha (r + \gamma V(s') - V(s))$ at $s$.**

Source: derived here. -/
theorem tdUpdate_apply_self (α γ : ℝ) (V : S → ℝ) (s : S) (r : ℝ) (s' : S) :
    tdUpdate α γ V s r s' s = V s + α * (r + γ * V s' - V s) := by
  simp [tdUpdate, BatchTemporalDifference.tdStep]

/-- **The other entries do not change: for a set of states with decidable equality, reals
$\alpha$ and $\gamma$, a table $V$, states $s$, $s'$ and $x \ne s$, and a reward $r$, one step of
tabular TD(0) at the transition $(s, r, s')$ leaves the entry $V(x)$ unchanged.**

Source: derived here. -/
theorem tdUpdate_apply_of_ne (α γ : ℝ) (V : S → ℝ) {s x : S} (hx : x ≠ s) (r : ℝ) (s' : S) :
    tdUpdate α γ V s r s' x = V x := by
  simp [tdUpdate, BatchTemporalDifference.tdStep, Ne.symm hx]

/-- **Tabular TD(0) along a sequence of transitions: for a set of states with decidable equality,
reals $\alpha$ and $\gamma$, an initial table $V$ and transitions $\tau_t = (S_t, R_{t+1}, S_{t+1})$
for $t = 0, 1, \dots$, the tables $V_0 = V$ and $V_{t+1} = V_t$ updated by one step of TD(0) at the
transition $\tau_t$, so that $V_t$ is the table after the first $t$ transitions.**

The successor of a transition need not be the state of the next one: the transitions may come
from several episodes.

Source: tabular TD(0) as in [R. S. Sutton and A. G. Barto, *Reinforcement Learning: An
Introduction* (second edition, Section 6.1)][sutton2018reinforcement]; written here for a given
sequence of transitions. -/
noncomputable def tdRun (α γ : ℝ) (V : S → ℝ) (τ : ℕ → S × ℝ × S) : ℕ → S → ℝ
  | 0 => V
  | t + 1 => tdUpdate α γ (tdRun α γ V τ t) (τ t).1 (τ t).2.1 (τ t).2.2

/-- **Zero-discount TD(0) is single-cue error correction: for a set of states with decidable
equality, a real $\alpha$, an initial table $V$, transitions $\tau_t = (S_t, R_{t+1}, S_{t+1})$ for
$t = 0, 1, \dots$, a state $s$ and a real $\lambda$ with $R_{t+1} = \lambda$ whenever $S_t = s$, the
tables $V_t$ of tabular TD(0) with the discount $0$ satisfy, at every time $t$ with $S_t = s$,
$V_{t+1}(s) = V_t(s) + \alpha (\lambda - V_t(s))$; and at every time $t$, $V_t(s) = f^{n_t}(V(s))$,
where $f(v) = v + \alpha (\lambda - v)$ and $n_t$ is the number of times $i < t$ with $S_i = s$.**

Source: the zero-discount case of tabular TD(0) is compared with the Rescorla–Wagner rule in
[R. S. Sutton and A. G. Barto, *Reinforcement Learning: An Introduction* (second edition,
Section 14.2)][sutton2018reinforcement]; written here for one state with a fixed reward; the proof
is derived here. -/
theorem tdRun_apply_eq_iterate (α : ℝ) (V : S → ℝ) (τ : ℕ → S × ℝ × S) (s : S) (lam : ℝ)
    (hr : ∀ t, (τ t).1 = s → (τ t).2.1 = lam) :
    (∀ t, (τ t).1 = s →
      tdRun α 0 V τ (t + 1) s = tdRun α 0 V τ t s + α * (lam - tdRun α 0 V τ t s)) ∧
    ∀ t, tdRun α 0 V τ t s =
      (fun v => v + α * (lam - v))^[Nat.count (fun i => (τ i).1 = s) t] (V s) := by
  have hstep : ∀ t, (τ t).1 = s →
      tdRun α 0 V τ (t + 1) s = tdRun α 0 V τ t s + α * (lam - tdRun α 0 V τ t s) := by
    intro t ht
    simp only [tdRun]
    rw [← ht, tdUpdate_apply_self, hr t ht, ht]
    ring
  refine ⟨hstep, fun t => ?_⟩
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.count_succ]
    by_cases ht : (τ t).1 = s
    · rw [hstep t ht, ih, ite_eq_left ht, Function.iterate_succ_apply']
    · rw [ite_eq_right ht, add_zero, ← ih]
      simp only [tdRun]
      exact tdUpdate_apply_of_ne α 0 _ (Ne.symm ht) _ _

end Cslib.Algorithms.Lean.MarkovDecision.TabularTemporalDifference
