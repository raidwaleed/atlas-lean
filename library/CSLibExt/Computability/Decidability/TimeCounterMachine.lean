/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.CounterMachineTerminal
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fin.VecNotation

/-!
# Three-counter machines with a time counter

Write $\mathbb N=\{0,1,2,\ldots\}$. A three-counter machine with a time counter has a finite
nonempty set $Q$ of states, an initial state $s_1\in Q$, and a partial transition function
$\delta:Q\times\{0,1\}^2\rightharpoonup Q\times\{-1,0,1\}^2$. Its configurations are tuples
$(s,v_1,v_2,t)\in Q\times\mathbb N^3$, and it starts at $(s_1,0,0,0)$. In a configuration
$(s,v_1,v_2,t)$ let $b_i=0$ if $v_i=0$ and $b_i=1$ otherwise, for $i\in\{1,2\}$. If
$\delta(s,b_1,b_2)=(s',d_1,d_2)$, the next configuration is
$(s',\max(0,v_1+d_1),\max(0,v_2+d_2),t+1)$; if the transition is undefined, there is no next
configuration. The machine halts if its run reaches a configuration without a next one after
finitely many transitions, possibly zero.

The third counter $t$ counts the transitions and is never tested: the transition function sees
only the zero tests $b_1,b_2$ of the first two counters. This is not main's
`Cslib.ThreeCounterMachine`, whose labels select increment or zero-test-and-decrement instructions
on three counters that can all be tested, nor `Cslib.CounterAutomata.KCounterMachine`, a
nondeterministic machine reading letters that may not decrement a counter tested zero. Here the
counters are updated by the truncated rule $v\mapsto\max(0,v+d)$: a transition may prescribe the
change $-1$ for a counter that is zero, and that counter then stays at zero.

## Main definitions

* `TimeCounterMachine Q`: the machine, with its initial state and partial transition function.
* `TimeCounterMachine.next`: the next configuration, if any.
* `TimeCounterMachine.run`: the configuration after $n$ transitions, if the run gets that far.
* `TimeCounterMachine.Halts`: the run reaches a configuration with no next configuration.

Configurations are main's `Cslib.CounterMachine.Configuration Q 3`: a state and three counters,
where counters $0$ and $1$ are $v_1$ and $v_2$ and counter $2$ is the time counter $t$. The zero
tests are elements of `Fin 2` and the counter changes are elements of `SignType`.

## References

* [L. Larroque and Q. Manière, *Will My Favorite Chases Terminate If Evaluating Conjunctive
  Queries Does? One Does Not Simply Decide This*, IJCAI 2026, pp. 3935–3942,
  doi:10.24963/ijcai.2026/438 (§2.1 of arXiv:2605.12349v1)](https://arxiv.org/abs/2605.12349v1)
  (not read; unverified)
-/

@[expose] public section

namespace Cslib.Databases

open Cslib.CounterMachine (Configuration)

/-- **Three-counter machine with a time counter.** A machine with a finite nonempty set $Q$ of
states consists of an initial state $s_1\in Q$ and a partial transition function
$\delta:Q\times\{0,1\}^2\rightharpoonup Q\times\{-1,0,1\}^2$, written here as a function to
`Option`. The value $\delta(s,b_1,b_2)$ depends on the state $s$ and the zero tests $b_1,b_2$ of the
first two counters only; `none` means that no transition is defined. A change $-1$ is allowed
for a zero counter: counters are updated by $v\mapsto\max(0,v+d)$ (`next`).

Source: [L. Larroque and Q. Manière, *Will My Favorite Chases Terminate If Evaluating Conjunctive
Queries Does? One Does Not Simply Decide This*, IJCAI 2026 (§2.1 of
arXiv:2605.12349v1)](https://arxiv.org/abs/2605.12349v1) (not read; unverified). -/
structure TimeCounterMachine (Q : Type*) [Finite Q] where
  /-- The initial state $s_1$. -/
  init : Q
  /-- The partial transition function $\delta$: the next state and the changes of the first two
  counters, or `none` where no transition is defined. -/
  δ : Q → Fin 2 → Fin 2 → Option (Q × SignType × SignType)

namespace TimeCounterMachine

variable {Q : Type*} [Finite Q] (M : TimeCounterMachine Q)

/-- **Zero test.** For a counter value $v\in\mathbb N$, the bit $b=0$ if $v=0$ and $b=1$
otherwise. -/
def zeroTest (v : ℕ) : Fin 2 :=
  if v = 0 then 0 else 1

/-- **Truncated counter change.** For a counter value $v\in\mathbb N$ and a change
$d\in\{-1,0,1\}$, the value $\max(0,v+d)$. -/
def change (v : ℕ) (d : SignType) : ℕ :=
  ((v : ℤ) + (d : ℤ)).toNat

/-- **Initial configuration.** The configuration $(s_1,0,0,0)$: the initial state with all three
counters zero. -/
def start : Configuration Q 3 :=
  (M.init, 0)

/-- **Next configuration.** In the configuration $(s,v_1,v_2,t)$, with $b_i$ the zero test of
$v_i$, if $\delta(s,b_1,b_2)=(s',d_1,d_2)$ the next configuration is
$(s',\max(0,v_1+d_1),\max(0,v_2+d_2),t+1)$; if $\delta(s,b_1,b_2)$ is undefined there is none
(`none`). Counters $0$, $1$ and $2$ of a configuration are $v_1$, $v_2$ and the time counter
$t$. -/
def next (c : Configuration Q 3) : Option (Configuration Q 3) :=
  (M.δ c.1 (zeroTest (c.2 0)) (zeroTest (c.2 1))).map fun r =>
    (r.1, ![change (c.2 0) r.2.1, change (c.2 1) r.2.2, c.2 2 + 1])

/-- **The run.** The configuration after $n$ transitions from $(s_1,0,0,0)$, or `none` if the
run stops before $n$ transitions. -/
def run : ℕ → Option (Configuration Q 3)
  | 0 => some M.start
  | n + 1 => (run n).bind M.next

/-- **Halting.** The machine halts if its run from $(s_1,0,0,0)$ reaches, after finitely many
transitions, possibly zero, a configuration that has no next configuration. -/
def Halts : Prop :=
  ∃ n c, M.run n = some c ∧ M.next c = none

end TimeCounterMachine

end Cslib.Databases
