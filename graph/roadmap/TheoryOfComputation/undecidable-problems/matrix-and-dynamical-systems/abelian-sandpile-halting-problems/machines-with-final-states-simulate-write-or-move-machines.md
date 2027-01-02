# Machines with final states simulate write-or-move machines

Let $\Gamma$ be a finite alphabet with a blank letter $\beta$, and let $M$ be a single-tape machine in which each step either writes a letter or moves the head, as on the page on [halting of a single-tape machine](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md): for a state $q$ and the letter $a$ under the head, $M(q,a)$ is either undefined, and then $M$ halts, or a pair $(q',s)$ with $s$ either "write $b$" or "move left" or "move right". Let $S$ be a finite set of states that contains the start state $q_0$ and is closed under the transitions of $M$.

Let $M'$ be the [Turing machine with final states](turing-machines-with-final-states.md) with tape alphabet $\Gamma$, blank $\beta$, states the pairs $(q,\mathrm{main})$ and $(q,\mathrm{back})$ for $q\in S$ and one more state $f$, start state $(q_0,\mathrm{main})$, final states $\{f\}$, and, for $q\in S$ and $a,c\in\Gamma$,

- $\delta((q,\mathrm{main}),a)=(f,a,R)$ if $M(q,a)$ is undefined;
- $\delta((q,\mathrm{main}),a)=((q',\mathrm{main}),a,d)$ if $M(q,a)=(q',\text{move }d)$;
- $\delta((q,\mathrm{main}),a)=((q',\mathrm{back}),b,R)$ if $M(q,a)=(q',\text{write }b)$;
- $\delta((q,\mathrm{back}),c)=((q,\mathrm{main}),c,L)$.

Then for every finite word $w$ over $\Gamma$, $M'$ halts on the tape $T_w$, with $T_w(i)=w_i$ for $0\le i<|w|$ and $T_w(n)=\beta$ otherwise, if and only if $M$ halts on the input $w$.

## Depends on

- [Turing machines with final states](turing-machines-with-final-states.md)
- [Halting of a single-tape machine](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md)

## Proof depends on

- [Turing machines with final states](turing-machines-with-final-states.md): the tape is indexed by all integers, so moving right and then left is always possible; each step writes and moves; and the machine halts exactly when it reaches a final state.
- [Halting of a single-tape machine](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/tm0-halts-on.md): the run starts in the start state with the head on the first letter of $w$, a step writes or moves, and the machine halts on $w$ exactly when its run reaches a configuration with no transition: $\mathrm{TM0.eval}$ is a map of the evaluation of the step function, with the same domain (Mathlib, `Turing.TM0.step`, `Turing.TM0.init`, `Turing.TM0.eval`, `Turing.TM0.Supports`, `Part.map_Dom`, `StateTransition.mem_eval`, `Part.dom_iff_mem`), and [a run halts exactly when it reaches a configuration without successor](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/dom-eval-iff-exists-iterate.md).
- The tape of $M$ seen from its head: a configuration of $M$ in state $q$ with tape $U$ corresponds to the configuration $((q,\mathrm{main}),\hat U,h)$ of $M'$ with $\hat U(n)=U_{n-h}$, the letter of $U$ at offset $n-h$ from the head; writing changes only the letter at offset $0$, and moving left or right shifts the offsets by one (Mathlib, `Turing.Tape.nth`, `Turing.Tape.nth_zero`, `Turing.Tape.write_nth`, `Turing.Tape.move_left_nth`, `Turing.Tape.move_right_nth`).
- The initial tape: the tape with $w$ from the head has, at offset $i\ge0$, the letter $w_i$ when $i<|w|$ and the blank when $i\ge|w|$, and the blank at every negative offset, also for the empty word (Mathlib, `Turing.Tape.mk₁`, `Turing.Tape.mk'_nth_nat`, `Turing.ListBlank.nth_mk`, `List.getI_eq_default`, `List.getI_nil`); so it corresponds to $T_w$ with head $0$.
- Rewriting the scanned letter leaves a tape unchanged: for the tape of $M'$, a function on $\mathbb Z$, updating at $h$ with its own value gives the same function (Mathlib, `Function.update_eq_self`); for the tape of $M$ the same holds (Mathlib, `Turing.Tape.write_self`).
- Induction on the number of steps of $M$, each simulated by one or two steps of $M'$ (plain text).

## Expansion

- Formalize the simulation and its halting equivalence.

## Sources

- The result is derived here.
