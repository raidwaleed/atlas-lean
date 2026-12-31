# Reachable markings in a two-register semi-simulation

A Petri net can guess that a register is zero. If the guess is false, a second transition with the same letter can record the error without changing either register. Only the two register places can be unbounded.

Let $P$ be any deterministic [two-register Minsky program](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) on a finite set $Q$ of labels. Fix start and halt labels $s,h\in Q$, possibly equal. There is one instruction at each label except $h$, none at $h$, and all successors lie in $Q$. Start with any register values $m,n\in\mathbb N$.

Use the transition rules of the [marking-to-trace construction](marking-equivalence-reduces-to-trace-equivalence.md) with this program and input. Give each increment and each of the two branches of each test a distinct letter, even for branches with the same successor. Reserve one more letter $f$ for termination.

Form two ordinary [labeled Petri nets](labeled-net-pair-codes.md) $A$ and $B$. Each has two register places initially holding $m,n$ tokens and a control place $(q,b)$ for each $q\in Q$ and $b\in\{0,1\}$. Initially the only control token is at $(s,0)$. For each bit, an instruction step consumes the token at the current label and bit and puts one at the successor and resulting bit. Its letter is independent of the bit.

- An increment adds one token to the specified register. A positive branch takes one token from the tested register. Both preserve the bit.
- The ordinary zero branch leaves both registers and the bit unchanged, without testing anything. Another copy of this branch consumes and returns one token of the tested register and sets the bit to one. Both copies have the same letter and successor label.
- A step labeled $f$ removes the control token at $h$ without replacing it. It is available for either bit in $A$ and only for bit one in $B$.

All unmentioned weights are zero, all present arcs have weight one, and there are no other places or transitions.

Call a finite program run *relaxed* if it follows the instructions except that it may also take a zero branch at a positive value, leaving that value unchanged. Call such a step a *false zero*.

**Lemma.** In either net a word $w$ of instruction letters, possibly empty, is executable exactly when it spells a relaxed run from $(s,m,n)$. In that case the relaxed program run is unique, even if several firing sequences spell $w$. If it ends at $(q,u,v)$, the [markings reachable](../../../reachability-set-and-reachability-graph.md) by $w$ have register values $u,v$ and a single control token. Its possible locations are exactly $(q,0)$ and, if the run contains a false zero, also $(q,1)$.

After $f$ there is no control token and no further step. Thus at every reachable marking at most one token in total occupies the control places. Each is [bounded](../../../boundedness-and-safeness.md) by one, so at most two places in each net are unbounded.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Marking equivalence reduces to trace equivalence](marking-equivalence-reduces-to-trace-equivalence.md) for the transition rules only
- [Pair codes for trace and language equivalence of labeled Petri nets](labeled-net-pair-codes.md)
- [Reachability set and reachability graph](../../../reachability-set-and-reachability-graph.md)
- [Boundedness and safeness of Petri nets](../../../boundedness-and-safeness.md)

## Proof depends on

None.

## Sources

- Javier Esparza and Mogens Nielsen, *Decidability issues for Petri nets: a survey*, EIK 30(3), 1994, pp. 143–160, [arXiv:2411.01592v1](https://arxiv.org/abs/2411.01592v1), Section 2 (not read; unverified), for the net conventions.
- The marking characterization for arbitrary programs and initial values is derived here.
