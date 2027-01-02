# Safety over a finite horizon follows from the finite executions

Let $H$ be a closed-invariant [hybrid automaton](hybrid-automata-and-their-executions.md), let $S$ be a set of its states, and let $T \ge 0$. The duration of a finite execution is the sum of the durations of its dwells. Suppose that every finite execution of duration at most $T$ from a state in $\mathrm{Init}$ ends in $S$.

Then every state that an [infinite execution](infinite-and-zeno-executions.md) from a state in $\mathrm{Init}$ occupies at a time $t \le T$ belongs to $S$. In particular, if the execution makes only finitely many jumps at times in $[0, T']$ for every $T' \ge 0$, or if its jumps have a dwell time $\delta > 0$, then it occupies at least one state at every time $t \in [0, T]$, and all of them are in $S$.

For a Zeno execution with elapsed time $Z < T$ the first statement holds too, but the execution occupies no state at the times in $(Z, T]$, so nothing is said about them. For this reason a statement about the whole horizon $[0, T]$ is made for executions with finitely many jumps in bounded time, or under a dwell-time hypothesis.

## Depends on

- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md), for finite executions
- [Infinite and Zeno executions of a hybrid automaton](infinite-and-zeno-executions.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md): sum the durations over the indices of the dwells.
- [Closed order intervals](../../../../Order/intervals-and-graded-orders/intervals-as-sets/closed-order-intervals/closed-order-intervals.md)

## Proof depends on

- [A finite execution to each occupied state](a-finite-execution-to-each-occupied-state.md): apply the finite-execution hypothesis separately to each state occupied at $t\le T$.
- [An execution is not Zeno exactly if it jumps finitely often in bounded time](finitely-many-jumps-in-bounded-time.md): use the implication from condition 2 to condition 3 and the conclusion under a positive dwell time.
- [Sum over the empty range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-zero.md): the empty block prefix has duration zero.
- [Last term of a sum over a range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md): each dwell ends at a partial sum of the durations.
- [The supremum of initial partial sums](../../../../Topology/infinite-sums/extended-nonnegative-series-as-suprema-of-partia/the-supremum-of-initial-partial-sums.md): the elapsed time $Z$ is the supremum of these partial sums.
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): every dwell endpoint is at most $Z$.

## Expansion

Formalize the finite prefix with its elapsed duration, not only its
endpoint. For a Zeno execution exclude occupation strictly after $Z$;
the safety argument at $Z$ itself applies whenever a block witnesses
occupation there.

## Sources

- ATLAS, [Hybrid automata and their executions](hybrid-automata-and-their-executions.md), for the definitions only. The main result is derived here.
