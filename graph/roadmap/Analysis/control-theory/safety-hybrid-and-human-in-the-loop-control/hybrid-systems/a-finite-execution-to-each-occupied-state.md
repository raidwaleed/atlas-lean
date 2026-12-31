# A finite execution to each occupied state

Fix an infinite execution of a closed-invariant hybrid automaton from $p$.
Write $d_i$ for the duration of the optional dwell in block $i$ and put
$t_0=0$, $t_{i+1}=t_i+d_i$. Let $i\ge 0$ and $t_i\le t\le t_{i+1}$.
Let $q$ be the state occupied at time $t$ in that dwell, using the starting
state of the block when the dwell is omitted.

There is a finite execution from $p$ to $q$ of duration exactly $t$.
It uses the first $i$ complete blocks followed by an optional final dwell
of duration $t-t_i$, with no jump from block $i$. Duration means the sum
of the dwell durations, counting an omitted dwell as zero.

## Depends on

- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md)
- [Infinite and Zeno executions of a hybrid automaton](infinite-and-zeno-executions.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md): sum the durations over the indices of the dwells.
- [Closed order intervals](../../../../Order/intervals-and-graded-orders/intervals-as-sets/closed-order-intervals/closed-order-intervals.md)

## Proof depends on

- [Definition of reflexive transitive closure](../../../../SetTheory/sets-functions-relations/binary-relations-as-sets-of-pairs/reflexive-transitive-closure/definition-of-reflexive-transitive-closure.md): take the chain of the first $i$ blocks, empty if $i=0$.
- [Sum over the empty range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-zero.md): the empty block prefix has duration zero.
- [Last term of a sum over a range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md): those blocks contribute $\sum_{j<i}d_j=t_i$.
- [Cutting a time step at a prescribed time](cutting-a-time-step-at-a-prescribed-time.md): use $u=t-t_i$ if the dwell is a time step. If the dwell is omitted, omit the final dwell too.

## Expansion

Use the block index witnessing occupation. At a jump time the states
before and after the jump can require different prefixes, even if several
jumps occur at that time.

## Sources

Derived from the definitions of [finite executions](hybrid-automata-and-their-executions.md)
and [occupation along an infinite execution](infinite-and-zeno-executions.md).
