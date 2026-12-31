# An execution is not Zeno exactly if it jumps finitely often in bounded time

For an [infinite execution](infinite-and-zeno-executions.md) of a hybrid automaton with dwell durations $d_0, d_1, \dots$ the following are equivalent:

1. the execution is not Zeno;
2. for every $T \ge 0$ it makes only finitely many jumps at times in $[0, T]$;
3. it occupies a state at every time $t \ge 0$.

Let $\delta > 0$ and suppose that every two consecutive jumps are at least $\delta$ apart, that is, $d_i \ge \delta$ for all $i \ge 1$. Then these conditions hold, and for every $T \ge 0$ the number of jumps at times in $[0, T]$, including a jump at time $0$, is at most

$$
\lfloor T / \delta \rfloor + 1 .
$$

Equality holds for every $T$ if $d_0 = 0$ and $d_i = \delta$ for all $i \ge 1$.

## Depends on

- [Infinite and Zeno executions of a hybrid automaton](infinite-and-zeno-executions.md)
- [Hybrid automata and their executions](hybrid-automata-and-their-executions.md): the closed-invariant model, with a state at each dwell endpoint.
- [Closed order intervals](../../../../Order/intervals-and-graded-orders/intervals-as-sets/closed-order-intervals/closed-order-intervals.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Cardinality of a finite set](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/card.md)
- [Natural-valued floor and ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md): on the nonnegative input $T/\delta$ the natural floor agrees with the integer floor.

## Proof depends on

- [Last term of a sum over a range](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum-range-succ.md): $t_0=0$ and $t_{i+1}=t_i+d_i$ give $t_n=\sum_{i<n}d_i$.
- [Successor criterion for monotone sequences](../../../../Order/ordered-sets/monotone-functions-maxima-and-minima/monotone-sequences/monotone-nat-iff-le-succ.md): $d_i\ge 0$ makes $(t_i)$ nondecreasing.
- [The supremum of initial partial sums](../../../../Topology/infinite-sums/extended-nonnegative-series-as-suprema-of-partia/the-supremum-of-initial-partial-sums.md): the elapsed time is $\sup_n t_n$, possibly infinite.
- [Least upper bound of a subset](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md): the supremum is infinite exactly when no finite $T\ge0$ bounds every $t_n$.
- [Counting terms before the first strict crossing](../../../../Order/ordered-sets/monotone-functions-maxima-and-minima/monotone-sequences/counting-terms-before-the-first-strict-crossing.md): parts 1 and 2 compare finite jump counts with strict exceedance of $T$. The index in part 3 gives the count, including in the equality case.
- [The interval test for the integer floor](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/the-interval-test-for-the-integer-floor/statement.md): for $m=\lfloor T/\delta\rfloor$ one has $m\delta\le T<(m+1)\delta$.
- [Covering a half-open interval by consecutive steps](../../../../Order/intervals-and-graded-orders/intervals-as-sets/covering-a-half-open-interval-by-consecutive-ste/covering-a-half-open-interval-by-consecutive-ste.md): for $0<t\le t_N$ choose $i<N$ with $t_i<t\le t_{i+1}$; at zero use the initial state.
- [A dwell-time bound rules out Zeno executions](executions-with-half-open-domains/a-dwell-time-bound-rules-out-zeno-executions.md): parts 1 and 2 use only the interval endpoints. Apply the same estimate with $\tau_i=t_i$ and $\tau'_i=t_{i+1}$, without changing the automaton model.

## Expansion

Formalize the equivalence using the positive indices of $(t_j)$, so a jump
at time zero counts but the initial index does not. For the sharp bound use
$t_{j+1}=j\delta$ in the equality case. The first term strictly above $T$
then has index $\lfloor T/\delta\rfloor+2$.

## Sources

- ATLAS, [A dwell-time bound rules out Zeno executions](executions-with-half-open-domains/a-dwell-time-bound-rules-out-zeno-executions.md), for the bound under a dwell time. The equivalence is derived here.
