# Log-space many-one reductions are transitive

Log-space many-one reducibility is transitive: for any decision problems $L_1, L_2, L_3$, if $L_1$ is
log-space many-one reducible to $L_2$ and $L_2$ is log-space many-one reducible to $L_3$, then $L_1$ is
log-space many-one reducible to $L_3$.

See [Decision problems](../the-classes-p-np-and-conp/decision-problem.md) and
[Log-space many-one reductions](../time-and-space-complexity-classes/log-space-red.md) for the
notions used.

## Proof sketch

Let $f$ and $g$ be the two reductions, both
[log-space computable](../time-and-space-complexity-classes/log-space-computable.md). Then
$L_1(x)$ is true if and only if $L_3(g(f(x)))$ is true, so it remains to compute $g \circ f$ in
logarithmic space. Run a machine for $g$, and each time it reads a symbol of $f(x)$, compute that
symbol anew with a machine for $f$, with a counter for the position and without storing $f(x)$. By
the [configuration-count time bound](../containments-between-time-and-space-classes/runs-in-time-core-bound.md)
the run of the machine for $f$ on $x$, and hence the length of $f(x)$, is bounded by a polynomial in
$|x|$. So the counters and the work tapes of both machines use $O(\log(|x| + 2))$ cells. This sketch is
derived here.

The proof uses [Log-space computable functions](../time-and-space-complexity-classes/log-space-computable.md)
and [Halting space-bounded runs obey the configuration-count time bound](../containments-between-time-and-space-classes/runs-in-time-core-bound.md).

## Sources

- J. E. Savage, *Models of Computation: Exploring the Power of Computing*, Addison-Wesley, 1998 (author's electronic edition of 23 July 2008, <https://cs.brown.edu/people/jsavage/book/book.html>), Chapter 8, Definition 8.8.1 (p. 350) and Theorem 8.8.1 (pp. 350-351).
