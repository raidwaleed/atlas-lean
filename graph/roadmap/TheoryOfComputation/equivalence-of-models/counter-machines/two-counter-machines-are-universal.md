# Two-counter machines are universal

For every Turing machine $M$ there is a machine with two counters (registers over $\mathbb{N}$ with increment, decrement and test for zero) that, started with both counters at $0$, halts if and only if $M$ halts on the blank tape; more generally every partial computable function $f$ is computed by a two-counter machine that maps the counter value $2^x$ to $2^{f(x)}$. Consequently the halting problem for two-counter machines started with zero counters is undecidable.

## Proof sketch

One proof has two steps:

- Register machines compute exactly the partial recursive functions.
- Simulate $k$ counters with values $a_1,\ldots,a_k$ by storing $2^{a_1}3^{a_2}\cdots p_k^{a_k}$ in one counter and using the other as scratch space, where $p_i$ is the $i$-th prime, with each operation implemented by multiplication and division loops (divisibility by $p_i$ tests whether $a_i>0$).

## Sources

- M. L. Minsky, *Computation: Finite and Infinite Machines*, Prentice-Hall, 1967
- M. L. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing machines", *Annals of Mathematics* 74(3):437–455, 1961
