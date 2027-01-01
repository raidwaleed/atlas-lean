# The result of live-variables analysis is the least solution of its constraints

Let a control-flow graph be given, and consider the constraints of [live-variables analysis](live-variables-analysis-as-a-least-fixed-point.md), one for each node. Let $L(v)$ be the set of variables that the analysis assigns to the node $v$.

1. The family $L$ is a solution: for every node $v$, the constraint of $v$ holds when each $[\![w]\!]$ is $L(w)$.
2. It is the least solution: if a family of sets $x(v)$ of variables satisfies the constraints of all nodes, then $L(v) \subseteq x(v)$ for every node $v$.

## Related results

- [The least fixed point of a monotone map on a complete lattice](../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-least-lfp.md)

## Sources

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, 2022, <https://cs.au.dk/~amoeller/spa/>, Section 5.4
