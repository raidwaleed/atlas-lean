# Fixed-length problem for a hanging chain graph

Let $g,b,A,B,L$ be real numbers. Call a function $z:\mathbb R\to\mathbb R$ admissible when it is continuously differentiable on $[0,b]$, with one-sided derivatives at the endpoints, and satisfies

$$
z(0)=A,\qquad z(b)=B,\qquad \ell[z]=L,
$$

where $\ell[z]$ is the [length](length-of-a-hanging-chain-graph.md) of the graph of $z$ over the interval from $0$ to $b$. A function $y:\mathbb R\to\mathbb R$ is called a solution of the fixed-length problem when it is admissible and

$$
E[y]\le E[z]\qquad\text{for every admissible }z,
$$

where $E$ is the [energy](energy-and-length-of-a-hanging-chain-graph.md) with the constants $g$ and $b$. When $b\le0$ the condition of continuous differentiability on $[0,b]$ is void.

See [First integral for a length-constrained chain](first-integral-for-a-length-constrained-chain.md) and [Hyperbolic cosine profile of a stationary chain](hyperbolic-cosine-profile-of-a-stationary-chain.md) for constrained extrema of the energy.

## Remarks

The problem is posed for $b>0$ and $g>0$: the numbers $A$ and $B$ are the heights of the two anchors of a uniform chain, and $L$ is the length of the chain. For $b>0$ only the values of a function on $[0,b]$ matter, so a solution may be changed freely outside $[0,b]$. The definition specifies the problem and does not assert that a solution exists. This is not part of the definition.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=314), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.3, Example 10.2.2, the energy and length functionals on p. 304.
