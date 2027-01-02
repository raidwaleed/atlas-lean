# Energy of a hanging chain graph

Let $g$ and $b$ be real numbers and let $y:\mathbb R\to\mathbb R$ be a function. The energy of the graph of $y$ over the interval from $0$ to $b$ is

$$
E[y]=g\int_0^b y(x)\sqrt{1+y'(x)^2}\,dx.
$$

Here $y'(x)$ is the derivative of $y$ at $x$, taken to be $0$ at a point where $y$ is not differentiable. The integral is oriented from $0$ to $b$, and it is taken to be $0$ when the integrand is not integrable between $0$ and $b$.

See [Length of a hanging chain graph](length-of-a-hanging-chain-graph.md) for the length of the same graph, and [Fixed-length problem for a hanging chain graph](fixed-length-problem-for-a-hanging-chain-graph.md) for the minimization of the energy at a prescribed length.

## Remarks

Let $b>0$ and $g>0$, and let $y$ be continuously differentiable on $[0,b]$, with one-sided derivatives at the endpoints. Then the integrand is bounded and is continuous on $(0,b)$, so the integral exists, and $E[y]$ depends only on the values of $y$ on $[0,b]$. It is the potential energy of a uniform chain of unit mass per unit length that hangs along the graph of $y$ between two anchors with horizontal coordinates $0$ and $b$, when the gravitational acceleration is constant, is directed downwards and has magnitude $g$, and the potential energy is counted from height $0$. This is not part of the definition.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=314), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.3, Example 10.2.2, the energy functional on p. 304.
