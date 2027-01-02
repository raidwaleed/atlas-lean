# Length of a hanging chain graph

Let $b$ be a real number and let $y:\mathbb R\to\mathbb R$ be a function. The length of the graph of $y$ over the interval from $0$ to $b$ is

$$
\ell[y]=\int_0^b\sqrt{1+y'(x)^2}\,dx.
$$

Here $y'(x)$ is the derivative of $y$ at $x$, taken to be $0$ at a point where $y$ is not differentiable. The integral is oriented from $0$ to $b$, and it is taken to be $0$ when the integrand is not integrable between $0$ and $b$.

See [Energy of a hanging chain graph](energy-and-length-of-a-hanging-chain-graph.md) for the energy of the same graph, and [Fixed-length problem for a hanging chain graph](fixed-length-problem-for-a-hanging-chain-graph.md) for the problem in which this length is prescribed.

## Remarks

Let $b>0$ and let $y$ be continuously differentiable on $[0,b]$, with one-sided derivatives at the endpoints. Then $\ell[y]$ is the [length](../../../../real-functions/multivariable-calculus/integration-in-several-variables/length-of-a-curve/curve-length-eq-integral-norm-deriv.md) of the plane curve $x\mapsto(x,y(x))$, $0\le x\le b$. For $0 < x < b$ its velocity has Euclidean norm $\sqrt{1+y'(x)^2}$, and the values of the integrand at the two end points do not change the integral. This is not part of the definition.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=314), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.3, Example 10.2.2, the length functional on p. 304.
