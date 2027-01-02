# Absolute convergence of a complex product to a given limit

Let $(a_n)_{n\ge1}$ be a sequence of complex numbers and let $L\in\mathbb C$. The infinite product of the factors $1+a_n$ **converges absolutely to $L$** when the following two conditions both hold:

- the partial products $\prod_{n=1}^N(1+a_n)$ tend to $L$ in $\mathbb C$ as $N\to\infty$;
- the real products $\prod_{n=1}^N(1+|a_n|)$ have a finite limit as $N\to\infty$.

The value $L=0$ is allowed. The limit in the second condition need not be equal to $L$.

See [Convergence of a complex product](convergence-of-a-complex-product.md) for the first condition alone, and [Absolute convergence of a complex product](absolute-convergence-of-a-complex-product.md) for the second condition alone.

## Remarks

For $a_1=-1$ and $a_n=0$ for $n\ge2$ the product converges absolutely to $0$: for every $N\ge1$ the partial product is $0$, and the product of the factors $1+|a_n|$ is $2$. This is not part of the definition.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=195), v1.10 (November 5, 2026), §8.1, Definition 8.1.1, p. 195, the zero-limit convention on pp. 195–196, and the paragraph immediately before Proposition 8.1.4, p. 197.
