# The method of conditional expectations on finite product spaces

Let $n \ge 0$ be an integer, let $A_1, \dots, A_n$ be finite sets and let $\mu_i$ be a probability measure on $A_i$. Put $\Omega = \prod_{i=1}^{n} A_i$ and $\mu = \bigotimes_i \mu_i$, and let $f : \Omega \to \mathbb{R}$. For $x \in \Omega$ and $0 \le k \le n$ let

$$
E_k(x) = \sum_{z \in \Omega} \mu(\{z\})\, f(x_1, \dots, x_k, z_{k+1}, \dots, z_n).
$$

This is the conditional expectation of $f$ given that the first $k$ coordinates are $x_1, \dots, x_k$, when that event has positive probability; the same formula is used when its probability is $0$. In particular $E_0(x) = \mathbb{E}_\mu[f]$ and $E_n(x) = f(x)$.

For each $i$ fix a finite list that contains every element of $A_i$. Start from any point of $\Omega$ and run through the coordinates $i = 1, \dots, n$ in this order. At step $i$, replace the $i$-th coordinate of the current point by the first element $a$ of the list for which $E_i$ of the changed point is largest. Let $x$ be the point after step $n$. Then:

1. for every $i$ and every $a \in A_i$, the value of $E_i$ at the point obtained from $x$ by changing its $i$-th coordinate to $a$ is at most $E_i(x)$;
2. $E_{k}(x) \le E_{k+1}(x)$ for $0 \le k \lt n$;
3. $f(x) \ge \mathbb{E}_\mu[f]$.

For the computation of $x$ in polynomial time see [Method of conditional expectations in polynomial time](method-of-conditional-expectations-in-polynomial-time.md).

## Proof sketch

The value $E_{k}(x)$ is the average of the values of $E_{k+1}$ at the points obtained from $x$ by changing the coordinate $k+1$ to $a$, with weights $\mu_{k+1}(\{a\})$. So $E_k(x)$ is at most the largest of these values. As $E_{k+1}$ depends only on the first $k+1$ coordinates, later steps do not change it, and the choice at step $k+1$ is still a largest one for the final point.

## Sources

- N. Alon and J. H. Spencer, "The Probabilistic Method", 4th ed., Wiley, 2016.
- P. Raghavan, "Probabilistic Construction of Deterministic Algorithms: Approximating Packing Integer Programs", Journal of Computer and System Sciences 37(2), 1988.
