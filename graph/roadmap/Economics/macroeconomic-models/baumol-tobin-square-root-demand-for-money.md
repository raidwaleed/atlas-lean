# Baumol–Tobin square-root demand for money

At time $0$ a person has an income $Y > 0$ in an account that pays interest at the rate $i > 0$, and spends it in cash at a constant rate over the period $[0, 1]$. The person makes $n \ge 1$ withdrawals, at times $0 = t_1 < t_2 < \dots < t_n < 1$, each at a cost $b > 0$; put $t_{n+1} = 1$. The withdrawal at time $t_k$ is the amount $Y (t_{k+1} - t_k)$ that is spent before the next one. If $M$ is the average amount of cash held over the period, the total cost of the withdrawals and of the interest forgone is $b n + i M$.

For a given number $n$ of withdrawals, this cost is least exactly when they are equally spaced, that is $t_k = (k - 1) / n$. Then

$$
M = \frac{Y}{2n}, \qquad \text{with cost} \qquad K(n) = b n + \frac{i Y}{2 n} .
$$

Over all real numbers $n > 0$, the function $K$ has exactly one minimiser $n^*$, and the corresponding average cash $M^* = Y / (2 n^*)$ is the *square-root demand for money*:

$$
n^* = \sqrt{\frac{i Y}{2 b}}, \qquad M^* = \sqrt{\frac{b Y}{2 i}} .
$$

Over the integers $n \ge 1$, $K$ is least at one or both of the two integers next to $n^*$ if $n^* > 1$ is not an integer, at $n^*$ if it is an integer, and at $1$ if $n^* < 1$.

## Remarks

As a function of the interval $T = 1/n$ between withdrawals, the cost $K$ has the form of the average cost on the page [The optimal order interval and the economic order quantity](../inventory-transport-and-spatial-models/economic-order-quantity/optimal-order-interval-and-economic-order-quantity.md), with setup cost $b$, holding cost rate $i$ and demand rate $Y$.

## Expansion

The average amount of cash is $M = \frac{Y}{2} \sum_{k=1}^n (t_{k+1} - t_k)^2$. The $n$ gaps add up to $1$, so by the Cauchy–Schwarz inequality the sum of their squares is at least $1/n$, with equality only for equal gaps. The function $K$ is strictly convex on $(0, \infty)$ and its derivative $b - i Y / (2 n^2)$ vanishes at $n^*$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the articles of Baumol and of Tobin for the square-root formula, for the equal spacing of the withdrawals and for the integer number of withdrawals, compare the statement with them and give the places.

## Depends on

- [Real square root](../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- W. J. Baumol, "The transactions demand for cash: an inventory theoretic approach", *Quarterly Journal of Economics* 66(4), 1952, 545–556 (not read; unverified).
- J. Tobin, "The interest-elasticity of transactions demand for cash", *Review of Economics and Statistics* 38(3), 1956, 241–247 (not read; unverified).
