# Uniform tails of factorial series after an index shift

Let $m,N$ be nonnegative integers and $R\ge0$ real. The series $\sum_{n\ge0}z^n/(n+m)!$ converges absolutely and uniformly for $|z|\le R$. The maximum modulus of its tail starting at $N$ is attained at the real point $R$ and satisfies

$$
\max_{|z|\le R}\left|\sum_{n=N}^{\infty}\frac{z^n}{(n+m)!}\right|
=\sum_{n=N}^{\infty}\frac{R^n}{(n+m)!}
\le \frac{R^N e^R}{(N+m)!}.
$$

Use $R^0=1$ also at $R=0$.

## Proof sketch

Absolute convergence means summability of the termwise moduli. Uniform convergence on the disc means that the supremum of the absolute error of the partial sums there tends to zero. The factorial is the product of the positive integers up to its argument, with $0!=1$.

For nonnegative integers $a,b$ one has $(a+b)!\ge a!\,b!$, by comparing the last $b$ factors with $1,\ldots,b$. Write the tail index as $N+j$ and use this with $a=N+m$ and $b=j$. For $|z|\le R$ it gives

$$
\left|\frac{z^{N+j}}{(N+j+m)!}\right|\le\frac{R^{N+j}}{(N+j+m)!}\le\frac{R^N}{(N+m)!}\cdot\frac{R^j}{j!}.
$$

By the [power series of the exponential function](../../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md), the right sides have the sum $R^Ne^R/(N+m)!$ over $j\ge0$. This is the last bound of the statement. For $N=0$ the right sides do not depend on $z$, so the series converges absolutely, and uniformly for $|z|\le R$ by the [Weierstrass bound](../../../../../sequences-and-series/convergence/uniform-convergence/uniform-convergence-from-a-summable-majorant/the-weierstrass-bound-for-an-indexed-family.md).

The modulus of an absolutely convergent sum is at most the sum of the moduli. So the modulus of the tail is at most $\sum_{n\ge N}R^n/(n+m)!$ on the disc. At $z=R$ all terms are nonnegative real numbers, so the modulus of the tail is equal to this sum, and the maximum is attained there. For $R=0$ the disc is the point $0$, and the argument holds with $R^0=1$.

## Sources

- Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in Complex Analysis*, edition 1.6, for the exponential divided difference. The uniform estimate for general shifts is derived here.
