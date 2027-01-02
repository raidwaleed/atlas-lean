# Integral representation of the Lerch transcendent

Let $a > 0$ be a real number, let $z$ be a complex number with $|z| \le 1$, and let $s$ be a complex number with $\operatorname{Re} s > 0$ if $z \ne 1$ and with $\operatorname{Re} s > 1$ if $z = 1$. Then the series

$$
\Phi(z, s, a) = \sum_{n=0}^{\infty} \frac{z^n}{(n + a)^s}
$$

converges, where $z^0 = 1$ also for $z = 0$ and $(n + a)^s = e^{s \log(n + a)}$ with the real logarithm. The integral on the right-hand side of the next formula converges absolutely, and

$$
\Phi(z, s, a) = \frac{1}{\Gamma(s)} \int_0^{\infty} \frac{t^{s - 1} e^{-at}}{1 - z e^{-t}} \, dt .
$$

## Expansion

For each $n \ge 0$ the integral of $t^{s-1} e^{-(n + a)t}$ over $(0, \infty)$ is $\Gamma(s) (n + a)^{-s}$. Multiply by $z^n$ and add for $0 \le n \le N$: the sum is the integral in the statement minus $z^{N+1}$ times the integral of $t^{s-1} e^{-(N + 1 + a)t} / (1 - z e^{-t})$. If $z \ne 1$, then $|1 - z e^{-t}|$ is bounded below by a positive constant for $t > 0$; if $z = 1$, then $t / (1 - e^{-t})$ is at most $1 + t$. In both cases dominated convergence shows that the last integral tends to $0$ as $N \to \infty$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the handbook of Erdélyi and others for the integral representation of the function $\Phi(z, s, a)$, compare the statement and its conditions on $z$, $s$ and $a$ with it and give the place.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Lerch transcendent](../../../Biology/cancer-genomics/driver-mutations-in-a-two-type-branching-process/lerch-phi.md), defined there by the integral

## Sources

- A. Erdélyi, W. Magnus, F. Oberhettinger and F. G. Tricomi, *Higher Transcendental Functions*, Vol. I, McGraw-Hill, 1953 (not read; unverified).
