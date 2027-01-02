# Logarithmic growth of the $L^1$ norm of the Dirichlet kernel

For an integer $N \ge 0$ let $D_N(t) = \sum_{k=-N}^{N} e^{ikt}$ for $t \in \mathbb{R}$, and let

$$L_N = \frac{1}{2\pi} \int_{-\pi}^{\pi} |D_N(t)|\,dt.$$

There is a constant $C$ such that

$$\Big|L_N - \frac{4}{\pi^2} \log N\Big| \le C \qquad \text{for every integer } N \ge 1.$$

In particular $L_N/\log N \to 4/\pi^2$ as $N \to \infty$.

See [Norm of the Fourier partial sum functional at zero](regularity-and-divergence-of-fourier-sums/norm-of-fourier-summation-at-zero.md) for $L_N$ as the norm of a linear functional on the continuous $2\pi$-periodic functions.

## Expansion

In this proof $O(1)$ stands for a quantity that is bounded for all integers $N \ge 1$. Since $|D_N|$ is even, the sine quotient for $D_N$ gives

$$L_N = \frac{1}{\pi} \int_0^{\pi} \frac{|\sin((N + \frac12)\,t)|}{\sin(t/2)}\,dt.$$

The function $1/\sin(t/2) - 2/t$ is continuous on $(0, \pi]$ and tends to $0$ as $t \to 0$, so it is bounded there. Hence, with the substitution $v = (N + \frac12)\,t$,

$$L_N = \frac{2}{\pi} \int_0^{\pi} \frac{|\sin((N + \frac12)\,t)|}{t}\,dt + O(1) = \frac{2}{\pi} \int_0^{(N + 1/2)\pi} \frac{|\sin v|}{v}\,dv + O(1).$$

Because $|\sin v| \le v$ for $v \ge 0$, the part of the last integral over $[0, \pi]$ is at most $\pi$. The part over $[N\pi, (N + \frac12)\pi]$ is at most $\frac{\pi}{2} \cdot \frac{1}{N\pi} \le \frac12$. For an integer $k \ge 1$ the integral of $|\sin v|$ over $[k\pi, (k+1)\pi]$ is $2$, so

$$\frac{2}{(k+1)\pi} \le \int_{k\pi}^{(k+1)\pi} \frac{|\sin v|}{v}\,dv \le \frac{2}{k\pi}.$$

Let $H_N = \sum_{k=1}^{N} 1/k$. Summed over $1 \le k \le N - 1$ (an empty sum for $N = 1$), the lower bounds give $\frac{2}{\pi}(H_N - 1)$ and the upper bounds give $\frac{2}{\pi}(H_N - \frac1N)$. So

$$\int_0^{(N + 1/2)\pi} \frac{|\sin v|}{v}\,dv = \frac{2}{\pi}\,H_N + O(1) = \frac{2}{\pi} \log N + O(1),$$

because $H_N - \log N$ is bounded for $N \ge 1$. Multiplication by $2/\pi$ gives $L_N = \frac{4}{\pi^2} \log N + O(1)$. This proof is not part of the statement.

- Source-check: look in Zygmund's book for the asymptotic formula for the Lebesgue constants of Fourier series, compare the statement with it and give the place.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Values of the Dirichlet kernel on the whole circle](dirichlet-kernel-on-the-whole-circle.md)
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md)
- [Explicit harmonic error bound at integers](../../../../NumberTheory/special-numbers/harmonic-numbers/harmonic-numbers-and-the-euler-mascheroni-consta/abs-harmonic-sub-log-sub-euler-mascheron.md): $H_N - \log N$ is bounded for $N \ge 1$.

## Sources

- A. Zygmund, *Trigonometric Series*, 2nd ed., Volume I, Cambridge University Press, 1959 (not read; unverified).

## Related topics

- [The Dirichlet kernels have divergent $L^1$ norms and bounded Fourier coefficients](../fourier-coefficients/riemann-lebesgue-lemma/dirichlet-kernels-test-the-circle-coefficient-norm.md)
