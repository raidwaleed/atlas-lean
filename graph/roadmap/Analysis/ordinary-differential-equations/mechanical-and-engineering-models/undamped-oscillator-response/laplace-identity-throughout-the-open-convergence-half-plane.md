# Laplace identity for a driven oscillator on a right half-plane

Let $\omega>0$ and $M,a\ge 0$ be real. Suppose that $f\colon[0,\infty)\to\mathbb C$ is continuous and $|f(t)|\le M e^{at}$ for every $t\ge 0$. Let $x\colon[0,\infty)\to\mathbb C$ be a twice continuously differentiable solution of

$$
x''(t)+\omega^2 x(t)=f(t)\quad(t\ge 0),\qquad x(0)=x'(0)=0,
$$

with derivatives at zero taken from the right. Write $X$ and $F$ for the [one-sided Laplace transforms](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace.md) of $x$ and $f$, respectively.

For every complex $s$ with $\operatorname{Re}s>a$, both transforms converge absolutely and

$$
(s^2+\omega^2)X(s)=F(s),\qquad s^2+\omega^2\ne 0.
$$

Thus $X(s)=F(s)/(s^2+\omega^2)$ throughout this half-plane. The roots of $s^2+\omega^2$ are exactly $\pm i\omega$; they lie on the imaginary axis, outside the half-plane. No growth bound on the solution is assumed.

## Remarks

The source's claims beyond the statement above. The solution $x$ exists and is unique: see [Sine response and exponential bound for a driven oscillator](sine-response-and-exponential-bound-for-a-driven-oscillator.md).

## Proof sketch

Choose $b$ with $a<b<\operatorname{Re}s$. By the page on the sine response, $x$, $x'$ and $x''$ are bounded by $Ce^{bt}$ for one constant $C$. Also $|f(t)|\le Me^{at}$, and $\operatorname{Re}s$ is larger than $a$ and $b$, so the transforms of $f$, $x$, $x'$ and $x''$ [converge absolutely](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-convergent-of-norm-le-exp.md) at $s$. The rule for the [Laplace transform of a derivative](../../../harmonic-analysis/integral-transforms/laplace-transform/laplace-transform-of-a-derivative.md) therefore applies to $x$ and to $x'$, and with the zero initial values the transform of $x''$ at $s$ is $s^2X(s)$. Transforming the equation gives the identity, since the integral is linear. The two roots have real part $0\le a$.

## Related topics

- [Initial jets in the unilateral Laplace transform](../../../harmonic-analysis/integral-transforms/laplace-transform/initial-jets-in-the-unilateral-laplace-transform.md): higher derivatives with arbitrary initial values.

## Sources

- The identity on the whole stated half-plane under a growth bound on the forcing alone is derived here. For the transform rules and oscillator example: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, <https://www.jirka.org/diffyqs/diffyqs.pdf>, 6th ed., version 6.11 (May 18, 2026), §6.2.1, Table 6.2, p. 300, and §6.2.4, Example 6.2.3, p. 304 (not read; unverified).
