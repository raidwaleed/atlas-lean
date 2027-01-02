# Sine response and exponential bound for a driven oscillator

Let $\omega>0$ and $M,a\ge 0$ be real. Suppose that $f\colon[0,\infty)\to\mathbb C$ is continuous and satisfies $|f(t)|\le M e^{at}$ for every $t\ge 0$.

There is a unique twice continuously differentiable function $x\colon[0,\infty)\to\mathbb C$ satisfying

$$
x''(t)+\omega^2 x(t)=f(t)\quad(t\ge 0),\qquad x(0)=x'(0)=0,
$$

where the derivatives at zero are taken from the right. Its displacement is

$$
x(t)=\frac{1}{\omega}\int_0^t \sin\bigl(\omega(t-u)\bigr)f(u)\,du \qquad (t\ge 0).
$$

For every real $b>a$ there is a constant $C\ge 0$ such that, for every $t\ge 0$,

$$
\max\{|x(t)|,|x'(t)|,|x''(t)|\}\le C e^{bt}.
$$

## Proof sketch

For a solution $x$ and a fixed $t\ge 0$, the function $u\mapsto \omega\cos(\omega(t-u))\,x(u)+\sin(\omega(t-u))\,x'(u)$ has derivative $\sin(\omega(t-u))f(u)$. Integrating from $0$ to $t$ gives the formula for $x(t)$, and so uniqueness. In the same way $x'(t)=\int_0^t\cos(\omega(t-u))f(u)\,du$. Conversely, the formula defines a solution.

Both integrals have absolute value at most $tMe^{at}$, and $(b-a)t\le e^{(b-a)t}$, so they are at most $\frac{M}{b-a}e^{bt}$. This bounds $x$ and $x'$, and $x''=f-\omega^2x$ gives the bound for $x''$.

## Sources

- The solution formula, uniqueness and growth estimate are derived here. For the transform context only: Jiří Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*, <https://www.jirka.org/diffyqs/diffyqs.pdf>, 6th ed., version 6.11 (May 18, 2026), §6.2.1, Table 6.2, p. 300, and §6.2.4, Example 6.2.3, p. 304 (not read; unverified).
