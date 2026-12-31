# Driven continuum Kuramoto flow

Let $K,\Lambda,\Omega$ be real numbers and let $g$ be a probability density on $\mathbb R$. Put $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. A **state** is a probability measure on $\mathbb T\times\mathbb R$ whose second marginal is $g(\omega)\,d\omega$.

For a continuous $F:[0,\infty)\to\mathbb C$ let $X^F_t(\theta,\omega)$ be the solution of

$$
\dot x=(\omega-\Omega)+\operatorname{Im}\bigl(F(t)e^{-ix}\bigr),\qquad x(0)=\theta .
$$

The right side is the [phase velocity](velocity.md) under the forcing $F(t)$. It is Lipschitz in $x$ with constant $|F(t)|$, so the solution exists for all $t\ge0$, and it is defined on $\mathbb T$.

A **driven continuum Kuramoto flow** from the state $f_0$ is a family $(f_t)_{t\ge0}$ of states together with a continuous function $\eta:[0,\infty)\to\mathbb C$, the **order parameter**, such that for $F(t)=K\eta(t)+\Lambda$ and every $t\ge0$

$$
f_t\ \text{is the image of}\ f_0\ \text{under}\ (\theta,\omega)\mapsto\bigl(X^F_t(\theta,\omega),\omega\bigr),
\qquad
\eta(t)=\int_{\mathbb T\times\mathbb R}e^{i\theta}\,f_t(d\theta,d\omega).
$$

For $K>0$ and $\Lambda=\Omega=0$ this is the [continuum Kuramoto flow](../coupled-oscillators/continuum-kuramoto-flow.md). In general it describes a population with an external drive of strength $\Lambda$ and frequency $\Omega$, in the frame that rotates at $\Omega$.

## Depends on

- [Phase velocity](velocity.md)
- [Continuum Kuramoto flow and order parameter](../coupled-oscillators/continuum-kuramoto-flow.md)

## Proof depends on

None.

## Expansion

This is a definition; no further steps need pages.

## Sources

- E. Ott and T. M. Antonsen, Low dimensional behavior of large systems of globally coupled oscillators, Chaos 18 (2008), 037113, <https://arxiv.org/abs/0806.0004>, Section IV.b and Eq. (13), for the driven model (not read; unverified). The formulation with characteristics follows the page on the continuum Kuramoto flow.
