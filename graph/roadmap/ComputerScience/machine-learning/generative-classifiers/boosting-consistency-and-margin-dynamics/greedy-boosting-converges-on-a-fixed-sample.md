# Greedy boosting converges to the infimum of the empirical loss on every fixed sample

Greedy boosting with small steps drives the empirical loss of a fixed sample to its infimum over the span of the base functions, for every nonnegative, convex and differentiable loss. No bound on second derivatives or on second-order remainders is needed.

**Theorem.** Let $\mathcal X$ be a set, and let $\mathcal H$ be a nonempty class of functions $h:\mathcal X\to[-1,1]$ with $-h\in\mathcal H$ for every $h\in\mathcal H$. Let $n\ge1$, let $x_1,\dots,x_n\in\mathcal X$, and let $\phi_1,\dots,\phi_n:\mathbb R\to[0,\infty)$ be convex and differentiable; for example $\phi_i(u)=\phi(u,y_i)$ for a loss $\phi$ and labels $y_1,\dots,y_n$. For $F:\mathcal X\to\mathbb R$ put

$$
\hat A(F)=\frac1n\sum_{i=1}^n\phi_i(F(x_i)).
$$

Let $\epsilon_k\ge0$ and $\delta_k\ge0$ for $k\ge0$, with $\epsilon_k\to0$, $\sum_k\epsilon_k=\infty$ and $\sum_k\delta_k<\infty$. Let $F_0=0$, and for every $k\ge0$ let $F_{k+1}=F_k+\alpha_kh_k$ with $|\alpha_k|\le\epsilon_k$ and $h_k\in\mathcal H$ such that

$$
\hat A(F_{k+1})\le\inf_{|\alpha|\le\epsilon_k,\ h\in\mathcal H}\hat A(F_k+\alpha h)+\delta_k.
$$

Then $\hat A(F_k)$ converges to the infimum of $\hat A$ over the span of $\mathcal H$ as $k\to\infty$.

This result is derived here. It gives no rate and no error bound that is independent of the sample.

## Expansion

A good expansion separates three steps. Write $\partial_h\hat A(F)$ for the derivative of $t\mapsto\hat A(F+th)$ at $t=0$.

1. The losses $\hat A(F_k)$ converge, and the derivatives $\phi_i'$ are uniformly continuous near the values that occur.
2. The largest directional derivative $\sup_{h\in\mathcal H}|\partial_h\hat A(F_k)|$ tends to zero along a subsequence, because the steps have an infinite sum.
3. Along a further subsequence every $F_k(x_i)$ has a limit in $[-\infty,\infty]$, and convexity at these limits bounds $\hat A$ from below on the span.

## Depends on

None.

## Proof depends on

None.

## Related results

- [Zhang-Yu convergence and consistency of boosting with early stopping](boosting-early-stopping-convergence-and-consistency.md): with a summable bound on the second-order remainders there is also an error bound that does not depend on the sample.

## Sources

- T. Zhang and B. Yu, *Boosting with early stopping: convergence and consistency*, Annals of Statistics 33(4) (2005), Sections 3–4. <https://doi.org/10.1214/009053605000000255> For the setting only, greedy boosting with restricted steps; the result is derived here.
