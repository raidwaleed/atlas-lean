# Weak-type bound for martingale transforms

Let $(\mathcal F_n)_{n\ge0}$ be a filtration on a probability space, and let $f=(f_n)_{n\ge0}$ be a real-valued [martingale](../martingales-submartingales-and-supermartingales/martingale.md) with respect to it such that $\|f\|_1:=\sup_{n\ge0}E|f_n|<\infty$. Let $v_0$ be an $\mathcal F_0$-measurable real random variable, let $(v_n)_{n\ge1}$ be a [predictable sequence](../martingales-submartingales-and-supermartingales/predictable-sequence.md), and suppose that $|v_n|\le1$ for every $n\ge0$. Put

$$g_n=v_0f_0+\sum_{k=1}^nv_k(f_k-f_{k-1}),\qquad n\ge0.$$

Then for every real $\lambda>0$

$$\lambda\,P\Big(\sup_{n\ge0}|g_n|>\lambda\Big)\le14\,\|f\|_1.$$

## Expansion

Write $f=a+b+d$ as in Gundy's decomposition at the level $\lambda$. Then $g$ is almost surely the sum of the transforms of $a$, $b$ and $d$ by the same sequence $(v_n)$, so if $\sup_n|g_n|>\lambda$, then, outside a null set, one of three events occurs.

- Some $a_n$ is not $0$. This has probability at most $2\|f\|_1/\lambda$.
- The transform of $b$ exceeds $\lambda/2$ in absolute value at some time. It is at most $|b_0|+\sum_{n\ge1}|b_n-b_{n-1}|$ in absolute value, so by Markov's inequality the probability is at most $4\|f\|_1/\lambda$.
- The transform $h$ of $d$ exceeds $\lambda/2$ in absolute value at some time. The increments of $d$ are orthogonal in $L^2$, and so are those of $h$, hence $E h_n^2\le E d_n^2\le2\lambda E|d_n|\le2\lambda\|f\|_1$. The maximal inequality for the submartingale $(h_n^2)$ gives the bound $8\|f\|_1/\lambda$ for the probability that $\max_{k\le n}|h_k|>\lambda/2$, for each $n$, and then for the event over all times.

The sum of the three bounds is $14\|f\|_1/\lambda$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Burkholder's article for the weak-type bound for transforms of $L^1$-bounded martingales, compare the statement and the constant with it and give the place.

## Depends on

- [Martingales, submartingales and supermartingales](../martingales-submartingales-and-supermartingales/martingale.md)
- [Predictable sequence](../martingales-submartingales-and-supermartingales/predictable-sequence.md)

## Proof depends on

- [Gundy's decomposition of an $L^1$-bounded martingale](gundy-decomposition.md)
- [Orthogonality of martingale increments](../square-integrable-martingales/integral-sub-mul-eq-zero.md)
- [Convex functions of martingales are submartingales](../convex-functions-of-martingales/submartingale-comp-convex.md)
- [Doob's maximal inequality for nonnegative submartingales](../doob-s-lp-maximal-inequality/maximal-ineq.md)

## Sources

- D. L. Burkholder, "Martingale transforms", *Annals of Mathematical Statistics* 37 (1966), 1494–1504 (not read; unverified).
