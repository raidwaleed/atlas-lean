# Binary-divergence tail bound for an empirical transition law

Let $E$ be a finite nonempty state set of size $m$, let $p$ be a probability law on $E$, and take $n$ independent samples with law $p$, where $n$ is a positive integer. Let $\hat p_n(x)$ be the fraction of samples equal to $x$ and write $p(B)=\sum_{x\in B}p(x)$ for $B\subseteq E$. For $u,v\in[0,1]$, let $D_{\mathrm B}(u\Vert v)=u\log(u/v)+(1-u)\log((1-u)/(1-v))$, with natural logarithms, zero-weight terms equal to zero, and a positive weight with zero denominator contributing $+\infty$. For $v\in[0,1]$ and $u\notin[0,1]$, set $D_{\mathrm B}(u\Vert v)=+\infty$, and take $\exp(-\infty)=0$. For every $\varepsilon>0$,

$$
\Pr\!\left[\sum_{x\in E}|\hat p_n(x)-p(x)|\ge\varepsilon\right]
\le (2^m-2)\exp\!\left(-n\min_{B\subseteq E}D_{\mathrm B}\bigl(p(B)+\varepsilon/2\Vert p(B)\bigr)\right).
$$

## Depends on

None.

## Proof depends on

- [L¹ distance as twice a one-sided excess](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/sum-abs-sub-eq-two-mul-sum-filter.md): for every probability law $q$ on $E$, with $q(B)=\sum_{x\in B}q(x)$, it gives $\sum_{x\in E}|q(x)-p(x)|=2\max_{B\subseteq E}\bigl(q(B)-p(B)\bigr)$, with the maximum at $B=\{x\in E:q(x)>p(x)\}$
- [One-sided Chernoff bound for an empirical transition subset](transition-subset-chernoff-bound.md)

## Related topics

- [Exponent factor for finite-state transition concentration](transition-concentration-factor.md): the factor in the exponent of the source's inequality (8), which follows from the bound here
- [L¹ deviation inequality for the empirical distribution](../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-le-empirical-l1-dist-le.md): the form with the exponent $-n\varepsilon^2/2$

## Sources

- T. Weissman, E. Ordentlich, G. Seroussi, S. Verdú and M. J. Weinberger, "Inequalities for the L1 Deviation of the Empirical Distribution", HP Laboratories Technical Report HPL-2003-97 (R.1), 2003, Theorem 2.1, equation (7), p. 3, and Section 4, equations (14)–(16), pp. 5–6; for the $\ell_1$ identity also Appendix A, equation (A.3), p. 9.
