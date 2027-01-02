# Peres product condition for reversible finite Markov chains

For $n=1,2,\dots$ let $P_n$ be the transition matrix of an irreducible aperiodic Markov chain on a nonempty finite set $S_n$, with stationary distribution $\pi_n$, and let

$$
d_n(k)=\max_{x\in S_n}\frac12\sum_{y\in S_n}|P_n^k(x,y)-\pi_n(y)|,\qquad k=0,1,2,\dots,
$$

be the largest total variation distance to stationarity after $k$ steps. Let $t_{\mathrm{mix}}^{(n)}=\min\{k\ge0:d_n(k)\le1/4\}$ be the mixing time. Let

$$
\gamma_n=1-\lambda_n,\qquad
\lambda_n=\sup_f\frac{\bigl|\sum_x\pi_n(x)f(x)\,(P_nf)(x)\bigr|}{\sum_x\pi_n(x)f(x)^2},
$$

be the absolute spectral gap, where $f$ runs over the nonzero functions $S_n\to\mathbb R$ with $\sum_x\pi_n(x)f(x)=0$, and $\lambda_n=0$ if $S_n$ has one point; here $(P_nf)(x)=\sum_yP_n(x,y)f(y)$. The sequence $(P_n)$ is said to satisfy the **Peres product condition** when

- every chain is reversible, $\pi_n(x)P_n(x,y)=\pi_n(y)P_n(y,x)$ for all $x,y\in S_n$;
- $\gamma_n>0$ for every $n$;
- $\gamma_n\,t_{\mathrm{mix}}^{(n)}\to\infty$ as $n\to\infty$.

See [Peres product condition in terms of relaxation times](peres-product-condition-and-relaxation-times.md) for an equivalent form, and [Cutoff window for a sequence of finite Markov chains](aldous-diaconis-cutoff-window-and-product-condition.md).

## Remarks

For an irreducible aperiodic reversible chain on a finite set, the second condition holds automatically. This is not part of the definition.

## Sources

- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed. (with contributions by E. L. Wilmer), American Mathematical Society (2017), [AMS](https://doi.org/10.1090/mbk/107), Chapter 18, Section 18.1.
