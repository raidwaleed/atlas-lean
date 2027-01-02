# Cutoff window for a sequence of finite Markov chains

For $n=1,2,\dots$ let $P_n$ be the transition matrix of an irreducible aperiodic Markov chain on a nonempty finite set $S_n$, with stationary distribution $\pi_n$, and let

$$
d_n(k)=\max_{x\in S_n}\frac12\sum_{y\in S_n}|P_n^k(x,y)-\pi_n(y)|,\qquad k=0,1,2,\dots,
$$

be the largest total variation distance to stationarity after $k$ steps. Let $(t_n)$ and $(w_n)$ be sequences of real numbers. The sequence $(P_n)$ is said to have **cutoff with window** $(w_n)$ around $(t_n)$ when $w_n=o(t_n)$, that is, for every $\varepsilon>0$ the inequality $|w_n|\le\varepsilon|t_n|$ holds for all large $n$, and

$$
\lim_{c\to+\infty}\limsup_{n\to\infty}d_n\bigl(\lceil t_n+cw_n\rceil\bigr)=0,\qquad
\lim_{c\to-\infty}\liminf_{n\to\infty}d_n\bigl(\lfloor t_n+cw_n\rfloor\bigr)=1.
$$

Here $c$ is real, and a negative value of a ceiling or floor is replaced by $0$.

See [Cutoff from a window around centres that tend to infinity](cutoff-from-a-window-with-divergent-centres.md) for the relation to [cutoff for a family of distance profiles](../has-cutoff.md), and [Peres product condition for reversible finite Markov chains](peres-product-condition.md) for a condition on spectral gaps and mixing times.

## Remarks

The centres $t_n$ are not required to tend to infinity. This is not part of the definition.

The window $(w_n)$ quantifies the sharpness of total-variation cutoff for finite Markov chains: for every $\varepsilon\in(0,1)$ there is $c>0$ such that, for all large $n$, the distance $d_n$ is at least $1-\varepsilon$ at the time $\lfloor t_n-cw_n\rfloor$ and at most $\varepsilon$ at the time $\lceil t_n+cw_n\rceil$, with negative values replaced by $0$. For reversible chains, the Peres product condition $t_{\mathrm{rel}}^{(n)}=o(t_{\mathrm{mix}}^{(n)})$ is a necessary condition for cutoff with centres that tend to infinity, see [Total-variation cutoff and the Peres product condition](cutoff-implies-product-condition.md). This is not part of the definition.

## Sources

- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed. (with contributions by E. L. Wilmer), American Mathematical Society (2017), [AMS](https://doi.org/10.1090/mbk/107), Chapter 18, Section 18.1.
- D. Aldous and P. Diaconis, *Shuffling cards and stopping times*, Amer. Math. Monthly 93 (1986), 333–348, [DOI](https://doi.org/10.1080/00029890.1986.11971821).
