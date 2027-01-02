# Cutoff from a window around centres that tend to infinity

For $n=1,2,\dots$ let $P_n$ be the transition matrix of an irreducible aperiodic Markov chain on a nonempty finite set $S_n$, with stationary distribution $\pi_n$, and let

$$
d_n(k)=\max_{x\in S_n}\frac12\sum_{y\in S_n}|P_n^k(x,y)-\pi_n(y)|,\qquad k=0,1,2,\dots,
$$

be the largest total variation distance to stationarity after $k$ steps. Suppose that the sequence $(P_n)$ has [cutoff with window](aldous-diaconis-cutoff-window-and-product-condition.md) $(w_n)$ around $(t_n)$, for two sequences of real numbers $(t_n)$ and $(w_n)$, and that $t_n\to\infty$. Then the family $(d_n)$ exhibits [cutoff](../has-cutoff.md).
