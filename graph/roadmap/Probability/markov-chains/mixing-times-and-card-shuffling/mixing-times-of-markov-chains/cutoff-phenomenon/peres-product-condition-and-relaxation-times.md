# Peres product condition in terms of relaxation times

For $n=1,2,\dots$ let $P_n$ be the transition matrix of an irreducible aperiodic Markov chain on a nonempty finite set $S_n$, with stationary distribution $\pi_n$, and let

$$
d_n(k)=\max_{x\in S_n}\frac12\sum_{y\in S_n}|P_n^k(x,y)-\pi_n(y)|,\qquad k=0,1,2,\dots,
$$

be the largest total variation distance to stationarity after $k$ steps. Let $t_{\mathrm{mix}}^{(n)}=\min\{k\ge0:d_n(k)\le1/4\}$ be the mixing time. Suppose that every chain is reversible, $\pi_n(x)P_n(x,y)=\pi_n(y)P_n(y,x)$ for all $x,y\in S_n$, and that its absolute spectral gap $\gamma_n$, defined as for the [Peres product condition](peres-product-condition.md), is positive. Let $t_{\mathrm{rel}}^{(n)}=1/\gamma_n$ be the relaxation time. Then the sequence $(P_n)$ satisfies the Peres product condition if and only if $t_{\mathrm{rel}}^{(n)}=o(t_{\mathrm{mix}}^{(n)})$, that is, for every $\varepsilon>0$ the inequality $t_{\mathrm{rel}}^{(n)}\le\varepsilon\,t_{\mathrm{mix}}^{(n)}$ holds for all large $n$.
