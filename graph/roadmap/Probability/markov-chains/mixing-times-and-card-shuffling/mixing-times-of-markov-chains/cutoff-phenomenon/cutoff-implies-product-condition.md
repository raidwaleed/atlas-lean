# Total-variation cutoff and the Peres product condition

For finite irreducible aperiodic reversible chains, the spectral lower bound on mixing times shows that total-variation cutoff with centres that tend to infinity forces $t_{\mathrm{rel}} = o(t_{\mathrm{mix}})$.

Let $(P_n)$ be a sequence of finite irreducible aperiodic reversible Markov chains. Let $t_{\mathrm{rel}}^{(n)}$ be the relaxation time, the reciprocal of the absolute spectral gap, and for $\varepsilon>0$ let $t_{\mathrm{mix}}^{(n)}(\varepsilon)$ be the first time $k\ge0$ at which the largest total-variation distance to stationarity is at most $\varepsilon$; write $t_{\mathrm{mix}}^{(n)}=t_{\mathrm{mix}}^{(n)}(1/4)$. Each of these chains obeys, for every $\varepsilon>0$, the spectral lower bound

$$
t_{\mathrm{mix}}^{(n)}(\varepsilon) \ge \bigl(t_{\mathrm{rel}}^{(n)} - 1\bigr) \log\left(\frac{1}{2\varepsilon}\right).
$$

If the largest total-variation distances to stationarity of the chains exhibit cutoff, with centres that tend to infinity, then the sequence satisfies the Peres product condition.

## Depends on

- [Cutoff for a family of distance profiles](../has-cutoff.md)
- [Peres product condition for reversible finite Markov chains](peres-product-condition.md)

## Proof depends on

- [Peres product condition in terms of relaxation times](peres-product-condition-and-relaxation-times.md)
- [Relaxation time controls mixing: upper and lower bounds](../../mixing-time-bounds/spectral-bounds-on-mixing-times/relaxation-time-mixing-bounds.md)

## Sources

- D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed. (with contributions by E. L. Wilmer), American Mathematical Society (2017), [AMS](https://doi.org/10.1090/mbk/107), Chapter 12, and Chapter 18, Proposition 18.4.
