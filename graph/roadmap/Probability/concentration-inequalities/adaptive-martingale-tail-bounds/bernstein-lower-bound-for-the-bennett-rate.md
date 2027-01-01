# Bernstein lower bound for the Bennett rate

Let $h(u) = (1 + u)\ln(1 + u) - u$ for real $u \ge 0$ (natural logarithm). Then for every $u \ge 0$,

$$
h(u) \ge \frac{u^2}{2(1 + u/3)}.
$$

This is the step from the first to the second bound in [Bennett's inequality and its Bernstein relaxation](bennett-inequality.md).

## Proof sketch

Both sides and their first derivatives are $0$ at $u = 0$. The second derivatives are $\frac{1}{1 + u}$ and $\frac{1}{(1 + u/3)^3}$, and $(1 + u/3)^3 \ge 1 + u$. Integrating twice from $0$ gives the bound. This proof is derived here.

## Sources

- J. A. Tropp, "Freedman's inequality for matrix martingales", [arXiv:1101.3039v1](https://arxiv.org/pdf/1101.3039v1#page=7), proof of Theorem 1.2, p. 7 (not read; unverified).
- G. Bennett, "Probability Inequalities for the Sum of Independent Random Variables", Journal of the American Statistical Association 57, 1962.
- D. A. Freedman, "On Tail Probabilities for Martingales", The Annals of Probability 3(1), 1975.
