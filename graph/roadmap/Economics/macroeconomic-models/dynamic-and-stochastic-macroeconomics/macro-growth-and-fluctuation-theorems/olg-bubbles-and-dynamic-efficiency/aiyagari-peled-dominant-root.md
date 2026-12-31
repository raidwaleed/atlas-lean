# Aiyagari-Peled dominant root criterion

In stationary stochastic overlapping-generations economies with finitely many states, a stationary equilibrium is Pareto optimal exactly when the dominant root of the matrix of one-period Arrow security prices is at most one, extending the deterministic interest-versus-growth test.

**Setting.** A Markov state $s$ takes values in $S=\{1,\dots,k\}$ with a strictly positive transition matrix $\Pi=(\pi(s,s'))$. Population is constant; each generation has a representative consumer living two periods with state-dependent endowments and expected utility $u(c_y)+\mathbb{E}[v(c_o)]$, with $u,v$ smooth, strictly increasing and strictly concave. The young trade complete one-period Arrow securities, which pay off in the next period, when they are old. In an interior stationary equilibrium the allocation depends on the current state, and the price at $s$ of one unit of the good next period in state $s'$ is

$$
q(s,s')=\pi(s,s')\,\frac{v'\big(c_o(s,s')\big)}{u'\big(c_y(s)\big)}>0 .
$$

Let $\rho(Q)$ be the Perron-Frobenius root of $Q=(q(s,s'))$. Optimality is conditional Pareto optimality, treating generations born in different states as different agents.

**Theorem (Aiyagari and Peled 1991).** An interior stationary equilibrium is conditionally Pareto optimal if and only if $\rho(Q)\le1$. Moreover, under the source's endowment and interiority hypotheses, optimal stationary equilibria exist, supported by a suitable stationary intergenerational transfer (money) scheme.

One such scheme can be written down. Suppose that the endowments of the young and of the old at each date depend only on the current state, let $Y(s)$ be their sum, and let $0<c_y(s)<Y(s)$ solve $u'(c_y(s))=v'(Y(s)-c_y(s))$ in every state $s$. In state $s$ transfer the endowment of the young minus $c_y(s)$ from the young to the old; this amount may be negative. Then there is a stationary equilibrium without trade, with $c_o(s,s')=Y(s')-c_y(s')$, and it is conditionally Pareto optimal. These are balanced transfers. Whether a positive stock of money can carry them out is another question.

## Expansion

- Since $Q$ is strictly positive it has a positive Perron eigenvector $z$ with $Qz=\rho(Q)z$.
- Weight state-contingent transfers by $z$ to reduce the stochastic problem to a deterministic chain whose interest factor is $1/\rho(Q)$.
- Apply the deterministic optimality criterion: improvements exist iff the implied interest factor is below the growth factor $1$, i.e. iff $\rho(Q)>1$.
- For the scheme above, $q(s,s')=\pi(s,s')\,u'(c_y(s'))/u'(c_y(s))$. At these prices the first-order conditions hold without trade, so by concavity no trade is optimal. The matrix $Q$ is similar to $\Pi$, hence $\rho(Q)=1$.

## Depends on

None.

## Proof depends on

- [Balasko-Shell Pareto optimality criterion in OLG](balasko-shell-olg-optimality.md)

## Sources

- [Aiyagari and Peled (1991), Dominant root characterization of Pareto optimality and the existence of optimal equilibria in stochastic overlapping generations models, Journal of Economic Theory 54(1), 69-83](https://doi.org/10.1016/0022-0531(91)90105-d)
