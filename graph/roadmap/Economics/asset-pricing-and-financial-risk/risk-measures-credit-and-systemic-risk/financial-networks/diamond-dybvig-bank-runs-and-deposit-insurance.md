# Diamond–Dybvig bank runs and deposit insurance

A continuum of depositors of total mass $1$ deposits one unit each in a bank at date $0$. Each unit that the bank holds yields $1$ if it is liquidated at date $1$, and $R > 1$ at date $2$ otherwise. A fraction $\lambda \in (0, 1)$ of the depositors is impatient and always withdraws at date $1$. The other depositors are patient: each of them either withdraws at date $1$ or waits until date $2$, and maximises the expected value of $u(c)$, where $c$ is the amount received and $u \colon [0, \infty) \to \mathbb{R}$ is strictly increasing. The bank promises $r$ units to a depositor who withdraws at date $1$, where

$$
1 < r < \frac{R}{1 + \lambda (R - 1)} .
$$

Let $f \in [\lambda, 1]$ be the fraction of all depositors who withdraw at date $1$.

- If $f r \le 1$, each depositor who withdraws receives $r$, and each one who waits receives $R (1 - f r) / (1 - f)$.
- If $f r > 1$, withdrawals are served in random order until the bank is empty: each depositor who withdraws receives $r$ with probability $1 / (f r)$ and $0$ otherwise, and a depositor who waits receives $0$.

An *equilibrium* is a choice for every patient depositor that is optimal given the fraction $f$ that results from all choices; one depositor alone does not change $f$. Then:

1. It is an equilibrium that all patient depositors wait, and it is also an equilibrium, a *bank run*, that all of them withdraw.
2. Suppose that, instead of the payments in the order of arrival, deposit insurance gives each depositor who withdraws the same net amount, paid by a tax on the withdrawals at date $1$ that goes to the bank: the amount $r$ if $f = \lambda$ and the amount $1$ if $f > \lambda$, so that each depositor who waits receives $R (1 - \lambda r) / (1 - \lambda)$ if $f = \lambda$ and $R$ if $f > \lambda$. Then the only equilibrium is that all patient depositors wait.

## Expansion

If $f = \lambda$, the upper bound on $r$ says that a depositor who waits receives more than $r$, and it implies $\lambda r < 1$. If $f = 1$, the bank is emptied because $r > 1$, so waiting gives $0$, while withdrawing gives $r$ with positive probability. With the tax, a depositor who waits receives strictly more than one who withdraws, whatever the other depositors do. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Diamond and Dybvig's article for the equilibrium without a run and the bank run of the demand deposit contract and for the deposit insurance that is paid by a tax on withdrawals, compare the model and the statement with it and give the places.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. W. Diamond and P. H. Dybvig, "Bank runs, deposit insurance, and liquidity", *Journal of Political Economy* 91(3), 1983, 401–419 (not read; unverified).
