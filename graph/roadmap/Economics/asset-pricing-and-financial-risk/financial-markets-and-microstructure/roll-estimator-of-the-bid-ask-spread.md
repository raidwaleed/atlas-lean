# Roll's estimator of the bid–ask spread

Let $s \ge 0$ be the bid–ask spread of an asset, and let $m_0$ be a real number. Let $\varepsilon_1, \varepsilon_2, \dots$ be independent identically distributed real random variables with mean $0$ and finite variance, and let $q_0, q_1, \dots$ be independent random variables, independent of the sequence $(\varepsilon_t)$, each equal to $1$ (a trade at the ask) or $-1$ (a trade at the bid) with probability $1/2$. The efficient price $m_t$ and the transaction price $p_t$ are

$$
m_t = m_{t-1} + \varepsilon_t \quad (t \ge 1), \qquad p_t = m_t + \frac{s}{2} \, q_t \quad (t \ge 0).
$$

Let $\Delta_t = p_t - p_{t-1}$ for $t \ge 1$. Then for every $t \ge 2$

$$
\operatorname{Cov}(\Delta_t, \Delta_{t-1}) = -\frac{s^2}{4}, \qquad \text{so} \qquad s = 2 \sqrt{-\operatorname{Cov}(\Delta_t, \Delta_{t-1})} .
$$

Moreover, the estimator

$$
\hat s_T = 2 \sqrt{\max\Big( -\frac{1}{T-1} \sum_{t=2}^{T} \Delta_t \Delta_{t-1}, \ 0 \Big)} \qquad (T \ge 2)
$$

converges to $s$ almost surely as $T \to \infty$.

## Expansion

One has $\Delta_t = \varepsilon_t + \frac{s}{2} (q_t - q_{t-1})$. Two successive price changes have only $q_{t-1}$ in common, with opposite signs, which gives the covariance. The products $\Delta_t \Delta_{t-1}$ are identically distributed and integrable, and the products whose indices lie in one residue class modulo $3$ are mutually independent. The strong law of large numbers, applied to the indices in each residue class modulo $3$, gives the convergence. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Roll's article for the covariance of successive price changes and for the measure of the spread that is derived from it, compare the assumptions and the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Strong law of large numbers from the ergodic theorem](../../../Dynamics/ergodic-theory/ergodic-theorems-and-averages/birkhoff-ergodic-theorem/tendsto-average-coordinates-ae.md)

## Sources

- R. Roll, "A simple implicit measure of the effective bid-ask spread in an efficient market", *Journal of Finance* 39(4), 1984, 1127–1139 (not read; unverified).
