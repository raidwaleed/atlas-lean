# Long-run fraction of up time of an alternating renewal process

Let $(U_k, D_k)$, $k \ge 1$, be i.i.d. pairs of nonnegative random variables (within a pair, $U_k$ and $D_k$ may be dependent) with finite means $m_u = E[U_1]$, $m_d = E[D_1]$ and $m_u + m_d > 0$. A component is up on $[T_{k-1}, T_{k-1} + U_k)$ and down on $[T_{k-1} + U_k, T_k)$, where $T_0 = 0$ and $T_k = \sum_{i \le k}(U_i + D_i)$. Then the fraction of $[0, t]$ during which the component is up converges almost surely to $m_u/(m_u + m_d)$ as $t \to \infty$. If $U_k$ and $D_k$ are exponential of rates $\lambda > 0$ and $\mu > 0$, the limit is $\mu/(\lambda + \mu)$. A component that is up on all of $[0, \infty)$ is up for the fraction $1$ of $[0, t]$ for every $t > 0$, and a component that is up exactly on $[0, u)$ for some $u \ge 0$ is up for a fraction of $[0, t]$ that tends to $0$.

Proof. Let $N(t) = \max\{k : T_k \le t\}$ and $R(t)$ the up time in $[0, t]$. By the strong law, $T_k/k \to m_u + m_d > 0$ and $\frac1k\sum_{i \le k}U_i \to m_u$ almost surely; so $T_k \to \infty$, hence $N(t)$ is finite for every $t \ge 0$; $N(t) \to \infty$ since every $T_k$ is finite; and $T_{N(t)} \le t < T_{N(t)+1}$ gives $N(t)/t \to 1/(m_u + m_d)$. Since $\sum_{i \le N(t)}U_i \le R(t) \le \sum_{i \le N(t)+1}U_i$, both bounds divided by $t$ tend to $m_u/(m_u + m_d)$. For exponential durations, $m_u = 1/\lambda$ and $m_d = 1/\mu$, so $m_u/(m_u + m_d) = \mu/(\lambda + \mu)$; in the last two cases the up time in $[0, t]$ is $t$ and $\min(t, u)$.

## Background

- [Availability of a two-state repairable component](availability-of-a-two-state-repairable-component.md): the limiting probability of being up.
- [Long-run cost rate of an age-replacement policy](long-run-cost-of-age-replacement.md): renewal–reward for replacement policies.
- [Jump-and-holding-time construction of a minimal CTMC](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/jump-and-holding-time-construction-for-minimal-ctmcs.md): applied to a two-state Markov component, started up, with failure rate $\lambda \ge 0$ and repair rate $\mu \ge 0$. If $\lambda, \mu > 0$, the $U_k$ and $D_k$ are independent exponentials of rates $\lambda$ and $\mu$. If $\lambda = 0$, the component stays up; if $\mu = 0 < \lambda$, it stays down after its first failure, which comes at a finite time almost surely.

## Sources

- K. Sigman, *Renewal theory, inspection paradox and renewal reward theorem* (lecture notes, IEOR 6711), Columbia University, 2009, Section 2, Theorem 2.1 (Renewal Reward Theorem), applied with reward R_j = U_j, <http://www.columbia.edu/~ks20/stochastic-I/stochastic-I-RRT.pdf>. The source states a special case or part of the statement; the rest is derived on this page.
