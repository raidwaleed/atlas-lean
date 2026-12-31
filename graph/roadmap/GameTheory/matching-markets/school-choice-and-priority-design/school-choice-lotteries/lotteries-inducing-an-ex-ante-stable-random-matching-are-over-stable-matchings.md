# Lotteries inducing an ex ante stable random matching are over stable matchings

In a [school-choice problem](problem.md), let $\rho$ be an [ex ante stable](is-ex-ante-stable.md) [random matching](is-random-matching.md), and let $\lambda$ be a [lottery over matchings](is-lottery.md) that [induces](induced.md) it, $\rho^\lambda = \rho$. Then every [matching](is-matching.md) $\mu$ in the support of $\lambda$, that is, with $\lambda_\mu > 0$, is [stable](is-stable.md).

## Remarks

Every random matching is induced by some lottery over matchings; this is a school-choice form of the Birkhoff–von Neumann theorem. Combined with the statement above, it gives that every ex ante stable random matching is [ex post stable](is-ex-post-stable.md). Neither of these two facts is part of the formal statement.

## Proof sketch

Suppose that a matching $\mu$ in the support is not stable. Then there are students $i$ and $j$ such that $i$ prefers $\mu_j$ to $\mu_i$ and has strictly higher priority than $j$ at $\mu_j$; in particular $i \ne j$. As $\lambda_\mu > 0$ and no weight is negative, $\rho_{j,\mu_j} > 0$ and $\rho_{i,\mu_i} > 0$. This is ex ante justified envy of $i$ toward $j$ at $\mu_j$, so $\rho$ is not ex ante stable.

## Sources

- Onur Kesten and M. Utku Ünver, "A theory of school-choice lotteries", Theoretical Economics 10 (2015), 543–595, Proposition 1 (second part) and its proof (Section 4.2). <https://doi.org/10.3982/TE1558>
