# Poisson network SIR as a reparametrized classical SIR model

**Setting.** An SIR epidemic spreads on a configuration-model random graph on $n$ nodes with Poisson degree distribution of mean $\mu$, per-edge transmission rate $\beta$ and recovery rate $\gamma$. The Poisson network SIR model with $S(0) = 1$, $I(0) = \rho$ is

$$\dot S = -\tilde\beta\,S\big(1 + \rho - S + \tilde{\mathcal R}^{-1}\log S\big), \qquad \dot I = -\dot S - \gamma I, \qquad R = 1 + \rho - S - I,$$

with $\tilde\beta = \mu\beta$, $\tilde\gamma = \beta + \gamma$ and the network reproduction number $\tilde{\mathcal R} = \tilde\beta/\tilde\gamma = \mu\beta/(\beta + \gamma)$.

For $b, c > 0$, the classical SIR model $\dot S = -bSI$, $\dot I = bSI - cI$, $\dot R = cI$ with $S(0) = 1$, $I(0) = d$, $R(0) = 0$ satisfies

$$\dot S = -b\,S\big(1 + d - S + \mathcal{R}_0^{-1}\log S\big), \qquad \dot I = -\dot S - cI, \qquad \mathcal{R}_0 = b/c .$$

**Proposition.** Let $b, c, \beta, \gamma > 0$ and $\mu > 0$. The closed susceptible right-hand sides agree on $(0,1]$ iff $b = \tilde\beta$, $d = \rho$ and $c = \tilde\gamma$. Under these conditions the two $S$-curves coincide, $\mathcal R_0 = \tilde{\mathcal R} < \mu$, and the network model's infection curve satisfies

$$\dot I = -\dot S - c\Big(1 - \frac{\mathcal R_0}{\mu}\Big)I.$$

## Proof sketch

In the classical model $\dot I = -\dot S - cI$ and $\dot S = -bSI$; integrating $\dot S/S = -b I$ and eliminating $I$ with the conservation law yields the closed $S$ equation with the $\log S$ term. For the Poisson network the exact pairwise closure leads to the same closed form with $(\tilde\beta, \tilde\gamma, \rho)$, where the effective "recovery" $\tilde\gamma = \beta + \gamma$ in the $S$ equation includes edges lost when a partner transmits. Under the matched parameters the infected compartment still recovers at rate $\gamma = \tilde\gamma - \tilde\beta/\mu = c(1 - \mathcal R_0/\mu)$, which gives the corrected infection curve. Matching coefficients of the two closed $S$ equations proves the "iff".

## Remarks

For $d > 0$ the $S$-curves themselves coincide only under the conditions of the Proposition. Indeed, the classical $S$ then decreases strictly from $1$ and takes every value in some interval $(a, 1]$ with $a < 1$. If the two curves coincide, the two right-hand sides agree on this interval, so $S$, $S^2$ and $S \log S$ have the same coefficients in both. For $d = \rho = 0$ both curves are constantly $1$, whatever the rates.

The source's claims beyond the statement above. Write $[S]$ for the number of susceptible nodes, $[AB]$ for the number of ordered pairs of adjacent nodes in states $A$ and $B$, and $[ASI]$ for the number of ordered triples of distinct nodes in states $A$, $S$ and $I$ whose middle node is adjacent to both others. The constant-$\kappa$ closure for the source's pairwise system (3) is

$$[ASI] \simeq \kappa\,\frac{[AS][SI]}{[S]} \qquad (A \in \{S, I\}).$$

Assume the setting and the conditions on the degree law stated in [Exactness of the pairwise closure on configuration-model networks](../../epidemics-on-networks/mean-field-and-pair-approximations/exact-pairwise-closure-on-configuration-model-networks/exactness-of-the-pairwise-closure.md). In particular, the initial states of the nodes are independent, susceptible with a probability strictly between $0$ and $1$ and infectious otherwise. Then there is a constant $\kappa \ge 0$ for which the closure is exact if and only if the degree distribution is binomial, Poisson or negative binomial (Theorem 1, p. 4); the linked page gives the value of $\kappa$ for each family. Exact means that the difference of the two sides, divided by $n$, tends to zero in probability as $n \to \infty$, uniformly on finite time intervals.

For the Poisson degree law, with generating function $\Psi(x) = e^{\mu(x-1)}$, the source notes that $\mu = \Psi'(1) = \Psi''(1)/\mu$. So the mean excess degree equals the mean degree $\mu$, and $\kappa = 1$ (Section II.B, p. 5; Theorem 1).

When the mean degree $\mu$ is large, the network model's $I$ and $R$ curves are close to those of the classical model with the matched parameters; its $S$ curve coincides with the classical one for every $\mu > \mathcal R_0$, by the Proposition. Indeed, let $\mu$ grow while $b$, $c$ and $d$ stay fixed. Then the factor $1 - \mathcal R_0/\mu$ tends to $1$, and the $I$ and $R$ curves tend to the classical ones, uniformly on finite time intervals. In the source's comparison of infection curves for several $\mu$, the lowest one, for $\mu = \infty$, is that of the classical model, the source's equations (1) and (2) (Section II.B, p. 5, after Proposition 1).

## Sources

- J. K. Wairimu, A. Gothard and G. A. Rempała, "Poisson Network SIR Epidemic Model", *Afrika Matematika* 36(3) (2025), 119, equations (1) and (2), Theorem 1, Section II.B and Proposition 1, <https://doi.org/10.1007/s13370-025-01339-0> (preprint arXiv:2501.00187).
