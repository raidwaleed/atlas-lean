# Subsidy constraints and the terms of trade in the Horn–Maggi–Staiger model

In the [Horn–Maggi–Staiger model](horn-maggi-staiger-model.md), fix a state with $\sigma,\gamma>0$ and suppose that the subsidy is constrained to a value $s$ while Home chooses the tariff $\tau$. Write Home's choice through its import volume $m$: let $p(m;s)$ be the Home consumer price with $p>0$ and $p+s>0$ that solves $d(p)-X(p+s)=m$, and $P^*(m)$ the positive world price at which Foreign exports $m$, $E^*(P^*(m))=m$, where they exist. Where the model's prices are positive, Home's welfare is

$$W(m; s) = \Gamma(p) + \Pi(p + s) + \bigl(p - P^*(m)\bigr)m - (s - \sigma)X(p + s) - \gamma\,d(p), \qquad p = p(m; s),$$

the tariff being $\tau = p(m; s) - P^*(m)$. Suppose (labelled hypotheses) that at positive prices $d$, $X$ and $E^*$ are twice continuously differentiable with $d'<0$, $X'>0$ and $E^{*\prime}>0$; that with the subsidy $s^N=\sigma-\gamma$ some tariff $\tau_0$ maximizes Home's welfare among the nonprohibitive ones, with import volume $\hat M(s^N)$; that the prices $p^*$, $p$ and $q$ are positive at all policy pairs near $(\tau_0,s^N)$; and that $W_{mm}(\hat M(s^N);s^N)<0$.

**Theorem.** For every $s$ near $s^N$ exactly one tariff maximizes Home's welfare among the nonprohibitive ones. Its import volume $\hat M(s)$ is differentiable at $s^N$ with $\hat M'(s^N)=0$. Hence a small change of the subsidy away from its noncooperative level, with the tariff left to Home, has zero first-order effect on the terms of trade $P^*(\hat M(s))$ and on Foreign welfare. The same conclusions hold if the twice continuous differentiability and strict derivative signs for demand, supply and exports are assumed only near the respective positive prices at the reference optimum, with the other hypotheses unchanged.


## Depends on

- [Horn–Maggi–Staiger model of trade agreements with contracting costs](horn-maggi-staiger-model.md)

## Proof depends on

- [Efficient and noncooperative policies with externalities and terms of trade](efficient-and-noncooperative-trade-policies.md)
- [Implicit function theorem](../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Sources

- H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete contracts", *American Economic Review* 100(1):394–419, 2010, <https://doi.org/10.1257/aer.100.1.394>: Section I.D, Proposition 1 and the explanation after it, and the Appendix, proof of Proposition 1 (the import-volume formulation and the cross-partial $W_{ms}$). This page states a first-order result; the source's Proposition 1 for general demand and supply is treated, under explicit hypotheses, in [Agreements on subsidies alone in the Horn–Maggi–Staiger model](contracting-on-subsidies-alone-cannot-help.md), which this page does not cover. (Read in the published version.)
