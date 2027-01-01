# The marginal-cost multicast mechanism is efficient and strategyproof

Take a [multicast cost-sharing problem](multicast-cost-sharing-problem.md): a tree with a root, a nonnegative cost on each link, and a finite set of receivers located at vertices. For a set $R$ of receivers, let $c(R)$ be the sum of the costs of the links that lie on the path from the root to some receiver in $R$, each link counted once. At reported values $u=(u_j)_j$ with $u_j\ge0$, the net welfare of $R$ is $\mathrm{NW}_u(R)=\sum_{j\in R}u_j-c(R)$. Let $W(u)$ be its maximum over all sets $R$ of receivers, and let $u^{j\to0}$ be $u$ with $u_j$ replaced by $0$.

**Theorem.** For all reported values $u$:

1. Net welfare is supermodular: $\mathrm{NW}_u(R)+\mathrm{NW}_u(S)\le\mathrm{NW}_u(R\cup S)+\mathrm{NW}_u(R\cap S)$ for all sets $R$ and $S$ of receivers. The union of two welfare-maximizing sets is welfare-maximizing, and there is a unique welfare-maximizing set $R^*(u)$ that contains all the others.
2. The **marginal-cost mechanism** serves the receivers in $R^*(u)$ and charges each served receiver $j$

    $$x_j(u)=u_j-\bigl(W(u)-W(u^{j\to0})\bigr),$$

    its reported value minus its marginal contribution to maximum net welfare. A receiver that is not served pays nothing. The mechanism maximizes net welfare at the reported values, and it makes no positive transfers: $x_j(u)\ge0$.
3. The payment of each receiver is its [Groves payment](../../mechanism-design/vickrey-clarke-groves-mechanisms/groves-payment.md) in the [Vickrey–Clarke–Groves mechanism](../../mechanism-design/vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md) with [Clarke pivot terms](../../mechanism-design/vickrey-clarke-groves-mechanisms/clarke-pivot.md) that chooses the set $R^*(u)$. Its agents are the receivers, where $j$ values a set at $u_j$ if it belongs to the set and at $0$ otherwise, and the network, which values $R$ at $-c(R)$.
4. The mechanism is strategyproof: if the utility of a receiver is its value minus its charge when it is served, and $0$ otherwise, then, whatever the others report, no receiver gets a higher utility by reporting another nonnegative number than its value.
5. The mechanism satisfies voluntary participation: a receiver that reports its value has nonnegative utility.

The mechanism is not budget-balanced in general: for some multicast cost-sharing problem and some reported values, the charges do not add up to the cost $c(R^*(u))$.

## Proof sketch

A link that is used for $R\cup S$ is used for $R$ or for $S$, and a link that is used for $R\cap S$ is used for both; so $c$ is submodular and net welfare is supermodular. If $R$ and $S$ maximize net welfare, so does $R\cup S$. Truthfulness is that of [VCG with Clarke pivots](../../mechanism-design/vickrey-clarke-groves-mechanisms/is-incentive-compatible-clarke.md). A served receiver that reports its value has utility $W(u)-W(u^{j\to0})\ge0$. Its charge is nonnegative, because $W(u^{j\to0})$ is at least the net welfare of $R^*(u)$ at $u^{j\to0}$, which is $W(u)-u_j$. For a receiver that is not served, $W(u^{j\to0})=W(u)$, and its payment in the Vickrey–Clarke–Groves mechanism is $0$.

## Remarks

The source's claims beyond the statement above.

The largest welfare-maximizing set is computable by a bottom-up pass over the tree; see [A bottom-up pass computes the largest welfare-maximizing set of multicast receivers](bottom-up-pass-for-the-largest-welfare-maximizing-set.md).

## Sources

- Herve Moulin and Scott Shenker, "Strategyproof Sharing of Submodular Costs: Budget Balance versus Efficiency", Economic Theory, 2001.
- Joan Feigenbaum, Christos H. Papadimitriou and Scott Shenker, "Sharing the Cost of Multicast Transmissions", Journal of Computer and System Sciences, 2001.
- Joan Feigenbaum, Michael Schapira and Scott Shenker, "Distributed Algorithmic Mechanism Design", Algorithmic Game Theory, Cambridge University Press, 2007.
