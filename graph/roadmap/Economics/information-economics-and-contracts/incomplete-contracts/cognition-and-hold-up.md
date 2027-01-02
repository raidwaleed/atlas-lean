# Costly cognition and hold-up in contract design

A buyer and a seller contract on a good. A common-knowledge design $A$ costs the seller $c$ to produce; with probability $1 - \rho$ it is appropriate and gives the buyer utility $v > c$. With probability $\rho \in (0, 1)$ an initially undescribed design $A'$ gives utility $v$ while $A$ gives only $v - \Delta$, with $\Delta > 0$; converting a delivered $A$ into $A'$ costs the seller an adjustment cost $a \in [0, \Delta)$, while specifying $A'$ at the contracting stage costs only $c$. Assume $v - c - \rho a > 0$. Renegotiation and the ex ante contract follow the generalized Nash bargaining solution with bargaining powers $\beta \ge 0$ (buyer) and $\sigma > 0$ (seller), $\beta + \sigma = 1$, the same ex ante and ex post; announcing $A'$ fully reveals that $A'$ is appropriate.

Only the buyer can think ahead (one-sided cognition): before contracting he chooses an unobserved intensity $b \in [0, 1)$ at cost $T_B(b)$ and, if $A'$ is the appropriate design, learns $A'$ with probability $b$ (and nothing otherwise). Here $T_B$ has a first derivative $T_B'$ and a second derivative $T_B''$ on $[0, 1)$, with $T_B(0) = 0$, $T_B'(0) = 0$ and $T_B(b) \to +\infty$ as $b \to 1$, and

$$
T_B''(b) > \frac{\rho^2 (1 - \rho)\, \sigma \Delta}{(1 - \rho b)^2} \quad \text{for all } b \in [0, 1).
$$

In particular, $T_B$ is strictly increasing and strictly convex on $[0, 1)$. Write $\hat\rho(b) = \rho(1 - b)/(1 - \rho b)$ for the posterior probability that $A$ is not appropriate after intensity $b$ and no discovery, $h = \sigma(\Delta - a)$ for the hold-up, and $\hat b$ for the socially efficient intensity, $T_B'(\hat b) = \rho a$.

**Equilibrium.** When $A$ is priced at $p$, the buyer's expected payoff from the intensity $b$ is $-T_B(b)$, plus, with probability $\rho b$, the best of disclosing $A'$ (worth $\beta(v - c)$), concealing it and contracting on $A$ (worth $v - a - h - p$ after the renegotiation) and not trading (worth $0$), plus, with probability $1 - \rho b$, the better of contracting on $A$ (worth $v - p - \hat\rho(b)(a + h)$ in expectation) and not trading (worth $0$). A pure-strategy equilibrium in which the buyer, when he learns nothing, contracts on $A$ consists of his intensity $b^* \in [0, 1)$ and a price $p$ of $A$ such that

- the seller's expected profit is the share $\sigma$ of the expected gains from trade, $p - c + \hat\rho(b^*) h = \sigma\bigl(v - c - \hat\rho(b^*) a\bigr)$;
- contracting on $A$ when he learns nothing is worth at least $0$ to the buyer, $v - p - \hat\rho(b^*)(a + h) \ge 0$;
- $b^*$ maximizes the buyer's expected payoff at the price $p$ over all $b \in [0, 1)$.

**Theorem.**

1. In every such equilibrium the price of $A$ is $p = c + \sigma\bigl(v - c - \hat\rho(b^*)\Delta\bigr)$, and $b^*$ is the unique solution in $(0, 1)$ of

$$
T_B'(b^*) = \rho a + \rho\Bigl[h - \frac{\rho(1 - b^*)}{1 - \rho b^*}\, \sigma \Delta\Bigr].
$$

2. This equation has a solution $b^*$ in $(0, 1)$, and the function $b \mapsto -T_B(b) + \rho b \beta(v - c)$ has a maximizer $b'$ on $[0, 1)$, whether or not there is an equilibrium. For all such $b^*$ and $b'$, an equilibrium exists if and only if

$$
\beta\bigl(v - c - \rho(1 - b^*) a\bigr) - T_B(b^*) \ \ge\ \rho b' \beta(v - c) - T_B(b').
$$

3. There is exactly one $\hat b \in [0, 1)$ with $T_B'(\hat b) = \rho a$. In every such equilibrium cognition is excessive, $b^* > \hat b$, if and only if

$$
\frac{1 - \rho}{1 - \rho b^*}\, \Delta > a .
$$

In particular, with no adjustment cost ($a = 0$), $\hat b = 0 < b^*$ in every such equilibrium, and the contract is always too complete: all cognition is spent avoiding the seller's hold-up, which is pure rent seeking.

## Sources

- J. Tirole, "Cognition and incomplete contracts", *American Economic Review* 99(1) (2009), 265–294, <https://doi.org/10.1257/aer.99.1.265>: Section II (designs, renegotiation, transaction costs, Assumption 1) and Section II.A(a) (price (1), buyer's problem (2), first-order conditions (3)–(4) with uniqueness under Assumption 1, condition (5) for non-local deviations, and the excess-cognition condition (6) derived from $T_B'(b^*) = \rho(a - \Delta U_S)$). Read in the author's manuscript marked "Forthcoming, American Economic Review" (dated March 25, 2008).
