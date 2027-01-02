# Pareto optimal collateral equilibria and Walrasian equilibrium

Consider a collateral equilibrium of an [economy with collateralized securities](economy-with-collateralized-securities.md), with prices $p, q$ and plans $(x^i, \varphi^i, \psi^i)$, in which every consumer's plan is [financially interior](financially-interior-plan.md). Suppose:

- the equilibrium allocation $(x^i)$ is Pareto optimal: among the allocations of nonnegative bundles with the same total $\sum_i x^i$, none is at least as good for every consumer and better for some consumer;
- some consumer $h$ consumes a positive amount of every good, $x^h_{s\ell} > 0$ for all $s, \ell$, and has a [marginal utility of income](fundamental-collateral-and-liquidity-values.md) $\mu^h_0 \ne 0$ at date $0$;
- for every security $(A^j, c^j)$ that is traded, (a) $x^h_{0\ell} > \operatorname{Coll}(\psi^h)_\ell$ for every commodity $\ell$ with $c^j_\ell > 0$, or (b) some consumer $i$ with $\varphi^i_j > 0$ and $\mu^i_0 \ne 0$ has a commodity $\ell$ with $x^i_{0\ell} > \operatorname{Coll}(\psi^i)_\ell$ and $x^h_{0\ell} > \operatorname{Coll}(\psi^h)_\ell$.

The third condition holds if no security is traded, and also if $h$ sells no security.

With the [marginal utilities](fundamental-collateral-and-liquidity-values.md) of consumer $h$, define prices $\pi_{s\ell} = MU^h_{s\ell}/\mu^h_0$ for all $s, \ell$.

**Theorem.** The prices $\pi$ are positive in every coordinate, and $\langle \pi, (x^i) \rangle$ is a [Walrasian equilibrium](walrasian-and-gei-equilibrium-with-durable-goods.md) of the durable goods economy $\langle (e^i, u_i) \rangle$.

## Depends on

- [Economy with collateralized securities](economy-with-collateralized-securities.md)
- [Financially interior plan](financially-interior-plan.md)
- [Fundamental value of a collateralized security](fundamental-collateral-and-liquidity-values.md)
- [Walrasian and GEI equilibrium with durable goods](walrasian-and-gei-equilibrium-with-durable-goods.md)

## Proof depends on

- [Pricing of traded collateralized securities](pricing-of-traded-collateralized-securities.md)

## Proof sketch

Let $g$ be the gradient of $u_h$ at $x^h$.

1. Let $y \ge 0$ be at least as good as $x^i$ for consumer $i$. Then $g \cdot y \ge g \cdot x^i$. For $i = h$ this is quasi-concavity. For another consumer $i$, otherwise $i$ could move a little towards $y$, and $h$, who consumes every good, could take the opposite change and gain.
2. Every traded security has the price $q_j = FV^h_{(A^j, c^j)}$. In case (a) this follows from the first-order conditions of $h$ for buying the security, and for selling more of it while holding more of its collateral. In case (b) the gradient of $u_i$ at $x^i$ is at most $\lambda g$ in every coordinate for some $\lambda > 0$, with equality where $x^i$ is positive, and $\mu^i_0 = \lambda \mu^h_0$. So the buyer $i$ and $h$ have the same fundamental value of the security.
3. It follows that $\pi_0 = p_0$, and $\pi_s$ is a positive multiple of $p_s$ for $s \ge 1$. The budgets of each consumer, with the weight $1$ at date $0$ and $\mu^h_s/\mu^h_0$ in state $s$, then add up to the Walrasian budget at $\pi$.
4. If a consumer $i$ strictly prefers $y$ to $x^i$, step 1 for a slightly smaller bundle gives $g \cdot y > g \cdot x^i$. So $y$ is not in the Walrasian budget set at $\pi$.

## Expansion

Compare the statement with Theorem 3 of the source: the condition $\mu^h_0 \ne 0$, the third condition, and the claim that $\pi$ is positive.

## Sources

- The theorem as stated above is derived here. For the setting, the definitions and the prices $\pi$: J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 4.6, Theorem 3, pp. 464–465.
