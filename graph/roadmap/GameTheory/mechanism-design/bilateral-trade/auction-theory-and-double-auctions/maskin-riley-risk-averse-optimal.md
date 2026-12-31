# Optimal auctions with risk-averse buyers

With symmetric independent private values and identical risk-averse bidders, the first-price auction raises strictly more expected revenue than the second-price auction, and the revenue-maximizing mechanism is generally neither, partially insuring bidders through payments that depend on losing bids.

**Setting.** There are $n\geq2$ bidders and one object. Values $v_1,\dots,v_n$ are independent draws from a distribution $F$ on $[\underline v,\bar v]$ with a continuous positive density. Each bidder evaluates a net gain $y$ by a common utility $u$ that is twice continuously differentiable, strictly increasing and strictly concave with $u(0)=0$. The seller is risk neutral. Equilibria of the first- and second-price auctions are symmetric Bayes-Nash equilibria in increasing strategies; in the second-price auction bidders bid their values. Both auctions have the same reserve price, at most $\underline v$, so the object is always sold.

**Theorem (Maskin and Riley 1984).**

- The expected revenue of the first-price auction strictly exceeds that of the second-price auction.
- Among Bayesian incentive-compatible and interim individually rational mechanisms, a revenue-maximizing mechanism in general differs from both auctions: under the regularity conditions of Maskin and Riley, bidders whose reports are high but who lose receive transfers from the seller, while bidders with low reports pay, so that the optimal mechanism partially insures bidders against losing.

**Reserve price inside the support.** The first item also holds if both auctions have the same reserve price $r$ with $\underline v<r<\bar v$, although the object then stays unsold if all values are below $r$.

## Expansion

- In the second-price auction truthful bidding is dominant regardless of risk preferences, so its revenue equals the risk-neutral benchmark.
- In the first-price auction strict concavity of $u$ makes every type above $\underline v$ bid above the risk-neutral bid in the standard symmetric solution, while the two bids agree at $\underline v$, which yields the strict revenue ranking.
- With a reserve price $r$ inside the support exactly the types $v\ge r$ take part in both auctions. Let $b$ be the bid function of the risk-averse bidders in the first-price auction and $b_0$ that of risk-neutral ones. Then $b(r)=b_0(r)=r$. For $v>r$ the first-order conditions are $b'=(n-1)\frac fF\cdot\frac{u(v-b)}{u'(v-b)}$ and $b_0'=(n-1)\frac fF\,(v-b_0)$. Since $b<v$ and $u(y)>y\,u'(y)$ for $y>0$, the first one gives $b'>(n-1)\frac fF\,(v-b)$. So $F^{n-1}(b-b_0)$ has a positive derivative for $v>r$, and $b>b_0$ there. By revenue equivalence the risk-neutral bids $b_0$ give the revenue of the second-price auction with the same reserve price.
- For the optimal mechanism, reduce to a control problem over interim winning probabilities and type-dependent payments when winning and when losing, and derive the first-order conditions that make losing payments decreasing in the report.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Maskin and J. Riley, Optimal Auctions with Risk Averse Buyers, Econometrica 52(6) (1984) 1473-1518: [doi:10.2307/1913516](https://doi.org/10.2307/1913516).
