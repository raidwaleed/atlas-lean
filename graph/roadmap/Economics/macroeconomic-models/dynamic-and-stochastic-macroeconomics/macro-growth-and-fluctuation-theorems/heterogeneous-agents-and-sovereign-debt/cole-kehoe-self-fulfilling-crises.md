# Cole-Kehoe self-fulfilling debt crisis zone

With a government that cannot commit and lenders who may refuse to roll over its debt, there is an intermediate crisis zone of debt levels in which default happens exactly when lenders coordinate on not rolling over. A longer maturity raises the lower end of this zone, and just above that end it is best to leave the zone at once.

**Setting.** This is the endowment version of the model. A government has income $y>0$ in every period and one-period debt $b\ge0$; it maximizes $\mathbb{E}\sum_t\beta^tu(c_t)$ with $u$ strictly increasing, strictly concave and continuous. Its lenders are atomistic, risk neutral and discount with the same $\beta\in(0,1)$. Default triggers permanent exclusion and a permanent output loss: income falls to $\alpha y$ with $0<\alpha<1$, so the value of default is $V^d=u(\alpha y)/(1-\beta)$. Each period a sunspot $\zeta$ is drawn i.i.d., uniform on $[0,1]$; lenders refuse to roll over when $\zeta\le\pi$ if a refusal would make default optimal, where $0<\pi<1$. Bond prices reflect equilibrium default probabilities, as in the [Sovereign default economy](sovereign-default-economy.md).

Let $V^n(b)=u(y-b)+\beta u(y)/(1-\beta)$ be the value of repaying $b\le y$ without new loans, and $V^n(b)=-\infty$ for $b>y$. Let $V^r(b)$ be the value of repaying when new debt can be sold at the equilibrium prices. Both decrease in $b$, and $V^n\le V^r$, since the government need not borrow. Put

$$
\bar b=\sup\{b:V^n(b)\ge V^d\},\qquad\bar B=\sup\{b:V^r(b)\ge V^d\}.
$$

A government that is indifferent repays. Since $V^n$ is continuous on $[0,y]$, $V^n(\bar b)\ge V^d$. Assume that also $V^r(\bar B)\ge V^d$, which holds if $V^r$ is continuous from the left at $\bar B$. Then $0<\bar b<\bar B$.

**Theorem (after Cole and Kehoe 2000).**

1. For $b\le\bar b$ the government repays whatever lenders do. New debt $b'\le\bar b$ is sold at the price $\beta$.
2. For $\bar b<b\le\bar B$ (the crisis zone) the government repays if lenders roll over but defaults if they refuse, so default occurs with probability $\pi$. New debt in this zone is sold at the price $\beta(1-\pi)$.
3. For $b>\bar B$ the government defaults even when lenders roll over.
4. Suppose that debt with the total face value $b$ falls due in $N$ equal parts in $N$ successive periods, the first of them now, and let $\bar b_N$ be the largest $b$ for which paying all parts without new loans is worth at least $V^d$. Then $\bar b_1=\bar b$, and $\bar b_N$ increases strictly with $N$: a longer maturity raises the lower end of the zone.
5. If $b>\bar b$ is close enough to $\bar b$ and there is no refusal, every optimal choice of new debt satisfies $b'\le\bar b$.

**The whole zone.** Put $S(b)=u(y-b+\beta\bar b)+\frac\beta{1-\beta}u(y-(1-\beta)\bar b)$ and $J(b)=\frac1{1-\beta}u\bigl(y-(1-\beta)b-\beta\pi(1-\alpha)y\bigr)$, read as $-\infty$ if the argument is negative. If $y-\bar B+\beta\bar b\ge0$ and $S(\bar B)>J(\bar B)$, the conclusion of 5 holds for every $b$ in the zone: without a refusal it is best to leave the zone at once.

**Thresholds that depend on the state.** Let income or other conditions depend on a state $s$ that is known at the start of the period. Suppose that for each $s$ the values $V^n(b,s)\le V^r(b,s)$ decrease in $b$, and that the sets of all $b\ge0$ with $V^n(b,s)\ge V^d(s)$ and with $V^r(b,s)\ge V^d(s)$ are nonempty, closed and bounded, the second with the larger maximum. Then they are intervals $[0,\bar b(s)]$ and $[0,\bar B(s)]$ with $\bar b(s)<\bar B(s)$. In the state $s$ debt up to $\bar b(s)$ is repaid in any case, debt between the two thresholds only if there is no refusal, and larger debt not at all.

A longer maturity makes the zone shorter if it raises the upper end by less than the lower end; 4 says nothing about the upper end.

**Remark.** The sunspot alone does not give such a zone: for $\pi=1$ debt in it would have the price $0$. Farther up in the zone it need not be optimal to reduce the debt at once.

## Expansion

- Compare the government's value of repaying with and without new borrowing to the default value; the two comparisons define $\bar B$ and $\bar b$. The zone is not empty: with the debt $\bar b$ the government can sell the same safe debt for ever and consume $y-(1-\beta)\bar b$ in every period. By Jensen's inequality this is strictly better than consuming $y-\bar b$ now and $y$ later, so it is worth more than $V^d$, and it remains so if the debt at the start is slightly larger than $\bar b$. This gives 1 to 3 and the prices in each region: default-free, probability-$\pi$ default, and certain default.
- With longer maturity, less debt comes due in a refusal. Repaying $b$ in $N$ parts without new loans costs $\frac{1-\beta^N}{1-\beta}\,(u(y)-u(y-b/N))$ in utility. This is the average of $1,\beta,\dots,\beta^{N-1}$ times $N\,(u(y)-u(y-b/N))$. The average falls strictly as $N$ rises, and by concavity the other factor, which is positive for $b>0$, does not rise. So the cost falls strictly with $N$, and more debt passes the test. A government that passes it at the start also passes it later, when fewer parts are left.
- For 5, a plan that keeps $b'>\bar b$ leads to default in the next period with probability at least $\pi$. Lenders break even, so the expected present value of consumption is at most $\frac{y-\beta\pi(1-\alpha)y}{1-\beta}-\bar b$. By Jensen's inequality the plan is worth at most $u\bigl(y-(1-\beta)\bar b-\beta\pi(1-\alpha)y\bigr)/(1-\beta)$. Reducing the debt to $\bar b$ at once and keeping it there gives $u(y-b+\beta\bar b)+\frac\beta{1-\beta}u(y-(1-\beta)\bar b)$, which is larger for $b$ near $\bar b$.
- For the whole zone use the same two bounds at each $b$: a plan with $b'>\bar b$ is worth at most $J(b)$, and leaving at once gives $S(b)$. The derivative of $S-J$, one-sided if $u$ has kinks, is $u'\bigl(y-(1-\beta)b-\beta\pi(1-\alpha)y\bigr)-u'(y-b+\beta\bar b)$. It is nonnegative for $b\le\bar b+\pi(1-\alpha)y$ and nonpositive beyond, so $S-J$ is smallest at an end of the zone. At $\bar b$ it is positive, because $S(\bar b)=\frac1{1-\beta}u(y-(1-\beta)\bar b)$. If the argument of $u$ in $J$ reaches $0$ inside the zone, $J$ is finite only up to that debt, where $J=\frac1{1-\beta}u(0)<S$; for larger debts no plan with $b'>\bar b$ is feasible.

## Depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Proof depends on

- [Sovereign default economy](sovereign-default-economy.md)

## Sources

- [Cole and Kehoe (2000), Self-Fulfilling Debt Crises, Review of Economic Studies 67(1), 91-116](https://doi.org/10.1111/1467-937x.00123)
