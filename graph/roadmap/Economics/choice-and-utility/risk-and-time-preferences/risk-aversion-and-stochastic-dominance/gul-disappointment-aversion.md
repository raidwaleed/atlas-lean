# Gul disappointment aversion representation

Gul's disappointment aversion weakens independence so that outcomes worse than a lottery's own value are reweighted by a single parameter $\beta$ (overweighted for $\beta > 0$, unchanged for $\beta = 0$, underweighted for $\beta < 0$), producing the simplest one-parameter extension of expected utility with betweenness.

**Setting.** Let $X = [m, M]$ with $m < M$ and let $u \colon X \to \mathbb{R}$ be continuous and strictly increasing, and $\beta > -1$. For a simple lottery $p$ on $X$, the disappointment-averse value $V(p)$ is the unique real $v$ solving

$$
\mathbb{E}_p u - v + \beta \sum_{x \colon u(x) < v} p(x)\bigl(u(x) - v\bigr) = 0.
$$

The left side is continuous and strictly decreasing in $v$ because $\beta > -1$, nonnegative at $v = \min u$ on the support and nonpositive at $v = \max u$ on the support, so $V(p)$ exists and is unique.

**Theorem (Gul 1991).** (i) A preference on simple lotteries on $X$ satisfies weak order, continuity, monotonicity and Gul's weak independence axiom if and only if it is represented by $V$ for some such $u$ and $\beta$; $u$ is unique up to a positive affine transformation and $\beta$ is unique. (ii) If $\beta \ge 0$ then $V(p) \le \mathbb{E}_p u$ for every $p$; if moreover $u$ is concave, the preference is weakly risk averse: the sure prize equal to the mean of $p$ is weakly preferred to $p$.

**Part (i) is a claim to be repaired.** With weak independence as the remarks below describe it, the "only if" half of (i) is false, as the next paragraph shows. This page leaves out an axiom that ties the utilities of elation and of disappointment together, or describes Gul's axiom incompletely. This is no claim about the paper, which was not read. The uniqueness claim in (i) and part (ii) are not affected.

**A case in which (i) fails.** This case is derived here. Let $X=[0,1]$, and for a simple lottery $p$ let $C(p)$ be the unique $c\in[0,1]$ with

$$
\sum_{x > c}p(x)(x-c)+\sum_{x < c}p(x)(x^2-c^2)=0.
$$

Order lotteries by $C$. This is a weak order, and it is continuous and monotone, since each summand is continuous in $(x,c)$, strictly increasing in $x$ and, for $x\ne c$, strictly decreasing in $c$. If $p=\alpha q+(1-\alpha)r$ with all prizes of $q$ at least as good and all prizes of $r$ at most as good as $p$, then

$$
\alpha C(p)+(1-\alpha)C(p)^2=\alpha\,\mathbb E_q[x]+(1-\alpha)\,\mathbb E_r[x^2].
$$

So lotteries with a common elation probability $\alpha$ are ordered by a function that is affine in $(q,r)$. Hence the order of two of them is kept when both are mixed in the same proportion with a third lottery with the same $\alpha$, as long as the mixed parts are again such decompositions of the mixtures. This is weak independence as the remarks below describe it. But no $u$ and $\beta$ represent this order. Let $0\le y < c < x\le1$, and choose $\alpha\in(0,1)$ with $\alpha(x-c)=(1-\alpha)(c^2-y^2)$. Then the lottery with the prize $x$ with probability $\alpha$ and $y$ otherwise is as good as $c$, and the equation for $V$ gives

$$
\frac{u(x)-u(c)}{x-c}=(1+\beta)\,\frac{u(c)-u(y)}{c^2-y^2}.
$$

The right side does not depend on $x$, so $u$ is affine on $[c,1]$ for every $c\in(0,1)$, hence on $[0,1]$. Then the equation says $c+y=1+\beta$ for all $0\le y < c < 1$, which is impossible.

**Remarks.** Weak independence imposes independence only across mixtures that share an elation and disappointment decomposition with a common elation probability. $\beta = 0$ gives expected utility. Part (ii) follows because $V(p) - \mathbb{E}_p u = \beta \sum_{u(x) < V(p)} p(x)(u(x) - V(p)) \le 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Check the axioms in the source: find the axiom that ties the utility of elation prizes to that of disappointment prizes, and state weak independence as the source does. Then repair part (i).
- Decompose each lottery into an elation part, with prizes at least as good as the lottery, and a disappointment part.
- Weak independence makes the preference linear within each family of lotteries with a common elation probability $\alpha$, giving value $\gamma(\alpha)\mathbb{E}_q u + (1 - \gamma(\alpha))\mathbb{E}_r u$. One function $u$ for both parts needs the missing axiom: in the case above they have the utilities $x$ and $x^2$.
- Consistency across families forces $\gamma(\alpha) = \alpha / (1 + (1 - \alpha)\beta)$, which is equivalent to the implicit equation.

## Sources

- [Gul, F. (1991). A theory of disappointment aversion. Econometrica 59, 667.](https://doi.org/10.2307/2938223) (not read; unverified)
