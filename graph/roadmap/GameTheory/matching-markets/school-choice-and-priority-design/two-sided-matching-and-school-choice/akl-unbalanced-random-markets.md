# Unbalanced random matching markets

In a random two-sided market with $n$ men and $n+k$ women, a single extra woman already makes the short side choosy: with high probability men then get wives of average rank about $\log n$, women get husbands of average rank about $n/\log n$, and the core is small.

**Setting.** There are $n$ men and $n+k$ women with $1\leq k=k(n)\leq n$. Each agent's preference is a complete strict ranking of all agents on the other side, all rankings drawn independently and uniformly at random. Ranks are counted from $1$ for the most preferred partner. In any stable matching all $n$ men are matched and the same set of $n$ women is matched.

**Theorem (Ashlagi, Kanoria and Leshno 2017).** For every $\varepsilon>0$, with probability tending to $1$ as $n\to\infty$, the following hold simultaneously in every stable matching:

- the men's average rank of their wives is at most $(1+\varepsilon)\frac{n+k}{n}\log\frac{n+k}{k}$;
- the matched women's average rank of their husbands is at least

$$ \frac{n}{1+(1+\varepsilon)\frac{n+k}{n}\log\frac{n+k}{k}}; $$

- the fraction of agents who have more than one stable partner is at most $\varepsilon$.

**One extra woman.** For $k=1$ the first two bounds are sharp. For every $\varepsilon>0$, with probability tending to $1$, in every stable matching the men's average rank of their wives is also at least $(1-\varepsilon)\log n$, and the matched women's average rank of their husbands is also at most $(1+\varepsilon)\frac n{\log n}$.

## Expansion

- Analyze men-proposing and women-proposing deferred acceptance through the principle of deferred decisions, tracking the number of proposals as a coupon-collector process with $k$ extra women.
- Show that the women-optimal stable matching already gives men an average rank of order $\frac{n+k}{n}\log\frac{n+k}{k}$, which bounds every stable matching.
- Translate total proposal counts into women's ranks and show that men-optimal and women-optimal matchings agree for all but a vanishing fraction of agents.
- For the sharp bounds with $k=1$ it is enough to consider the men-optimal stable matching, since the men's ranks are lowest and the women's ranks highest there. Let every man draw women uniformly at random, with replacement, and propose to them in this order; the order of the first draws is a uniformly random ranking. A repeated proposal is rejected again. All draws together are independent and uniform, and men-proposing deferred acceptance ends when $n$ of the $n+1$ women have been drawn. So the number $T$ of draws is a coupon-collector time, and $T/(n\log n)\to1$ in probability.
- With probability tending to $1$ no man makes more than $\sqrt n$ draws. The number of draws of a man does not depend on the order in which the men move, so let a given man come last. Assume that $T\le2n\log n$, which has probability tending to $1$. Then at any time at most half of the women have been drawn more than $4\log n$ times. So, for large $n$, each of his first $\sqrt n$ draws is accepted with probability at least $\frac1{9\log n}$. After that he draws again only if the woman who holds him is drawn by another man, and each draw does this with probability $\frac1{n+1}$. With probability $1-O(n^{-2})$ this happens at most $20\log n$ times, and he needs at most $30\log^2n$ draws each time, which makes fewer than $\sqrt n$ draws in all if $n$ is large. This holds for each of the $n$ men, so for all of them with probability tending to $1$.
- Hence a draw repeats an earlier draw of the same man with probability at most $\frac{\sqrt n}{n+1}$, and with probability tending to $1$ there are at most $\sqrt n\,\log^2n$ repeated draws. The men's ranks add up to the number of the other draws, so their average is $(1+o(1))\log n$.
- By a Chernoff bound, and because there are few repeated draws, all but $o(n/\log n)$ women are drawn by at least $(1-\varepsilon)\log n$ different men, with probability tending to $1$. Given all proposals and all comparisons between them, the places of the $d$ proposers of a woman in her ranking form a uniformly random set of $d$ of the $n$ places, independently for different women. So her husband's rank has the conditional mean $\frac{n+1}{d+1}$. The conditional variance of the average over the $n$ matched women is at most $n$, so the average is within $o(n/\log n)$ of its mean with probability tending to $1$. The exceptional women add only $o(n/\log n)$ to the mean. This gives the upper bound for the women.

## Depends on

None.

## Proof depends on

None.

## Sources

- I. Ashlagi, Y. Kanoria and J. D. Leshno, Unbalanced Random Matching Markets: The Stark Effect of Competition, Journal of Political Economy 125(1) (2017) 69-98: [doi:10.1086/689869](https://doi.org/10.1086/689869).
- Related record (conference abstract): Unbalanced random matching markets, Proceedings of the Fourteenth ACM Conference on Electronic Commerce (2013) 27-28: [doi:10.1145/2482540.2482590](https://doi.org/10.1145/2482540.2482590).
