# Crémer–McLean full surplus extraction with correlated types

A seller offers one indivisible object to finitely many bidders. Bidder $i$ has a finite type set $M_i$ and a private value $w_i(s_i) \ge 0$ for the object, the type profile has a common prior whose marginals are strictly positive, and utilities are quasilinear. The mechanism asks each bidder for its type. At each profile of reports the [auction](is-feasible.md) gives the object to bidder $j$ with probability $q_j \ge 0$, where $\sum_j q_j \le 1$, and charges it $x_j \in \mathbb{R}$. Bidder $i$ of type $s_i$ then has the utility $q_i w_i(s_i) - x_i$.

An auction is called a *full-extraction auction* for the values $w$ if, when all bidders report truthfully,

- it [allocates the object to a bidder with the highest value](allocates-to-highest.md) whenever that value is positive: only bidders with the highest value get it with positive probability, and these probabilities add up to $1$;
- it satisfies interim individual rationality with equality for every type: the [interim expected utility](../revelation-principle/interim-utility.md) of every type of every bidder is $0$.

The [conditional belief](belief.md) of type $s_i$ of bidder $i$ is $\Pr[s_{-i} \mid s_i]$, viewed as a vector indexed by $s_{-i}$.

1. If for every bidder $i$ the conditional beliefs are linearly independent across $s_i$, then for every choice of the value functions $w_i$ there is a full-extraction auction that is [dominant-strategy incentive compatible](../revelation-principle/is-dominant-strategy-incentive-compatibl.md). Its [expected revenue](revenue-2.md) is the [full expected surplus](full-surplus.md) $\mathbb{E}[\max_i w_i(s_i)]$, where the maximum is read as $0$ if there is no bidder.
2. Conversely, if the condition in 1 fails for some bidder, then for some choice of values there is no dominant-strategy incentive-compatible full-extraction auction.
3. For every choice of values there is a [Bayesian incentive-compatible](../revelation-principle/is-bayes-incentive-compatible.md) full-extraction auction, with truthful reporting a [Bayes–Nash equilibrium](../revelation-principle/is-bayes-nash.md) and with expected revenue $\mathbb{E}[\max_i w_i(s_i)]$, if and only if no type's conditional belief is a convex combination of the conditional beliefs of the bidder's other types.

## Remarks

If there is at least one bidder, the auctions in 1 and 3 can be chosen so that at every profile one bidder with the highest value gets the object with probability $1$. The auctions of the proof below do this. This is not part of the formal statement.

## Proof sketch

If there is no bidder, the three claims are immediate. Suppose that there is at least one.

*Independent beliefs.* The Vickrey auction gives the object to one bidder with the highest value, and it is dominant-strategy incentive compatible by the [Vickrey–Clarke–Groves theorem](../vickrey-clarke-groves-mechanisms/is-incentive-compatible-groves.md). Since the beliefs of bidder $i$ are linearly independent, there is a fee $r_i(s_{-i})$ whose conditional expectation under the belief of each type $s_i$ is the expected utility of that type in the Vickrey auction. Charge this fee as well. It does not depend on the report of bidder $i$, so the incentives stay, and every interim utility becomes $0$. The expected revenue is then the expected value of the allocation, which is $\mathbb{E}[\max_i w_i(s_i)]$.

*Dependent beliefs.* Let $\sum_{s_i} \alpha(s_i) \Pr[\,\cdot \mid s_i] = 0$ with $\alpha \ne 0$. Give bidder $i$ positive values $v(s_i)$ and all others the value $0$. In a full-extraction auction bidder $i$ always wins, so by dominant-strategy incentives its payment does not depend on its report. Each $v(s_i)$ is the conditional expectation of this payment, hence $\sum_{s_i} \alpha(s_i) v(s_i) = 0$. This fails for suitable positive values $v$.

*Bayesian incentives, sufficiency.* If the belief of type $r$ of bidder $i$ is not in the convex hull of the other beliefs, a separating hyperplane gives a lottery $z_r(s_{-i})$ with expectation $0$ under the belief of $r$ and positive expectation under the belief of every other type. Allocate as in the Vickrey auction, and charge the report $r$ the expected value of its allocation under the value and the belief of type $r$, plus a large multiple of $z_r$. Then every interim utility is $0$ and no misreport gains.

*Bayesian incentives, necessity.* Suppose that the belief of type $s$ of bidder $i$ is a convex combination of the beliefs of its other types. Give bidder $i$ the value $1$ in type $s$ and $2$ in its other types, and all other bidders the value $0$. In a full-extraction auction bidder $i$ always wins. Its payment after the report $s$ has conditional expectation $1$ under the belief of $s$ and, by the incentive constraints, at least $2$ under the belief of every other type. The convex combination gives $1 \ge 2$, a contradiction.

## Sources

- Jacques Cremer and Richard P. McLean, "Full Extraction of the Surplus in Bayesian and Dominant Strategy Auctions", Econometrica 56(6), 1988, pp. 1247–1257, Lemma 1 (full extraction means binding individual rationality and efficient allocation), Theorem 1 (dominant-strategy auctions; the full-rank condition on the belief matrices) and Theorem 2 (Bayesian auctions; no type's belief is a convex combination of the other types' beliefs).
