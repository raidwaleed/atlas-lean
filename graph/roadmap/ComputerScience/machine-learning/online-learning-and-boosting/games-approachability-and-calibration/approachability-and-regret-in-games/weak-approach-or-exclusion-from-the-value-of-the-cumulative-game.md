# Weak approach or exclusion from the value of the cumulative game

Let $A,B$ be finite nonempty action sets, $g:A\times B\to\mathbb R^k$ a vector payoff,
and $C\subseteq\mathbb R^k$ nonempty and closed. Write $d(z,C)=\inf_{c\in C}\lVert z-c\rVert$
for Euclidean distance to $C$. In the $n$-stage game both players observe earlier action
pairs and draw their current actions independently conditional on the past. Write
$\bar g_n=n^{-1}\sum_{m=1}^n g(a_m,b_m)$ for the realized average payoff.

Suppose the [differential game of cumulated payoffs](value-of-the-cumulated-payoff-differential-game.md)
has value $v$ for terminal cost $d(G(1),C)$. Here $G(t)=\int_0^t g(x(s),y(s))\,ds$
for $0\le t\le 1$, where $x,y$ are measurable controls in the probability simplices
on $A,B$, respectively, and $g$ extends bilinearly to mixed actions.
Player 1 minimizes and player 2 maximizes. The value is the common upper and lower value,
each taken over nonanticipative strategies of one player against controls of the other.

1. If $v=0$, player 1 can [weakly approach](weak-approachability.md) $C$.
2. If $v=\eta > 0$, player 2 can weakly approach the closed exterior
   $C^{\eta/2}=\{z\in\mathbb R^k:d(z,C)\ge\eta/2\}$ and hence
   [weakly exclude](weak-excludability.md) $C$.

In each case, for the indicated set $D$ and every $\varepsilon > 0$ there is an integer
$N\ge 1$ such that for each $n\ge N$ the indicated player has a strategy guaranteeing
$\mathbb E[d(\bar g_n,D)]\le\varepsilon$ against every opposing strategy. The strategy
may depend on $n$. In the second case the distance in this guarantee is to the exterior,
not to $C$.

For the empty target, use $d(z,\emptyset)=+\infty$ separately: every positive-radius
exterior is the whole space, so player 2 weakly excludes the empty set.

## Depends on

- [Weak approachability](weak-approachability.md)
- [Weak excludability](weak-excludability.md)
- [Value of the differential game of cumulated payoffs](value-of-the-cumulated-payoff-differential-game.md)

## Proof depends on

- [A finite-action strategy tracking a nonanticipative payoff guide](a-finite-action-strategy-tracking-a-nonanticipative-payoff-guide.md)
- [Cauchy–Schwarz for finite sums](../../../../../Algebra/big-operators/cauchy-schwarz-for-finite-sums/statement.md)
- [The distance to a set is 1-Lipschitz](../../../../../Topology/metric-spaces/distance-to-a-set.md), for nonempty sets
- [Distance to a set compared with distance to a member](../../../../../Topology/metric-spaces/hausdorff-distance-between-sets/distance-to-a-set-compared-with-distance-to-a-member.md)

## Sources

- The two implications for realized actions, including the radius $\eta/2$, are derived here.

- V. Perchet, *Approachability, regret and calibration: implications and equivalences*, Journal of Dynamics and Games 1(2) (2014), 181–254. In arXiv:1301.2663v1 (2013), proof sketch of Theorem 1.9, p. 28 (not read; unverified), for the discretization and the transfer for both players. <https://arxiv.org/abs/1301.2663v1>

- V. Perchet and M. Quincampoix, *A differential game on Wasserstein space. Application to weak approachability with partial monitoring*, Journal of Dynamics and Games 6(1) (2019), 65–85. In arXiv:1811.04575v1 (2018), §1.1, p. 2, footnote 1 (not read; unverified), and Theorem 11 with its proof, pp. 10–11 (not read; unverified), for the variant with observed mixed actions. <https://arxiv.org/abs/1811.04575v1>

- N. Vieille, *Weak approachability*, Mathematics of Operations Research 17(4) (1992), 781–791 (not read; unverified), for the original argument as credited by Perchet, p. 28 (not read; unverified). <https://doi.org/10.1287/moor.17.4.781>
