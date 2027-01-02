# Tightness of the H_k bound for the price of stability on directed single-sink networks

Let $k \ge 1$ be an integer, let $H_k = \sum_{i=1}^k \frac1i$, and let $\varepsilon \ge 0$. Consider the [fair connection game](fair-connection-game-on-a-network.md) of the players $1, \dots, k$ on the following network with $k + 2$ vertices: the sources $s_1, \dots, s_k$ of the players, a hub $v$, and the common sink $t$. Its edges are

- for each player $i$, a feeder from $s_i$ to $v$ of cost $0$ and a bypass from $s_i$ to $t$ of cost $1/i$;
- a trunk from $v$ to $t$ of cost $1 + \varepsilon$.

In the directed network each edge can be used only in the direction given here; in the undirected network each edge can be used in both directions.

1. For every real $r < H_k$ there is an $\varepsilon > 0$ such that, in the directed network, the profile in which every player takes its bypass is the unique [pure Nash equilibrium](../../potential-games/is-pure-nash.md), and its social cost is greater than $r$ times the optimal social cost.
2. For $\varepsilon = 0$, in the directed network, the profile in which every player takes its bypass has social cost $H_k$, the profile in which every player takes its feeder and the trunk has social cost $1$, and both are pure Nash equilibria.
3. For every $\varepsilon \ge 0$, in the undirected network, the [price of stability](../../price-of-anarchy/is-price-of-stability.md) of the set of pure Nash equilibria, each taken as the point mass at its profile, is $1$. The profile in which every player uses the bypass of player $k$ (player $k$ directly, and every other player through its feeder, $v$ and the feeder of player $k$) is a pure Nash equilibrium of optimal social cost.

See [Price of stability of fair cost sharing is at most H(k)](../../potential-games/exists-is-pure-nash-network-cost-le.md) for the bound $H_k$.

## Proof sketch

In the directed network player $i$ has two routes: its bypass, and its feeder followed by the trunk. If every player takes its bypass, a player $i$ that changes to the trunk pays $1 + \varepsilon \ge 1/i$; so this profile is a pure Nash equilibrium. Let $\varepsilon > 0$, suppose that some players use the trunk, and let $i$ be the largest of them. At most $i$ players use the trunk, so player $i$ pays at least $(1 + \varepsilon)/i$, more than the $1/i$ of its bypass. So no other profile is a pure Nash equilibrium. The social cost is $H_k$ when every player takes its bypass, and $1 + \varepsilon$ when every player takes the trunk. So the optimal social cost is at most $1 + \varepsilon$, and item 1 holds for each $\varepsilon > 0$ with $r(1 + \varepsilon) < H_k$ if $r > 0$, and for each $\varepsilon > 0$ if $r \le 0$. For $\varepsilon = 0$, each player pays $1/k \le 1/i$ when every player takes the trunk.

In the undirected network every route enters $t$ by the trunk or by a bypass, an edge of cost at least $1/k$ that at most $k$ players share. So at every profile each player pays at least $1/k^2$, and the social cost is at least $1/k$. When every player uses the bypass of player $k$, each player pays $1/k^2$.

## Remarks

Anshelevich et al. (Section 1, on Figure 1.1) say of the directed network: "The optimal solution would connect all agents through the common path for a total cost of $1 + \epsilon$. However, if this solution were offered to the users, they would defect from it one by one to their alternative paths. The unique Nash equilibrium has a cost of $\sum_{i=1}^k \frac{1}{i} = H(k)$." As printed, the source's statement omits the hypothesis $k \ge 2$, without which its optimal cost of $1 + \epsilon$ does not hold for any $\epsilon > 0$; for $k \ge 2$ it holds when $\epsilon \le H_k - 1$. The statement above compares with the optimum itself. The optimal social cost of the directed network is $\min(1 + \varepsilon, H_k)$, since a profile in which some player uses the trunk costs at least $1 + \varepsilon$. This formula and the condition $\epsilon \le H_k - 1$ are derived here. These remarks are not part of the formal statement.

## Sources

- Elliot Anshelevich et al., "The Price of Stability for Network Design with Fair Cost Allocation", SIAM Journal on Computing, 2008, Section 1 and Figure 1.1, read in the authors' copy <https://timroughgarden.org/papers/pos.pdf>.
- Tim Roughgarden and Eva Tardos, "Introduction to the Inefficiency of Equilibria", Algorithmic Game Theory, Cambridge University Press, 2007.
- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007, Section 19.3 (Example 17.3, Figure 19.3(b), p. 494) and Open Problems ("if the edges are undirected, then the price of stability falls to 1"), read in the authors' copy <https://www.cs.cornell.edu/~eva/agtchap19.pdf>.

The case $\varepsilon = 0$ and the equilibrium of optimal social cost in the undirected network are derived here.
