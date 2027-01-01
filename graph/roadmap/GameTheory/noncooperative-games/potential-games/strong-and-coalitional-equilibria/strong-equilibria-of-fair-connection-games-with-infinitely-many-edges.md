# Strong equilibria of fair connection games with infinitely many edges

Let $G$ be a [fair connection game](../../atomic-congestion-games-with-affine-delays/atomic-congestion-efficiency/fair-connection-game-on-a-network.md) with $k$ players on a directed graph whose set of edges may be infinite, where parallel edges are allowed and every edge $e$ has a cost $c_e \ge 0$. At a profile $s$ every player $i$ chooses a simple directed path $s_i$ from its source to its sink, which has finitely many edges, and pays $\sum_{e \in s_i} c_e / n_e(s)$, where $n_e(s)$ is the number of players whose path uses $e$. Let $C(s)$ be the total cost of the finitely many edges that at least one player uses at $s$, and let $H_k = \sum_{j=1}^k 1/j$.

**Theorem.** Every [strong equilibrium](strong-equilibrium-strong-nash-equilibrium-and-k-resilience.md) $s$ of $G$ satisfies $C(s) \le H_k \cdot C(s^*)$ for every profile $s^*$.

## Proof sketch

Keep only the edges on the paths of $s$ and $s^*$, which are finitely many. Every profile of the game on these edges is a profile of $G$ in which every player pays the same, so $s$ is a strong equilibrium of the smaller game, and $C(s)$ and $C(s^*)$ are the same in both games. The bound for finitely many edges gives the claim.

## Depends on

- [Strong equilibrium](strong-equilibrium-strong-nash-equilibrium-and-k-resilience.md)
- [Fair connection game on a network](../../atomic-congestion-games-with-affine-delays/atomic-congestion-efficiency/fair-connection-game-on-a-network.md)

## Proof depends on

- [Strong equilibria of fair cost-sharing games cost at most H_k times the optimum](strong-equilibria-of-fair-cost-sharing-games-cost-at-most-h-k-times-the-optimum.md)

## Expansion

- The restriction of a fair connection game to a finite set of edges that contains the paths of two given profiles, with the same payments at every profile of the restricted game.

## Sources

- Amir Epstein, Michal Feldman and Yishay Mansour, "Strong Equilibrium in Cost Sharing Connection Games", Games and Economic Behavior 67 (2009), 51–68, for fair connection games, strong equilibria and the bound $H(n)$ for $n$ players (Theorem 3.7). The statement for infinitely many edges is derived here.
