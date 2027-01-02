# A Nash equilibrium of a finite bimatrix game is perfect exactly when neither mixed strategy is weakly dominated

Let $M$ and $N$ be nonempty finite sets of pure strategies of players 1 and 2, let $\Delta(M)$ and $\Delta(N)$ be their sets of mixed strategies (probability vectors), and let $A, B \in \mathbb{R}^{M \times N}$ be their payoff matrices. A mixed strategy is *completely mixed* if all its coordinates are positive.

- A pair $(x, y) \in \Delta(M) \times \Delta(N)$ is a *perfect equilibrium* if there are completely mixed strategies $x^k \in \Delta(M)$ and $y^k \in \Delta(N)$, for $k = 1, 2, \dots$, with $x^k \to x$ and $y^k \to y$, such that for every $k$ the strategy $x$ maximises $x'^{\mathsf T} A y^k$ over $x' \in \Delta(M)$ and the strategy $y$ maximises $(x^k)^{\mathsf T} B y'$ over $y' \in \Delta(N)$.
- The strategy $x$ is *weakly dominated* if there is $x' \in \Delta(M)$ with $(x'^{\mathsf T} A)_j \ge (x^{\mathsf T} A)_j$ for every $j \in N$ and with strict inequality for at least one $j$. The strategy $y$ is *weakly dominated* if there is $y' \in \Delta(N)$ with $(B y')_i \ge (B y)_i$ for every $i \in M$ and with strict inequality for at least one $i$.

Let $(x, y)$ be a [Nash equilibrium of the game](../../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md) $(A, B)$. Then $(x, y)$ is a perfect equilibrium if and only if neither $x$ nor $y$ is weakly dominated.

## Remarks

The page [Perfect equilibrium](../../equilibrium-refinements-and-purification/perfect-equilibrium.md) defines perfect equilibria of finite extensive-form games with perfect recall, by equilibria of perturbed games.

## Expansion

If $x'$ weakly dominates $x$, then $x'$ earns strictly more than $x$ against every completely mixed strategy of player 2, so $x$ is a best reply to none of them. Conversely, let $x$ be a strategy that is not weakly dominated. The vectors $c_i = (A_{ij} - (x^{\mathsf T} A)_j)_{j \in N}$, for $i \in M$, generate a closed convex cone in $\mathbb{R}^N$ whose only vector with nonnegative coordinates is $0$. Strict separation of this cone from the compact set $\Delta(N)$ gives a completely mixed strategy $\bar y$ of player 2 to which $x$ is a best reply. As $x$ is also a best reply to $y$, it is one to every mixture of $y$ and $\bar y$, and mixtures that give $\bar y$ a small positive weight are completely mixed and close to $y$. The argument for player 2 is the same. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in van Damme's book for the characterisation of the perfect equilibria of bimatrix games by undominated strategies, compare the statement with it and give the place.

## Depends on

- [Nash equilibrium of a bimatrix game](../../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md)

## Proof depends on

None.

## Sources

- E. van Damme, *Stability and Perfection of Nash Equilibria*, Springer, 1987 (not read; unverified).
