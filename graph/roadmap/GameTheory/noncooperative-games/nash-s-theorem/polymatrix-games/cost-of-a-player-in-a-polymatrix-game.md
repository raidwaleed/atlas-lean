# Cost of a player in a polymatrix game

In a [polymatrix game](polymatrix-game.md) with a finite set $I$ of players, strategy sets $S_i$ and cost matrices $C_{ij}$, the *cost* of player $i$ at the strategy profile $s = (s_j)_{j \in I}$, with $s_j \in S_j$, is

$$
\sum_{j \ne i} C_{ij}(s_i, s_j),
$$

the sum over all players $j$ other than $i$. If $i$ is the only player, the sum is empty and the cost is $0$.

## Remarks

The source's claims beyond the statement above. With infinitely many players the same sum is the cost of player $i$ at $s$ whenever it converges absolutely. Without that it need not have a value, for example when every $C_{ij}$ is the constant $1$.

## Sources

- Elena B. Janovskaja, "Equilibrium Points in Polymatrix Games", Litovskii Matematicheskii Sbornik, 1968.
- Joseph T. Howson Jr., "Equilibria of Polymatrix Games", Management Science, 1972.
