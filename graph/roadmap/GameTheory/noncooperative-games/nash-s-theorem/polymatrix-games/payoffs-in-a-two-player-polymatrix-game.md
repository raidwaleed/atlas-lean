# Payoffs in a two-player polymatrix game

Take a [polymatrix game](polymatrix-game.md) with two players $0$ and $1$, strategy sets $S_0$ and $S_1$ and cost matrices $C_{01}$ and $C_{10}$. Let $A(a, b) = -C_{01}(a, b)$ and $B(a, b) = -C_{10}(b, a)$ for $a \in S_0$ and $b \in S_1$ be the payoff matrices of [its bimatrix game](two-player-polymatrix-games-as-bimatrix-games.md). At every strategy profile $s = (s_0, s_1)$, minus the [cost](cost-of-a-player-in-a-polymatrix-game.md) of player $0$ is $A(s_0, s_1)$, and minus the cost of player $1$ is $B(s_0, s_1)$. These are the payoffs of the two players at $s$ in the bimatrix game with payoff matrices $A$ and $B$.

## Proof sketch

For two players the sum in the cost of a player has one term. So the cost of player $0$ is $C_{01}(s_0, s_1) = -A(s_0, s_1)$, and the cost of player $1$ is $C_{10}(s_1, s_0) = -B(s_0, s_1)$.

## Sources

- Elena B. Janovskaja, "Equilibrium Points in Polymatrix Games", Litovskii Matematicheskii Sbornik, 1968.
- Joseph T. Howson Jr., "Equilibria of Polymatrix Games", Management Science, 1972.
