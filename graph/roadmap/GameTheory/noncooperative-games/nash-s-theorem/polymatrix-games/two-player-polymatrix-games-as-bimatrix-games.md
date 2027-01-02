# Two-player polymatrix games as bimatrix games

Let $S_0$ and $S_1$ be the strategy sets of two players $0$ and $1$. A [polymatrix game](polymatrix-game.md) with these two players consists of the cost matrices $C_{01}$ on $S_0 \times S_1$ and $C_{10}$ on $S_1 \times S_0$. Send it to the pair $(A, B)$ of real matrices on $S_0 \times S_1$, that is, of functions $S_0 \times S_1 \to \mathbb{R}$, with

$$
A(a, b) = -C_{01}(a, b), \qquad B(a, b) = -C_{10}(b, a) \qquad (a \in S_0,\ b \in S_1),
$$

the payoff matrices of players $0$ and $1$ of a bimatrix game. This correspondence is a bijection between the polymatrix games with these two players and the pairs of real matrices on $S_0 \times S_1$. Its inverse sends $(A, B)$ to the game with $C_{01}(a, b) = -A(a, b)$ and $C_{10}(b, a) = -B(a, b)$.

See [Payoffs in a two-player polymatrix game](payoffs-in-a-two-player-polymatrix-game.md) for the payoffs at a strategy profile, and [Nash equilibrium of a bimatrix game](../../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md) for the equilibria of a bimatrix game with finite strategy sets.

## Sources

- Elena B. Janovskaja, "Equilibrium Points in Polymatrix Games", Litovskii Matematicheskii Sbornik, 1968.
- Joseph T. Howson Jr., "Equilibria of Polymatrix Games", Management Science, 1972.
