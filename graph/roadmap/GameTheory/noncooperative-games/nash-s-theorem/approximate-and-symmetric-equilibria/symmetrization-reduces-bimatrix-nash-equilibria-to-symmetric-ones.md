# Nash equilibria of a bimatrix game and of its symmetrization

Let $(A, B)$ be an $m \times n$ bimatrix game with $m, n \ge 1$ and real payoffs, and let

$$
C = \begin{pmatrix} 0 & A \\ B^\top & 0 \end{pmatrix}
$$

be the payoff matrix of the [symmetric game](symmetric-bimatrix-game.md) $(C, C^\top)$ with $m + n$ actions. Write a probability vector on these actions as $z = (p, q)$, with $p$ its first $m$ entries and $q$ its last $n$ entries.

1. Suppose that all payoffs in $A$ and $B$ are positive. If $z = (p, q)$ is a [symmetric Nash equilibrium](symmetric-bimatrix-nash-equilibrium.md) of $(C, C^\top)$, then $\sum_i p_i > 0$ and $\sum_j q_j > 0$, and the pair

    $$
    \Bigl( \frac{p}{\sum_i p_i},\ \frac{q}{\sum_j q_j} \Bigr)
    $$

    is a [Nash equilibrium](../../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md) of $(A, B)$.
2. Suppose again that all payoffs in $A$ and $B$ are positive. Then every Nash equilibrium $(x, y)$ of $(A, B)$ arises in this way: there are $\alpha, \beta > 0$ such that $(\alpha x, \beta y)$ is a symmetric Nash equilibrium of $(C, C^\top)$.
3. For any real $A$ and $B$ there is a constant $c$ such that all payoffs $A_{ij} + c$ and $B_{ij} + c$ are positive. For every real $c$, the game with payoffs $A_{ij} + c$ and $B_{ij} + c$ has the same Nash equilibria as $(A, B)$.

So parts 1 and 2 apply to an arbitrary game after a constant is added to all payoffs.

## Proof sketch

*Part 1.* If $p = 0$, then $z$ puts weight only on the second block, where every action earns $0$ against $z$, while every action of the first block earns a positive payoff. This contradicts that the support of $z$ consists of best responses. The case $q = 0$ is similar. The best-response conditions of the symmetrized game then split into those of the two original players.

*Part 2.* Let $u = x^\top A y > 0$ and $v = x^\top B y > 0$. With $\alpha = u / (u + v)$ and $\beta = v / (u + v)$, no action earns more than $uv / (u + v)$ against $(\alpha x, \beta y)$, and this is the payoff of $(\alpha x, \beta y)$ against itself.

*Part 3.* A large enough $c$ makes the finitely many payoffs positive. Adding $c$ to all payoffs of a player adds $c$ to each of that player's expected payoffs, so the best responses stay the same.

## Sources

- Christos H. Papadimitriou, "The Complexity of Finding Nash Equilibria", Algorithmic Game Theory, Cambridge University Press, 2007.
- Rahul Savani and Bernhard von Stengel, "Unit vector games", International Journal of Economic Theory 12 (2016), 7–27; in the numbering of arXiv:1501.02243v3, Proposition 2 (p. 7), stated for $A$ and $B^\top$ nonnegative without zero columns.
- Bernhard von Stengel, "Equilibrium Computation for Two-Player Games in Strategic and Extensive Form", Algorithmic Game Theory, Cambridge University Press, 2007.
