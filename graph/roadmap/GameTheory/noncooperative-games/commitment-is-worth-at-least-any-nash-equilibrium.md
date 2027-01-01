# Optimal mixed commitment and Nash equilibria in bimatrix games

In a bimatrix game with leader payoff matrix $A$ and follower payoff matrix $B$, under leader-favourable tie-breaking, the optimal value of committing to a mixed strategy is at least $x^{*\top} A y^*$ for every mixed Nash equilibrium $(x^*, y^*)$.

Let $M$ and $N$ be finite nonempty sets of pure strategies of the leader (the rows) and of the follower (the columns), and let $A, B \in \mathbb{R}^{M \times N}$. The leader commits to a mixed strategy $x$, and the follower plays a [pure best response](bimatrix-games-and-the-lemke-howson-algorithm/best-responses-2.md) to $x$, that is, a column $j$ in the set $\mathrm{BR}(x)$ of the columns that maximize $(x^\top B)_j$. Ties are broken in the leader's favour, so the value to the leader of [committing to $x$](optimal-mixed-commitment/optimal-strategy-to-commit-to.md) is $\max_{j \in \mathrm{BR}(x)} (x^\top A)_j$.

**Theorem.** This value has a maximum $v^*$ over all mixed strategies $x$ of the leader, and $v^* \ge x^{*\top} A y^*$ for every [mixed Nash equilibrium](bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md) $(x^*, y^*)$ of the game $(A, B)$, in which both players choose at the same time.

## Proof sketch

The maximum exists because there are finitely many columns $j$, each set $\{x : j \in \mathrm{BR}(x)\}$ is compact, these sets cover the nonempty set of mixed strategies $x$, since every $x$ has a best response, and $(x^\top A)_j$ is continuous in $x$. See [The best feasible linear program gives an optimal mixed strategy to commit to](optimal-mixed-commitment/best-feasible-program-gives-an-optimal-commitment.md).

By the [best response condition](bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash-iff.md) every pure strategy $j$ in the support of $y^*$ is a follower best response to $x^*$. If the leader commits to $x^*$, the follower picks a best response $j$ maximizing the leader's payoff among best responses, so the leader gets $\max_{j \in \mathrm{BR}(x^*)} (x^{*\top} A)_j \ge \sum_j y^*_j (x^{*\top} A)_j = x^{*\top} A y^*$, since $y^*$ is a convex combination of best responses. The optimal commitment value is at least this.

## Sources

- V. Conitzer and T. Sandholm, *Computing the optimal strategy to commit to*, ACM EC 2006, Section 1 (commitment can only help the leader under favourable tie-breaking). Background reference. <https://users.cs.duke.edu/~conitzer/commitEC06.pdf>
