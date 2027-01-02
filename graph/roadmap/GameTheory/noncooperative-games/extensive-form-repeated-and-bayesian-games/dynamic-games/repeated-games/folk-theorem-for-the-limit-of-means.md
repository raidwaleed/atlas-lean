# Folk theorem for the limit of means in pure strategies

Let $n \ge 1$ players have finite nonempty action sets $A_1, \dots, A_n$, let $A = A_1 \times \dots \times A_n$, and let $u = (u_1, \dots, u_n) \colon A \to \mathbb{R}^n$ be the payoffs of the stage game. The stage game is played in the periods $t = 0, 1, 2, \dots$, and after each period all players observe the actions chosen in it. A pure strategy of player $i$ assigns an element of $A_i$ to every finite sequence of elements of $A$, the empty one included. A profile $\sigma$ of pure strategies gives the play $a^0, a^1, a^2, \dots$ in $A$, and the payoff of player $i$ is the lower limit of means

$$
U_i(\sigma) = \liminf_{T \to \infty} \frac{1}{T} \sum_{t=0}^{T-1} u_i(a^t).
$$

A profile is a Nash equilibrium if no player can raise her payoff by changing only her own pure strategy. It is a subgame perfect equilibrium if after every finite sequence of elements of $A$ the strategies that it induces for the rest of the game form a Nash equilibrium. Let $F \subseteq \mathbb{R}^n$ be the convex hull of the vectors $u(a)$ with $a \in A$, and let

$$
\underline{v}_i = \min_{a_{-i}} \max_{b \in A_i} u_i(b, a_{-i})
$$

be the pure minmax payoff of player $i$, where $a_{-i}$ runs through the action profiles of the other players.

For every $v \in \mathbb{R}^n$ the following are equivalent:

1. $v \in F$ and $v_i \ge \underline{v}_i$ for every player $i$;
2. there is a subgame perfect equilibrium in pure strategies whose play satisfies $\frac{1}{T} \sum_{t=0}^{T-1} u(a^t) \to v$ as $T \to \infty$;
3. there is a Nash equilibrium in pure strategies whose play satisfies $\frac{1}{T} \sum_{t=0}^{T-1} u(a^t) \to v$ as $T \to \infty$.

## Expansion

If the means converge to $v$, then $v \in F$, because $F$ is closed and convex. In a Nash equilibrium player $i$ could choose in every period a best reply to the actions that the strategies of the others prescribe after the history at hand, and this would give her at least $\underline{v}_i$ in every period; so $v_i \ge \underline{v}_i$. For the converse, choose a sequence of action profiles whose mean payoffs converge to $v$, and let the players follow it. If exactly one player $i$ departs from the prescribed actions, the others then play actions that hold $i$ to at most $\underline{v}_i$ in every period, until the mean payoff of $i$ since the start of the game is at most $\underline{v}_i + 1/k$, where $k$ is the number of punishments of $i$ begun so far; then the players start the sequence again. During a punishment of $i$ the actions of $i$ are ignored. If exactly one of the other players departs during it, a punishment of that player begins, and if several of them depart, the players start the sequence again. Whenever several players depart from the sequence itself, all continue it. If no other player departs, a punishment of $i$ ends after finitely many periods, since $i$ gets at most $\underline{v}_i$ in each of them. So if all players follow their strategies after some history, their mean payoffs converge to $v$. Suppose that after some history only player $i$ departs from her strategy. If she is punished infinitely often, then her lower limit of means is at most $\underline{v}_i \le v_i$, and otherwise she gets $v_i$ in the limit. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Osborne and Rubinstein's book for the folk theorems for the limit of means, compare the statement, the payoff criterion and the treatment of payoffs equal to the minmax payoff with them and give the place.

## Depends on

- [Feasible Payoffs](../../../feasible-and-individually-rational-payoffs/feasible-payoffs.md)
- [Pure minmax payoff](../../../feasible-and-individually-rational-payoffs/pure-minmax-payoff.md)
- [Pure-strategy Nash equilibrium](../../../../not-yet-classified/part-02/strategic-game/is-nash.md), for games in strategic form
- [The convex hull of a subset](../../../../../Geometry/convex-geometry/convex-hulls/convex-hull-operator.md)

## Proof depends on

None.

## Related topics

- [Friedman's theorem for the convex hull](../../friedman-folk-theorem-convex-hull.md)

## Sources

- M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, 1994 (not read; unverified).
- R. J. Aumann and L. S. Shapley, "Long-term competition: a game-theoretic analysis", in *Essays in Game Theory: In Honor of Michael Maschler*, Springer, 1994 (not read; unverified).
