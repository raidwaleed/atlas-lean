# Optimal penal codes in discounted repeated games

Let $n \ge 1$ players have finite nonempty action sets $A_1, \dots, A_n$, let $A = A_1 \times \dots \times A_n$, and let $u_i \colon A \to \mathbb{R}$ be the stage payoffs. The stage game is played in the periods $t = 0, 1, 2, \dots$, all past actions are observed, the players use pure strategies, and they discount with a common factor $\delta \in (0, 1)$. The payoff of player $i$ from a path $Q = (Q(0), Q(1), \dots)$ in $A$ is $V_i(Q) = (1 - \delta) \sum_{t=0}^{\infty} \delta^t u_i(Q(t))$. For paths $Q^0, Q^1, \dots, Q^n$ let $\sigma(Q^0, Q^1, \dots, Q^n)$ be the [simple strategy profile](simple-strategy-profiles.md) that begins with $Q^0$ and begins $Q^j$ anew after every period in which exactly one player $j$ departs from the path that is being followed.

Suppose that the repeated game has a subgame perfect equilibrium in pure strategies. Then for every player $i$ there is a least payoff $w_i$ of player $i$ among all subgame perfect equilibria in pure strategies, and there are paths $Q^1, \dots, Q^n$ with the following properties:

1. $V_i(Q^i) = w_i$ for every player $i$, and $\sigma(Q^i, Q^1, \dots, Q^n)$ is a subgame perfect equilibrium;
2. a path $Q^0$ is the play of some subgame perfect equilibrium in pure strategies if and only if $\sigma(Q^0, Q^1, \dots, Q^n)$ is a subgame perfect equilibrium.

## Expansion

Let $w_i$ be the infimum of the payoffs of player $i$ in subgame perfect equilibria in pure strategies. After a departure by player $i$ from the play of such an equilibrium the continuation is again a subgame perfect equilibrium of the repeated game, so it gives $i$ at least $w_i$. Hence at every period $t$ of the play $Q$ of an equilibrium no player $i$ gains by another action followed by the payoff $w_i$. For a fixed player $i$ take equilibria whose payoffs for $i$ converge to $w_i$. Since the action sets are finite, a subsequence of their plays converges in every period to a path $Q^i$. The payoffs are continuous for this convergence, so $V_i(Q^i) = w_i$, and the inequalities just described hold along $Q^i$ for all players. So for each $i$ the family $Q^i, Q^1, \dots, Q^n$ satisfies the condition for simple strategy profiles, and so does the family $Q^0, Q^1, \dots, Q^n$ when $Q^0$ is the play of a subgame perfect equilibrium in pure strategies. Conversely, $Q^0$ is the play of $\sigma(Q^0, Q^1, \dots, Q^n)$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Abreu's article for optimal penal codes, compare the statement and the assumptions on the action sets with it and give the place.

## Depends on

- [Simple strategy profiles in discounted repeated games](simple-strategy-profiles.md)
- [Is Subgame Perfect](../../is-subgame-perfect.md)

## Proof depends on

- [Simple strategy profiles in discounted repeated games](simple-strategy-profiles.md)

## Sources

- D. Abreu, "On the theory of infinitely repeated games with discounting", *Econometrica* 56 (1988), 383–396 (not read; unverified).
