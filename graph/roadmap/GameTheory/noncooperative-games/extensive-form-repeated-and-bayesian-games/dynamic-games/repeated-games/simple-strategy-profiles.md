# Simple strategy profiles in discounted repeated games

Let $n \ge 1$ players have nonempty action sets $A_1, \dots, A_n$, let $A = A_1 \times \dots \times A_n$, and let the stage payoffs $u_i \colon A \to \mathbb{R}$ be bounded. The stage game is played in the periods $t = 0, 1, 2, \dots$, all past actions are observed, the players use pure strategies, and they discount with a common factor $\delta \in (0, 1)$. A path is a sequence $Q = (Q(0), Q(1), \dots)$ in $A$. For a path $Q$, a player $i$ and a period $t \ge 0$ let

$$
V_i(Q; t) = (1 - \delta) \sum_{s=0}^{\infty} \delta^s u_i(Q(t+s)), \qquad V_i(Q) = V_i(Q; 0).
$$

Let $Q^0, Q^1, \dots, Q^n$ be paths. The simple strategy profile $\sigma(Q^0, Q^1, \dots, Q^n)$ is the following profile of pure strategies: the players begin with the path $Q^0$; if in some period exactly one player $j$ does not play her action on the path that is being followed, the players begin the path $Q^j$ in the next period; in all other cases they continue the path that is being followed.

Consider the condition that

$$
(1 - \delta)\, u_i\bigl(b, Q^j_{-i}(t)\bigr) + \delta\, V_i(Q^i) \le V_i(Q^j; t)
$$

for all $j \in \{0, 1, \dots, n\}$, all players $i$, all periods $t \ge 0$ and all $b \in A_i$ with $b \ne Q^j_i(t)$, where $Q^j_{-i}(t)$ denotes the actions of the players other than $i$ in $Q^j(t)$.

If this condition holds, then $\sigma(Q^0, Q^1, \dots, Q^n)$ is a subgame perfect equilibrium. Conversely, if every $A_i$ has at least two elements and $\sigma(Q^0, Q^1, \dots, Q^n)$ is a subgame perfect equilibrium, then the condition holds.

## Expansion

After every history the simple strategy profile prescribes the rest of one of the paths $Q^j$ from some period $t$ on. If player $i$ changes only her next action, to some $b \ne Q^j_i(t)$, she gets the left side of the inequality, and without the change she gets the right side. By the one-shot deviation principle the profile is a subgame perfect equilibrium if and only if no such change is profitable after any history. If every player has at least two actions, then every path $Q^j$ and every period $t$ of it occur after some history. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Abreu's article for simple strategy profiles, compare the statement and the assumptions on the action sets with it and give the place.

## Depends on

- [Is Subgame Perfect](../../is-subgame-perfect.md)

## Proof depends on

- [One-shot deviation principle](../../is-subgame-perfect-iff-one-shot.md)

## Sources

- D. Abreu, "On the theory of infinitely repeated games with discounting", *Econometrica* 56 (1988), 383–396 (not read; unverified).
