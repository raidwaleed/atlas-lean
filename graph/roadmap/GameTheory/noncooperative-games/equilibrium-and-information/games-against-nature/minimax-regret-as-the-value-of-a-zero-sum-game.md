# The minimax regret of a finite decision table with randomized actions is the value of a zero-sum game

Let $A$ be a finite nonempty set of actions, $\Omega$ a finite nonempty set of states and $u : A \times \Omega \to \mathbb{R}$ a payoff function, that is, a [decision table](criteria-for-a-decision-table.md). Let

$$
r(a, \omega) = \max_{a' \in A} u(a', \omega) - u(a, \omega)
$$

be the regret of the action $a$ in the state $\omega$. Write $\Delta(A)$ and $\Delta(\Omega)$ for the sets of probability distributions on $A$ and on $\Omega$. The decision maker may randomize: the *minimax regret* of the table is the smallest possible maximum, over the states, of the expected regret of a randomized action $p \in \Delta(A)$. Then

$$
\min_{p \in \Delta(A)} \max_{\omega \in \Omega} \sum_{a \in A} p(a) \, r(a, \omega)
= \max_{q \in \Delta(\Omega)} \min_{a \in A} \sum_{\omega \in \Omega} q(\omega) \, r(a, \omega),
$$

where all the minima and maxima are attained. The common number is the [value of the zero-sum game](../../von-neumann-s-minimax-theorem/matrix-game-minimax.md) in which nature chooses a state $\omega$, the decision maker chooses an action $a$, both may randomize, and the decision maker pays $r(a, \omega)$ to nature.

## Remarks

Savage's criterion on the page on [the criteria for a decision table](criteria-for-a-decision-table.md) compares the actions without randomization, and the smallest maximum regret of a single action can be larger than the minimax regret defined here. For two actions and two states with $u(a_i, \omega_j) = 1$ if $i = j$ and $0$ otherwise, the first number is $1$ and the second is $\frac{1}{2}$.

## Expansion

Apply von Neumann's minimax theorem to the matrix with the entries $r(a, \omega)$, with nature as the maximizing player. For a fixed $p$ the expected regret is linear in $q$, so its maximum over $\Delta(\Omega)$ is attained by a distribution concentrated on one state; for a fixed $q$ it is linear in $p$, so its minimum over $\Delta(A)$ is attained by a distribution concentrated on one action. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Savage's article for the regret table and its minimax solution with randomized actions, compare the statement with it and give the place.

## Depends on

- [The criteria of Wald, Savage, Hurwicz and Laplace for a decision table](criteria-for-a-decision-table.md)
- [Von Neumann's minimax theorem](../../von-neumann-s-minimax-theorem/matrix-game-minimax.md)

## Proof depends on

- [Von Neumann's minimax theorem](../../von-neumann-s-minimax-theorem/matrix-game-minimax.md)

## Sources

- L. J. Savage, "The theory of statistical decision", *Journal of the American Statistical Association* 46 (1951), 55–67 (not read; unverified).
- R. D. Luce and H. Raiffa, *Games and Decisions*, Wiley, 1957 (not read; unverified).
