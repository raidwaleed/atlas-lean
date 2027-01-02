# Cooperative facility location game

A *facility location instance* has finitely many facilities $i$, at least one of them, with opening costs $f_i$, and finitely many agents $j$, with connection costs $d(i, j)$ between facility $i$ and agent $j$. The costs are real numbers; they are meant to be nonnegative, but the definition does not need this. The *cooperative facility location game* of the instance is the [cost-sharing game](cost-sharing-game-and-its-approximate-core.md) on the agents with $c(\emptyset) = 0$ and, for every nonempty coalition $S$ of agents,

$$
c(S) = \min_{F \ne \emptyset} \Bigl( \sum_{i \in F} f_i + \sum_{j \in S} \min_{i \in F} d(i, j) \Bigr),
$$

where $F$ runs over the nonempty sets of facilities, the facilities that are opened.

## Remarks

The source's claims beyond the statement above. If $f_i \ge 0$ and $d(i, j) \ge 0$ for all $i$ and $j$, the game is subadditive: $c(S \cup T) \le c(S) + c(T)$ for all coalitions $S$ and $T$. Derived here: for nonempty $S$ and $T$ open the facilities of a cheapest set for $S$ and of a cheapest set for $T$.

An instance with $f_i \ge 0$ for every $i$ is *metric* if its connection costs extend to a metric on the facilities and the agents together, where distinct points may have distance $0$ (a pseudometric), so that a facility and an agent can be at the same place. The connection costs are then nonnegative too.

Derived here: if all costs are nonnegative, then for nonempty $S$ the cost $c(S)$ is the optimal cost of the [uncapacitated facility location problem](../../../TheoryOfComputation/np-completeness/set-systems-and-location/facility-location/facility-location-formulation-and-lp-bound.md) with the agents of $S$ as customers.

## Sources

- Kamal Jain and Mohammad Mahdian, "Cost Sharing", Algorithmic Game Theory, Cambridge University Press, 2007.
