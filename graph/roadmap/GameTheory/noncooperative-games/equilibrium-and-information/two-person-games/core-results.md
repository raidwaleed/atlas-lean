# Two-person games: core results

Games between two players, above all zero-sum games: values and optimal strategies on finite and infinite strategy sets, the shape of the sets of solutions, and games without a value.

Mathematics Subject Classification (MSC2020): 91A05.

## Depends on

- [Von Neumann's minimax theorem](../../von-neumann-s-minimax-theorem/matrix-game-minimax.md)
- [Nash equilibrium of a bimatrix game](../../bimatrix-games-and-the-lemke-howson-algorithm/is-bimatrix-nash.md)

## Proof depends on

None.

## Expansion

These items of the list have a page, which gives the statement and its hypotheses; where an item follows from its page in one more step, the item says how:

- Skew-symmetric matrix games have value zero and a common set of optimal strategies: [Symmetric zero-sum game and its solutions](../../../../ComputerScience/algebraic-and-numerical-algorithms/linear-programs-as-symmetric-zero-sum-games/symmetric-zero-sum-game.md), where the solutions $z$ of the game are the optimal strategies of either player: on that page a player who uses $z$ receives $Pz$ from the opponent's pure strategies, and because $P^{\mathsf T} = -P$ the condition $Pz \ge 0$ is the same for both
- Kaplansky’s theorem: a completely mixed matrix game is square and both players have unique optimal strategies: [Kaplansky's theorem on completely mixed matrix games](completely-mixed-matrix-games.md)
- Ville–Glicksberg minimax theorem for continuous payoffs on compact strategy spaces: [Debreu–Glicksberg–Fan continuous game equilibrium existence theorem](../../infinite-discontinuous-and-supermodular-games/debreu-glicksberg-fan-existence.md), which states the existence of equilibria: for two players with the continuous payoffs $u$ and $-u$ on nonempty compact Hausdorff spaces, its second part gives an equilibrium in mixed strategies, and this is a saddle point of the expected payoff, so the maximin and the minimax over mixed strategies are attained and equal
- Finitely supported optimal strategies in compact zero-sum games with a continuous finite-rank separable payoff: [Finitely supported optimal strategies in separable zero-sum games](finitely-supported-strategies-in-separable-games.md)
- A continuous zero-sum payoff on the square convex in the minimizing player’s action admits an optimal pure action for that player: [Optimal pure actions in convex zero-sum games on the unit square](pure-actions-in-convex-games-on-the-square.md)

A good expansion replaces this node by pages that each state one result and cite the source they follow. At least these are still missing, in this order:

1. Bohnenblust–Karlin–Shapley relation between the dimensions of the two sets of optimal strategies
2. Shapley–Snow theorem: extreme optimal strategies come from square submatrices; a part, a special case or a related result is on [Optimal strategy sets of a finite zero-sum game are convex polytopes](../../von-neumann-s-minimax-theorem/optimal-strategy-sets-of-a-matrix-game/optimal-strategy-sets-are-convex-polytopes.md)
3. Sion–Wolfe example of a game on the unit square without a value

Search the graph for each of them first, and link a page that states it. Before you remove this node, compare the folder with a graduate textbook or a survey of the subject, and leave a node for each part of the subject that has no page.

## Related topics

- [Von Neumann's minimax theorem](../../von-neumann-s-minimax-theorem/README.md)
- [Bimatrix games and the Lemke–Howson algorithm](../../bimatrix-games-and-the-lemke-howson-algorithm/README.md)
- [Regrets and cycling in matrix games](../../regrets-and-cycling-in-matrix-games/README.md)
- [Linear Programs as Symmetric Zero-Sum Games](../../../../ComputerScience/algebraic-and-numerical-algorithms/linear-programs-as-symmetric-zero-sum-games/README.md)
- [Sion’s minimax theorem](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/sion-s-minimax-theorem/README.md)
- [Support enumeration](../../support-enumeration/README.md)

## Sources

- Associate Editors of Mathematical Reviews and zbMATH, [*MSC2020-Mathematics Subject Classification System*](https://msc2020.org/MSC_2020.pdf), 2020, code 91A05, for the scope of the subject.
