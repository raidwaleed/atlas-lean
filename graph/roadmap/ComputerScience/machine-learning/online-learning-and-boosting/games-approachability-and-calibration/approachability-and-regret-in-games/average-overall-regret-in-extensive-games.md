# Average overall regret in extensive-form games

Let $\sigma^1,\ldots,\sigma^T$ be behavior profiles in a [finite extensive-form game](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/finite-extensive-form-game-with-information-sets.md), with $T\ge 1$. For player $i$ let $\Sigma_i$ be the set of [behavior strategies](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/behavior-strategy.md), $\sigma_{-i}^t$ the other players' strategies at round $t$, and $u_i$ the [expected terminal payoff](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/expected-payoff.md) of player $i$ under a profile, for the [distribution on terminal histories](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/tree-semantics.md) that the profile induces.

Player $i$'s average overall regret compares play to a single strategy fixed across the rounds:

$$
R_i^T=\frac{1}{T}\sup_{\tau_i\in\Sigma_i}
\sum_{t=1}^T\bigl(u_i(\tau_i,\sigma_{-i}^t)-u_i(\sigma^t)\bigr).
$$

For $T=0$ the regret is read as $0$.

## Remarks

The source's claims beyond the statement above. For $T\ge1$: if player $i$ has [perfect recall](../../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-recall.md), the supremum is a maximum.

Derived here, also for $T\ge1$: if player $i$ has perfect recall, this maximum is attained by a pure strategy of player $i$. Without perfect recall the supremum is a maximum too, but a pure strategy need not attain it.

## Sources

- M. Zinkevich, M. Johanson, M. Bowling and C. Piccione, [*Regret Minimization in Games with Incomplete Information*](https://proceedings.neurips.cc/paper_files/paper/2007/file/08d98638c6fcd194a4b1e6992063e944-Paper.pdf), Advances in Neural Information Processing Systems 20 (2007), §§2.1 and 2.3, PDF p. 3, (3).
- R. Gibson, [*Regret Minimization in Games and the Development of Champion Multiplayer Computer Poker-Playing Agents*](https://doi.org/10.7939/R39P2WF2V), PhD thesis, University of Alberta (2014), deposited version, §2.2, (2.2), p. 15, for cumulative regret in the general game.
