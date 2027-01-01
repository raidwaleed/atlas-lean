# The modular mean-payoff game of a reachability game has the same winner

Let $G$ be a [reachability game over $\mathbb Z^k$](reachability-games-over-integer-vectors.md) with initial vertex $v_0$ in which no two edges have the same start and the same end. Player 1 has a winning modular strategy, for the lim-inf mean payoff $\ge 0$ in every dimension, in the [modular mean-payoff game](modular-mean-payoff-game-of-a-reachability-game.md) of $G$ exactly when player 1 wins $G$ from $v_0$ (Lemmas 17 and 18).

## Proof sketch

In the source's proof (Chatterjee and Velner, Lemmas 17 and 18, pp. 22–23), player 1 must exit $A_1$ and must reach $v^*$ on every play, or some dimension has mean payoff $-1$; the first $2k$ dimensions force the accumulated vector to be exactly $\vec0$ when $v^*$ is entered, and because a modular strategy cannot depend on earlier invocations, a modular winning strategy exists if and only if player 1 wins the reachability game.

## Depends on

- [The modular mean-payoff game of a reachability game](modular-mean-payoff-game-of-a-reachability-game.md)
- [Weighted recursive game graphs and modular strategies for mean-payoff objectives](weighted-recursive-game-graphs-and-modular-strategies.md)
- [Reachability games over integer vectors](reachability-games-over-integer-vectors.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md), to bound the number of rounds player 1 needs to win $G$

## Sources

- Krishnendu Chatterjee and Yaron Velner, *Hyperplane separation technique for multidimensional mean-payoff games*, *Journal of Computer and System Sciences* 88, 2017, pp. 236–259, doi:[10.1016/j.jcss.2017.04.005](https://doi.org/10.1016/j.jcss.2017.04.005); read in arXiv:1210.3141v2 ([arXiv](https://arxiv.org/abs/1210.3141v2)), whose numbering and pages are used: Section 4.1, Observation 1 and Lemmas 17 and 18 with their proofs, pp. 22–23.
