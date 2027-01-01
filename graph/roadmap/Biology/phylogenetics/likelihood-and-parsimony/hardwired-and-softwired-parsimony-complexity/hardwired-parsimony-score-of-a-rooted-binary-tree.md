# Hardwired parsimony score of a rooted binary tree

Let $t$ be a [rooted binary tree](../felsenstein-s-pruning-algorithm/tree.md) with [unit costs](../small-parsimony-problem/is-unit-cost.md) on every edge, let $S$ be a finite set of states, and let $\sigma$ give an observed state $\sigma(l)\in S$ to every leaf label $l$. The hardwired parsimony score $PS_{\mathrm{hw}}(t,\sigma)$ is the least number of edges of $t$ whose two ends receive different states, over all assignments of states in $S$ to the nodes of $t$ that give each leaf the observed state of its label. Then

$$PS_{\mathrm{hw}}(t,\sigma)=\min_{s\in S}\mathrm{Sk}(t,s),$$

where $\mathrm{Sk}(t,s)$ is [Sankoff's cost](../small-parsimony-problem/sankoff.md) of $t$ with state $s$ at the root, for the observed states $\sigma$.

See [Hardwired parsimony score as a minimum multiterminal cut](hardwired-parsimony-score-as-a-minimum-multiterminal-cut.md) and [Fitch's algorithm computes the small-parsimony score](../small-parsimony-problem/fitch-score-eq.md).

## Sources

- Mareike Fischer, Leo van Iersel, Steven Kelk, Celine Scornavacca, On computing the maximum parsimony score of a phylogenetic network, arXiv:1302.2430 (2013). <https://doi.org/10.48550/arXiv.1302.2430>. Published version: SIAM Journal on Discrete Mathematics 29(1) (2015), 559–585, <https://doi.org/10.1137/140959948>.
