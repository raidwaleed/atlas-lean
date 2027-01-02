# Complexity of computing the hardwired parsimony score

The input is a finite phylogenetic network $N$ on a finite set $X$, rooted or unrooted, and a $p$-state character $\alpha: X \to \{1,\dots,p\}$. The task is to compute the hardwired parsimony score $PS_{\mathrm{hw}}(N,\alpha)$ of [Hardwired parsimony score as a minimum multiterminal cut](hardwired-parsimony-score-as-a-minimum-multiterminal-cut.md).

1. For a binary character ($p = 2$) the hardwired score is computable in polynomial time, as a minimum $s$-$t$ cut (Corollary 3.2).
2. For every fixed $p \ge 3$ computing the hardwired score is NP-hard and APX-hard, for rooted and unrooted networks alike (Corollary 3.3).
3. The hardwired score is fixed-parameter tractable in the score itself, and admits a polynomial-time $1.3438$-approximation for every $p$ and a $\tfrac{12}{11}$-approximation for $p = 3$ (Corollary 3.4).

## Depends on

- [Hardwired parsimony score as a minimum multiterminal cut](hardwired-parsimony-score-as-a-minimum-multiterminal-cut.md)
- [Polynomial-time computable functions](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)
- [NP-hardness](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md)
- [Fixed-parameter tractable problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)

## Proof depends on

None.

## Expansion

- Check in the source, at Corollaries 3.2, 3.3 and 3.4, the statement of each of the three items and its conditions: the class of networks, which of the number $p$ of states and the character are fixed and which are part of the input, and the meaning of APX-hardness and of the approximation ratios.
- Divide the page into one page for each result.

Hardness for every fixed $p \ge 3$ is the reverse reduction: from a multiterminal cut instance with $p$ terminals, replace each terminal by leaves of one state attached to its neighbours and suppress degree-2 nodes; the score does not depend on edge orientation. This is an outline: an edge between two terminals is cut in every solution and is counted apart, and it remains to show how to keep the result a network, connected and without parallel edges, and how to root it. The approximation ratios and the fixed-parameter algorithm are inherited from multiterminal cut and from multicut parameterized by cut size.

## Sources

- Mareike Fischer, Leo van Iersel, Steven Kelk, Celine Scornavacca, On computing the maximum parsimony score of a phylogenetic network, arXiv:1302.2430 (2013). <https://doi.org/10.48550/arXiv.1302.2430>. Published version: SIAM Journal on Discrete Mathematics 29(1) (2015), 559–585, <https://doi.org/10.1137/140959948>; locators above refer to the arXiv version.
