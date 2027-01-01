# Hardwired parsimony score as a minimum multiterminal cut

Let $N$ be a finite phylogenetic network on a finite set $X$ (rooted: a directed acyclic graph with one root, no indegree-1 outdegree-1 nodes and leaves bijectively labelled by $X$; or unrooted: a connected undirected graph without degree-2 nodes and with leaves bijectively labelled by $X$). Let $p\ge1$. A $p$-state character is a map $\alpha: X \to \{1,\dots,p\}$; an extension $\tau$ of $\alpha$ assigns states in $\{1,\dots,p\}$ to all nodes of $N$ agreeing with $\alpha$ on $X$. The **hardwired parsimony score** is

$$
PS_{\mathrm{hw}}(N,\alpha) = \min_{\tau} \sum_{(u,v) \in E(N)} \mathbf{1}[\tau(u) \neq \tau(v)],
$$

the minimum over extensions $\tau$ of the number of edges of $N$ whose endpoints receive different states.

Let $G$ be the undirected multigraph obtained from $N$ by merging, for each $i = 1,\dots,p$, all leaves $x$ with $\alpha(x) = i$ into a single terminal $\gamma_i$. Every edge of $N$ is kept, so that $G$ can have parallel edges and loops, and $\gamma_i$ is an isolated node of $G$ if no leaf has state $i$. A multiterminal cut of $(G,\{\gamma_1,\dots,\gamma_p\})$ is a set of edges whose removal places any two distinct terminals in different connected components. Then (Theorem 3.1)

$$
PS_{\mathrm{hw}}(N,\alpha) = \min\{|E'| : E' \text{ is a multiterminal cut of } (G,\{\gamma_1,\dots,\gamma_p\})\}.
$$

See [Hardwired parsimony score of a rooted binary tree](hardwired-parsimony-score-of-a-rooted-binary-tree.md) and [Complexity of computing the hardwired parsimony score](complexity-of-the-hardwired-parsimony-score.md).

## Proof sketch

The edges changing state in an optimal extension separate any two distinct terminals, so they form a multiterminal cut; conversely, labelling every node by the state of the terminal in its component after removing a minimum cut (and any fixed state for components without a terminal) is an extension whose changes lie inside the cut.

## Remarks

The source's claims beyond the statement above.

When $N$ is a tree the hardwired score is the ordinary small-parsimony score.

The paper also shows that the extended Fitch heuristic previously proposed for rooted networks does not always compute the hardwired score, even for binary characters on a three-leaf tree-child time-consistent network (not read; unverified).

## Sources

- Mareike Fischer, Leo van Iersel, Steven Kelk, Celine Scornavacca, On computing the maximum parsimony score of a phylogenetic network, arXiv:1302.2430 (2013). <https://doi.org/10.48550/arXiv.1302.2430>. Published version: SIAM Journal on Discrete Mathematics 29(1) (2015), 559–585, <https://doi.org/10.1137/140959948>; locators above refer to the arXiv version.
