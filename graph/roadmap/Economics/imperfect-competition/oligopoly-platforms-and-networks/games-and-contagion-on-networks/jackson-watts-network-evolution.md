# Jackson–Watts improving paths and stochastic stability

From any network, improving paths of single-link changes lead to a pairwise stable network or a closed cycle, and under small random mutations the stochastically stable networks are those of minimum resistance.

**Setting.** Let $N$ be finite with $n\ge 2$, let $\mathcal G$ be the set of undirected graphs on $N$, and let $u_i:\mathcal G\to\mathbb R$ be payoffs. A graph $g$ is pairwise stable if for each $ij\in g$, $u_i(g)\ge u_i(g-ij)$ and $u_j(g)\ge u_j(g-ij)$, and for each $ij\notin g$, $u_i(g+ij)>u_i(g)$ implies $u_j(g+ij)<u_j(g)$. An improving path is a sequence $g_1,g_2,\dots$ in which each step deletes a link $ij$ with $u_i(g_k-ij)>u_i(g_k)$ or $u_j(g_k-ij)>u_j(g_k)$, or adds a link with both endpoints weakly and at least one strictly better off. A cycle is a set $\mathcal C$ of at least two networks such that any two members are joined by an improving path; it is closed if no improving path leaves it. In the dynamic process, each period a pair $ij$ is drawn from a fixed distribution in which every pair has a positive probability. The link $ij$ is deleted or added if this is improving and left as it is if not, except that with probability $\varepsilon\in(0,1)$ the opposite decision is taken. In a tree with root $g$ each network other than $g$ has one change of a link, and these changes lead from every network to $g$; the resistance of the tree is the number of its changes that are not improving.

**Theorem (Jackson and Watts 2002).**

1. From every network there is an improving path to a pairwise stable network or to a closed cycle; in particular, either a pairwise stable network or a closed cycle exists.
2. The perturbed process has a unique stationary distribution $\mu_\varepsilon$, and $\mu^*=\lim_{\varepsilon\to 0}\mu_\varepsilon$ exists; its support consists of the roots of the trees with the least resistance among the trees with all roots, and each of these networks is pairwise stable or lies in a closed cycle.

## Expansion

- The improving-path relation on the finite set $\mathcal G$ has terminal classes, which are pairwise stable singletons or closed cycles.
- With mutations the chain is irreducible and aperiodic, so $\mu_\varepsilon$ is unique; the unperturbed chain's recurrent classes are those terminal classes.
- Apply Young's resistance-tree characterisation of stochastically stable states.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jackson, M. O. and Watts, A. (2002). The evolution of social and economic networks. Journal of Economic Theory 106(2), 265–295. [doi:10.1006/jeth.2001.2903](https://doi.org/10.1006/jeth.2001.2903)
