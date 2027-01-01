# Fair connection game on a network

A *fair connection game* is played on a directed multigraph or undirected graph with nonnegative edge costs $c_e$. Each of $k$ players chooses a simple path from its source $s_i$ to its sink $t_i$; the cost of each used edge is split equally among the players using it, and the social cost is the total cost of the edges in the formed subnetwork. It is a fair cost-sharing game whose resources are edges.

## Related results

- [The social optimum of a fair connection game](../fair-connection-game-optimum-iff-minimum.md): on a finite network in which every player has a route, a profile is socially optimal exactly when the union of its routes is a minimum-cost subnetwork that contains a route for each player, respecting the direction of each edge. In an undirected network this is the Steiner-forest optimization problem of connecting all terminal pairs at least cost; in a directed network the optimal subnetwork need not be a forest.

## Sources

- Elliot Anshelevich et al., "The Price of Stability for Network Design with Fair Cost Allocation", SIAM Journal on Computing, 2008.
- Eva Tardos and Tom Wexler, "Network Formation Games and the Potential Function Method", Algorithmic Game Theory, Cambridge University Press, 2007.
