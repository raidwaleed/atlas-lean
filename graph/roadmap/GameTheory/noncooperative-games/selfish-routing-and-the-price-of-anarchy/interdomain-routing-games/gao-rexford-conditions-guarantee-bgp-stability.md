# Gao–Rexford conditions and stable interdomain routing

Let $I$ be a [stable paths problem](stable-paths-problem-and-dispute-wheels.md) on a finite simple graph with destination $d$. The vertices of the graph stand for the autonomous systems (AS) of an interdomain network. Let some of the links, possibly none or all of them, be customer–provider links, each with one end as the provider and the other end as its customer; the other links are peer–peer links. An edge of a path, followed towards $d$, goes to a customer, to a provider or to a peer, according to what its second end is for its first end. The **Gao–Rexford conditions** are:

1. the provider-to-customer relation is acyclic: no chain of one or more steps, each from a provider to one of its customers, returns to its start;
2. every permitted path is valley-free: after an edge to a peer or to a customer, every later edge goes to a customer;
3. every vertex prefers paths through customers: each of its permitted paths whose first edge goes to a customer is ranked strictly higher than each of its permitted paths whose first edge goes to a peer or to a provider.

**Theorem.** Under the Gao–Rexford conditions, $I$ has no dispute wheel. It has exactly one stable assignment $\pi$, and every run of the best-response dynamics in which every vertex is activated at arbitrarily late times equals $\pi$ from some time on, whatever the initial assignment.

Runs of the best-response dynamics are defined as in [Absence of dispute wheels guarantees a unique stable assignment and convergence](absence-of-dispute-wheels-guarantees-a-unique-stable-assignment-and-convergence.md): at each time, every activated vertex switches to a best response to the current assignment, and every other vertex keeps its path.

## Proof sketch

Take a dispute wheel with spokes $Q_i$ and rims $R_i$. Each path $R_iQ_{i+1}$ is ranked at least as high as $Q_i$. No pivot is the destination, since a rim with an edge followed by a spoke would be a nontrivial permitted path from the destination to itself. If some $Q_i$ starts with an edge to a customer, then by the preference condition $R_iQ_{i+1}$ does too, and valley-freeness forces all its edges to go to customers; so $Q_{i+1}$ starts with an edge to a customer as well, and following the wheel produces a provider-to-customer cycle. If no spoke starts with an edge to a customer, then valley-freeness of $R_iQ_{i+1}$ forces every edge of every rim to go to a provider, and the wheel, followed backwards, produces such a cycle. Both contradict acyclicity. The rest is the theorem on [the absence of dispute wheels](absence-of-dispute-wheels-guarantees-a-unique-stable-assignment-and-convergence.md).

## Sources

- Lixin Gao and Jennifer Rexford, "Stable Internet Routing Without Global Coordination", IEEE/ACM Transactions on Networking, 2001.
- Joan Feigenbaum, Michael Schapira and Scott Shenker, "Distributed Algorithmic Mechanism Design", Algorithmic Game Theory, Cambridge University Press, 2007.
