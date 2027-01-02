# Morris's 1/2 bound on the contagion threshold

Each vertex of a simple graph $G$ chooses between an old and a new behavior. For a real number $q$, adopting the new behavior is a best response at a vertex $v$ exactly when $q \deg(v)$ is at most the number of neighbors of $v$ that have adopted it. Starting from a set $S$ of initial adopters, under the best-response dynamics every vertex updates to its best response in each round; under the progressive dynamics adopters also keep the new behavior. A set $S$ is contagious under a dynamics when every vertex $v$ has a round after which $v$ is an adopter in every round. The [contagion threshold](contagion-threshold.md) of $G$ is the supremum of the $q \in [0, 1]$ for which some finite set is contagious under the progressive dynamics.

If $G$ is an infinite locally finite simple graph without isolated vertices, then for every real $q > 1/2$ no finite set is contagious under either dynamics, and the contagion threshold of $G$ is at most $1/2$.

## Proof sketch

Track the number of edges between adopters and non-adopters under progressive dynamics: when $q > 1/2$ a new adopter has more than half its edges into the adopter set, so the boundary strictly decreases at every round with new adopters (add them successively within the round). Local finiteness makes the initial boundary and each round's adopter set finite. Only finitely many such rounds are possible, and best-response adopters are contained in the progressive adopter set by induction.

## Sources

- Jon Kleinberg, "Cascading Behavior in Networks: Algorithmic and Economic Issues", Algorithmic Game Theory, Cambridge University Press, 2007.
- Stephen Morris, "Contagion", Review of Economic Studies, 2000.
