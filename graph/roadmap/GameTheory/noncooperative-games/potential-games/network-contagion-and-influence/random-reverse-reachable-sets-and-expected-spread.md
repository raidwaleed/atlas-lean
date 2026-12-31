# Random reverse-reachable sets and expected spread in the independent cascade model

Let $G$ be a directed graph on a finite set $V$ with $n \ge 1$ vertices, and let $p_{uv} \in [0, 1]$ be given for every edge $(u, v)$ of $G$. For a set $S \subseteq V$ of seeds let $\sigma(S)$ be the expected number of active vertices at the end of the independent cascade that starts from $S$: the vertices of $S$ are active at the start, each edge $(u, v)$ is tried at most once, when $u$ is active and $v$ is not, a trial of $(u, v)$ makes $v$ active with probability $p_{uv}$, independently of all other trials, and the cascade ends when no such edge is left to try.

Let $H$ be the random subgraph of $G$ on the vertex set $V$ that contains each edge $(u, v)$ of $G$ with probability $p_{uv}$, independently for different edges. Let $v$ be a uniformly distributed random vertex that is independent of $H$. The *random reverse-reachable set* $R$ is the set of all $u \in V$ for which $H$ contains a directed path from $u$ to $v$; a path of length zero is allowed, so $v \in R$.

Then, for every $S \subseteq V$,

$$\sigma(S) = n \, P(R \cap S \ne \emptyset).$$

## Expansion

If the outcome of every trial is drawn before the cascade starts, the vertices that become active are those that can be reached from $S$ in $H$, whatever the order of the trials. So $\sigma(S)$ is the sum over all vertices $w$ of the probability that $H$ contains a directed path from $S$ to $w$. For the random vertex $v = w$ this event says that $R$ meets $S$, and each $w$ has the probability $1/n$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Borgs, Brautbar, Chayes and Lucier and in the article of Tang, Xiao and Shi for the identity between the expected spread and the probability of meeting a random reverse-reachable set, compare the statement with it and give the place.

## Depends on

- [Independent cascade model](independent-cascade-model.md)
- [Influence in a cascade process](cascade-influence.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Uniform distribution on a finite set](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md)

## Proof depends on

- [Influence in the independent cascade and linear threshold models is submodular](influence-in-the-independent-cascade-and-linear-threshold-models-is-submodular.md), for the expected number of vertices that can be reached

## Sources

- C. Borgs, M. Brautbar, J. Chayes and B. Lucier, *Maximizing social influence in nearly optimal time*, Proceedings of the Twenty-Fifth Annual ACM-SIAM Symposium on Discrete Algorithms (2014), 946–957 (not read; unverified).
- Y. Tang, X. Xiao and Y. Shi, *Influence maximization: near-optimal time complexity meets practical efficiency*, Proceedings of the 2014 ACM SIGMOD International Conference on Management of Data (2014), 75–86 (not read; unverified).
