# Consensus time of the voter model and coalescence time of the dual walks

Let $G$ be a finite connected simple graph with vertex set $V$, $|V| \ge 2$, and let $S$ be a finite nonempty set of opinions. In the voter model on $G$ in continuous time, each vertex has an opinion in $S$, and each vertex, independently of the others, at rate $1$ chooses a uniformly distributed neighbour and adopts its current opinion. Let $\eta_t(x)$ be the opinion of $x$ at time $t \ge 0$, let the initial opinions $\eta_0$ be deterministic, and let

$$\tau = \inf \{ t \ge 0 : \eta_t \text{ is constant on } V \}$$

be the consensus time.

In the system of coalescing random walks on $G$, one walk starts at each vertex at time $0$. Each walk jumps at rate $1$ to a uniformly distributed neighbour of its position; walks at different vertices move independently, and walks that meet move together from then on. Let $C$ be the first time at which all walks are at the same vertex.

Then $P(\tau > t) \le P(C > t)$ for every $t \ge 0$, and

$$E \tau \le E C < \infty.$$

If the initial opinions of different vertices are different, then $\tau$ and $C$ have the same law, and in particular $E \tau = E C$.

## Expansion

Fix $t$. By duality the opinions at time $t$ are the initial opinions at the positions of coalescing walks after the time $t$. If all walks have met by the time $t$, all vertices have the same opinion at time $t$. A constant configuration does not change any more, so $\tau > t$ says that $\eta_t$ is not constant, up to an event of probability zero. This gives the inequality of the probabilities, and integration over $t$ gives that of the means. If the initial opinions are all different, equal opinions at time $t$ come only from walks that have met. The mean of $C$ is finite because from every configuration all walks meet within one unit of time with a probability that is bounded below by a positive constant. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Liggett for the duality of the voter model with coalescing random walks and its use for the time to consensus on a finite set, compare the statement with it and give the place.

## Depends on

- [Coalescing random walks dual to the voter model on a finite graph](../../Biology/coalescent-theory/structured-coalescent/coalescing-random-walks-dual-to-the-voter-moran.md)
- [Finite simple graph](../planar-graphs-and-minors/graph-minors/fin-graph.md)
- [Connectedness by walks in a nonempty graph](../paths-cycles-connectivity/reachability-and-connectedness/connected-iff.md)
- [Uniform distribution on a finite set](../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-finset.md)
- [Hitting time of a continuous-time Markov chain](../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)
- [Expected value of a random variable](../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Finite voter-model duality with coalescing random walks](../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/finite-voter-model-and-coalescing-random-walks.md)
- [Weighted layer cake with strict upper level sets](../../MeasureTheory/integration/layer-cake-formula/weighted-layer-cake-with-strict-upper-level-sets.md), for the mean as the integral of the tail probabilities

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Springer, 1985 (not read; unverified).
