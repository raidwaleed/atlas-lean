# Markov chains on a finite set with converging generators converge in Skorokhod space

Let $E$ be a finite set with the discrete metric. For $N \ge 1$ let $P_N$ be a stochastic matrix on $E$, let $\varepsilon_N > 0$ with $\varepsilon_N \to 0$, and suppose that

$$
\frac{P_N - I}{\varepsilon_N} \to Q \qquad \text{entrywise} .
$$

Then $Q$ is a [rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md). Let $(Y^N_g)_{g \ge 0}$ be a Markov chain with the transition matrix $P_N$, let $X^N_t = Y^N_{\lfloor t / \varepsilon_N \rfloor}$ for $t \ge 0$, and suppose that the law of $Y^N_0$ converges to a probability measure $\mu$ on $E$. Then $X^N$ converges in law in $D([0, \infty), E)$ with the local $J_1$ topology to the continuous-time Markov chain with the rate matrix $Q$ and the initial law $\mu$.

The hypothesis excludes in the limit two jumps at the same time: a chain that moves by two steps in consecutive generations with a probability of the order $\varepsilon_N$ does not satisfy it.

## Depends on

- [Rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](../../markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Path of a continuous-time Markov chain](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [Stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Finite-state Markov chain with a given transition matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Natural-valued floor and ceiling](../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Convergence in distribution](../convergence-in-distribution-and-bounded-continuous-functions/tendsto-in-distribution.md)
- [Measurability and laws of càdlàg paths on the half-line](measurability-and-laws-of-cadlag-paths-on-the-half-line.md)

## Proof depends on

- [Compound-interest limit for the exponential in a Banach algebra](../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-smul-pow.md)
- [Finite-dimensional distributions of a Markov chain](../../markov-chains/finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md)
- [Finite-dimensional distributions](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Endpoint-aware modulus w'_T of finite-valued cadlag paths](endpoint-aware-modulus-w-t-of-finite-valued-cadl.md)
- [J1 tightness criterion for finite-state pure-jump processes (jump separation)](j1-tightness-criterion-for-finite-state-pure-jum.md)
- [Limit of a finite sum](../../../Topology/topological-groups/limit-of-a-finite-sum.md)
- [Maximum of a nonempty finite set](../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md)
- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Jump times are nondecreasing](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-jump-time-mono.md)
- [Continuity of the ring operations in the order topology](../../../Topology/topological-rings-fields/the-order-topology-makes-a-linearly-ordered-fiel/continuity-of-the-ring-operations-in-the-order-t.md)
- [Matrix powers of a stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/mat-pow.md)
- [Transition kernel of a stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/finite-chain-kernel.md)
- [Finite Markov chains satisfy the general Markov property](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/to-is-markov-chain.md)
- [Finite additivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Transition powers between two rounded observation times](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/transition-powers-between-two-rounded-observation-times.md): use successive observation times, beginning at zero.
- [Measurability of the chain state at a fixed time](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-path.md)
- [Measurability of the jump times](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/measurable-ctmc-jump-time.md)
- [Non-explosion](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ae-tendsto-ctmc-jump-time.md)
- [Path value between consecutive jump times](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path-eq-of-mem.md)
- [No jump at a fixed time in a finite continuous-time chain](../../markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/no-jump-at-a-fixed-time-in-a-finite-continuous-time-chain.md): the limit chain has no fixed discontinuities.
- [Jump separation for a chain on a deterministic grid](jump-separation-for-a-chain-on-a-deterministic-grid.md): use a uniform bound $q_N\le C\varepsilon_N$ on the one-step change probabilities.
- [A sufficient criterion for tightness on the half-line](sufficient-criterion-for-relative-compactness-an.md): condition (b) holds for every positive horizon.
- [Measurability and laws of càdlàg paths on the half-line](measurability-and-laws-of-cadlag-paths-on-the-half-line.md): the coordinate laws give measurable random paths.

## Expansion

The consecutive-generation comparison concerns a prescribed pair of
steps: the probability of changing state at both is at most
$C^2\varepsilon_N^2$ for all sufficiently large $N$. Searching a whole
fixed time interval for such a pair introduces a factor of order
$1/\varepsilon_N$. Keep the endpoint strips in the jump bound, including
the right endpoint when it lies on the grid.

First compare the statement with the convergence theorems for Markov chains in S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence* (not read; unverified).

## Sources

The proof given with this page is derived here. The statement is an instance of known convergence theorems; see the work named under Expansion.
