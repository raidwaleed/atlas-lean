# No jump at a fixed time in a finite continuous-time chain

Let $X$ be a continuous-time Markov chain on a nonempty finite set with
rate matrix $Q$ and any initial law. For every fixed $t>0$,

$$
\mathbb P\{X_{t-}\ne X_t\}=0.
$$

The exceptional event may depend on $t$.

## Depends on

- [Probability measure](../../../foundations/probability-measures/is-probability-measure.md)
- [Rate matrix](../rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Path of a continuous-time Markov chain](ctmc-path.md)
- [Separation by a finite real distance](../../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [The strict left limit](../../../../Topology/ordered-topological-spaces/strict-left-limits-in-the-order-topology/the-strict-left-limit.md)

## Proof depends on

- [Jump times are nondecreasing](ctmc-jump-time-mono.md)
- [Path value between consecutive jump times](ctmc-path-eq-of-mem.md)
- [Non-explosion](ae-tendsto-ctmc-jump-time.md)
- [Measurability of the chain state at a fixed time](measurable-ctmc-path.md)
- [Measurability of the jump times](measurable-ctmc-jump-time.md)
- [Transition function of a rate matrix is stochastic](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition-mem-row-stochastic.md)
- [Maximum of a nonempty finite set](../../../../SetTheory/finite-sets/bounds-and-extrema-of-finite-sets/max.md)
- [Finite-dimensional distributions](ctmc-input-measure-real-ctmc-path-fdd.md): use the two increments $t-h$ and $h$, mixing over the initial state.
- [Transition function at time zero is the identity](../the-transition-semigroup-of-a-finite-continuous/ctmc-transition-zero.md)
- [Kolmogorov forward equation](../the-transition-semigroup-of-a-finite-continuous/has-deriv-at-ctmc-transition-forward.md)
- [A function with a derivative at a point is continuous there](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md)
- [When powers in an ordered field tend to zero](../../../../Analysis/sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md)
- [Finite additivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Countable subadditivity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)

## Expansion

Compare the state at $t$ with the state at $t-t2^{-n}$. A jump at $t$
forces disagreement for every sufficiently large $n$, not just for a
subsequence.

## Sources

Derived from the two-time distribution and continuity of the transition
function at zero.
