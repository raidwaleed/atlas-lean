# Jump separation for a chain on a deterministic grid

Let $Y_0,Y_1,\ldots$ be a Markov chain on a nonempty finite set with
the discrete metric and stochastic matrix $P$. Let $q\in[0,1]$ satisfy
$1-P(i,i)\le q$ for every state $i$. For $h>0$ put
$X_t=Y_{\lfloor t/h\rfloor}$. If $0<\delta<T$, write
$m=\lfloor T/h\rfloor$ and $b=\lfloor\delta/h\rfloor$. Then the
endpoint-aware modulus satisfies

$$
\mathbb P\{w'_T(X,\delta)>0\}\le (2b+1)q+mbq^2.
$$

The estimate includes a possible jump exactly at $T$ and does not require
independence of the changes of state.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Separation by a finite real distance](../../../Topology/metric-spaces/metric-spaces/separation-by-a-finite-real-distance.md)
- [Finite-state Markov chain with a given transition matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Stochastic matrix](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/kolmogorov-s-criterion-for-reversibility/stochastic-matrix.md)
- [Natural-valued floor and ceiling](../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/natural-valued-floor-and-ceiling/statement.md)
- [Endpoint-aware modulus w'_T of finite-valued cadlag paths](endpoint-aware-modulus-w-t-of-finite-valued-cadl.md)

## Proof depends on

- [Finite-dimensional distributions of a Markov chain](../../markov-chains/finite-dimensional-distributions-of-markov-chain/markov-chain-finite-dimensional-distribu.md): sum the probabilities of histories ending with a change of state.
- [Finite Markov chains satisfy the general Markov property](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/to-is-markov-chain.md)
- [Transition kernel of a stochastic matrix evaluated on a set](../../markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/finite-chain-kernel-apply.md)
- [Finite additivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-bi-union-finset.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [Endpoint-aware modulus w'_T of finite-valued cadlag paths](endpoint-aware-modulus-w-t-of-finite-valued-cadl.md): count jumps within either endpoint strip and pairs at distance at most the allowed gap.

## Expansion

Include the boundary of each strip. For a prescribed pair of distinct
steps, use the one-step bound at the later step with the earlier change
already recorded in the history.

## Sources

Derived by counting grid points and pairs of grid points.
