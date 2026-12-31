# Rate of marks before renewal epochs

Let $T_0=0$ and $T_n=X_1+\cdots+X_n$ be renewal epochs. The gaps $X_j$ are
i.i.d., almost surely strictly positive and of finite mean $m=E[X_1]>0$.
On the same probability space attach a real mark $Y_i$ to each $T_i$, including $T_0$. Suppose the
marks are pairwise independent and identically distributed, with
$E|Y_0|<\infty$ and $b=E[Y_0]$. No independence between the marks and the
gaps is required.

Almost surely,

$$
\lim_{n\to\infty}\frac{1}{T_n}\sum_{i=0}^{n-1}Y_i=\frac{b}{m}.
$$

On the same event this limit holds along every strictly increasing sequence
of positive indices, even if the indices are chosen from the observed path.
The sum counts the mark at zero but not the mark at the observation epoch.

## Depends on

- [Renewal processes](renewal-processes.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md): the random-variable clause applied to each pair of distinct marks.
- [Equality in distribution on possibly different measure spaces](../../foundations/identically-distributed-random-variables/equality-in-distribution-on-possibly-different-m.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Subsequences of a real sequence](../../../Analysis/sequences-and-series/limits-of-real-sequences/subsequence.md)

## Proof depends on

- [Divergence of renewal epochs](ae-tendsto-arrival-time.md): the observation times tend to infinity.
- [Strictly increasing arrival times](../poisson-processes/arrival-time-strict-mono.md): positive gaps give $T_n<T_{n+1}$.
- [Count between arrival times](../poisson-processes/count-of-gap.md): the renewal count at $T_n$ is $n$, excluding epoch zero.
- [Elementary renewal theorem](elementary-renewal-theorem.md): evaluate the count per unit time at $T_n$ to obtain $n/T_n\to 1/m$.
- [Almost sure convergence of averages under pairwise independence](../../laws-of-large-numbers/the-strong-law-for-pairwise-independent-identica/almost-sure-convergence-of-averages-under-pairwi.md): the first $n$ marks have empirical mean tending to $b$.
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md): combine the almost sure statements by taking the union of their exceptional sets.
- [Convergence along tails in a pseudometric space](../../../Analysis/sequences-and-series/limits-of-real-sequences/pseudometric-limit.md): a tail bound for all sufficiently large times applies at all sufficiently late epochs.
- [Triangle inequality for pseudometric distance](../../../Topology/metric-spaces/triangle-inequality-for-pseudometric-distance.md): bound the error in the product of the empirical mean and the count per unit time.
- [Multiplicativity of absolute value](../../../Algebra/ordered-algebraic-structures/ordered-rings-and-fields/multiplicativity-of-absolute-value/statement.md): factor each absolute error term.
- [Limits along subsequences](../../../Analysis/sequences-and-series/limits-of-real-sequences/subsequence-convergence.md): apply the subsequence limit on each path where the full sequence converges.

## Expansion

Formalize the product limit on one event of probability one before
selecting any subsequence. The pairs of marks and gaps need not be independent across cycles.

## Sources

Derived from the elementary renewal theorem and the strong law for pairwise independent variables.
