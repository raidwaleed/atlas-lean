# Scale and boundaries of logistic Brownian motion

Let $B$ be standard real Brownian motion starting at $0$. For $0<p<1$ set

$$X_t=\frac{1}{1+\exp(-B_t-\log(p/(1-p)))},\qquad t\ge0.$$

Then $X$ is a regular diffusion on $(0,1)$ starting at $p$: every interior
level can be reached from every other. Its increasing scale function
$S(x)=\log(x/(1-x))$ has limits $-\infty$ at $0$ and $+\infty$ at $1$.
Almost surely $X$ never hits either endpoint. Thus interior regularity
alone supplies neither the finite scale limits nor the accessibility
assumed in the [occupation formula](occupation-integral-before-exit.md).

## Depends on

- [Existence of Brownian motion](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/exists-is-brownian-real.md)
- [Scale function and exit probabilities on an interval](../../../Biology/population-genetics/diffusion-theory/selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md): use the exit ratio on interior subintervals, not the finite-boundary hypotheses on all of $(0,1)$.
- [Real Brownian motion: Brownian finite-dimensional laws and almost surely continuous paths](../construction-of-brownian-motion/real-brownian-motion/real-brownian-motion-brownian-finite-dimensional.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [The logistic function at `x` over its value at `-x`](../../../Analysis/special-functions/elementary-transcendental-functions/logistic-function/sigmoid-div-sigmoid-neg.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Occupation integral before exit from an interval](occupation-integral-before-exit.md): the boundary hypotheses being tested, not a formula applied to this process.

## Proof depends on

- [Strong Markov property of Brownian motion](../markov-properties-and-paths-of-brownian-motion/strong-markov-property-and-reflection-principle/strong-markov.md)
- [Linear Brownian motion hits every level](../construction-of-brownian-motion/construction-and-sample-paths-of-brownian-motion/ae-exists-eq.md)
- [Which endpoint Brownian motion hits first](../markov-properties-and-paths-of-brownian-motion/brownian-interval-exit/interval-first-passage.md)
- [The logit as an increasing homeomorphism](../../../Analysis/special-functions/elementary-transcendental-functions/logistic-function/the-logit-as-an-increasing-homeomorphism.md): the range excludes both endpoints simultaneously at every finite time.
- [Brownian restart in new coordinates](brownian-restart-in-new-coordinates.md): use the logistic function for $h$.
- [Continuity of the ring operations in the order topology](../../../Topology/topological-rings-fields/the-order-topology-makes-a-linearly-ordered-fiel/continuity-of-the-ring-operations-in-the-order-t.md)
- [The composite of two continuous maps is continuous](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-maps-composite-continuous.md)
- [The measure restricted to a subset](../../../MeasureTheory/measures/measures-and-countable-additivity/restriction-of-a-measure-to-a-set/the-measure-restricted-to-a-subset.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md): take the singleton of an interior level.
- [Completion of a measure](../../../MeasureTheory/measures/completion-of-measures-and-null-measurable-sets/completed-measure.md)
- [Almost sure equality of entire paths](../../stochastic-processes/indistinguishable-processes/almost-sure-equality-of-entire-paths.md): work with a continuous realization, discarding only one exceptional set for the entire path.

## Expansion

Formalize the restart and interior hitting statements with regularity
meaning communication between interior points. For $0<a<p<b<1$ verify

$$
P_p(T_b<T_a)=\frac{S(p)-S(a)}{S(b)-S(a)},
$$

where $P_p$ is the law from $p$ and $T_y$ the first time the process
reaches $y$. Use this interior exit ratio to specify scale up to a
positive affine change. Do not apply
an exit theorem requiring finite scale limits at $0$ and $1$.

## Sources

The scale convention is from the following reference. The assertions about
the logistic transform are derived here.

Source: [S. Karlin and H. M. Taylor, *A Second Course in Stochastic Processes* (Chapter 15)][karlinTaylor1981second] (not read; unverified).

[karlinTaylor1981second]: https://search.worldcat.org/search?q=Karlin+Taylor+A+Second+Course+in+Stochastic+Processes+1981
