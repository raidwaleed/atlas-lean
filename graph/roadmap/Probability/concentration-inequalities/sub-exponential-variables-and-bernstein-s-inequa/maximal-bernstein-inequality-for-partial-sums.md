# Maximal Bernstein inequality for partial sums

Let $Y_0, Y_1, Y_2, \ldots$ be a sequence of mutually
[independent](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
measurable real random variables on a probability space. Let $M>0$ be a real number such that, for every $i\ge 0$,
$\mathbb E[Y_i]=0$ and $|Y_i|\le M$ almost surely. Let $n\ge 0$ be an integer and $V>0$ a real number with
$\sum_{i=0}^{n-1}\mathbb E[Y_i^2]\le V$. Then for every real $x\ge 0$,

$$
\mathbb P\!\left[\text{there is an integer } k \text{ with } 0\le k\le n \text{ and }
\sum_{i=0}^{k-1}Y_i\ge\sqrt{2Vx}+\frac{Mx}{3}\right]\le e^{-x}.
$$

Here the sum for $k=0$ is $0$.

See [Bernstein's inequality](bernstein-inequality.md) for a two-sided bound on the full sum,
[A one-sided Bernstein bound for the sample mean with true variance](one-sided-bernstein-bound-with-true-variance.md)
for sample means of independent, identically distributed variables with values in $[0,1]$,
[Maximal Bennett bounds for running sums of variables bounded above](maximal-bennett-bounds-for-running-means.md) for
square-integrable, independent, identically distributed variables that are bounded above, and
[Freedman's inequality on a filtered probability space](../adaptive-martingale-tail-bounds/freedman-crossing-and-deviation-bounds.md)
for square-integrable martingale differences that are bounded above by a constant.

## Sources

This result is derived here from Doob's maximal inequality for an exponential submartingale of the partial sums.

- J.-Y. Audibert, R. Munos and Cs. Szepesvári, "Exploration–exploitation tradeoff using variance estimates in multi-armed bandits", *Theoretical Computer Science* 410(19), 2009, Lemma 5 and Section A.3, in substance (not read; unverified).
