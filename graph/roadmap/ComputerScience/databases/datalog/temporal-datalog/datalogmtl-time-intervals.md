# Time intervals in real-time datalogMTL

A *time interval* of real-time datalogMTL is specified by a lower and an upper
bound. The lower bound is $-\infty$ or finite, and the upper bound is $+\infty$ or
finite. Each finite bound is a [dyadic rational](../../../../Probability/stochastic-calculus/construction-of-brownian-motion/kolmogorov-continuity-theorem/dyadic-rationals.md)
and is marked as included or excluded.

A number $t$ *passes* a finite lower bound $l$ if $l < t$, or if $t=l$ and $l$ is
included. It passes a finite upper bound $u$ if $t < u$, or if $t=u$ and $u$ is
included. Every number passes an infinite bound. The two bounds of a time interval
must satisfy one condition: some rational number passes both.

An interval for a data fact is such an interval, and its set of time points is a
nonempty subset of the real line. Its finite bounds are written in binary. If the two
bounds of a time interval are not equal finite numbers, each finite bound may be
included or excluded independently. Equal finite bounds $a$ are allowed only for the
singleton $[a,a]$, in which both are included. This is not part of the definition.

See [Time points of an interval in real-time datalogMTL](datalogmtl-interval-time-points.md)
for the set of real numbers that an interval denotes. See
[Metric ranges in real-time datalogMTL](datalogmtl-metric-ranges.md) for the intervals
with nonnegative bounds. See [Interval](../interval.md) for intervals of rational
times whose finite bounds are rational numbers.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Section 2 (not read; unverified).
