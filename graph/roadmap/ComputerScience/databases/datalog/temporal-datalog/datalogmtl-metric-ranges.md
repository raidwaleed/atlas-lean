# Metric ranges in real-time datalogMTL

A *metric range* is a [time interval](datalogmtl-time-intervals.md) of real-time
datalogMTL with nonnegative bounds: its lower bound is a finite number $l\ge 0$,
and its upper bound is $+\infty$ or a finite number $u\ge 0$.

A metric range specifies elapsed times, not absolute dates. The range includes delay
zero exactly when its lower bound is zero and included. This is not part of the
definition.

See [Time points of an interval in real-time datalogMTL](datalogmtl-interval-time-points.md)
for the real numbers in a metric range. See
[Truth of a propositional metric atom on the real line](datalogmtl-real-time-truth.md) for the
future and past windows that a metric range determines at a given time.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Section 2 (not read; unverified).
