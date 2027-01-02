# Time points of an interval in real-time datalogMTL

Let $I$ be a [time interval](datalogmtl-time-intervals.md) of real-time datalogMTL.
A real number $t$ is a *time point* of $I$ if both conditions hold.

- If the lower bound of $I$ is a finite number $l$, then $l < t$, or $t=l$ and $l$
  is included.
- If the upper bound of $I$ is a finite number $u$, then $t < u$, or $t=u$ and $u$
  is included.

An infinite bound places no condition on $t$, and neither infinity is a time point.
Where $I$ is used as a subset of $\mathbb R$, as in $t\in I$, it denotes the set of
its time points.

In particular, this set is nonempty: a time interval is required to have a rational
number that passes both bounds, and every such number is a time point.

## Sources

- Sebastian Brandt, Elem Güzel Kalaycı, Vladislav Ryzhikov, Guohui Xiao and Michael Zakharyaschev,
  *Querying Log Data with Metric Temporal Logic*, Journal of Artificial Intelligence Research 62,
  pp. 829–877, 2018, <https://doi.org/10.1613/jair.1.11229>;
  [arXiv:1703.08982v3](https://arxiv.org/abs/1703.08982v3), Section 2 (not read; unverified).
