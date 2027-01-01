# Stationary divisor methods

For each $\delta \in [0, 1]$ the $\delta$-divisor method apportions seats by scaling populations with a common positive multiplier, chosen so that the rounded numbers can sum to the house size $H$ (for $\delta = 0$ this is possible only if $H$ is at least the number of states), and rounding each scaled population $t + u$, with an integer $t \ge 0$ and $0 \le u < 1$, to $t$ if $u < \delta$, to $t + 1$ if $u > \delta$, and to either of the two if $u = \delta$ (for $\delta = 1$, an integer $t \ge 1$ may also be rounded to $t - 1$); an apportionment produced by two of these methods is produced by every method in between, and the number of values of $\delta$ in $(0, 1)$ where the output changes is at most the number of vertices of a level in an arrangement of at most $2n - 1$ lines, $n \ge 1$ being the number of states.

## Idea

Jefferson ($\delta = 1$), Webster ($\delta = 1/2$) and Adams ($\delta = 0$) are three members of one family. Cembrano, Correa, Schmidt-Kraepelin, Tsigonias-Dimitriadis and Verdugo study how the output changes as $\delta$ moves through $[0, 1]$: the set of $\delta$ producing a given apportionment is an interval, because multipliers that work at two values of $\delta$ can be interpolated linearly. The values of $\delta$ in $(0, 1)$ where the output changes are the *breaking points* in $(0, 1)$; $0$ and $1$ are breaking points too. By the rounding rule, seat $t + 1$ of state $i$ must be awarded when the multiplier exceeds the seat line $(t + \delta)/p_i$, cannot be awarded below it, and is a choice when the multiplier equals it; the choices must give $H$ seats in all. So, under the house size assumption ($H \ge n$ when $\delta = 0$), the output at $\delta$ is read off the $H$-th lowest seat line; a breaking point in $(0, 1)$ is a point where two different seat lines meet on it, and at most $2n - 1$ seat lines ever meet it. The resulting numerical bounds (Corollary 1) and the matching lower bound are not stated here. Each $\delta$-divisor method is the divisor method with signpost sequence $s(0) = 0$ and $s(t) = t - 1 + \delta$ for $t \ge 1$, so under the house size assumption the optimization view of [Divisor apportionments are the optimal seat vectors](../divisor-methods-as-optimization/divisor-apportionment-optimality.md) applies to it.

## Statements

- [Outputs of stationary divisor methods form intervals in δ](stationary-divisor-outputs-are-intervals-in-delta.md)
- [Interior breaking points are bounded by a level of at most 2n − 1 lines for n ≥ 1 states](breaking-points-are-bounded-by-a-level-of-few-lines.md)
- [Interior breaking points are vertices of the threshold](breaking-points-are-vertices-of-the-threshold.md)
- [Seat-line characterization of the outputs of a stationary divisor method](seat-line-characterization-of-delta-divisor-outputs.md)
- [Apportionment instance](apportionment-instance.md)
- [δ-rounding](delta-rounding.md)
- [δ-divisor method](delta-divisor-method.md)
- [Breaking points](breaking-points.md)
- [Stationary divisor methods are divisor methods](stationary-divisor-methods-as-signpost-methods.md)
- [Seat lines and the threshold of an apportionment instance](seat-lines-and-the-threshold-of-an-apportionment-instance.md): the geometric model
- [Seat lines that meet the threshold of an apportionment instance](seat-lines-that-meet-the-threshold.md)
- [Vertices of the threshold of an apportionment instance](vertices-of-the-threshold.md)
- [Vertices of the h-th smallest value of finitely many affine functions](vertices-of-the-h-th-smallest-value-of-affine-functions.md)

## Sources

- J. Cembrano, J. Correa, U. Schmidt-Kraepelin, A. Tsigonias-Dimitriadis and V. Verdugo, "New Combinatorial Insights for Monotone Apportionment", *Mathematics of Operations Research*, published online 14 October 2025 (Articles in Advance), <https://doi.org/10.1287/moor.2024.0817>; published version, on J. Correa's page: <http://dii.uchile.cl/~jcorrea/papers/Journals/2025CCSTV.pdf>.
