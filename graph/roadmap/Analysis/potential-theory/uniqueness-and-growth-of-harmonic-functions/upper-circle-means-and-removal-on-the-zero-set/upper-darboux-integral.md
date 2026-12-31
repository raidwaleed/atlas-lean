# Upper Darboux integral for bounded-above interval data

For $a<b$ and a bounded-above function $v:[a,b]\to[-\infty,\infty)$, its upper Darboux integral is the infimum of $\int_a^b s(t)\,dt$ over the real step functions $s$ with $v(t)\le s(t)$ at every point. A step function here is constant between finitely many partition points. The infimum can be $-\infty$.

## Remarks

The step majorant is constant on the open pieces of a finite [partition](../../../real-functions/integration/riemann-stieltjes-and-gauge-integrals/riemann-integral/partition.md) and must majorize the data also at the partition points. [Integrate](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) the real step majorant with ordinary length measure, not the possibly minus-infinite function itself.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf), version 1.10 (November 5, 2026), §7.4.1, paragraph following Theorem 7.4.3, p. 189.
