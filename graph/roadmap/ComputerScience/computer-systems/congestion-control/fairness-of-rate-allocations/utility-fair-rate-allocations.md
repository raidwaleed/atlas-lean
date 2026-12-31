# Utility-fair rate allocations

In the [network model](network-model-and-feasible-rate-allocations.md), give each source $s$ a utility function $u_s$, where $u_s(r)\in[-\infty,+\infty]$ is the value to $s$ of a rate $r$, and each link $l$ a cost function $g_l$, where $g_l(f)\in[-\infty,+\infty]$ is the cost of carrying an amount $f$ of flow on it. A *utility-fair* allocation is a feasible allocation $x$ that maximizes, among all feasible allocations,

$$
H(x) = \sum_{s=1}^{S} u_s(x_s) - \sum_{l=1}^{L} g_l(f_l), \qquad f_l = \sum_{s} A_{l,s} x_s .
$$

Here a sum with a term $-\infty$ is $-\infty$, any other sum with a term $+\infty$ is $+\infty$, and $a-b=a+(-b)$, read by the same rule.

## Remarks

[Proportional fairness](proportionally-fair-rate-allocations.md) is the case $u_s = \ln$, with $\ln 0=-\infty$, and $g_l(f) = 0$ for $f \le c_l$ and $g_l(f) = +\infty$ for $f > c_l$ (the source puts the boundary on the other side, which would give every Pareto-efficient allocation of a network with at least one source the value $-\infty$). For weights $w_s>0$, the case $u_s = w_s \ln$ with the same costs is weighted proportional fairness, where the term of source $s$ in the condition for proportional fairness is multiplied by $w_s$. This is not part of the formal statement.

## Sources

- J.-Y. Le Boudec, *Rate adaptation, congestion control and fairness: a tutorial*, EPFL, version of 1 November 2021, <https://leboudec.github.io/leboudec/latex/cc/LEB3132.pdf>, Section 1.2.3.
