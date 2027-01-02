# Forward survivor of two branches

Let $F:X\to X$ be a map of a set $X$ to itself and let $I_0,I_1\subseteq X$. The forward survivor of $I_0$ and $I_1$ under $F$ is the set

$$
K=\{x\in X:F^j(x)\in I_0\cup I_1\text{ for all }j=0,1,\ldots\},
$$

where $F^0(x)=x$: the points whose whole [forward orbit](../../../topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/forward-orbit.md) stays in $I_0\cup I_1$.

In particular $K\subseteq I_0\cup I_1$. For $x\in K$, the [binary itinerary](two-branch-survivor-and-binary-itinerary.md) records at each step whether the iterate lies in $I_0$. When $I_0$ and $I_1$ are disjoint, this says which of the two contains it.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, <https://doi.org/10.1090/gsm/140>; in the author's preliminary version, §11.7, p. 312, (11.58) in Theorem 11.23, for a continuously differentiable interval map and two disjoint compact intervals.
