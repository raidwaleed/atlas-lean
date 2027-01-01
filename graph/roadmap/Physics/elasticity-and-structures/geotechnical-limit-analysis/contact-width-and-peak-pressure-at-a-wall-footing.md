# Contact width and peak pressure at a wall footing

Take the data of the [triangular pressure model](triangular-pressure-under-a-wall-footing.md) for a rigid wall footing: the width $B>0$ of the base, the effective normal force $N>0$ per unit length of wall and its signed eccentricity $e$ from the center, with $B/6<|e|<B/2$. Let $0<b<B$ be a compression width and $P>0$ a peak pressure, taken at the toe. The pair $(b,P)$ is in equilibrium for these data if and only if

$$
b=3(B/2-|e|)\qquad\text{and}\qquad P=\frac{2N}{b}.
$$

In particular, since $0<3(B/2-|e|)<B$, there is exactly one equilibrium pair.

## Proof sketch

Let $d=B/2-|e|$. By [Resultant of a triangular pressure diagram](resultant-of-a-triangular-pressure-diagram.md), the two equilibrium equations are $Pb/2=N$ and $Pb^2/6=Nd$. The left side of the second is $(Pb/2)(b/3)$. As $N>0$, the two equations hold if and only if $Pb/2=N$ and $b/3=d$, that is, $P=2N/b$ and $b=3d$.

## Remarks

The load resultant here is given. Determining uplift and its effect on the resultant requires a separate model. The pressure calculation does not give a bearing capacity; see [Bearing capacity by limit analysis](bearing-capacity-by-limit-analysis.md). This is not part of the formal statement.

## Related results

- [Kern rule for eccentrically loaded footings](../kern-condition-iff.md)
- [The full-contact criterion for a rigid footing on a Winkler foundation](../rigid-footing-on-a-winkler-foundation/footing-pressure-nonneg-iff.md)
- [Bearing capacity by limit analysis](bearing-capacity-by-limit-analysis.md)

## Sources

The equilibrium solution above is derived here from the triangular pressure model.

- U.S. Army Corps of Engineers, [*Retaining and Flood Walls*](https://www.publications.usace.army.mil/portals/76/publications/engineermanuals/em_1110-2-2502.pdf), EM 1110-2-2502, 29 September 1989, §3-9a–b, pp. 3-9 and 3-11, and Glossary, Kern, for equilibrium, the middle third and the triangular pressure diagram with compression from the toe.
- Related reading only: U.S. Army Corps of Engineers, [*Stability Analysis of Concrete Structures*](https://www.publications.usace.army.mil/Portals/76/Publications/EngineerManuals/EM_1110-2-2100.pdf), EM 1110-2-2100, 1 December 2005 (not read; unverified).
- Background on footings: J. E. Bowles, *Foundation Analysis and Design*, 5th edition, McGraw-Hill, 1996, Chapter 4 (not read; unverified).
