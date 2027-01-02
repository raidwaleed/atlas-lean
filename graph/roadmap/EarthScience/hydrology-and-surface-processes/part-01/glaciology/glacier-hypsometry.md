# Mapping the glacier into elevation bands

**Definition (binned glacier hypsometry).** Let $G\subseteq\mathbb R^2$ be a set, a glacier's horizontal footprint at one date, and let $z:\mathbb R^2\to\mathbb R$ be a function whose value $z(p)$ at $p\in G$ is the elevation of the glacier's surface there at that date. Let $(I_i)_i$ be a finite family of intervals of $\mathbb R$, each bounded or not, with or without its end points, a single point included. The *elevation bands* are the sets

$$
G_i=\{p\in G: z(p)\in I_i\}.
$$

Suppose that the bands are pairwise disjoint and cover $G$, and that each of them is a Borel set of finite positive area, the Lebesgue measure in the plane; so each $I_i$ belongs to an occupied band. The binned hypsometry of $G$ consists of the map area $A_i>0$ of each band, the total area $A$ of $G$, which is $A=\sum_i A_i$, and the fraction $w_i=A_i/A$ in each band.

If $G$ is nonempty, then $A>0$ and $\sum_i w_i=1$. If $G$ is empty, there are no bands and no fractions, and $A=0$.

## Remarks

The source's claims beyond the statement above. Partition a dated glacier's horizontal footprint into finitely many disjoint elevation bands covering the glacier. Its binned hypsometry assigns to each occupied band $i$ its map area $A_i>0$. For a nonempty glacier the total area is $A=\sum_i A_i$ and the fraction in band $i$ is $w_i=A_i/A$. This holds for all bands that are Lebesgue measurable and have finite positive area, since area is additive; the formal statement takes Borel bands.

### The geometry of a survey

Choose a dated glacier outline, a surface elevation map in a common datum, and units of horizontal map area. Intersect the outline with successive elevation intervals. Assign a shared edge to just one interval, for example by including the lower boundary of each interval and the very highest elevation in the last one. Disconnected pieces at the same elevation belong to the same band.

A densely instrumented tongue can occupy only a small fraction of the map; the number of stakes is not its area. Use the horizontal footprint, not the surface area obtained by tracing each slope, which is larger on a sloping surface. The [surveying example on map cells](../../../geophysical-data-and-inversion/coordinates-mapping-and-surveying/README.md#when-does-counting-cells-measure-land-area) shows that cell counts alone work for equal-area cells, with appropriate treatment of cells cut by the outline, and that they can fail when the cells have unequal areas. A band can have positive area without containing a stake. Such a band still belongs in the area denominator; its balance is missing, not zero.

### Which surface is the question about?

A **conventional** balance uses geometry appropriate to the observation period. A **reference-surface** balance asks what the balance would have been on the topography of a stated reference date. It fixes elevations as well as the outline, so it requires estimates on that reference surface. Reusing an old area denominator with point balances at new elevations does not accomplish this. The distinction matters if a low tongue retreats or the surviving ice thins: both the areas assigned to elevation bands and the elevations at which balance is evaluated can change.

## Sources

- Cogley et al., [*Glossary of Glacier Mass Balance and Related Terms* (2011), “Area-altitude distribution,” p. 25](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=35), and [“Hypsometry,” p. 51](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=61). The finite-band fractions normalize the tabulated areas by their sum.
- Elsberg et al., [“Quantifying the effects of climate and surface change on glacier mass balance,” section “Definition of the conventional and reference-surface glacier-wide balance rates,” equations (2)–(5)](https://www.cambridge.org/core/journals/journal-of-glaciology/article/quantifying-the-effects-of-climate-and-surface-change-on-glacier-mass-balance/1D22241CE9685C1DE7981F5BDCBD1B9D), for the actual and reference area distributions, the map-plane projection and evaluating balance on the corresponding surface. See also Cogley et al., [“Conventional balance,” p. 32](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=42), and [“Reference-surface balance,” p. 77](https://pure.manchester.ac.uk/ws/portalfiles/portal/37902520/FULL_TEXT.PDF#page=87).
