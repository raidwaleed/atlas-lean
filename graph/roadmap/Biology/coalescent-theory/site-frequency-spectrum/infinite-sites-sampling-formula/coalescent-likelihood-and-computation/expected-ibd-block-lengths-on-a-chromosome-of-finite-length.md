# Expected IBD block lengths on a chromosome of finite length

Let $\gamma > 0$ and let $\mu$ be a probability measure on $(0, \infty)$. For $t > 0$ take a Poisson point process on the
interval $(0, \gamma)$ whose intensity is $2t$ times Lebesgue measure. Almost surely it has finitely many points. They cut
the interval into pieces, the connected components of what is left when the points are removed. For a Borel set
$B \subseteq (0, \gamma]$ let $K_t(B)$ be the expected number of pieces whose length is in $B$, and put

$$
\nu_\mu(B) = \int_{(0, \infty)} K_t(B)\, \mu(dt) .
$$

In the model of Ralph and Coop the interval is a chromosome of genetic length $\gamma$, in Morgans. The points are the
crossovers in the $2t$ meioses that separate two haploid genomes from an ancestor $t$ generations ago, and $\mu$ is the law
of the time $t$ to their most recent common ancestor at a fixed site. Then $\nu_\mu(B)$ is the expected number of blocks
with a length in $B$ that the two genomes share identical by descent on this chromosome.

**Theorem.** For $0 < x \le \gamma$,

$$
\nu_\mu([x, \gamma]) = \int_{(0, \infty)} \bigl(2t (\gamma - x) + 1\bigr) e^{-2tx}\, \mu(dt) .
$$

Equivalently, $\nu_\mu$ has an atom of mass $\int_{(0, \infty)} e^{-2t\gamma}\, \mu(dt)$ at $\gamma$, and on $(0, \gamma)$ it
has the density

$$
\int_{(0, \infty)} \bigl((2t)^2 (\gamma - \ell) + 4t\bigr) e^{-2t\ell}\, \mu(dt) \qquad (0 < \ell < \gamma) .
$$

The term $(2t)^2 (\gamma - \ell)$ comes from the pieces between two points, the term $4t$ from the pieces that touch exactly
one end of the interval, and the atom from the interval without a point. In total
$\nu_\mu((0, \gamma]) = 2\gamma \int_{(0, \infty)} t\, \mu(dt) + 1$, which can be infinite.

## Depends on

- [Poisson point process with finite intensity](../../../../../Probability/point-processes/poisson-point-processes/poisson-point-process.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)

## Proof depends on

- [Mecke equation](../../../../../Probability/point-processes/poisson-point-processes/lintegral-lintegral-mecke.md)
- [Point counts of a Poisson point process are Poisson](../../../../../Probability/point-processes/poisson-point-processes/map-apply-eq-poisson-measure.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Finite measures agreeing on a generating π-system](../../../../population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/transferring-path-laws/finite-measure-uniqueness.md)

## Remarks

The source's claims beyond the statement above. For a genome of several chromosomes Ralph and Coop add these numbers over
the chromosomes. For two diploid individuals they multiply the sum by four, since each chromosome gives four pairs of
genomes to compare (after Equation (6)).

## Sources

- P. Ralph and G. Coop, The geography of recent genetic ancestry across Europe, PLoS Biol. 11 (2013), e1001555, Materials
  and Methods: *Inferring Ages of Common Ancestors*, Equations (5) and (6), for the model and the formula for
  $\nu_\mu([x, \gamma])$, with a sum over the number $n = 2t$ of meioses, and *Numbers of Common Ancestors*, first
  paragraph, for the total. <https://doi.org/10.1371/journal.pbio.1001555> (PMC3646727)
- H. Ringbauer, G. Coop and N. H. Barton, Inferring recent demography from isolation by distance of long shared sequence
  blocks, Genetics 205 (2017), 1335–1351, Equations (2)–(4), for the density, with a continuous time $t$.
  <https://doi.org/10.1534/genetics.116.196220> (PMC5340342)
