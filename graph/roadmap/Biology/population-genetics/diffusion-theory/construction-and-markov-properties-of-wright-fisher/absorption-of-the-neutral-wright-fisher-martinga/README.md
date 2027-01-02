# Absorption of the neutral Wright–Fisher martingale problem

## Martingale property and allele symmetry

- [The neutral allele frequency is a martingale](martingale-of-neutral.md)
- [Relabeling the alleles preserves neutral solutions](is-wright-fisher-solution-one-sub.md)
- [Neutral solutions keep their initial mean frequency](integral-apply-eq.md)

## Boundary states, fixation and loss

- [A neutral solution started at 0 stays at 0](ae-forall-eq-zero.md)
- [A neutral solution started at 1 stays at 1](ae-forall-eq-one.md)
- [A neutral solution started at x is fixed with probability x](measure-real-fixation-eq.md)
- [A neutral solution started at x is lost with probability 1 − x](measure-real-loss-eq.md)

## Absorption time

- [From an interior frequency the mean absorption time is positive](integral-absorption-time-pos.md)
- [Absorption from an interior frequency takes a positive time](ae-absorption-time-pos.md)
- [Started at 0 or 1, the absorption time is zero](ae-absorption-time-eq-zero.md)

## Occupation integrals until absorption

- [Expected occupation integral until absorption, from L₀u = −g](integral-absorption-time-of-generator-eq.md)
- [Occupation integral until absorption for the neutral realization](integral-absorption-time-of-generator-eq-2.md)
- [Expected integral of heterozygosity until absorption](integral-two-mul-one-sub-absorption-time.md)
- [Heterozygosity functional of the neutral realization](integral-two-mul-one-sub-absorption-time-2.md)
- [Neutral generator of the squared-heterozygosity potential](generator-zero-heterozygosity-sq-potenti.md)
- [Expected integral of squared heterozygosity until absorption](integral-sq-two-mul-one-sub-absorption-t.md)
- [Squared-heterozygosity functional of the neutral realization](integral-sq-two-mul-one-sub-absorption-t-2.md)

## Stability of stopped occupation under uniform limits

- [Occupation identity until absorption persists under uniform limits](integral-absorption-time-of-generator-eq-3.md)
- [Uniform-limit occupation identity for the neutral realization](integral-absorption-time-of-generator-eq-2-2.md)

## Neutral substitution rates

- [Fixation of a uniformly placed neutral mutation under linked selection](neutral-fixation-under-linked-selection.md)
- [Expected origin flux of neutral fixers under linked selection](neutral-origin-flux-under-linked-selection.md)
- [Neutral diversity at fixed origin flux](neutral-diversity-at-fixed-origin-flux.md)

These pages count the mutations that eventually fix by the generation in which they arise, not by
the generation in which fixation is complete. Suppose that almost surely all copies of the site
eventually descend from one of the $M_t$ copies in generation $t$, and let $A_c$ be the event that
this is copy $c$. These events
[partition the possibilities](neutral-fixation-under-linked-selection.md), so a neutral mutation on
a uniformly chosen copy, independent of the genealogy, fixes with probability
$\sum_c \mathbb P(A_c)/M_t = 1/M_t$. If each copy mutates with probability $u$, independently of
the genealogy, the [expected number of successful origins](neutral-origin-flux-under-linked-selection.md)
is $\sum_c u\,\mathbb P(A_c) = u$ per generation, whatever the selection at linked sites. The flux
does not determine [neutral diversity](neutral-diversity-at-fixed-origin-flux.md), which linked
selection can change.

- **Rate per year.** With a fixed generation time of $G>0$ years, the neutral rate is $u/G$ per
  year. Species with the same $u>0$ per generation but different generation times therefore have
  different neutral rates per year.
- **Selection on the mutation itself.** Let each of $M$ copies mutate with probability $u$, and let
  a mutation with selection coefficient $s$ that has arisen fix with probability $\pi_M(s)$. The
  expected number of successful origins is then $M u\,\pi_M(s)$ per generation. The neutral case
  $\pi_M=1/M$ gives $u$ again.

These are statements about models. They do not claim that observed molecular evolution is neutral.
