# STAAR omnibus test by Cauchy combination

For Beta parameters $a_1, a_2 > 0$, let $p_{\mathrm{Burden},k}, p_{\mathrm{SKAT},k}, p_{\mathrm{ACAT\text{-}V},k}$ ($k = 0, \dots, K$) be the p-values of the annotation-weighted [burden](annotation-weighted-burden-skat-and-acat-v-statistics.md), [SKAT](annotation-weighted-skat-statistic.md) and [ACAT-V](annotation-weighted-acat-v-statistic.md) statistics, all strictly between $0$ and $1$. Define for each test type, e.g. burden,

$$T_{\mathrm{STAAR\text{-}B}} = \frac{1}{K+1} \sum_{k=0}^{K} \tan\big((0.5 - p_{\mathrm{Burden},k})\pi\big), \qquad p_{\mathrm{STAAR\text{-}B}} = \frac12 - \frac{\arctan(T_{\mathrm{STAAR\text{-}B}})}{\pi},$$

the approximate p-value of the combined test, and likewise STAAR-S and STAAR-A from the SKAT and ACAT-V p-values. For a finite nonempty set $\mathcal{A}$ of pairs $(a_1, a_2)$ of positive numbers (in practice $\{(1, 25), (1, 1)\}$), with such p-values for each pair, the omnibus statistic is

$$T_{\mathrm{STAAR\text{-}O}} = \frac{1}{3|\mathcal{A}|} \sum_{(a_1,a_2) \in \mathcal{A}} \Big[\tan\big((0.5 - p_{\mathrm{STAAR\text{-}B}}^{(a_1,a_2)})\pi\big) + \tan\big((0.5 - p_{\mathrm{STAAR\text{-}S}}^{(a_1,a_2)})\pi\big) + \tan\big((0.5 - p_{\mathrm{STAAR\text{-}A}}^{(a_1,a_2)})\pi\big)\Big],$$

with $p_{\mathrm{STAAR\text{-}O}} = \tfrac12 - \arctan(T_{\mathrm{STAAR\text{-}O}})/\pi$.

## Depends on

- [Annotation-weighted burden statistic](annotation-weighted-burden-skat-and-acat-v-statistics.md)
- [Annotation-weighted SKAT statistic](annotation-weighted-skat-statistic.md)
- [Annotation-weighted ACAT-V statistic](annotation-weighted-acat-v-statistic.md)

## Expansion

If $p$ is uniform on $(0,1)$ then $\tan((0.5 - p)\pi)$ is standard Cauchy, and $\tfrac12 - \arctan(t)/\pi$ is the standard Cauchy upper tail at $t$. An average of independent standard Cauchy variables is standard Cauchy. So if the combined p-values are independent and uniform on $(0,1)$, the combined p-value is uniform on $(0,1)$. The p-values here come from the same scores under different weights and are in general dependent; for them the source uses the Cauchy tail as an approximation at small significance levels, without permutation. The omnibus combines tests with complementary power: burden when most variants are causal with effects in one direction, SKAT when effects have mixed signs, and ACAT-V when few variants, or many extremely rare ones, are causal.

## Sources

- X. Li, Z. Li, H. Zhou et al., "Dynamic incorporation of multiple in silico functional annotations empowers rare variant association analysis of large whole-genome sequencing studies at scale", Nature Genetics 52 (2020), <https://doi.org/10.1038/s41588-020-0676-4> (PMC7483769). Online Methods.
