# Gompertz growth curve

Let $y_i < y_f$ be real numbers and let $b > 0$ and $c > 0$. The **Gompertz growth curve** with parameters $y_i$,
$y_f$, $b$ and $c$ is the function $y : \mathbb{R} \to \mathbb{R}$,

$$y(x) = y_i + (y_f - y_i)\exp\!\left(-b\,e^{-cx}\right).$$

See [Asymptotes, monotonicity and shape parameters of the Gompertz growth curve](gompertz-asymptotes-and-shape-parameters.md)
for its lower asymptote $y_i$, its upper asymptote $y_f$ and the roles of $b$ and $c$, and
[Inflection point, maximum rate and lag time of the Gompertz growth curve](gompertz-lag-time-and-maximum-rate.md) for its
rate of growth.

## Remarks

The formula makes sense for all real $y_i$, $y_f$, $b$ and $c$. The ranges $y_f > y_i$, $b > 0$ and $c > 0$ are this
page's convention for the increasing curve used to describe growth; the source writes the formula without stating ranges
for its parameters. This is not part of the definition.

The source's claims beyond the statement above. In applications to microbial growth the variable $x$ is time and $y$ is
a measured biomass, product or substrate concentration (Mockaitis, Section 4, pp. 13–14). Palacios, Marín, Quinto and
Wiper describe a bacterial growth curve by a lag stage, an exponential stage and a stationary stage, and model bacterial
density over time with a reparametrized form of this curve (Section 3.1, pp. 6–7); that form is stated on
[Inflection point, maximum rate and lag time of the Gompertz growth curve](gompertz-lag-time-and-maximum-rate.md).

## Sources

- G. Mockaitis, "Mono- and Polyauxic Growth Kinetics: A Semi-Mechanistic Framework for Complex Biological Dynamics", *Bulletin of Mathematical Biology* 88(4) (2026), Article 55, Section 4, Eq. (18), p. 11 (canonical form of the Gompertz function; $y_i$ and $y_f$ as the asymptotic minimum and maximum; roles of $b$ and $c$), <https://doi.org/10.1007/s11538-026-01621-7>; preprint arXiv:2507.05960.
- A. P. Palacios, J. M. Marín, E. J. Quinto and M. P. Wiper, "Bayesian modeling of bacterial growth for multiple populations", *The Annals of Applied Statistics* 8(3) (2014), 1516–1537, Section 3.1, Equation (3) (pages 6–7 of the electronic reprint arXiv:1411.5780v1) (lag, exponential and stationary stages of bacterial growth; the reparametrized Gompertz form for the expected bacterial density, stated on the linked page on the inflection point), <https://doi.org/10.1214/14-AOAS720>.
