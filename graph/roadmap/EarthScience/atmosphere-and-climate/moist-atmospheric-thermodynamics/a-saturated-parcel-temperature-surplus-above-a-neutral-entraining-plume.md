# A saturated parcel temperature surplus above a neutral entraining plume

Suppose an undiluted parcel and a plume start together and follow the same ascent to cloud base
$z_b$, with no entrainment below it. Above the base take both ascents to be saturated, with
constant plume entrainment rate $\epsilon\ge 0$ per unit height. Neglect virtual temperature
effects in this estimate and impose plume neutrality, so the plume has ambient temperature
$T_e$. The environment need not be saturated. Write $T_u$ for the parcel temperature.

Take positive constants $c_p$ (isobaric specific heat), $g$ (gravity), $L_v$ (latent heat of
vaporization), $R_d,R_v$ (dry-air and water-vapour gas constants), $T_0$ and $e_0$ (reference
temperature and saturation pressure). Use $d=R_d/R_v\in(0,1)$ and the laws

$$
e_s(T)=e_0\exp\left[\frac{L_v}{R_v}\left(\frac1{T_0}-\frac1T\right)\right],\qquad
q^*(T,p)=\frac{d e_s(T)}{p-(1-d)e_s(T)}.
$$

At each height $s\in[z_b,z]$, $z>z_b$, use the same pressure $p(s)$ for the two ascents.
For $a=u,e$ assume $T_a>0$ and $0<e_s(T_a)<p$, and put
$q_a^*=q^*(T_a,p)$ and $h_a^*=c_pT_a+gs+L_vq_a^*$. Let $q_e$ be ambient specific humidity,
$0\le q_e\le q_e^*$. Assume continuous profiles, with the energies differentiable in the interior.
Impose the base match, parcel conservation and neutral plume balance

$$
h_u^*(z_b)=h_e^*(z_b),\qquad (h_u^*)'=0,\qquad (h_e^*)'=-\epsilon L_v(q_e^*-q_e).
$$

Then the energy surplus at $z$ is

$$
\Delta h(z)=h_u^*(z)-h_e^*(z)=\epsilon L_v\int_{z_b}^z(q_e^*-q_e)\,ds\ge 0.
$$

At that height put $\Delta T=T_u-T_e$ and $D=p-(1-d)e_s(T_e)$. At fixed $p$ and $T_e$,

$$
S_e(z)=\frac{\partial q^*}{\partial T}(T_e,p)=\frac{q_e^* L_v p}{R_v T_e^2 D},\qquad
\Delta h(z)=(c_p+L_v S_e(z))\Delta T+o(|\Delta T|)\quad(\Delta T\to 0).
$$

Suppose in addition that the ambient vapour pressure is $R_e e_s(T_e)$ with fixed relative
humidity $0\le R_e\le 1$. If $e_s(T_e)\ll p$ throughout the layer and we use the dilute
approximation $q_e\simeq R_e q_e^*$, the first-order temperature estimate is

$$
\Delta T(z)\simeq
\frac{\epsilon L_v\displaystyle\int_{z_b}^z(1-R_e)q_e^*(s)\,ds}{c_p+L_v S_e(z)}.
$$

The denominator uses the final height only. In the dilute limit $e_s(T_e)\ll p$ the slope
simplifies to $S_e\simeq q_e^* L_v/(R_v T_e^2)$.

## Depends on

- [Saturation energy balance for a neutral entraining plume](neutral-entraining-plume.md)
- [Moist static energy conservation along hydrostatic adiabatic ascent](moist-static-energy-conservation.md), for the parcel model
- [Saturation mixing ratio, specific humidity, and virtual temperature](saturation-mixing-ratio-and-specific-humidity.md)
- [Parcel CAPE, inhibition and updraft speed](cape-cin-and-parcel-updraft-bound.md), for the separate virtual-buoyancy diagnostic

## Proof depends on

- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for the energy difference
- [Clausius–Clapeyron derivative of saturation vapour pressure](../saturation-vapour-pressure/has-deriv-at-saturation-pressure.md)
- [Derivative of the reciprocal function](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-reciprocal-function.md), for the pressure denominator
- [Derivative of a product](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md), for the specific humidity slope
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md), for the first-order remainder

## Remarks

For comparison with Singh and O'Gorman, Fig. 1 (not read; unverified), stipulate the following
diagnostics separately from the temperature estimate.

- At each height select updrafts with cloud water content above $0.01\,\mathrm{g\,kg^{-1}}$ and
  upward speed above $2\,\mathrm{m\,s^{-1}}$. For a nonempty sample, average the selected
  buoyancies relative to the space-time mean reference state. Integrate the positive part of
  that mean over the sampled heights.
- For parcel CAPE, start an undiluted pseudoadiabat at the bottom model level with the mean
  temperature and specific humidity there. Use mixed phase from $233.15$ to $273.15\,\mathrm{K}$.
  Integrate positive virtual buoyancy up to the upper-tropospheric neutral level, where parcel
  virtual temperature equals the horizontally and temporally averaged environmental profile.
- For a detailed plume calculation choose the upper cutoff separately: (a) that parcel neutral
  level or (b) the anvil detrainment level defined by the peak of horizontally and temporally
  averaged cloud ice concentration.

## Expansion

Separate the exact energy difference from the errors of the temperature linearization and the
dilute humidity approximations. The estimate supplies no identification of the updraft statistic
with parcel CAPE.

## Sources

The references give context for the conventions and comparison protocols only. The conditional
energy identity, slope and temperature estimate are derived here.

- M. S. Singh and P. A. O'Gorman, [*Influence of entrainment on the thermal stratification in simulations of radiative-convective equilibrium*](https://pog.mit.edu/src/singh_entrainment_2013.pdf), Geophysical Research Letters 40 (27 August 2013), §2, Figs. 1–2 and paragraphs 8–9, pp. 4399–4400; §3.1, paragraphs 11–14, p. 4400, (1)–(4); §3.2, paragraphs 15–16, pp. 4400–4401 (not read; unverified).
- M. S. Singh and P. A. O'Gorman, [*Influence of entrainment on the thermal stratification in simulations of radiative-convective equilibrium*, supplementary information](https://pog.mit.edu/src/singh_entrainment_supp_2013.pdf), Geophysical Research Letters 40 (2013), §S2, PDF pp. 2–3 (not read; unverified).
