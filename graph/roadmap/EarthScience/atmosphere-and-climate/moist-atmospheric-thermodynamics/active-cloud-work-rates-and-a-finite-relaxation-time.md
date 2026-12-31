# Active cloud work rates and a finite relaxation time

Consider finitely many entraining cloud types. For each type $i$ prescribe a reference mass flux
$M_i(t,z)\ge 0$ and a buoyancy acceleration $B_i(t,z)$ between base $b_i(t)$ and top $h_i(t)$,
where $t$ is time and $z$ is height. Assume $b_i<h_i$, the endpoints are $C^1$, the profiles are
jointly $C^1$ on a neighbourhood of the layer, and $M_i(t,b_i(t))>0$. Let $m_i(t)\ge 0$ be the
actual cloud-base flux. Define the normalized shape $\eta_i$, actual mass flux $J_i$ and cloud
work $A_i$ per unit base flux by

$$
\eta_i(t,z)=\frac{M_i(t,z)}{M_i(t,b_i(t))},\qquad
J_i(t,z)=m_i(t)\eta_i(t,z),\qquad A_i(t)=\int_{b_i(t)}^{h_i(t)}\eta_i(t,z)B_i(t,z)\,dz.
$$

The shape is defined even when $m_i=0$. Then, suppressing the time argument,

$$
A_i'=\int_{b_i}^{h_i}\big((\partial_t\eta_i)B_i+\eta_i\partial_t B_i\big)\,dz
       +(\eta_i B_i)(h_i)h_i'-(\eta_i B_i)(b_i)b_i'.
$$

Suppose the imposed work tendencies are $F_i$ and that the responses to the base fluxes add
linearly, with response $-K_{ij}$ in type $i$ per unit flux of type $j$. Under this closure,
$A_i'=F_i-\sum_j K_{ij}m_j$. For a proposed active set $S$, impose $m_j=0$ off $S$. The feasible
fluxes giving quasi-equilibrium ($A_i'=0$ for $i\in S$) are exactly the solutions of

$$
K_{SS}m_S=F_S,\qquad m_S\ge 0,
$$

where the rows and columns are restricted to $S$ and the inequality is componentwise. If $S$ is
to be the support, require $m_i>0$ for every $i\in S$. No balance is imposed off $S$. The closure
alone guarantees neither feasibility nor uniqueness.

For one type, instead of imposing zero tendency, suppose $F,K>0$ are constant and set
$m=A/(K\tau)$ for a constant relaxation time $\tau>0$. If $A(0)=A_0\ge 0$, the unique solution
for $t\ge 0$ is

$$
A(t)=F\tau+(A_0-F\tau)e^{-t/\tau}.
$$

The flux is nonnegative for all $t\ge 0$. Balance at any finite time holds if and only if
$A_0=F\tau$. Without a law coupling cloud work to the undiluted parcel or the ambient profile,
rate balance fixes neither a universal parcel CAPE nor a saturation entropy profile equal to
the subcloud entropy.

For two hydrostatic columns with $dp/dz=-pg/(R_d T_v)$, constant gravity $g>0$, dry-air gas
constant $R_d>0$ and continuous positive virtual temperatures $T_v(p)$, let $H$ be the height
of the top minus that of the base at fixed pressures $0<p_t<p_b$. Their differences satisfy

$$
\delta H=\frac{R_d}{g}\int_{p_t}^{p_b}\delta T_v(p)\,\frac{dp}{p}.
$$

A change in subcloud entropy or equivalent potential temperature alone does not specify this
integral without a vertical response law.

## Depends on

- [Parcel CAPE, inhibition and updraft speed](cape-cin-and-parcel-updraft-bound.md), for comparison with the work of a cloud type
- [Saturation entropy profile in a linearised convection model](strict-convective-quasi-equilibrium.md), for the separate profile constraint
- [Equivalent potential temperature of moist air](equivalent-potential-temperature.md)
- [Saturation mixing ratio, specific humidity, and virtual temperature](saturation-mixing-ratio-and-specific-humidity.md), for the density in hydrostatic balance

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md)
- [Derivative of an interval integral at the upper endpoint](../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md), for each moving limit
- [Derivative of a product](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Explicit relaxation solution of the one-box energy balance](../two-box-climate-response/scalar-relaxation.md), with unit capacity and feedback $1/\tau$
- [Uniqueness of solutions of the constant-input relaxation equation](../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/eq-amount.md)
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md), for thickness in pressure coordinates

## Expansion

Separate the choice of feasible fluxes from the response model for the profiles. For comparison
with Emanuel, Neelin and Bretherton, §4, p. 1123, (19) (not read; unverified), what assumptions
would relate a change of subcloud entropy to an approximate thickness change? What additional
law would determine the virtual-temperature response at each pressure?

## Sources

The references give context for the model conventions only. The conditional work, relaxation and
thickness formulas are derived here.

- K. A. Emanuel, J. D. Neelin and C. S. Bretherton, [*On large-scale circulations in convecting atmospheres*](https://texmex.mit.edu/pub/emanuel/PAPERS/enb.pdf), Quarterly Journal of the Royal Meteorological Society 120 (July 1994), §3, pp. 1120–1121, (11)–(13) and discussion of inversion; §4, pp. 1122–1123, (14)–(19) (not read; unverified).
- K. Emanuel, [*Quasi-Equilibrium Dynamics of the Tropical Atmosphere*](https://texmex.mit.edu/pub/emanuel/PAPERS/chapter7.pdf), in *The Global Circulation of the Atmosphere*, Princeton University Press (2007), chapter PDF dated 5 April 2007, §7.3.2, p. 191 (not read; unverified).
- Background: A. Arakawa and W. H. Schubert, *Interaction of a Cumulus Cloud Ensemble with the Large-Scale Environment, Part I*, Journal of the Atmospheric Sciences 31 (1974), pp. 674–701 (not read; unverified).
