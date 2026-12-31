# Convergence of pressure-weighted adjustment after affine cooling

Use the fixed grid, heights, pressure weights $w_i$, lapse bound and [pooling map $P$](weighted-pooling-with-a-prescribed-lapse-bound-on-a-pressure-grid.md) for $d\ge 1$ atmospheric layers. The ground stores no heat. For fixed net downward solar flux $S_0\in\mathbb R$ and $\kappa>0$, set the updated surface temperature to $T_s=S_0/\kappa$ and the net upward longwave flux to $F_0=\kappa T_s$. The surface is not another atmospheric layer.

Fix a time step $\Delta t>0$, targets $\theta_i\in\mathbb R$ and rates $a_i$ with $0<\Delta t\,a_i<2$ for every $i$. For an atmospheric profile $T\in\mathbb R^d$ the radiative tendency, trial profile and adjusted update are

$$
R_i(T)=a_i(\theta_i-T_i),\qquad U_i(T)=T_i+\Delta t\,R_i(T),\qquad G(T)=P(U(T)).
$$

The map $G$ is a contraction in the norm $\|V\|_w=(\sum_i w_iV_i^2)^{1/2}$ with constant $q=\max_i|1-\Delta t\,a_i|<1$. It has exactly one fixed point $T^*$. From every $T^{(0)}\in\mathbb R^d$, the iterates $T^{(n+1)}=G(T^{(n)})$ converge to $T^*$ and satisfy

$$
\|T^{(n)}-T^*\|_w\le q^n\|T^{(0)}-T^*\|_w\qquad(n\ge 0).
$$

Here $q^0=1$ even if $q=0$, in which case the first update reaches the fixed point. At every step each final block $B$ of that step satisfies the discrete heat budget

$$
\sum_{i\in B} w_i\frac{G(T)_i-T_i}{\Delta t}
=\sum_{i\in B} w_i R_i(T)+
\begin{cases}
S_0-F_0,&d\in B,\\
0,&d\notin B.
\end{cases}
$$

## Depends on

- [Weighted pooling with a prescribed lapse bound on a pressure grid](weighted-pooling-with-a-prescribed-lapse-bound-on-a-pressure-grid.md)
- [Manabe–Strickler heat budget for a convective layer](convective-layer-heat-budget.md), for the ground term and flux signs.
- [Contracting map](../../../Analysis/fixed-point-theory/banach-contraction-principle/contracting-with.md)
- [The fixed point of a contracting map](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point.md)

## Proof depends on

- [Nonexpansiveness of nearest-point selection](../../../Analysis/hilbert-spaces/hilbert-projection-theorem/norm-sub-le-of-is-nearest-point.md)
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Completeness in finite dimension](../../../Topology/topological-modules/complete-of-finite-dimensional.md)
- [Existence of a fixed point](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-is-fixed-pt.md)
- [Uniqueness of the fixed point](../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)
- [Convergence of iterates](../../../Analysis/fixed-point-theory/banach-contraction-principle/tendsto-iterate-fixed-point.md)

## Expansion

Separate termination of pooling within one step from convergence over time. For a trial law using [correlated-k transfer](correlated-k-longwave-flux-ordering.md) or prescribed clouds, check that surface balance determines a single update and that the resulting trial map on the same grid contracts in the same weighted norm with a uniform constant below one. A flux ordering alone does not give that bound.

## Remarks

The source's claims beyond the statement above. Manabe and Strickler started their example from two isothermal profiles, one warm and one cold. They report a maximum difference of about $0.2$ degrees between the final temperatures at corresponding levels (§2c, p. 364, Fig. 1 and accompanying text) (not read; unverified).

## Sources

The convergence result is derived here for the specified affine cooling and linear surface balance. It does not assert convergence of the historical radiation scheme. The reference is for the adjustment conventions and the numerical example.

- S. Manabe and R. F. Strickler, [*Thermal Equilibrium of the Atmosphere with a Convective Adjustment*](https://www.gfdl.noaa.gov/bibliography/related_files/sm6401.pdf), J. Atmos. Sci. 21 (1964), §§2a–2c, pp. 362–364, (1)–(5b), the iteration after (5b) and Fig. 1; §3a, p. 364 (absorption bands and clouds) (not read; unverified).
