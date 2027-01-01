# Kostrov self-similar shear crack and seismic strain summation

Let a homogeneous isotropic elastic whole space have shear modulus $\mu>0$ and S speed $\beta>0$.

1. (Self-similar crack) In the antiplane (mode III) case, let a planar shear crack nucleate at time $0$ at the origin and grow symmetrically at constant speed $v\in(0,\beta)$, so that at time $t>0$ it occupies $y=0$, $|x|\le vt$. Its faces are subject to a uniform stress drop $\Delta\tau>0$, and the medium is at rest before $t=0$. A self-similar solution of this problem is a displacement $w:\mathbb{R}^3\to\mathbb{R}$, a function of $(x,y,t)$, with the following properties, where the crack is the set $\{y=0,\ t>0,\ |x|\le vt\}$ and the S-wave cone is the set $\{x^2+y^2=\beta^2t^2\}$ in $\mathbb{R}^3$:

    - $w(x,y,t)=0$ for $t\le0$, and $w(x,-y,t)=-w(x,y,t)$ everywhere;
    - $w(cx,cy,ct)=c\,w(x,y,t)$ for every $c>0$, and $|w(x,y,t)|\le B\,(|x|+|y|+|t|)$ everywhere for some constant $B$;
    - $w$ is continuous off the crack, and off the crack and the cone it is of class $C^2$ and satisfies $\partial_t^2w=\beta^2(\partial_x^2w+\partial_y^2w)$;
    - $w(x,0,t)=0$ for $t>0$ and $|x|>vt$;
    - $\mu\,\partial_yw(x,y,t)\to-\Delta\tau$ as $y\to0^+$, for $t>0$ and $|x|<vt$.

    There is a function $C$, positive on $(0,1)$, with $C(r)\to2$ as $r\to0^+$, such that for all $v\in(0,\beta)$ and $\Delta\tau>0$ the problem has exactly one self-similar solution $w$, and the following hold for $t>0$. The slip across the crack, $D(x,t)=\lim_{y\to0^+}\big(w(x,y,t)-w(x,-y,t)\big)$, is

    $$D(x,t)=C\!\left(\frac v\beta\right)\frac{\Delta\tau}{\mu}\sqrt{v^2t^2-x^2},\qquad |x|<vt.$$

    The slip rate $\partial_tD=C(v/\beta)\,\frac{\Delta\tau}{\mu}\,v\,\big(1-x^2/(vt)^2\big)^{-1/2}$ for $|x|<vt$ depends on $x$ and $t$ only through $x/(vt)$. The stress ahead of the crack tip has an inverse-square-root singularity: there is $K>0$ with $\sqrt{x-vt}\;|\mu\,\partial_yw(x,0,t)|\to K$ as $x$ decreases to $vt$.

2. (Strain summation) Let $V$ be a region of finite volume $|V|>0$, and let earthquakes $n=1,\dots,N$ occur on faults in $V$. The surface measure $d\Sigma_n$ of the $n$-th fault is a finite measure on $\mathbb{R}^3$, the slip $[u]^{(n)}$ is a vector field with $d\Sigma_n$-integrable components, and the normal $\nu^{(n)}$ is a vector field that agrees $d\Sigma_n$-almost everywhere with a measurable one. The slip is tangential and the normal is a unit vector: $[u]^{(n)}\cdot\nu^{(n)}=0$ and $|\nu^{(n)}|=1$ hold $d\Sigma_n$-almost everywhere. The moment tensors are

    $$M^{(n)}_{ij}=\mu\int\big([u_i]^{(n)}\nu^{(n)}_j+[u_j]^{(n)}\nu^{(n)}_i\big)\,d\Sigma_n,$$

    and the average inelastic (seismic) strain that the earthquakes produce in $V$ is

    $$\bar\varepsilon_{ij}=\frac{1}{|V|}\sum_{n=1}^{N}\int\frac12\big([u_i]^{(n)}\nu^{(n)}_j+[u_j]^{(n)}\nu^{(n)}_i\big)\,d\Sigma_n.$$

    Then

    $$\bar\varepsilon_{ij}=\frac{1}{2\mu|V|}\sum_{n=1}^{N}M^{(n)}_{ij},$$

    and the tensor $\bar\varepsilon$ is trace-free. If the earthquakes span a time interval of length $T>0$, the average seismic strain rate is

    $$\frac{\bar\varepsilon_{ij}}{T}=\frac{1}{2\mu|V|T}\sum_{n=1}^{N}M^{(n)}_{ij}.$$

See [Slip factor of the self-similar antiplane crack and the static crack](slip-factor-of-the-self-similar-antiplane-crack.md) for what the source says of the function $C$ and for the static crack, and [Self-similar circular shear crack growing at constant speed](self-similar-circular-shear-crack.md) for the circular crack in three dimensions. See [Moment magnitude of an earthquake](../moment-magnitude-of-earthquakes/moment-magnitude.md) for the magnitude of a seismic moment.

## Remarks

The source's claims beyond the statement above. In item 1 both the slip rate and the stress have inverse-square-root singularities at the two crack tips $x=\pm vt$: at fixed $t>0$, $\sqrt{vt-|x|}\;\partial_tD(x,t)\to C(v/\beta)\,\frac{\Delta\tau}{\mu}\,v\sqrt{vt/2}$ as $|x|$ increases to $vt$, and $\sqrt{|x|-vt}\;|\mu\,\partial_yw(x,0,t)|\to K$ as $|x|$ decreases to $vt$. Since the tensor $\bar\varepsilon$ of item 2 is trace-free, the tangential seismic slip on the faults produces no volume change in the average inelastic strain of $V$. Item 2 also holds for fault surfaces $\Sigma_n\subset V$ of any area, finite or infinite, when the tangential slip $[u]^{(n)}$ is integrable over each $\Sigma_n$, since all its integrals then converge. The explicit limits at the two tips are derived here from item 1. These remarks are not part of the formal statement.

## Proof sketch

The proof uses [Navier–Cauchy equation of isotropic elastodynamics](../../../Physics/elasticity-and-structures/linear-elastostatics/navier-cauchy-equation-of-isotropic-elastodynamics.md) for the wave equation of an antiplane displacement, and [Backus–Mulcahy indigenous source and double-couple moment tensor](../seismic-waves-sources-and-free-oscillations/backus-mulcahy-double-couple-moment-tensor.md) and [Burridge–Knopoff elastodynamic representation theorem](../seismic-waves-sources-and-free-oscillations/burridge-knopoff-elastodynamic-representation.md) for the moment tensor of a fault.

## Sources

- B. V. Kostrov, Selfsimilar problems of propagation of shear cracks, *Journal of Applied Mathematics and Mechanics* 28 (1964), pp. 1077–1087, [DOI:10.1016/0021-8928(64)90010-3](https://doi.org/10.1016/0021-8928(64)90010-3), credited for the self-similar shear crack problem, whose antiplane case is item 1, as presented in K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §11.1, pp. 539–565 (not read; unverified).
- B. V. Kostrov, Seismic moment and energy of earthquakes, and seismic flow of rock, *Izvestiya, Academy of Sciences, USSR, Physics of the Solid Earth* 1 (1974), pp. 13–21, credited for the volume-averaged seismic strain summation formula in item 2, as presented in C. H. Scholz, *The Mechanics of Earthquakes and Faulting*, 2nd ed., Cambridge University Press (2002), [DOI:10.1017/CBO9780511818516](https://doi.org/10.1017/CBO9780511818516), Chapter 6 (Seismotectonics), pp. 300–350 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002), §11.1, pp. 539–565, for item 1 (not read; unverified).
