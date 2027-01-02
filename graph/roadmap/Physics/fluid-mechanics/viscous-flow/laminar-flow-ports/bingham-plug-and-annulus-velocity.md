# Plug and yielded-annulus velocity formulas for a Bingham fluid

Let $R>0$ be the tube radius, $G>0$ the pressure drop per unit length,
$\tau_y\ge 0$ the yield stress, and $\mu_p>0$ the plastic viscosity.
Let $u\colon[0,R]\to\mathbb R$ be continuous on $[0,R]$ and differentiable
on $(0,R)$, with no-slip condition $u(R)=0$. Suppose the shear stress satisfies
$\tau(r)=Gr/2$ on $(0,R)$ and the shear rate $\dot\gamma(r)=-u'(r)$ obeys
the Bingham law at every $r\in(0,R)$:

$$
\begin{aligned}
\dot\gamma(r)&=0 &&\text{if }\tau(r)\le\tau_y,\\
\tau(r)&=\tau_y+\mu_p\dot\gamma(r) &&\text{if }\tau(r)>\tau_y.
\end{aligned}
$$

Set $r_p=\min(R,2\tau_y/G)\in[0,R]$.

1. If $r_p>0$, then $u$ is constant on $[0,r_p]$.
2. If $r_p<R$, then for every $r\in[r_p,R]$,

$$
u(r)=\frac{G}{4\mu_p}(R^2-r^2)-\frac{\tau_y}{\mu_p}(R-r).
$$

## Depends on

- [Shear stress from axial momentum balance in a circular tube](axial-stress-in-a-circular-tube.md)
- [Continuity](../../../../Topology/topological-spaces/continuous-map.md)
- [Derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
  for real functions

## Proof depends on

- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
  to deduce constancy on $[0,r_p]$ from $u'=0$ on $(0,r_p)$ and on $[r_p,R]$
  after subtracting the quadratic profile

## Sources

- The form given here and its proof are derived here.
