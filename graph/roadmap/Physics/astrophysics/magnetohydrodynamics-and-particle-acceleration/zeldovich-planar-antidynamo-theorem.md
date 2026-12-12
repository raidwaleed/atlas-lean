# Zel'dovich's planar antidynamo theorem

A planar incompressible flow, one with no velocity component in a fixed direction, cannot act as a dynamo: the magnetic energy does not grow exponentially. The field component along that direction satisfies a source-free advection–diffusion equation and decays. Finite energy alone does not force the other components to decay; they do under the additional low-frequency condition below.

Setting: Cartesian coordinates $(x,y,z)$ on $\mathbb{R}^3$; a smooth, bounded velocity field $u(x,y,t)$, independent of $z$, with bounded derivatives, $\nabla\cdot u = 0$ and $u_z \equiv 0$; constant magnetic diffusivity $\eta>0$; a magnetic field $B$ with finite energy, $\int_{\mathbb{R}^3}|B|^2\,dV < \infty$, obeying

$$
\frac{\partial B}{\partial t} = \nabla\times(u\times B) + \eta\nabla^2 B, \qquad \nabla\cdot B = 0 .
$$

**Theorem (Zel'dovich 1957).** The component $B_z$ satisfies

$$
\frac{\partial B_z}{\partial t} + u\cdot\nabla B_z = \eta\nabla^2 B_z ,
$$

so $\int B_z^2\,dV$ is nonincreasing and tends to $0$ as $t\to\infty$. The total energy $\int |B|^2\,dV$ grows at most polynomially, so no planar incompressible flow makes a magnetic field grow exponentially. The total energy tends to $0$ if, in addition, the initial field is a sum $\nabla\times(A_0\hat z) + \partial_z^3C_0$ in which the scalar $A_0$ and the divergence-free vector field $C_0$ are square-integrable. The first term covers fields with $B_z = 0$ and a square-integrable flux function, the second fields without small vertical frequencies. This condition is sufficient, not necessary, but finite energy alone is not enough: step 6 gives a field of finite energy in the flow $u = (\tanh y, 0, 0)$ whose energy does not tend to $0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

1. Expand $\nabla\times(u\times B) = (B\cdot\nabla)u - (u\cdot\nabla)B$ using $\nabla\cdot u = \nabla\cdot B = 0$, and use $u_z = 0$ to obtain the equation for $B_z$.
2. Prove the energy identity $\frac{d}{dt}\int B_z^2 = -2\eta\int|\nabla B_z|^2$ and deduce decay of $B_z$ in $L^2$: by a Nash-type inequality for integrable initial data, then by density for all square-integrable data, because the $L^2$ norm does not increase.
3. Represent the horizontal field as $B_h = \nabla\times(A\hat z) + Q$. The part $Q$ is determined by $B_h(0)$ and $B_z$: with $u_h = (u_x, u_y)$ it solves $\partial_t Q = \eta\nabla^2 Q + \partial_z(u_h B_z)$, $Q(0) = B_h(0)$, so that $\nabla_h\cdot Q = \nabla_h\cdot B_h = -\partial_z B_z$.
4. Derive the advection–diffusion equation $\partial_t A + u\cdot\nabla A = \eta\nabla^2 A + (u\times Q)_z$, $A(0) = 0$, which is forced only by $Q$. The heat semigroup gives $\|Q\|_2 = O(1 + \sqrt t)$, hence $\|A\|_2 = O(t + t^{3/2})$ and $\int_0^t\|\nabla A\|_2^2\,ds = O((1 + t)^3)$. Since $\nabla u$ is bounded, the energy at time $t$ is at most a constant times its mean over the preceding unit of time, so it is $O((1 + t)^3)$ too.
5. Prove the decay. For the initial field $\nabla\times(A_0\hat z)$ take $Q = 0$ and $A(0) = A_0$. Then $2\eta\int_0^\infty\|\nabla A\|_2^2\,dt \le \|A_0\|_2^2$, so the energy is integrable in time and tends to $0$ by the bound over a unit of time in step 4. For $\partial_z^3C_0$ use that the evolution commutes with $\partial_z$, because $u$ does not depend on $z$. Half of the vertical diffusion, applied to the initial field, gives $t^{3/2}\|\partial_z^3e^{(\eta t/2)\partial_z^2}C_0\|_2 \to 0$ by dominated convergence in the frequencies; the evolution with the remaining diffusion has norm $O((1 + t)^{3/2})$ as in step 4.
6. Show that finite energy alone is not enough. Let $\eta = 1$, $u = (\tanh y, 0, 0)$ and $B = \nabla\times(A\hat z)$ with $\partial_t A + \tanh(y)\,\partial_x A = \nabla^2 A$. Write $k, l$ for the frequencies dual to $x, z$. Take a smooth cutoff $0 \le \chi \le 1$, equal to $1$ on $[-1,1]$ and to $0$ outside $[-2,2]$, and for each $T = 4^j$, $j \ge 1$, a smooth $f_T(k,l)$ of $L^2$ norm $1$ supported where $1 < kT < 1.1$ and $|l|T < 1$. Let $\widehat{A_0}(k,y,l) = \sum_T T^{1/4}f_T(k,l)\chi(y/T)$, with the reflected complex conjugate added to make $A_0$ real. The term with index $T$ has initial energy $O(T^{-1/2})$, so the total is finite. Fix a large $L$. At time $T$ this term is close to $T^{1/4}f_T\,e^{\mp ikT}$ at $y = \pm L\sqrt T$, because most Brownian paths that start there stay on one side, where $\tanh$ is close to $\pm1$. The two values differ by more than $T^{1/4}|f_T|$, so by the Cauchy–Schwarz inequality in $y$ the energy at all large times $T = 4^j$ stays above a positive constant.

## Sources

- Ya. B. Zel'dovich, "The magnetic field in the two-dimensional motion of a conducting turbulent liquid", Soviet Physics JETP 4 (1957), 460–462; Russian original 1956. Original antidynamo argument for planar motions.
- H. K. Moffatt, Magnetic Field Generation in Electrically Conducting Fluids, Cambridge University Press, Cambridge, 1978, ISBN 0-521-21640-0. Chapter on laminar dynamo theory, antidynamo theorems for planar flows.
