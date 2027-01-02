# Fixed-domain pressure model for fluid–structure coupling

Fix an open fluid region $\Omega_F\subseteq\mathbb R^3$ with interface $\Sigma\subseteq\partial\Omega_F$ and remaining boundary $\Gamma_F=\partial\Omega_F\setminus\Sigma$. Take the [outward unit normal](../../../../../population-dynamics/lotka-volterra-predator-prey-model/spatial-and-game-population-dynamics/inverse-problems-for-coupled-reaction-diffusion-systems/is-outward-unit-normal.md) $n$ as given on the boundary. Take a constant fluid density $\rho_F>0$, an interface displacement $d$ with prescribed acceleration $\partial_t^2 d$ and a traction $g$ on $\Gamma_F$.

Use the following classical solution convention at each time $t$. The real pressure $p$ is continuous on $\overline{\Omega_F}$ and $C^2$ in $\Omega_F$, with actual first and second spatial derivatives at every interior point. At each $x\in\Sigma$ require a unique spatial derivative $L_x$ of $p$ within $\overline{\Omega_F}$: a linear functional with

$$
p(y)-p(x)-L_x(y-x)=o(\|y-x\|)\quad\text{as }y\to x,\quad y\in\overline{\Omega_F}.
$$

Set $\partial_n p(x)=L_x(n(x))$. The **reduced pressure problem** is to find such a $p$ satisfying

$$
-\Delta p=0\quad\text{in }\Omega_F,\qquad
\partial_n p=-\rho_F\,\partial_t^2d\cdot n\quad\text{on }\Sigma,\qquad
p=-g\cdot n\quad\text{on }\Gamma_F.
$$

Here $\Delta$ is the sum of the spatial second partial derivatives. On $\Gamma_F$ the value is that of the continuous pressure on the closure. The scalar boundary value uses only the normal component of $g$. It does not prescribe a tangential traction. This is the pressure problem itself, not a claim of equivalence to a velocity system or a claim of solvability.

## Sources

- Jean-Frédéric Gerbeau and Marina Vidrascu, [*A quasi-Newton algorithm based on a reduced model for fluid-structure interaction problems in blood flows*](https://www.numdam.org/item/10.1051/m2an:2003049.pdf), *ESAIM: Mathematical Modelling and Numerical Analysis* **37** (4), 2003, 631–647, §2.1, pp. 632–633, for the normal and traction conventions, and §3.1, p. 635, the pressure problem (15). The classical regularity and trace requirements above specify the solution convention here, not an existence result from the paper.
