# Steenbeck–Krause–Rädler mean-field alpha-effect dynamo theorem

Let $\alpha\in\mathbb{R}$ and $\eta_T>0$ be constants. The mean-field induction equation with a constant alpha-effect $\alpha$ and a constant turbulent diffusivity $\eta_T$ is, for a mean magnetic field $\overline{\mathbf{B}}:\mathbb{R}^3\times\mathbb{R}\to\mathbb{R}^3$,

$$
\partial_t\overline{\mathbf{B}}=\nabla\times(\alpha\overline{\mathbf{B}})+\eta_T\nabla^2\overline{\mathbf{B}},\qquad\nabla\cdot\overline{\mathbf{B}}=0.
$$

Here a solution is a field that is twice continuously differentiable in $\mathbf{x}$ at each time, is differentiable in $t$ at each point, and satisfies both equations at every $\mathbf{x}\in\mathbb{R}^3$ and $t\in\mathbb{R}$. The Laplacian acts on each component.

**Theorem.** Suppose $\alpha\ne0$. For each $\mathbf{k}\in\mathbb{R}^3\setminus\{\mathbf{0}\}$, with $k=|\mathbf{k}|$, there is a nonzero $\hat{\mathbf{B}}\in\mathbb{C}^3$ with $i\mathbf{k}\times\hat{\mathbf{B}}=\mathrm{sgn}(\alpha)\,k\hat{\mathbf{B}}$, where the cross product is given by the usual formula in complex coordinates, without conjugation, and for every such $\hat{\mathbf{B}}$ the helical mode below is a solution of the equations above, with the growth rate $p$ below:

$$
\overline{\mathbf{B}}(\mathbf{x},t)=\mathrm{Re}\big[\hat{\mathbf{B}}e^{i\mathbf{k}\cdot\mathbf{x}+pt}\big],\qquad{p}=|\alpha|k-\eta_Tk^2.
$$

If moreover $k<|\alpha|/\eta_T$, then $p>0$, the initial field $\overline{\mathbf{B}}(\cdot,0)$ is not identically zero, and $\overline{\mathbf{B}}(\mathbf{x},t)=e^{pt}\,\overline{\mathbf{B}}(\mathbf{x},0)$ for all $\mathbf{x}$ and $t$: every such mode grows exponentially.

## Remarks

**The source's claims beyond the statement above.**

Moffatt and Dormy (2019, Ch. 7, §7.5, pp. 195-196, and §7.10, pp. 206-209), crediting Steenbeck, Krause and Rädler (1966), derive the mean-field induction equation above by first-order smoothing (not read; unverified). In that derivation the velocity and the magnetic field are split into ensemble means and fluctuations, $\mathbf{u}=\mathbf{u}'$ and $\mathbf{B}=\overline{\mathbf{B}}+\mathbf{b}'$, with zero mean flow; $\mathbf{u}'$ is statistically homogeneous, isotropic and stationary, but not mirror-symmetric; the term $\nabla\times(\mathbf{u}'\times\mathbf{b}'-\overline{\mathbf{u}'\times\mathbf{b}'})$ is dropped from the equation for $\mathbf{b}'$; $\overline{\mathbf{B}}$ varies slowly compared with the correlation length and time of $\mathbf{u}'$; and the fluctuations are taken in the weak-diffusion limit. The derivation gives the mean electromotive force $\boldsymbol{\mathcal{E}}=\overline{\mathbf{u}'\times\mathbf{b}'}$ as:

$$
\boldsymbol{\mathcal{E}}=\alpha\overline{\mathbf{B}}-\beta\nabla\times\overline{\mathbf{B}},\qquad\alpha=-\frac13\int_0^\infty\overline{\mathbf{u}'(\mathbf{x},t)\cdot\boldsymbol{\omega}'(\mathbf{x},t-\tau)}\,d\tau,\qquad\beta=\frac13\int_0^\infty\overline{\mathbf{u}'(\mathbf{x},t)\cdot\mathbf{u}'(\mathbf{x},t-\tau)}\,d\tau,
$$

where $\boldsymbol{\omega}'=\nabla\times\mathbf{u}'$, and the mean-field induction equation above with $\eta_T=\eta+\beta$, where $\eta$ is the molecular magnetic diffusivity. This derivation is not part of the formal statement.

## Sources

- Steenbeck, M., Krause, F. and Rädler, K.-H. (1966). Berechnung der mittleren Lorentz-Feldstärke für ein elektrisch leitendes Medium in turbulenter, durch Coriolis-Kräfte beeinflußter Bewegung. *Zeitschrift für Naturforschung A* 21(4), pp. 369-376, [DOI:10.1515/zna-1966-0401](https://doi.org/10.1515/zna-1966-0401), credited for the first-order-smoothing derivation of the alpha-effect as presented in Moffatt and Dormy (2019), Ch. 7, §7.5, pp. 195-196 (not read; unverified).
- Moffatt, H. K. and Dormy, E. (2019). *Self-Exciting Fluid Dynamos*, 1st edition. Cambridge University Press, Ch. 7, §7.1-7.2 (pp. 185-189), §7.5 "First-order smoothing" (pp. 195-196) and §7.10 "Lagrangian approach to the weak diffusion limit" (pp. 206-209), and Ch. 9, §9.2 "Free modes of the α²-dynamo" (pp. 233-236), [DOI:10.1017/9781107588691](https://doi.org/10.1017/9781107588691) (not read; unverified).
