# Hirota bilinear equations for KdV $\tau$-functions

In odd KP times, the bilinear residue identity below implies the first nontrivial KdV flow for $u = 2\partial_x^2\log\tau$, where $x=T_1$.

Define the Hirota bilinear operator $D_j^m (f \cdot g) := \left.(\partial_{y_j})^m f(\mathbf{T} + \mathbf{y}) g(\mathbf{T} - \mathbf{y})\right|_{\mathbf{y}=0}$ and rescaled odd KP times $T_{2k+1} = \frac{t_k}{(2k+1)!!}$ (with even times $T_{2k}$ absent, expressing the $2$-reduction condition $\partial_{T_{2k}} \tau = 0$). Let $\tau(T_1,T_3,T_5,\dots)$ be a formal power series over a field of characteristic zero with $\tau(0)=1$. Suppose that for all formal shift parameters $\mathbf y=(y_1,y_3,\dots)$,

$$\operatorname{Res}_{z=\infty} \exp\!\left(-2 \sum_{k \ge 0} y_{2k+1} z^{2k+1}\right) \tau\bigl(\mathbf{T} - \mathbf{y} - [z^{-1}]_{\mathrm{odd}}\bigr) \tau\bigl(\mathbf{T} + \mathbf{y} + [z^{-1}]_{\mathrm{odd}}\bigr)\, dz = 0,$$

where $[z^{-1}]_{\mathrm{odd}} = (z^{-1}, \frac{1}{3}z^{-3}, \frac{1}{5}z^{-5}, \dots)$. Then the coefficient of $y_3 z^{-1}$ in the integrand gives the classical Hirota KdV equation

$$\left(D_1^4 - 4 D_1 D_3\right)(\tau \cdot \tau) = 0.$$

Consequently, in these time variables,

$$4\partial_{T_3}u = \partial_x^3 u + 6u\partial_x u.$$

In fact the residue identity implies all the rescaled KdV flows, not only this one: for every $k \ge 0$,

$$\partial_{T_{2k+1}}u = 2\,(2k+1)!!\,\partial_x R_{k+1}\bigl[\tfrac12 u\bigr],$$

where $R_{k+1}$ is the [Gel'fand–Dikii polynomial](gelfand-dikii-polynomials-and-kdv-hierarchy.md) with $\hbar = 1$. The case $k = 1$ is the equation above.

**Converse.** Even all the rescaled KdV flows for $u$ do not force this residue identity for the given $\tau$. For $\tau=\exp(T_1T_3)$ one has $u=0$, but the coefficient of $y_3 z^{-1}$ in the integrand at $\mathbf T=0$ is $2/3$.

**Question left open here.** What additional normalization of $\tau$, beyond $\tau(0)=1$, suffices to recover the residue identity from the full rescaled KdV hierarchy for $u$?

## Depends on

- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [Kac–Schwarz operator and Sato Grassmannian characterization of the Airy $\tau$-function](sato-grassmannian-and-kac-schwarz-point.md)

## Proof depends on

- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [Kac–Schwarz operator and Sato Grassmannian characterization of the Airy $\tau$-function](sato-grassmannian-and-kac-schwarz-point.md)

## Sources

- E. Date, M. Jimbo, M. Kashiwara, and T. Miwa, *Transformation groups for soliton equations*, in *Nonlinear Integrable Systems — Classical Theory and Quantum Theory*, World Scientific, 1983, §1–§2, pp. 39–119.
- V. Kac and A. Schwarz, *Geometric interpretation of the partition function of 2D gravity*, Phys. Lett. B 257 (1991), §1, pp. 329–331, [https://doi.org/10.1016/0370-2693(91)91901-7](https://doi.org/10.1016/0370-2693(91)91901-7).
