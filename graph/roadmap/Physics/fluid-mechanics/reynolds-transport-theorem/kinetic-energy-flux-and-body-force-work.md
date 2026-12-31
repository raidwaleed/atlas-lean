# Kinetic energy flux and body-force work

Consider an open set $U\subseteq\mathbb R^3$ and an open time interval $I$. Throughout $U\times I$ let the density $\rho>0$ and velocity $u\in\mathbb R^3$ be $C^1$, and let $b:U\times I\to\mathbb R^3$ be continuous, with body-force density $\rho b$. Take a symmetric Cauchy stress $\sigma=-p\,\mathrm{Id}+\tau$ with pressure $p$, identity matrix $\mathrm{Id}$ and viscous stress $\tau$. Require $p$ and $\tau$ to be $C^1$ in space at each time, without prescribing a viscosity law.

Write $\partial_j=\partial/\partial x_j$ and sum repeated spatial indices over $1,2,3$. Suppose the following balances hold everywhere:

$$
\partial_t\rho+\partial_j(\rho u_j)=0,\qquad
\partial_t(\rho u_i)+\partial_j(\rho u_i u_j-\sigma_{ij})=\rho b_i
\quad(i=1,2,3).
$$

Then $K=\rho |u|^2/2$, the kinetic energy density, obeys

$$
\partial_t K+\partial_j\big(Ku_j-u_i\sigma_{ij}\big)
=\rho b\cdot u-\sigma_{ij}\partial_j u_i
$$

throughout $U\times I$. On a face with outward unit normal $n$, the outward energy flux is $K u\cdot n$ less the power $u\cdot(\sigma n)$ delivered per area by traction. In the bulk, $\rho b\cdot u$ accounts for body-force work. The deformation power $\sigma_{ij}\partial_j u_i$ includes pressure work when the flow expands or contracts.

## Depends on

- [Regularity on a domain](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Coordinate derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)
- [Conservative momentum balance](conservative-momentum-balance-with-variable-density.md), used as a hypothesis
- [Cauchy traction](../../elasticity-and-structures/linear-elastostatics/cauchy-stress-small-strain-and-mohr-s-circle/traction.md)

## Proof depends on

- [Product rule in coordinates](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md), for $\partial(\rho u_iu_i)$, $\partial(Ku_j)$ and $\partial_j(u_i\sigma_{ij})=\sigma_{ij}\partial_ju_i+u_i\partial_j\sigma_{ij}$, each factor being differentiable in the variable used.
- [Differentiating sums](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md), for the derivatives of the finite sums over the repeated indices $i,j\in\{1,2,3\}$ and of constant multiples such as $\tfrac12\rho|u|^2$ (plain text; Mathlib, `deriv_sum`, `deriv_const_mul`).
- The identities $\partial_t K=u_i\,\partial_t(\rho u_i)-\tfrac12|u|^2\,\partial_t\rho$ and $\partial_j(Ku_j)=u_i\,\partial_j(\rho u_iu_j)-\tfrac12|u|^2\,\partial_j(\rho u_j)$, from the product rule (plain text).
- The contraction $J\cdot n=Ku\cdot n-u_i\sigma_{ij}n_j=Ku\cdot n-u\cdot(\sigma n)$ with the traction $\sigma n$ of the traction page, and the stress split $\sigma_{ij}\partial_ju_i=-p\,\delta_{ij}\partial_ju_i+\tau_{ij}\partial_ju_i=-p\operatorname{div}u+\tau_{ij}\partial_ju_i$, by the entries of the identity matrix and, with the symmetry of $\tau$, the index swap $\tau_{ij}\partial_ju_i=\tau_{ij}D_{ij}$ (plain text; Mathlib, `Matrix.mulVec`, `Matrix.dotProduct_mulVec`, `Matrix.one_apply`, `Matrix.transpose_apply`).

## Expansion

- Formalize the statement.

## Sources

The local flux identity for $K$ is derived here.

- H. Lamb, [*Hydrodynamics*](https://archive.org/details/hydrodynamics00lamb), sixth edition, Dover reprint (1945), Arts. 5 (1) and 6, p. 3, Art. 7 (5), p. 6, Art. 323, p. 572, Art. 325 (4), p. 573, Art. 326, eqs. (5)–(6), p. 574, Art. 328 (1), p. 576, and Art. 329 (1)–(4), pp. 579–580: material acceleration, force convention, continuity, traction, the pressure term $-p\,\mathrm{Id}$ and the division of stress power between bulk motion and deformation. Our $\sigma_{ij}$ reverses Lamb's index order.
