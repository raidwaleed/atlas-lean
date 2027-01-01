# Dynamic optimal-transport regularization for velocity-field and flow recovery

Dynamic inverse optimal transport reconstructs a time-varying mass density $\rho_t$ and momentum/velocity field $m_t = v_t \rho_t$ (modeling crowd, traffic, or physical fluid flows) from indirect or noisy temporal measurements $y^\delta$ by minimizing data misfit plus the Benamou–Brenier kinetic energy subject to the continuity equation.

Let $\Omega \subset \mathbb{R}^d$ be a nonempty compact convex spatial domain, set $Q := [0, 1] \times \Omega$, let $H$ be a real Hilbert observation space, and let $K : \mathcal{M}(Q) \to H$ be a weak-$*$-to-weak continuous linear forward observation operator (for instance, spacetime Radon projections or continuous sensor observables $K \rho = \bigl(\int_Q \phi_j\, d\rho\bigr)_{j=1}^M$ with $\phi_j \in C(Q)$; Bredies–Fanzon 2020 also treat per-time operators $K_t : \mathcal{M}(\Omega) \to H_t$ acting on the narrowly continuous representative $t \mapsto \rho_t$ of finite-action continuity solutions). Given noisy measurements $y^\delta \in H$ and regularization weights $\alpha, \beta > 0$, the **dynamic optimal-transport variational inverse problem** minimizes over pairs $(\rho, m) \in \mathcal{M}_+(Q) \times \mathcal{M}(Q; \mathbb{R}^d)$ solving the [continuity equation](../geometric-and-dynamic-optimal-transport/continuity-equation-weak-solutions.md) $\partial_t \rho + \nabla \cdot m = 0$ on $(0, 1) \times \Omega$ (with no-flux boundary condition on $\partial\Omega$):

$$
\min_{\partial_t \rho + \nabla \cdot m = 0} \left\{ \frac{1}{2} \|K \rho - y^\delta\|_H^2 + \frac{\alpha}{2} \mathcal{B}(\rho, m) + \beta\, \rho(Q) \right\},
$$

where $\mathcal{B}(\rho, m)$ is the [Benamou–Brenier kinetic action functional](../geometric-and-dynamic-optimal-transport/benamou-brenier-action-functional.md) (so $\frac{1}{2}\mathcal{B}(\rho, m) = \frac{1}{2}\int_Q \left|\frac{dm}{d\rho}\right|^2 d\rho$ is the kinetic energy and $v = dm/d\rho$ is the recovered velocity field). For fixed total mass ($\rho_t(\Omega) = 1$) the $\beta$-term is constant; in general it enforces coercivity when $K$ does not control total mass.

## Depends on

- [Weak solutions of the continuity equation in probability spaces](../geometric-and-dynamic-optimal-transport/continuity-equation-weak-solutions.md)
- [Benamou–Brenier kinetic action functional](../geometric-and-dynamic-optimal-transport/benamou-brenier-action-functional.md)

## Proof depends on

None.

## Expansion

The pages on [dynamic transport minimizers](dynamic-transport-minimizers/README.md) treat observations that depend on time, and finitely many observations that are continuous under pointwise convergence of the slices. A good expansion adds the two targets below for the problem above, with one weak-$*$-to-weak continuous operator $K$ on $\mathcal{M}(Q)$. Put $\lambda := \beta / \alpha > 0$ and define the joint regularizer $J_\lambda(\rho, m) := \frac{1}{2}\mathcal{B}(\rho, m) + \lambda \rho(Q)$ on weak solutions of $\partial_t \rho + \nabla \cdot m = 0$ for which $\rho$ has no mass at the times $0$ and $1$.

1. **Existence, stability, and vanishing-noise convergence.** For every $y^\delta \in H$ and $\alpha, \beta > 0$, the variational problem $\min \bigl\{\frac{1}{2}\|K \rho - y^\delta\|_H^2 + \alpha J_\lambda(\rho, m)\bigr\}$ attains a global minimum $(\rho^*, m^*)$. It is weak-$*$ stable with respect to perturbations of $y^\delta$ in $H$: minimizers for data that converge to $y^\delta$ have weak-$*$ convergent subsequences, and every such limit is a minimizer for $y^\delta$. Fixing $\lambda > 0$ (so $\beta(\delta) = \lambda \alpha(\delta)$), if $\|y^\delta - K \rho^\dagger\|_H \le \delta$ for an exact finite-energy solution $(\rho^\dagger, m^\dagger)$ and $\alpha(\delta) \to 0^+$ with $\delta^2 / \alpha(\delta) \to 0$, then minimizers cluster weak-$*$ at a $J_\lambda$-minimizing solution of $K \rho = K \rho^\dagger$, $\partial_t \rho + \nabla \cdot m = 0$.
2. **Sparse trajectory representation.** If $H = \mathbb{R}^M$ is finite-dimensional ($M$ sensor measurements), then there exists an optimal solution $(\rho^*, m^*)$ that is a finite nonnegative linear (conic) combination of at most $M$ atomic particle curves $\gamma_j \in H^1([0, 1]; \Omega)$:

$$
\rho^*_t = \sum_{j=1}^r c_j \delta_{\gamma_j(t)}, \qquad m^*_t = \sum_{j=1}^r c_j \dot{\gamma}_j(t)\, \delta_{\gamma_j(t)} \qquad (r \le M,\ c_j > 0).
$$

For the first target, use weak-$*$ [compactness of the sublevel sets](dynamic-transport-minimizers/compactness-of-coercive-transport-sublevels.md) of $J_\lambda$ inside the continuity-equation cone (combining total-mass control from $\beta > 0$, the Cauchy–Schwarz momentum bound $|m|(Q) \le \sqrt{\rho(Q)\mathcal{B}(\rho, m)}$, and Banach–Alaoglu), and then Banach-space variational well-posedness. For the second, the [extreme points of the unit ball](dynamic-transport-minimizers/extreme-points-of-the-transport-ball.md) of $J_\lambda$ are $0$ and single weighted $H^1$ curves $(c \delta_{\gamma(t)}, c \dot\gamma(t) \delta_{\gamma(t)})$, via Ambrosio's superposition principle. Then apply the [representer theorem](finite-dimensional-representation-of-extreme-minimizers.md) of Boyer, Chambolle, De Castro, Duval, de Gournay and Weiss to the $M$ observations; it does not ask for continuity under pointwise convergence.

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of Radon measures*](https://doi.org/10.1051/m2an/2020056), ESAIM Math. Model. Numer. Anal. 54(6) (2020), 2351–2382: Section 3.
- K. Bredies, M. Carioni, S. Fanzon, and F. Romero, [*A generalized conditional gradient method for dynamic inverse problems with optimal transport regularization*](https://doi.org/10.1007/s10208-022-09561-z), Found. Comput. Math. 23(3) (2023), 833–898: Section 2.
