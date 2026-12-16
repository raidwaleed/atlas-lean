# Perelman's no local collapsing theorem for Ricci flow

A finite-time Ricci flow on a closed manifold cannot collapse locally at bounded curvature scales: for every scale $\rho > 0$ there exists $\kappa = \kappa(g(0), T, \rho) > 0$ depending on the initial metric, finite time horizon $T < \infty$, and $\rho$ such that every ball of radius $r \le \rho$ with $|\operatorname{Rm}| \le r^{-2}$ has volume at least $\kappa r^n$.

Let $(M, g(t))$, $t \in [0, T)$, be a smooth solution of Hamilton's Ricci flow on a compact $n$-dimensional manifold $M$ ($n \ge 2$) with finite time horizon $T < \infty$. Then for every scale $\rho > 0$ there exists a constant $\kappa = \kappa(g(0), T, \rho) > 0$ such that for all $t \in [0, T)$, $x_0 \in M$, and $r \in (0, \rho]$ satisfying

$$|\operatorname{Rm}(g(t))|_{g(t)} \le r^{-2} \qquad \text{everywhere on } B_{g(t)}(x_0, r),$$

the geodesic ball satisfies the uniform noncollapsing lower bound

$$\operatorname{Vol}_{g(t)}\!\left(B_{g(t)}(x_0, r)\right) \ge \kappa r^n.$$

This rules out finite-time collapsed singularity models and provides the injectivity-radius lower bound needed for Cheeger–Gromov compactness of blow-up limits.

## Depends on

- [Hamilton's Ricci flow equation](ricci-flow-equation.md)
- [Perelman's F- and W-entropy functionals and monotonicity formulas](perelman-f-and-w-entropy-monotonicity.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)
- [Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Kappa-noncollapsing on a scale](kappa-noncollapsing.md)

## Proof depends on

- [Perelman's F- and W-entropy functionals and monotonicity formulas](perelman-f-and-w-entropy-monotonicity.md)
- [Bishop–Gromov relative volume comparison theorem](../../riemannian-volume/volume-comparison/bishop-gromov-volume-comparison.md)
- [Perelman's infimal entropy](perelman-infimal-entropy.md)
- [Perelman's no local collapsing theorem in sequence form](perelman-no-local-collapsing-sequence.md)
- [Existence of a smooth minimizer for Perelman's infimal entropy](perelman-infimal-entropy-minimizer.md), on each connected component of $M$
- [Monotonicity of Perelman's infimal entropy](perelman-infimal-entropy-monotonicity.md)
- [Entropy estimate from cutoffs on collapsed balls](collapsed-balls-entropy-estimate.md)

## Expansion

- Prove that $\tau \mapsto \mu(g(0), \tau)$ is continuous on $(0, \infty)$ (used without proof in Kleiner–Lott, 2008, §13, proof of Theorem 13.3).
- Fix $\rho > 0$. Prove that $\mu(g(0), s)$ is bounded below by one constant for all $0 < s \le T + \rho^2$. Away from $s = 0$ this follows from continuity; for small $s$ it needs an estimate of its own, for example from the logarithmic Sobolev inequality of Euclidean space in finitely many small charts.
- Deduce a lower bound for $\mu(g(t), r^2)$ that depends only on $g(0)$, $T$ and $\rho$ and holds for all $0 \le t < T$ and $0 < r \le \rho$: by the [monotonicity](perelman-infimal-entropy-monotonicity.md) of the entropy with $t_0 = t + r^2$, one has $\mu(g(t), r^2) \ge \mu(g(0), t + r^2)$.
- Deduce the theorem. If no $\kappa > 0$ worked for $\rho$, there would be times $t_k \in [0, T)$, points $p_k$ and radii $r_k \in (0, \rho]$ with $|\operatorname{Rm}(g(t_k))|_{g(t_k)} \le r_k^{-2}$ on $B_{g(t_k)}(p_k, r_k)$ and $r_k^{-n} \operatorname{Vol}_{g(t_k)}(B_{g(t_k)}(p_k, r_k)) \to 0$. The [estimate from cutoffs](collapsed-balls-entropy-estimate.md) would give $\mu(g(t_k), r_k^2) \to -\infty$, against that lower bound. The [sequence form](perelman-no-local-collapsing-sequence.md) of the theorem is this argument for times $t_k \to T$ (Kleiner–Lott, 2008, §13, proof of Theorem 13.3); here the times are arbitrary, which is why small $s$ matter.

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §13, Theorem 13.3.
- J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, AMS Clay Mathematics Monographs 3, 2007, Ch. 8, Theorem 8.1.
