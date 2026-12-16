# Existence of a smooth minimizer for Perelman's infimal entropy

Let $M$ be a nonempty connected closed $n$-dimensional manifold, $n\ge 2$, with Riemannian metric $g$, and let $\tau>0$. Perelman's infimal entropy $\mu(g,\tau)$ is finite, and there exists a smooth real-valued function $f$ on $M$ such that

$$
\int_M(4\pi\tau)^{-n/2}e^{-f}\,dV_g=1,
\qquad
\mathcal W(g,f,\tau)=\mu(g,\tau),
$$

where $dV_g$ is Riemannian volume and $\mathcal W$ is Perelman's W-functional.

## Depends on

- [Perelman's infimal entropy](perelman-infimal-entropy.md)
- [Perelman's F- and W-entropy functionals and monotonicity formulas](perelman-f-and-w-entropy-monotonicity.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Perelman's W-entropy in nonnegative density variables](perelman-w-entropy-nonnegative-densities.md)

## Expansion

- Prove that the substitution $\Phi = e^{-f/2}$ recasts the normalized variational problem for $\mu(g, \tau)$ as an equivalent problem in $\Phi$ (Kleiner–Lott, 2008, §12, minimizer existence passage).
- Prove that, for connected $M$, $\mu(g, \tau)$ is finite and is attained by a positive continuous $\Phi$ in the normalized variational problem (used without proof in Kleiner–Lott, 2008, §12, citing Rothaus, 1981, §1).
- Prove that a positive continuous minimizer $\Phi$ is smooth, so $f = -2\log\Phi$ is smooth (used without proof in Kleiner–Lott, 2008, §12, minimizer existence passage).
- Prove that if $M$ is a closed manifold with connected components $M_1,\dots,M_m$, then $\mu(g,\tau)=\min_i\mu(g|_{M_i},\tau)$, which is finite, and that for $m\ge2$ no smooth real-valued $f$ attains it. If $f$ gives the component $M_i$ the mass $p_i>0$, with $p_1+\dots+p_m=1$, then $f_i=f|_{M_i}+\log p_i$ is normalized on $M_i$ and $\mathcal W(g,f,\tau)=\sum_ip_i\,\mathcal W(g|_{M_i},f_i,\tau)-\sum_ip_i\log p_i$, where the last term is positive for $m\ge2$ and tends to $0$ when one $p_i$ tends to $1$. In the variational problem for nonnegative $\Phi$ a minimizer exists for every closed $M$; it vanishes on all components except one, whose infimal entropy is the smallest.

## Sources

- B. Kleiner and J. Lott, [*Notes on Perelman's papers*](https://doi.org/10.2140/gt.2008.12.2587), Geom. Topol. 12 (2008), 2587–2855, §12, minimizer existence passage.
