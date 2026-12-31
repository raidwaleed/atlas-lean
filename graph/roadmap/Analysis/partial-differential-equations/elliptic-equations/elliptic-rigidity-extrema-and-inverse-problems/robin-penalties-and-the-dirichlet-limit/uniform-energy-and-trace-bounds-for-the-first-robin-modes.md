# Uniform energy and trace bounds for the first Robin modes

Let $\Omega\subset\mathbb R^d$ be a bounded smooth domain, $d\ge1$, let $D\subseteq\partial\Omega$ be a surface-measurable Dirichlet part whose relative boundary has surface measure zero, and put $R=\partial\Omega\setminus D$. Use the [energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md) and its [eigenvalues](mixed-laplacian-eigenvalues-by-trial-spaces.md) $\lambda_i(\alpha,D)$, in nondecreasing order with multiplicity starting at one. Let $\lambda_{D,k}(\Omega)=\lambda_k(\alpha,\partial\Omega)$ be the $k$-th eigenvalue with zero trace on the entire boundary, which does not depend on $\alpha$.

Let $\alpha>0$, $k\ge1$ and $1\le i\le k$, and let $u\in V_D$ be a real eigenfunction of $Q_{\alpha,D}$ for $\lambda_i(\alpha,D)$ with $\|u\|_{L^2(\Omega)}=1$. Then

$$
\int_\Omega|\nabla u|^2\,dx\le\lambda_{D,k}(\Omega),\qquad
\int_R|Tu|^2\,dS\le\frac{\lambda_{D,k}(\Omega)}{\alpha},\qquad
\|u\|_{H^1(\Omega)}^2\le1+\lambda_{D,k}(\Omega).
$$

The bounds do not depend on $\alpha$, except for the factor $1/\alpha$ in the trace bound.

## Depends on

- [Energy form for mixed Dirichlet and Robin data](energy-form-for-mixed-dirichlet-and-robin-data.md)
- [Mixed Laplacian eigenvalues by trial spaces](mixed-laplacian-eigenvalues-by-trial-spaces.md)

## Proof depends on

- [Eigenvalue comparison under a larger Dirichlet part](eigenvalue-comparison-under-a-larger-dirichlet-part.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- The statement and its proof are derived here.
