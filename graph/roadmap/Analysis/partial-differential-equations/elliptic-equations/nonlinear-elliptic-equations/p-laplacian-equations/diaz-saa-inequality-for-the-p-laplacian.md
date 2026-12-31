# Díaz–Saá inequality for the $p$-Laplacian

Let $n \ge 1$, let $\Omega \subseteq \mathbb R^n$ be an open set and $1 < p < \infty$, and read $|\xi|^{p-2} \xi$ as $0$ for $\xi = 0$. Let $u_1, u_2 \in W^{1,p}(\Omega)$ be real functions that are positive almost everywhere, with $u_1 - u_2 \in W^{1,p}_0(\Omega)$, and suppose that for some constant $M$ the inequalities $u_1 \le M u_2$ and $u_2 \le M u_1$ hold almost everywhere. Then the functions

$$
\varphi_1 = \frac{u_1^p - u_2^p}{u_1^{p-1}} , \qquad \varphi_2 = \frac{u_2^p - u_1^p}{u_2^{p-1}}
$$

belong to [$W^{1,p}_0(\Omega)$](../../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md), and

$$
\int_\Omega |\nabla u_1|^{p-2} \nabla u_1 \cdot \nabla \varphi_1 \, dx + \int_\Omega |\nabla u_2|^{p-2} \nabla u_2 \cdot \nabla \varphi_2 \, dx \ge 0 .
$$

Consequently, if moreover $h_1, h_2 \in L^{p/(p-1)}(\Omega)$ and $-\operatorname{div}(|\nabla u_i|^{p-2} \nabla u_i) = h_i$ weakly for $i = 1, 2$, that is, $\int_\Omega |\nabla u_i|^{p-2} \nabla u_i \cdot \nabla \varphi \, dx = \int_\Omega h_i \varphi \, dx$ for every $\varphi \in W^{1,p}_0(\Omega)$, then

$$
\int_\Omega \left( \frac{h_1}{u_1^{p-1}} - \frac{h_2}{u_2^{p-1}} \right) (u_1^p - u_2^p) \, dx \ge 0 .
$$

## Expansion

*The functions $\varphi_i$ are in $W^{1,p}_0(\Omega)$.* For $s, t > 0$ put $F(s, t) = s - t^p s^{1-p}$, so that $\varphi_1 = F(u_1, u_2)$. This function is smooth, homogeneous of degree $1$ and $0$ for $s = t$. We may enlarge $M$ and take $M > 1$. Let $K$ be the set of the $(s, t)$ with $s, t > 0$, $s \le M t$ and $t \le M s$. Multiply $F$ by a smooth function on $\mathbb R^2 \setminus \{0\}$ that is homogeneous of degree $0$, equal to $1$ on $K$ and equal to $0$ outside a closed cone contained in $\{s, t > 0\} \cup \{0\}$. The product $H$, extended by $0$, is smooth on $\mathbb R^2 \setminus \{0\}$, homogeneous of degree $1$, equal to $F$ on $K$ and $0$ for $s = t$. Let $\rho : [0, \infty) \to [0, 1]$ be smooth, $0$ on $[0, 1/2]$ and $1$ on $[1, \infty)$, and for $\varepsilon > 0$ put $F_\varepsilon(z) = \rho(|z|/\varepsilon) H(z)$, with $F_\varepsilon(0) = 0$. Then $F_\varepsilon$ is smooth on $\mathbb R^2$ and $0$ for $s = t$, and its gradient is bounded by a constant $C$ that does not depend on $\varepsilon$.

Choose $\zeta_k \in C^\infty(\Omega) \cap W^{1,p}(\Omega)$ with $\zeta_k \to u_2$ and $\psi_k \in C_c^\infty(\Omega)$ with $\psi_k \to u_1 - u_2$ in $W^{1,p}(\Omega)$, and pass to a subsequence for which both converge almost everywhere. The function $F_\varepsilon(\zeta_k + \psi_k, \zeta_k)$ is smooth and $0$ where $\psi_k = 0$, so it has compact support in $\Omega$ and is in $W^{1,p}_0(\Omega)$. As $k \to \infty$ it converges in $L^p(\Omega)$ to $F_\varepsilon(u_1, u_2)$, and, since the partial derivatives of $F_\varepsilon$ are bounded and continuous, by dominated convergence its gradient converges in $L^p(\Omega)$ to $\partial_s F_\varepsilon(u_1, u_2) \nabla u_1 + \partial_t F_\varepsilon(u_1, u_2) \nabla u_2$. So $F_\varepsilon(u_1, u_2)$ is in $W^{1,p}_0(\Omega)$ with this gradient. Almost everywhere $(u_1, u_2)$ is in $K$, where $H$ and $F$ have the same values and the same gradients, and $F_\varepsilon$ and $H$ are equal near this point as soon as $\varepsilon < |(u_1, u_2)|$. Moreover $|F_\varepsilon(u_1, u_2)| \le C (u_1 + u_2)$, and the length of its gradient is at most $C (|\nabla u_1| + |\nabla u_2|)$. By dominated convergence for $\varepsilon \to 0$, the function $\varphi_1$ is in $W^{1,p}_0(\Omega)$ and, with $q = u_2 / u_1$,

$$
\nabla \varphi_1 = \nabla u_1 - p \, q^{p-1} \nabla u_2 + (p - 1) \, q^p \nabla u_1 .
$$

The same holds for $\varphi_2 = F(u_2, u_1)$ with $1$ and $2$ exchanged.

*The inequality.* At almost every point put $a = \nabla u_1$ and $b = \nabla u_2$. Young's inequality, in the form $p X^{p-1} Y \le (p - 1) X^p + Y^p$ for $X, Y \ge 0$, with $X = q |a|$ and $Y = |b|$, and $a \cdot b \le |a| \, |b|$ give

$$
|a|^{p-2} a \cdot \nabla \varphi_1 \ge |a|^p + (p - 1) \, q^p |a|^p - p \, q^{p-1} |a|^{p-1} |b| \ge |a|^p - |b|^p .
$$

By symmetry $|b|^{p-2} b \cdot \nabla \varphi_2 \ge |b|^p - |a|^p$. The sum of the two left-hand sides is therefore nonnegative almost everywhere. By Hölder's inequality both are integrable, and integration gives the first inequality. The second one is the first one with the weak equations tested with $\varphi_1$ and $\varphi_2$. This is the proof, and it is not part of the statement.

- Source-check: look in the note of Díaz and Saá for their inequality, compare the statement and its hypotheses with it and give the place.

## Depends on

- [Sobolev class `W^{k,p}(U)`](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [W^{k,p}_0(U) and the dual of W^{1,p}_0(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/zero-boundary-sobolev-space-wkp0.md)

## Proof depends on

- [Meyers–Serrin theorem (H = W)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md)
- [Compact interior support gives zero Sobolev boundary values](../../../../function-spaces/sobolev-embedding-theorem/zero-extension-and-interior-approximation/compact-interior-support-gives-zero-boundary-values.md)
- [Completeness of Sobolev spaces on open domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Weighted AM–GM inequality](../../../../../Algebra/big-operators/inequalities-for-finite-sums-and-products-in-ord/weighted-am-gm-inequality/weighted-am-gm-inequality.md), for Young's inequality with the weights $(p-1)/p$ and $1/p$
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)

## Sources

- J. I. Díaz and J. E. Saá, "Existence et unicité de solutions positives pour certaines équations elliptiques quasilinéaires", *Comptes Rendus de l'Académie des Sciences, Série I* 305 (1987), 521–524 (not read; unverified).
