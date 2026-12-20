# Weil–Petersson volumes of bordered hyperbolic surfaces and Mirzakhani's recursion

Mirzakhani's theorem proves that the Weil–Petersson volume $V_{g,n}(L_1, \dots, L_n)$ of the moduli space of bordered hyperbolic surfaces of genus $g$ with geodesic boundary lengths $L_1, \dots, L_n \ge 0$ is an even symmetric polynomial whose coefficients are $\psi$- and $\kappa_1$-class intersection numbers on $\overline{\mathcal{M}}_{g,n}$.

For $2g - 2 + n > 0$, let $\mathcal{M}_{g,n}(L_1, \dots, L_n)$ be the moduli space of hyperbolic surfaces of genus $g$ with $n$ labeled geodesic boundary components of lengths $L_1, \dots, L_n \in \mathbb{R}_{\ge 0}$, equipped with the Weil–Petersson symplectic form $\omega_{\mathrm{WP}}$.

Here $n\ge 1$; a zero length means a cusp. In the formula below $V_{g,n}$
is the stack volume, not the unweighted topological volume.

1. **Polynomiality and intersection-number coefficients (Mirzakhani 2007)**:

$$V_{g,n}(L_1, \dots, L_n) = \sum_{\substack{d_0, d_1, \dots, d_n \ge 0 \\ d_0 + d_1 + \dots + d_n = 3g - 3 + n}} \frac{(2\pi^2)^{d_0}}{d_0!} \left( \int_{\overline{\mathcal{M}}_{g,n}} \kappa_1^{d_0} \psi_1^{d_1} \cdots \psi_n^{d_n} \right) \prod_{i=1}^n \frac{L_i^{2d_i}}{2^{d_i} d_i!},$$

where the leading homogeneous terms of degree $6g - 6 + 2n$ ($d_0 = 0$) encode all pure $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$;

2. **Mirzakhani's volume recursion**: using the generalized McShane identity for simple closed geodesics on bordered surfaces, $\frac{\partial}{\partial L_1}(L_1 V_{g,n}(L_1, \dots, L_n))$ is determined recursively from lower $(2g - 2 + n)$ volumes via explicit integral kernels $H(x, y) = \frac{1}{1 + e^{(x+y)/2}} + \frac{1}{1 + e^{(x-y)/2}}$; taking the leading polynomial degree recovers the DVV recursion and provides an independent hyperbolic-geometry proof of the Witten–Kontsevich theorem.

For example, $V_{0,3}(L_1, L_2, L_3) = 1$, $V_{1,1}(L_1) = \frac{1}{48}(L_1^2 + 4\pi^2)$ (reflecting $\langle \tau_1 \rangle_1 = 1/24$ and $\int_{\overline{\mathcal{M}}_{1,1}} \kappa_1 = 1/24$ with the $\mathbb{Z}/2$ elliptic involution factor), and $V_{0,4}(L_1, L_2, L_3, L_4) = 2\pi^2 + \frac{1}{2}(L_1^2 + L_2^2 + L_3^2 + L_4^2)$.

## Expansion

The exact stack coefficients and the recursive computation require
further steps:

- Establish the generalized McShane identity for bordered surfaces and
  state the ranges of the geodesic sums and the exceptional initial cases.
- Integrate the identity in Fenchel–Nielsen coordinates, including the
  stabilizer factors, and give the complete recursive integral formula.
  Use the recursion only with a distinguished boundary and handle the
  initial volumes separately.
- Identify the reduced class $2\pi^2\kappa_1+\frac12\sum_i L_i^2\psi_i$
  on the compactification and justify the intersection formula with stack
  weights. Compare the top-degree recursion with DVV.

## Depends on

- [Weil–Petersson volume and the generic stabilizer](weil-petersson-volume-conventions.md)
- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](../../stable-curves-and-deligne-mumford/deligne-mumford-stack-of-stable-curves.md)
- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](../../tautological-ring/psi-classes-on-mbar-gn.md)
- [Arbarello–Cornalba and Mumford $\kappa$-classes on $\overline{\mathcal{M}}_{g,n}$](../../tautological-ring/kappa-classes-on-mbar-gn.md)
- [Descendant $\psi$-class intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$](../descendant-intersection-numbers.md)
- [Symmetry under permutation of variables](../../../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/symmetric-polynomials/symmetric-polynomial.md)
- [Dijkgraaf–Verlinde–Verlinde recursion and uniqueness of Virasoro solutions](../dvv-recursion-from-virasoro-constraints.md)
- [The Witten–Kontsevich theorem](../witten-kontsevich-theorem.md)

## Proof depends on

- [Mirzakhani’s volume polynomial in squared boundary lengths](polynomiality-in-squared-boundary-lengths.md)
- [Genus-$1$ evaluation $\langle \tau_1 \rangle_1 = 1/24$ and the generic $\mathbb{Z}/2$ stabilizer](../genus-one-one-point-evaluation.md)

## Sources

- Alex Wright, [*A tour through Mirzakhani's work on moduli spaces of Riemann surfaces*](https://arxiv.org/abs/1905.01753v2), arXiv:1905.01753v2, 11 February 2020, §§5–6, pp. 13–16, for the recursion strategy, and §§7.3–8.2, pp. 19–22, for polynomiality and the intersection-theoretic interpretation. The arXiv listing, read 20 December 2026, records acceptance by the Bulletin of the AMS.
- M. Mirzakhani, *Simple geodesics and Weil–Petersson volumes of moduli spaces of bordered Riemann surfaces*, Invent. Math. 167 (2007), Theorem 1.1 and Theorem 8.1, pp. 179–222, [https://doi.org/10.1007/s00222-006-0013-2](https://doi.org/10.1007/s00222-006-0013-2) (not read; unverified).
- M. Mirzakhani, *Weil–Petersson volumes and intersection theory on the moduli space of curves*, J. Amer. Math. Soc. 20 (2007), Theorem 1.1 and Theorem 1.2, pp. 1–23, [https://doi.org/10.1090/S0894-0347-06-00526-1](https://doi.org/10.1090/S0894-0347-06-00526-1) (not read; unverified).
- Scott Wolpert, [*On the homology of the moduli space of stable curves*](https://doi.org/10.2307/2006980), Annals of Mathematics 118 (1983), pp. 491–523 (not read; unverified).
- Alex Wright, [*A tour through Mirzakhani's work on moduli spaces of Riemann surfaces*](https://doi.org/10.1090/bull/1687), Bulletin of the American Mathematical Society 57 (2020), pp. 359–408 (not read; unverified).
- Further locators from the original expansion: Mirzakhani, *Invent. Math.* (2007), Theorem 1.3 (not read; unverified) and Theorem 8.1 (not read; unverified); Mirzakhani, *J. Amer. Math. Soc.* (2007), Theorem 4.4 (not read; unverified).
