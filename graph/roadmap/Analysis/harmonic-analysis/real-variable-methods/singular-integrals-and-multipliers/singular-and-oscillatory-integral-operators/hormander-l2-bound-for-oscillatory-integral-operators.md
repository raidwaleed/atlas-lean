# Hörmander's $L^2$ bound for oscillatory integral operators with nondegenerate phase

Let $n \ge 1$, let $a : \mathbb{R}^n \times \mathbb{R}^n \to \mathbb{C}$ be an infinitely differentiable function with compact support $\operatorname{supp} a$, and let $\varphi : U \to \mathbb{R}$ be an infinitely differentiable real function on an open set $U \subseteq \mathbb{R}^n \times \mathbb{R}^n$ that contains $\operatorname{supp} a$. Suppose that

$$
\det \left(\frac{\partial^2 \varphi}{\partial x_i\,\partial y_j}(x, y)\right)_{1 \le i, j \le n} \ne 0 \qquad \text{for every } (x, y) \in \operatorname{supp} a .
$$

For $\lambda > 0$ and $f \in L^2(\mathbb{R}^n)$, for Lebesgue measure and complex functions, put

$$
(T_\lambda f)(x) = \int_{\mathbb{R}^n} e^{i \lambda \varphi(x, y)}\,a(x, y)\,f(y)\,dy \qquad (x \in \mathbb{R}^n),
$$

where the integrand is $0$ at the $y$ with $(x, y) \notin \operatorname{supp} a$. Then there is a constant $C$ that depends on $n$, $a$ and $\varphi$, but not on $\lambda$ or $f$, such that

$$
\|T_\lambda f\|_2 \le C\,\lambda^{-n/2}\,\|f\|_2 \qquad \text{for every } \lambda > 0 \text{ and every } f \in L^2(\mathbb{R}^n) .
$$

## Expansion

If $\operatorname{supp} a$ is empty, then $T_\lambda = 0$. Let it be nonempty. Write $\Phi(x, y)$ for the matrix $\big(\partial^2 \varphi / \partial x_i\,\partial y_j\big)(x, y)$ and $\nabla_x \varphi$ for the gradient in the variable $x$.

*Step 1: a lower bound for differences of the gradient.* The function $|\Phi(x, y)\,v|$ is continuous and positive on the compact set of the $(x, y, v)$ with $(x, y) \in \operatorname{supp} a$ and $|v| = 1$. So there is $c > 0$ with $|\Phi(x, y)\,v| \ge 2c\,|v|$ for every $(x, y) \in \operatorname{supp} a$ and every $v \in \mathbb{R}^n$. Choose $\rho_0 > 0$ such that the compact set $N$ of the points at distance at most $\rho_0$ from $\operatorname{supp} a$ is contained in $U$. The matrix $\Phi$ is uniformly continuous on $N$, so there is $\rho$ with $0 < \rho \le \rho_0$ such that the operator norm of $\Phi(x, w) - \Phi(x, y)$ is at most $c$ whenever $(x, y) \in \operatorname{supp} a$ and $|w - y| \le \rho$. Let $(x, y)$ and $(x, z)$ be in $\operatorname{supp} a$ with $|y - z| \le \rho$. The points $(x, z + \theta (y - z))$ with $0 \le \theta \le 1$ are in $N$, and

$$
\nabla_x \varphi(x, y) - \nabla_x \varphi(x, z) = \int_0^1 \Phi(x, z + \theta (y - z))\,(y - z)\,d\theta .
$$

The right side differs from $\Phi(x, y)\,(y - z)$ by a vector of length at most $c\,|y - z|$. Hence

$$
|\nabla_x \varphi(x, y) - \nabla_x \varphi(x, z)| \ge c\,|y - z| .
$$

*Step 2: reduction to a small support in $y$.* The set $\Pi$ of the $y$ for which some $(x, y)$ is in $\operatorname{supp} a$ is compact, so it is covered by finitely many open balls of radius $\rho/2$. Let $\chi_1, \dots, \chi_J$ be a smooth partition of unity on $\Pi$ subordinate to these balls. Then $T_\lambda$ is the sum of the $J$ operators that have $a(x, y)\,\chi_j(y)$ in the place of $a(x, y)$. The support of $a(x, y)\,\chi_j(y)$ is contained in $\operatorname{supp} a$, so step 1 holds for it with the same $c$ and $\rho$. By the triangle inequality in $L^2$ it is enough to prove the theorem for each of the $J$ operators. So we may assume that $|y - z| \le \rho$ for all $y, z \in \Pi$.

*Step 3: the square of the norm as a double integral.* Let $f \in L^2(\mathbb{R}^n)$. The function $f$ is integrable on the compact set $\Pi$, and $a$ is bounded with compact support, so Fubini's theorem gives

$$
\|T_\lambda f\|_2^2 = \int_{\mathbb{R}^n} \int_{\mathbb{R}^n} L_\lambda(y, z)\,f(y)\,\overline{f(z)}\,dy\,dz, \qquad L_\lambda(y, z) = \int_{\mathbb{R}^n} e^{i \lambda (\varphi(x, y) - \varphi(x, z))}\,a(x, y)\,\overline{a(x, z)}\,dx .
$$

Let $y \ne z$ be such that $u(x) = a(x, y)\,\overline{a(x, z)}$ is not identically $0$. Then $y, z \in \Pi$, so $|y - z| \le \rho$. The function $u$ is smooth, and its support is contained in the compact set of the $x$ with $(x, y) \in \operatorname{supp} a$ and $(x, z) \in \operatorname{supp} a$. On the open set of the $x$ with $(x, y) \in U$ and $(x, z) \in U$ put

$$
\psi(x) = \frac{\varphi(x, y) - \varphi(x, z)}{|y - z|} .
$$

By step 1, $|\nabla \psi| \ge c$ on $\operatorname{supp} u$. For $x \in \operatorname{supp} u$ the segment from $(x, z)$ to $(x, y)$ is in $N$, so for every multi-index $\beta$ the number $|\partial^\beta \psi(x)|$ is at most the maximum over $N$ of the length of the gradient in $y$ of $\partial_x^\beta \varphi$. The derivatives of $u$ and the volume of $\operatorname{supp} u$ are also bounded by constants that do not depend on $y$ and $z$. The non-stationary phase estimate, for the phase $\psi$, the amplitude $u$, the parameter $\lambda\,|y - z|$ and $n + 1$ integrations by parts, therefore gives a constant $C'$ that depends on $n$, $a$ and $\varphi$, but not on $\lambda$, $y$ and $z$, such that

$$
|L_\lambda(y, z)| \le C'\,(\lambda\,|y - z|)^{-n - 1} .
$$

This also holds for the $y \ne z$ for which $u = 0$. Moreover $|L_\lambda(y, z)|$ is bounded for all $y$ and $z$ by the maximum of $|a|^2$ times the volume of the compact set of the $x$ for which some $(x, y)$ is in $\operatorname{supp} a$. Increase $C'$, if necessary, so that it is at least this bound. Then

$$
|L_\lambda(y, z)| \le C' \min\big(1, (\lambda\,|y - z|)^{-n - 1}\big) \qquad (y \ne z) .
$$

*Step 4: the end of the proof.* Let $\omega_n$ be the volume of the unit ball of $\mathbb{R}^n$. For every $z$, the substitution $w = \lambda (y - z)$ and polar coordinates give

$$
\int_{\mathbb{R}^n} |L_\lambda(y, z)|\,dy \le C' \lambda^{-n} \int_{\mathbb{R}^n} \min\big(1, |w|^{-n - 1}\big)\,dw = C' \lambda^{-n} \left(\omega_n + n\,\omega_n \int_1^\infty \frac{d\rho}{\rho^2}\right) = C' (n + 1)\,\omega_n\,\lambda^{-n} .
$$

The same bound holds for the integral in $z$ with $y$ fixed, because $|L_\lambda(y, z)| = |L_\lambda(z, y)|$. Since $2\,|f(y)|\,|f(z)| \le |f(y)|^2 + |f(z)|^2$, Tonelli's theorem gives

$$
\|T_\lambda f\|_2^2 \le \frac12 \int_{\mathbb{R}^n} \int_{\mathbb{R}^n} |L_\lambda(y, z)|\,\big(|f(y)|^2 + |f(z)|^2\big)\,dy\,dz \le C' (n + 1)\,\omega_n\,\lambda^{-n}\,\|f\|_2^2 .
$$

This is the proof, and it is not part of the statement.

- Source-check: look in Hörmander's article for the $L^2$ bound of operators with an oscillating kernel, compare the statement with it and give the place.

## Depends on

- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Non-stationary phase estimate](../../../../distributions/oscillatory-integrals-and-kernels/non-stationary-phase-estimate.md): its constant depends on the phase and the amplitude through the bounds named in step 3.
- [Smooth partitions of unity subordinate to a finite open cover](../../../../distributions/test-function-partition-of-unity.md)
- [Continuity on a compact uniform space implies uniform continuity](../../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Polar coordinates for additive Haar measure](../../polar-coordinates-for-additive-haar-measure.md)

## Related topics

- [Stationary phase asymptotic expansion](../../../../distributions/oscillatory-integrals-and-kernels/stationary-phase-asymptotics.md)
- [Van der Corput oscillatory integral lemma](../../../oscillatory-integrals-and-restriction/van-der-corput-oscillatory-integral-lemma.md)

## Sources

- L. Hörmander, "Oscillatory integrals and multipliers on $FL^p$", *Arkiv för Matematik* 11 (1973), 1–11 (not read; unverified).
- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press, 1993, [DOI: 10.1515/9781400883929](https://doi.org/10.1515/9781400883929) (not read; unverified).
