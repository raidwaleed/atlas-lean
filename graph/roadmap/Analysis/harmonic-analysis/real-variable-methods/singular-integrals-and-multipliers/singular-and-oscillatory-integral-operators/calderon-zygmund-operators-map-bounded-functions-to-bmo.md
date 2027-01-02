# Calderón–Zygmund operators on $\mathbb{R}^n$ map bounded functions to functions of bounded mean oscillation defined up to an additive constant

Let $n \ge 1$, $0 < \delta \le 1$ and $A > 0$, and let $K : \{(x, y) \in \mathbb{R}^n \times \mathbb{R}^n : x \ne y\} \to \mathbb{C}$ be a Borel measurable function such that, for all $x \ne y$, with the Euclidean norm $|\cdot|$,

$$
|K(x, y)| \le \frac{A}{|x - y|^n}
$$

and

$$
|K(x, y) - K(x', y)| \le \frac{A\,|x - x'|^\delta}{|x - y|^{n + \delta}} \quad \text{for every } x' \text{ with } |x - x'| \le \tfrac12 |x - y| .
$$

Let $T : L^2(\mathbb{R}^n) \to L^2(\mathbb{R}^n)$, for Lebesgue measure and complex functions, be a linear map with $\|Tf\|_2 \le A\,\|f\|_2$ for every $f \in L^2(\mathbb{R}^n)$ and

$$
(Tf)(x) = \int_{\mathbb{R}^n} K(x, y)\,f(y)\,dy \qquad \text{for almost every } x \notin \operatorname{supp} f
$$

for every $f \in L^2(\mathbb{R}^n)$ with compact support, where $\operatorname{supp} f$ is the smallest closed set outside which $f = 0$ almost everywhere.

Let $f \in L^\infty(\mathbb{R}^n)$. For $k = 1, 2, \dots$ let $B_k = \{x \in \mathbb{R}^n : |x| \le k\}$, let $\mathbf 1_{B_{2k}}$ be the function that is $1$ on $B_{2k}$ and $0$ elsewhere, and put

$$
F_k(x) = T(f\,\mathbf 1_{B_{2k}})(x) + \int_{|y| > 2k} \big(K(x, y) - K(0, y)\big)\,f(y)\,dy \qquad \text{for almost every } x \in B_k ,
$$

where the integral converges absolutely for every $x \in B_k$. Then:

1. There is a locally integrable function $F : \mathbb{R}^n \to \mathbb{C}$ such that, for every $k \ge 1$, the function $F - F_k$ is almost everywhere equal to a constant on $B_k$. Two such functions $F$ differ by a constant almost everywhere. If $f$ is also in $L^2(\mathbb{R}^n)$, then $F - Tf$ is almost everywhere equal to a constant.
2. There is a constant $C$ that depends only on $n$ and $\delta$ such that, for every cube $Q \subset \mathbb{R}^n$ with sides parallel to the axes and of positive finite length,

    $$
    \frac{1}{|Q|} \int_Q |F(x) - F_Q|\,dx \le C A\,\|f\|_\infty, \qquad F_Q = \frac{1}{|Q|} \int_Q F(x)\,dx ,
    $$

    where $|Q|$ is the Lebesgue measure of $Q$. So the real and the imaginary part of $F$ belong to [$\mathrm{BMO}(\mathbb{R}^n)$](../../bounded-mean-oscillation/bounded-mean-oscillation-on-cubes.md).

## Expansion

Let $\omega_n$ be the volume of the unit ball of $\mathbb{R}^n$. By polar coordinates, for every $c \in \mathbb{R}^n$ and every $r > 0$,

$$
\int_{|y - c| > 2r} \frac{r^\delta}{|y - c|^{n + \delta}}\,dy = n\,\omega_n \int_{2r}^\infty \frac{r^\delta}{\rho^{1 + \delta}}\,d\rho = C_0, \qquad C_0 = \frac{n\,\omega_n}{\delta\,2^\delta} .
$$

If $|x - c| \le r$ and $|y - c| > 2r$, then $|x - c| \le \frac12 |c - y|$, and the second condition on $K$, with $c$ in the place of $x$ and $x$ in the place of $x'$, gives $|K(x, y) - K(c, y)| \le A\,r^\delta / |y - c|^{n + \delta}$. Hence

$$
\int_{|y - c| > 2r} |K(x, y) - K(c, y)|\,|f(y)|\,dy \le C_0 A\,\|f\|_\infty \qquad \text{whenever } |x - c| \le r .
$$

With $c = 0$ and $r = k$ this shows that the integral in $F_k$ converges absolutely for every $x \in B_k$ and is bounded on $B_k$. So $F_k$ is integrable on $B_k$.

*The function $F$.* Let $1 \le k < m$. The support of $f\,(\mathbf 1_{B_{2m}} - \mathbf 1_{B_{2k}})$ is compact and disjoint from $B_k$. So for almost every $x \in B_k$

$$
F_m(x) - F_k(x) = \int_{2k < |y| \le 2m} K(x, y)\,f(y)\,dy - \int_{2k < |y| \le 2m} \big(K(x, y) - K(0, y)\big)\,f(y)\,dy = a_m - a_k ,
$$

where $a_k = \int_{2 < |y| \le 2k} K(0, y)\,f(y)\,dy$, a convergent integral because $|K(0, y)| \le A\,2^{-n}$ there. Hence $F_m - a_m = F_k - a_k$ almost everywhere on $B_k$, and there is a locally integrable function $F$ on $\mathbb{R}^n$ that is almost everywhere equal to $F_k - a_k$ on $B_k$ for every $k$. If $\widetilde F$ is another function with the property in claim 1, then $F - \widetilde F$ is almost everywhere constant on each $B_k$. The constants for different $k$ are equal, because the sets $B_k$ increase and have positive measure.

*The case $f \in L^\infty \cap L^2$.* Fix $k$. As $m \to \infty$, the functions $T\big(f\,(\mathbf 1_{B_m} - \mathbf 1_{B_{2k}})\big)$ converge in $L^2$ to $T(f - f\,\mathbf 1_{B_{2k}})$, so a subsequence converges almost everywhere. For $m > 2k$ and almost every $x \in B_k$ the function with index $m$ has the value $\int_{2k < |y| \le m} K(x, y)\,f(y)\,dy$. For $x \in B_k$ and $|y| > 2k$ we have $|x - y| \ge \frac12 |y|$ and so $|K(x, y)| \le 2^n A\,|y|^{-n}$, which is a square-integrable function of $y$ on the set $|y| > 2k$. So $\int_{|y| > 2k} |K(x, y)\,f(y)|\,dy$ is finite by the Cauchy–Schwarz inequality. By dominated convergence, for almost every $x \in B_k$,

$$
(Tf)(x) - T(f\,\mathbf 1_{B_{2k}})(x) = \int_{|y| > 2k} K(x, y)\,f(y)\,dy ,
$$

and hence $(Tf)(x) - F_k(x) = \int_{|y| > 2k} K(0, y)\,f(y)\,dy$, which does not depend on $x$. So $Tf$ is a function as in claim 1, and it differs from $F$ by a constant almost everywhere.

*The mean oscillation.* Let $Q$ be a cube with centre $c$ and side $\ell$, let $r = \frac12 \sqrt n\,\ell$ and $B = \{y : |y - c| \le 2r\}$. Then $|x - c| \le r$ for every $x \in Q$. Choose an integer $k \ge |c| + 2r$ with $k \ge 1$, so that $Q \subset B \subset B_k$. The support of $f\,(\mathbf 1_{B_{2k}} - \mathbf 1_B)$ is compact and contained in $\{y : |y - c| \ge 2r\}$, so it is disjoint from $Q$. For almost every $x \in Q$ we get

$$
F_k(x) = T(f\,\mathbf 1_B)(x) + \int_{B_{2k} \setminus B} K(x, y)\,f(y)\,dy + \int_{|y| > 2k} \big(K(x, y) - K(0, y)\big)\,f(y)\,dy = T(f\,\mathbf 1_B)(x) + G(x) + a ,
$$

where

$$
G(x) = \int_{|y - c| > 2r} \big(K(x, y) - K(c, y)\big)\,f(y)\,dy, \qquad a = \int_{B_{2k} \setminus B} K(c, y)\,f(y)\,dy + \int_{|y| > 2k} \big(K(c, y) - K(0, y)\big)\,f(y)\,dy .
$$

The number $a$ does not depend on $x$. Its first integral converges because $|K(c, y)| \le A\,(2r)^{-n}$ there, and the second one because $c \in B_k$. By the bound above, $|G(x)| \le C_0 A\,\|f\|_\infty$ for $x \in Q$. By the Cauchy–Schwarz inequality

$$
\frac{1}{|Q|} \int_Q |T(f\,\mathbf 1_B)| \le |Q|^{-1/2}\,\|T(f\,\mathbf 1_B)\|_2 \le A \left(\frac{|B|}{|Q|}\right)^{1/2} \|f\|_\infty = A\,\big(\omega_n n^{n/2}\big)^{1/2}\,\|f\|_\infty .
$$

On $Q$ the functions $F$ and $F_k$ differ by a constant almost everywhere, so there is a number $a'$ such that the mean of $|F - a'|$ on $Q$ is at most $\big((\omega_n n^{n/2})^{1/2} + C_0\big)\,A\,\|f\|_\infty$. Since $|F_Q - a'|$ is at most this mean, the mean of $|F - F_Q|$ on $Q$ is at most twice as large. This proves claim 2 with $C = 2\,(\omega_n n^{n/2})^{1/2} + 2\,C_0$. The real part of $F_Q$ is the mean of the real part of $F$, and $|\operatorname{Re} F - \operatorname{Re} F_Q| \le |F - F_Q|$; the same holds for the imaginary part.

This is the proof, and it is not part of the statement.

- Source-check: look in Stein's book for the action of singular integral operators on bounded functions, compare the statement with it, the definition of $F$ included, and give the place.

## Depends on

- [Bounded mean oscillation on cubes](../../bounded-mean-oscillation/bounded-mean-oscillation-on-cubes.md)
- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Polar coordinates for additive Haar measure](../../polar-coordinates-for-additive-haar-measure.md)
- [Strong measurability of a parameter-dependent Bochner integral](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/strong-measurability-of-a-parameter-dependent-bochner-integral.md): the integral in $F_k$ is a measurable function of $x$.
- [An almost everywhere convergent subsequence from convergence in measure](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md): by Chebyshev's inequality, convergence in $L^2$ gives convergence in measure.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): for the inner product of $L^2$.

## Related topics

- [Weak type $(1, 1)$ bound and $L^p$ bounds, $1 < p < \infty$, for Calderón–Zygmund operators on $\mathbb{R}^n$](weak-type-and-lp-bounds-for-calderon-zygmund-operators.md)

## Sources

- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press, 1993, [DOI: 10.1515/9781400883929](https://doi.org/10.1515/9781400883929) (not read; unverified).
