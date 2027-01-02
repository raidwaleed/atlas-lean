# Weak type $(1, 1)$ bound and $L^p$ bounds, $1 < p < \infty$, for Calderón–Zygmund operators on $\mathbb{R}^n$

Let $n \ge 1$, $0 < \delta \le 1$ and $A > 0$. A Calderón–Zygmund kernel on $\mathbb{R}^n$ with constants $\delta$ and $A$ is a Borel measurable function $K : \{(x, y) \in \mathbb{R}^n \times \mathbb{R}^n : x \ne y\} \to \mathbb{C}$ such that, for all $x \ne y$,

$$
|K(x, y)| \le \frac{A}{|x - y|^n},
$$

$$
|K(x, y) - K(x, y')| \le \frac{A\,|y - y'|^\delta}{|x - y|^{n + \delta}} \quad \text{for every } y' \text{ with } |y - y'| \le \tfrac12 |x - y| ,
$$

$$
|K(x, y) - K(x', y)| \le \frac{A\,|x - x'|^\delta}{|x - y|^{n + \delta}} \quad \text{for every } x' \text{ with } |x - x'| \le \tfrac12 |x - y| .
$$

Here $|\cdot|$ is the Euclidean norm. A Calderón–Zygmund operator with the kernel $K$ and the constants $\delta$ and $A$ is a linear map $T : L^2(\mathbb{R}^n) \to L^2(\mathbb{R}^n)$, for Lebesgue measure and complex functions, with $\|Tf\|_2 \le A\,\|f\|_2$ for every $f \in L^2(\mathbb{R}^n)$ and

$$
(Tf)(x) = \int_{\mathbb{R}^n} K(x, y)\,f(y)\,dy \qquad \text{for almost every } x \notin \operatorname{supp} f
$$

for every $f \in L^2(\mathbb{R}^n)$ with compact support, where $\operatorname{supp} f$ is the smallest closed set outside which $f = 0$ almost everywhere.

Let $T$ be such an operator. Write $|E|$ for the Lebesgue measure of a set $E$. Then:

1. There is a constant $C_1$ that depends only on $n$ and $\delta$ such that, for every $f \in L^1(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$ and every $t > 0$,

    $$
    \big|\{x \in \mathbb{R}^n : |(Tf)(x)| > t\}\big| \le \frac{C_1 A}{t}\,\|f\|_1 .
    $$

2. For every $p$ with $1 < p < \infty$ there is a constant $C_p$ that depends only on $n$, $\delta$ and $p$ such that, for every $f \in L^p(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$,

    $$
    \|Tf\|_p \le C_p A\,\|f\|_p .
    $$

    Moreover, the restriction of $T$ to $L^p(\mathbb{R}^n) \cap L^2(\mathbb{R}^n)$ has exactly one extension to a bounded linear operator on $L^p(\mathbb{R}^n)$.

## Expansion

Let $\omega_n$ be the volume of the unit ball of $\mathbb{R}^n$. By polar coordinates, for every $c \in \mathbb{R}^n$ and every $r > 0$,

$$
\int_{|x - c| \ge 2r} \frac{r^\delta}{|x - c|^{n + \delta}}\,dx = n\,\omega_n \int_{2r}^\infty \frac{r^\delta}{\rho^{1 + \delta}}\,d\rho = C_0, \qquad C_0 = \frac{n\,\omega_n}{\delta\,2^\delta} .
$$

*Step 1: the decomposition of $f$.* Let $f \in L^1 \cap L^2$ and $s > 0$. A dyadic cube is a set $\prod_{i=1}^n [2^k m_i, 2^k (m_i + 1))$ with $k, m_1, \dots, m_n \in \mathbb{Z}$. A dyadic cube $Q$ on which the mean of $|f|$ is greater than $s$ has $|Q| < \|f\|_1 / s$, so it lies in a maximal dyadic cube with this property. Let $Q_1, Q_2, \dots$ be these maximal cubes; there are at most countably many of them, perhaps none, and they are pairwise disjoint. By maximality the mean of $|f|$ on the dyadic cube of twice the side that contains $Q_j$ is at most $s$. Hence

$$
s < \frac{1}{|Q_j|} \int_{Q_j} |f| \le 2^n s, \qquad \sum_j |Q_j| \le \frac{\|f\|_1}{s} .
$$

If $x$ is in no $Q_j$, then the mean of $|f|$ is at most $s$ on every dyadic cube that contains $x$. The closure of a dyadic cube is a closed ball for the maximum norm, so the Lebesgue differentiation theorem gives $|f(x)| \le s$ for almost every such $x$.

Let $g$ be equal to $f$ outside $\bigcup_j Q_j$ and to the mean of $f$ on $Q_j$ at the points of $Q_j$. Let $b_j$ be equal to $f - g$ on $Q_j$ and to $0$ elsewhere. Then $|g| \le 2^n s$ almost everywhere and $\|g\|_1 \le \|f\|_1$, so $\|g\|_2^2 \le 2^n s\,\|f\|_1$. Moreover $\int b_j = 0$, $\|b_j\|_1 \le 2 \int_{Q_j} |f|$ and $\|b_j\|_2^2 \le \int_{Q_j} |f|^2$. The $b_j$ vanish outside pairwise disjoint sets and $\sum_j \|b_j\|_2^2 \le \|f\|_2^2$, so $\sum_j b_j$ converges in $L^2$, and its sum is $b = f - g$.

*Step 2: the weak type bound.* Let $t > 0$ and use step 1 with $s = t/A$. The set where $|Tf| > t$ is contained in the union of the sets where $|Tg| > t/2$ and where $|Tb| > t/2$. By Chebyshev's inequality the first one has measure at most

$$
\frac{4}{t^2}\,\|Tg\|_2^2 \le \frac{4 A^2}{t^2}\,2^n \frac{t}{A}\,\|f\|_1 = \frac{2^{n + 2} A}{t}\,\|f\|_1 .
$$

Let $c_j$ be the centre of $Q_j$, let $\ell_j$ be its side, $r_j = \frac12 \sqrt n\,\ell_j$, and let $B_j$ be the open ball with centre $c_j$ and radius $2 r_j$. The support of $b_j$ is in the closure of $Q_j$, which is in the closed ball with centre $c_j$ and radius $r_j$. Since $\int b_j = 0$, for almost every $x \notin B_j$

$$
(T b_j)(x) = \int_{Q_j} \big(K(x, y) - K(x, c_j)\big)\,b_j(y)\,dy .
$$

For $x \notin B_j$ and $y \in Q_j$ we have $|y - c_j| \le r_j \le \frac12 |x - c_j|$. The second condition on $K$, with $c_j$ in the place of $y$ and $y$ in the place of $y'$, and Tonelli's theorem give

$$
\int_{\mathbb{R}^n \setminus B_j} |T b_j| \le \int_{Q_j} |b_j(y)| \int_{|x - c_j| \ge 2 r_j} \frac{A\,r_j^\delta}{|x - c_j|^{n + \delta}}\,dx\,dy = C_0 A\,\|b_j\|_1 .
$$

If there are infinitely many cubes, the functions $T(b_1 + \dots + b_J)$ converge to $Tb$ in $L^2$ as $J \to \infty$, so a subsequence converges almost everywhere. In every case $|Tb| \le \sum_j |T b_j|$ almost everywhere. Integrate this outside $\bigcup_j B_j$: the integral of $|Tb|$ there is at most $C_0 A \sum_j \|b_j\|_1 \le 2\,C_0 A\,\|f\|_1$. Since $|B_j| = \omega_n n^{n/2} |Q_j|$, the set where $|Tb| > t/2$ has measure at most

$$
\sum_j |B_j| + \frac{2}{t}\,2\,C_0 A\,\|f\|_1 \le \big(\omega_n n^{n/2} + 4\,C_0\big)\,\frac{A}{t}\,\|f\|_1 .
$$

This proves the first claim with $C_1 = 2^{n + 2} + \omega_n n^{n/2} + 4\,C_0$.

*Step 3: the bound for $1 < p < 2$.* Let $f \in L^p \cap L^2$. For $t > 0$ let $u_t$ be equal to $f$ where $|f| > t/A$ and to $0$ elsewhere, and let $v_t = f - u_t$. Then $u_t$ and $v_t$ are in $L^2$, and $\|u_t\|_1 \le (t/A)^{1 - p}\,\|f\|_p^p$ is finite. Step 2 for $u_t$ and Chebyshev's inequality for $T v_t$ give

$$
|\{|Tf| > t\}| \le |\{|T u_t| > t/2\}| + |\{|T v_t| > t/2\}| \le \frac{2\,C_1 A}{t} \int_{|f| > t/A} |f| + \frac{4 A^2}{t^2} \int_{|f| \le t/A} |f|^2 .
$$

Multiply by $p\,t^{p - 1}$ and integrate over $t > 0$. The left side becomes $\|Tf\|_p^p$. On the right side exchange the integrals by Tonelli's theorem, and use, for a number $\alpha = A\,|f(x)| > 0$, that $\int_0^\alpha t^{p - 2}\,dt = \alpha^{p - 1}/(p - 1)$ and $\int_\alpha^\infty t^{p - 3}\,dt = \alpha^{p - 2}/(2 - p)$; the points $x$ with $f(x) = 0$ contribute $0$. The result is

$$
\|Tf\|_p^p \le p \left(\frac{2\,C_1}{p - 1} + \frac{4}{2 - p}\right) A^p\,\|f\|_p^p .
$$

For $p = 2$ the bound holds by assumption, with $C_2 = 1$.

*Step 4: the bound for $2 < p < \infty$.* Let $T^*$ be the adjoint of $T$ on $L^2$, so that $\int (Tf)\,\overline g = \int f\,\overline{T^* g}$ for all $f, g \in L^2$. It is a Calderón–Zygmund operator with the kernel $K^*(x, y) = \overline{K(y, x)}$ and the same constants $\delta$ and $A$. Indeed $\|T^*\| = \|T\| \le A$, and $K^*$ satisfies the three conditions because the second and the third are exchanged. Let $g \in L^2$ have compact support and let $f \in L^2$ have compact support disjoint from $\operatorname{supp} g$. The kernel $K$ is bounded on $\operatorname{supp} g \times \operatorname{supp} f$, because these two compact sets have a positive distance, so by Fubini's theorem

$$
\int f\,\overline{T^* g} = \int \overline{g(x)} \int K(x, y)\,f(y)\,dy\,dx = \int f(y)\,\overline{\int \overline{K(x, y)}\,g(x)\,dx}\;dy .
$$

Let $h(y) = \int K^*(y, x)\,g(x)\,dx$ for $y \notin \operatorname{supp} g$. On every compact set $S$ disjoint from $\operatorname{supp} g$ the function $h$ is bounded, so we may take for $f$ the function that is $T^* g - h$ on $S$ and $0$ elsewhere. This gives $\int_S |T^* g - h|^2 = 0$. Since the complement of $\operatorname{supp} g$ is a countable union of such sets $S$, we get $T^* g = h$ almost everywhere outside $\operatorname{supp} g$.

Let $p' = p/(p - 1)$, so that $1 < p' < 2$, and let $f \in L^p \cap L^2$. For $k = 1, 2, \dots$ let $E_k$ be the set of the $x$ with $|x| \le k$ and $|(Tf)(x)| \le k$, let $g$ be equal to $|Tf|^{p - 2}\,Tf$ on $E_k$ and to $0$ elsewhere, and let $I_k = \int_{E_k} |Tf|^p$, which is finite. The function $g$ is bounded with compact support, and $\|g\|_{p'}^{p'} = I_k$ because $(p - 1)\,p' = p$. By Hölder's inequality and step 3 for $T^*$ and $p'$,

$$
I_k = \int (Tf)\,\overline g = \int f\,\overline{T^* g} \le \|f\|_p\,\|T^* g\|_{p'} \le C_{p'} A\,\|f\|_p\,I_k^{1/p'} .
$$

So $I_k^{1/p} \le C_{p'} A\,\|f\|_p$, also when $I_k = 0$. Let $k \to \infty$: by monotone convergence $\|Tf\|_p \le C_{p'} A\,\|f\|_p$.

*Step 5: the extension.* For $1 < p < \infty$ the subspace $L^p \cap L^2$ is dense in $L^p$, because it contains the smooth functions with compact support. So a linear map on it that is bounded for the norm of $L^p$ has exactly one bounded linear extension to $L^p$.

This is the proof, and it is not part of the statement.

- Source-check: look in Stein's book for the weak type and $L^p$ bounds of singular integral operators, compare the statement with them, the conditions on the kernel included, and give the place.

## Depends on

- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on

- [Lebesgue differentiation theorem for doubling measures](../../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): for $|f|$ and the maximum norm on $\mathbb{R}^n$.
- [Polar coordinates for additive Haar measure](../../polar-coordinates-for-additive-haar-measure.md)
- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [An almost everywhere convergent subsequence from convergence in measure](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/convergence-in-measure/almost-everywhere-subsequence-from-convergence-in-measure.md): by Chebyshev's inequality, convergence in $L^2$ gives convergence in measure.
- [Integrating a countable sum of nonnegative functions](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/nonnegative-series.md)
- [Weighted layer cake with strict upper level sets](../../../../../MeasureTheory/integration/layer-cake-formula/weighted-layer-cake-with-strict-upper-level-sets.md): with the weight $p\,t^{p - 1}$.
- [Adjoint of a bounded operator between Hilbert spaces](../../../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md)
- [Monotone convergence theorem](../../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md)
- [Unique bounded extension of a bounded linear map from a dense subspace](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md)

## Related topics

- [Calderón–Zygmund decomposition, dyadic form](../../dyadic-maximal-function/calderon-zygmund.md): the cubes of step 1 on the real line.

## Sources

- E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory Integrals*, Princeton University Press, 1993, [DOI: 10.1515/9781400883929](https://doi.org/10.1515/9781400883929) (not read; unverified).
