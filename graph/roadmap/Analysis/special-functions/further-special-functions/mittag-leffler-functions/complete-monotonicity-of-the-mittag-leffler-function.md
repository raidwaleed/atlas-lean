# Complete monotonicity of $E_\alpha(-x)$ for $0 < \alpha \le 1$

Let $0 < \alpha \le 1$, and let $E_\alpha$ be the entire function

$$
E_\alpha(z) = \sum_{k=0}^{\infty} \frac{z^k}{\Gamma(\alpha k + 1)} .
$$

Then there is a Borel probability measure $\mu_\alpha$ on $(0, \infty)$ such that, for every $z \in \mathbb C$, the integral on the right converges absolutely and

$$
E_\alpha(z) = \int_{(0, \infty)} e^{z u} \, d\mu_\alpha(u) .
$$

Moreover, $x \mapsto E_\alpha(-x)$ is [completely monotone](../../../../Geometry/discrete-geometry/lattice-energies-and-crystallisation/aimgeometry-problem81/is-completely-monotone.md) on $(0, \infty)$: for every integer $n \ge 0$ and every $x > 0$,

$$
(-1)^n \frac{d^n}{dx^n} E_\alpha(-x) = \int_{(0, \infty)} u^n e^{-x u} \, d\mu_\alpha(u) > 0 .
$$

In particular $0 < E_\alpha(-x) \le 1$ for every $x \ge 0$.

## Expansion

For $\alpha = 1$ we have $E_1(z) = e^z$, and $\mu_1$ is the point mass at $1$. In steps 1 and 2 let $0 < \alpha < 1$.

*Step 1: there is a probability measure $\nu$ on $(0, \infty)$ with $\int e^{-s y} \, d\nu(y) = e^{-s^\alpha}$ for every $s \ge 0$.* Put $c = \alpha / \Gamma(1 - \alpha)$. For $s > 0$, integration by parts gives

$$
\int_0^\infty (1 - e^{-s y}) \, c y^{-1-\alpha} \, dy = \frac{c}{\alpha} \int_0^\infty s e^{-s y} y^{-\alpha} \, dy = \frac{c}{\alpha} \, \Gamma(1 - \alpha) \, s^{\alpha} = s^\alpha ,
$$

because $(1 - e^{-s y}) y^{-\alpha}$, which is at most $\min(s y, 1) y^{-\alpha}$, tends to $0$ for $y \to 0$ and for $y \to \infty$. For $s = 0$ the first integral is $0$.

For an integer $n \ge 1$ let $\varrho_n$ be the measure $c y^{-1-\alpha} \, dy$ on $(1/n, \infty)$. It is finite. Let $\lambda_n$ be its total mass and put

$$
\nu_n = e^{-\lambda_n} \sum_{j=0}^{\infty} \frac{1}{j!} \varrho_n^{* j} ,
$$

where $\varrho_n^{*j}$ is the $j$-fold convolution power and $\varrho_n^{*0}$ is the point mass at $0$. This is a probability measure on $[0, \infty)$, and for $s \ge 0$

$$
\int e^{-s y} \, d\nu_n(y) = \exp \bigl( - \varphi_n(s) \bigr) , \qquad \varphi_n(s) = \int_{1/n}^{\infty} (1 - e^{-s y}) \, c y^{-1-\alpha} \, dy .
$$

By monotone convergence $\varphi_n(s)$ increases to $s^\alpha$. For $R > 0$ we have $1 - e^{-y/R} \ge 1 - e^{-1}$ on $(R, \infty)$, so

$$
(1 - e^{-1}) \, \nu_n \bigl( (R, \infty) \bigr) \le 1 - e^{-\varphi_n(1/R)} \le \varphi_n(1/R) \le R^{-\alpha} .
$$

So the sequence $(\nu_n)$ is tight. By Prokhorov's theorem a subsequence converges weakly to a probability measure $\nu$ on $\mathbb R$. Testing with the bounded continuous function $y \mapsto \min(\max(-y, 0), 1)$ gives $\nu([0, \infty)) = 1$, and testing with $y \mapsto e^{-s \max(y, 0)}$ gives $\int e^{-s y} \, d\nu(y) = e^{-s^\alpha}$ for every $s \ge 0$. Finally $\nu(\{0\}) \le e^{-s^\alpha}$ for every $s \ge 0$, so $\nu(\{0\}) = 0$.

*Step 2: the moments.* Let $\mu_\alpha$ be the image of $\nu$ under the map $y \mapsto y^{-\alpha}$ of $(0, \infty)$ to itself. Let $k \ge 1$ be an integer. For $y > 0$ we have $\Gamma(\alpha k) \, y^{-\alpha k} = \int_0^\infty s^{\alpha k - 1} e^{-s y} \, ds$. By Tonelli's theorem and the substitution $v = s^\alpha$,

$$
\int u^k \, d\mu_\alpha(u) = \int y^{-\alpha k} \, d\nu(y) = \frac{1}{\Gamma(\alpha k)} \int_0^\infty s^{\alpha k - 1} e^{-s^\alpha} \, ds = \frac{\Gamma(k)}{\alpha \, \Gamma(\alpha k)} = \frac{k!}{\Gamma(\alpha k + 1)} ,
$$

where the last step uses $\Gamma(w + 1) = w \Gamma(w)$ for $w = k$ and for $w = \alpha k$. For $k = 0$ both ends are $1$.

*Step 3: the theorem, for $0 < \alpha \le 1$.* Put $m_k = \int u^k \, d\mu_\alpha(u)$. By step 2, and directly for $\alpha = 1$, we have $m_k = k! / \Gamma(\alpha k + 1)$ for every integer $k \ge 0$, so $E_\alpha(z) = \sum_k m_k z^k / k!$. Let $n \ge 0$ be an integer. Differentiating the power series $n$ times gives

$$
E_\alpha^{(n)}(z) = \sum_{k=0}^{\infty} \frac{m_{n+k}}{k!} z^k \qquad (z \in \mathbb C) .
$$

At the point $|z|$ all terms are nonnegative, and Tonelli's theorem for the sum and the integral gives $\int u^n e^{|z| u} \, d\mu_\alpha(u) = E_\alpha^{(n)}(|z|) < \infty$. For every $z \in \mathbb C$ the partial sums of $\sum_k u^{n+k} z^k / k!$ are at most $u^n e^{|z| u}$ in absolute value, so by dominated convergence

$$
E_\alpha^{(n)}(z) = \int_{(0, \infty)} u^n e^{z u} \, d\mu_\alpha(u) .
$$

For $n = 0$ this is the first formula. For $z = -x$ with $x > 0$ it is the second one, since $\frac{d^n}{dx^n} E_\alpha(-x) = (-1)^n E_\alpha^{(n)}(-x)$. The integral is positive, because $u^n e^{-x u} > 0$ on $(0, \infty)$ and $\mu_\alpha$ is a probability measure on $(0, \infty)$. For $n = 0$ and $x \ge 0$ the integrand is in $(0, 1]$, so $0 < E_\alpha(-x) \le 1$.

This is the proof, and it is not part of the statement.

- Source-check: look in Pollard's article for the complete monotonicity of $E_\alpha(-x)$, compare the statement with it and give the place.

## Depends on

- [Is Completely Monotone](../../../../Geometry/discrete-geometry/lattice-energies-and-crystallisation/aimgeometry-problem81/is-completely-monotone.md)

## Proof depends on

- [Order and type of the Mittag-Leffler function $E_{\alpha,\beta}$](order-and-type-of-the-mittag-leffler-function.md), here for the convergence of the series for every $z$
- [Euler's gamma integral](../../../../Probability/distributions/continuous/gamma-and-chi-square-laws/gamma-distribution/gamma-moments/lintegral-rpow-mul-exp-neg-mul-ioi.md)
- [Recurrence of the gamma function](../../gamma-function/gamma-function-recurrence.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Prokhorov's theorem, sequential form on $\mathbb{R}$](../../../../Probability/convergence-of-measures/prokhorov-theorem/prokhorov-sequential.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- H. Pollard, "The completely monotonic character of the Mittag-Leffler function $E_a(-x)$", Bulletin of the American Mathematical Society 54 (1948), 1115–1116 (not read; unverified).
