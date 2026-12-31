# Local representation of a distribution by a derivative of a continuous function

Let $n \ge 1$, let $\Omega \subseteq \mathbb{R}^n$ be open, and let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$. Let $\mathcal{D}(\Omega)$ be the space of the smooth functions $\varphi : \mathbb{R}^n \to \mathbb{K}$ whose closed support is a compact subset of $\Omega$, with the [LF topology](variable-order-test-function-neighbourhoods.md). Let $u$ be a distribution on $\Omega$, that is, a continuous $\mathbb{K}$-linear map $u : \mathcal{D}(\Omega) \to \mathbb{K}$, and let $K \subseteq \Omega$ be compact.

Then there are a continuous function $f : \mathbb{R}^n \to \mathbb{K}$ and a multi-index $\alpha \in \mathbb{N}^n$ such that

$$
u(\varphi) = (-1)^{|\alpha|} \int_{\mathbb{R}^n} f(x)\, \partial^\alpha \varphi(x)\, dx
$$

for every $\varphi \in \mathcal{D}(\Omega)$ whose closed support lies in $K$. Here $|\alpha| = \alpha_1 + \dots + \alpha_n$.

So $u = \partial^\alpha f$ in the sense of distributions on the interior of $K$. The function $f$ and the multi-index $\alpha$ may depend on $K$.

## Expansion

Let $\mathcal{D}_K$ be the space of those $\varphi \in \mathcal{D}(\Omega)$ whose closed support lies in $K$; it contains the partial derivatives of its members. Write $D = \partial_1 \partial_2 \cdots \partial_n$, so that $D^m = \partial_1^m \cdots \partial_n^m$. For $x, y \in \mathbb{R}^n$ write $y \le x$ if $y_i \le x_i$ for $i = 1, \dots, n$.

*Step 1: two formulas.* Let $\psi : \mathbb{R}^n \to \mathbb{K}$ be smooth with compact support. The fundamental theorem of calculus in each variable and Fubini's theorem give, for all $x, y \in \mathbb{R}^n$,

$$
\psi(x) = \int_{\{y \,:\, y \le x\}} D\psi(y)\, dy , \qquad \psi(y) = (-1)^n \int_{\{x \,:\, y \le x\}} D\psi(x)\, dx .
$$

*Step 2: a bound of $u$ by an integral.* By the continuity criterion for distributions there are $N \ge 0$ and $C \ge 0$ with $|u(\varphi)| \le C \sum_{|\beta| \le N} \sup |\partial^\beta \varphi|$ for every $\varphi \in \mathcal{D}_K$. Choose $L \ge 1$ and $a \in \mathbb{R}^n$ such that $K$ lies in the box $\prod_{i=1}^n (a_i, a_i + L)$. If $\psi \in \mathcal{D}_K$ and $1 \le i \le n$, then $\psi$ vanishes outside this box and on its boundary, and integration of $\partial_i \psi$ in the variable $x_i$ from $a_i$ gives $\sup |\psi| \le L \sup |\partial_i \psi|$. Let $\varphi \in \mathcal{D}_K$ and $|\beta| \le N$. Then $\beta_i \le N$ for each $i$, and we use this inequality $N - \beta_i$ times in each variable $x_i$. Since $L \ge 1$, this and the first formula of step 1 for $\psi = D^N \varphi$ give

$$
\sup |\partial^\beta \varphi| \le L^{nN} \sup |D^N \varphi| \le L^{nN} \int_K |D^{N+1} \varphi(y)|\, dy .
$$

Let $C'$ be the product of $C$, $L^{nN}$ and the number of the multi-indices $\beta$ with $|\beta| \le N$. Then

$$
|u(\varphi)| \le C' \int_K |D^{N+1} \varphi(y)|\, dy \qquad \text{for every } \varphi \in \mathcal{D}_K .
$$

*Step 3: a bounded function.* Let $Y$ be the linear subspace of $L^1(K)$, for Lebesgue measure on $K$, that consists of the classes of the functions $D^{N+1} \varphi$ with $\varphi \in \mathcal{D}_K$. By step 2, applied to differences, $u(\varphi)$ depends on the class of $D^{N+1} \varphi$ only, and $D^{N+1} \varphi \mapsto u(\varphi)$ is a continuous linear functional on $Y$. By the Hahn–Banach theorem it extends to a continuous linear functional on $L^1(K)$. The measure of $K$ is finite, so this functional is given by an element of $L^\infty(K)$: there is a bounded measurable function $g : K \to \mathbb{K}$ with

$$
u(\varphi) = \int_K g(y)\, D^{N+1} \varphi(y)\, dy \qquad \text{for every } \varphi \in \mathcal{D}_K .
$$

Put $g = 0$ outside $K$. Then $g$ is bounded and integrable on $\mathbb{R}^n$.

*Step 4: a continuous function.* Put $G(x) = \int_{\{y \,:\, y \le x\}} g(y)\, dy$ for $x \in \mathbb{R}^n$. If $x_k \to x$ in $\mathbb{R}^n$, then the indicator functions of $\{y : y \le x_k\}$ converge to that of $\{y : y \le x\}$ at every $y$ with $y_i \ne x_i$ for all $i$, hence almost everywhere. So $G(x_k) \to G(x)$ by dominated convergence with the integrable function $|g|$, and $G$ is continuous.

Let $\varphi \in \mathcal{D}_K$ and $\psi = D^{N+1} \varphi$. The function $(x, y) \mapsto g(y)\, D\psi(x)$ is integrable on $\mathbb{R}^n \times \mathbb{R}^n$. So the second formula of step 1 and Fubini's theorem give

$$
u(\varphi) = \int_{\mathbb{R}^n} g(y)\, \psi(y)\, dy = (-1)^n \int_{\mathbb{R}^n} \Big( \int_{\{y \,:\, y \le x\}} g(y)\, dy \Big) D\psi(x)\, dx = (-1)^n \int_{\mathbb{R}^n} G(x)\, D^{N+2} \varphi(x)\, dx .
$$

Put $\alpha = (N + 2, \dots, N + 2)$ and $f = (-1)^{n + |\alpha|} G$. Then $\partial^\alpha = D^{N+2}$, and the right side is $(-1)^{|\alpha|} \int_{\mathbb{R}^n} f(x)\, \partial^\alpha \varphi(x)\, dx$.

This is the proof, and it is not part of the statement.

- Source-check: look in Rudin's book for the theorem that a distribution is locally a derivative of a continuous function, compare the statement with it and give the place.

## Depends on

- [Variable-order neighbourhoods in the space of test functions](variable-order-test-function-neighbourhoods.md): the LF topology.
- [Lebesgue measure on $\mathbb R^n$](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Continuity criterion for distributions by derivative bounds on compact sets](continuity-criterion-by-derivative-bounds-on-compact-sets.md)
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Hahn–Banach extension with the same norm](../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)
- [The dual of $L^1$ is $L^\infty$ for a σ-finite measure](../../../MeasureTheory/lp-spaces/duality-of-lp-spaces/dual-of-l1/l1-dual-sigma-finite.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- W. Rudin, *Functional Analysis*, 2nd ed., McGraw-Hill, 1991 (not read; unverified).
