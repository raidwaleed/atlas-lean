# An absolutely continuous curve on $[a,b]$ in a reflexive Banach space is differentiable almost everywhere and is its value at $a$ plus the integral of its derivative

Let $X$ be a Banach space over $\mathbb{K} = \mathbb{R}$ or $\mathbb{C}$ that is reflexive, that is, the canonical embedding of $X$ into its bidual $X^{**}$ is surjective. Let $a < b$ be real numbers and let $f : [a,b] \to X$ be [absolutely continuous](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): for every $\varepsilon > 0$ there is $\delta > 0$ such that $\sum_i \|f(b_i) - f(a_i)\| < \varepsilon$ for every finite family of pairwise disjoint intervals $(a_i, b_i]$ with $a \le a_i \le b_i \le b$ and $\sum_i (b_i - a_i) < \delta$.

Then for Lebesgue-almost every $t \in (a,b)$ the limit

$$
f'(t) = \lim_{h \to 0} \frac{f(t+h) - f(t)}{h}
$$

exists in the norm of $X$. With $f'(t) = 0$ at the other points $t$ of $[a,b]$, the function $f' : [a,b] \to X$ is [Bochner integrable](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md) for Lebesgue measure, and

$$
f(t) = f(a) + \int_a^t f'(s)\,ds \qquad \text{for every } t \in [a,b].
$$

## Remarks

See [A Lipschitz curve in $L^1([0,1])$ that is differentiable at no point](lipschitz-curve-in-l1-differentiable-at-no-point.md) for a curve with values in a Banach space that is not reflexive. This is not part of the statement.

## Expansion

*Step 1: a separable space.* Let $X_0$ be the closed linear span of $f([a,b])$. If $X_0 = \{0\}$, then $f = 0$ and there is nothing to prove. So let $X_0 \ne \{0\}$. Since $f$ is continuous, $f([a,b])$ is compact, so $X_0$ is separable. A closed subspace of a reflexive space is reflexive, so $X_0^{**}$ is isometric to $X_0$ and separable. A normed space whose dual is separable is separable, so $X_0^*$ is separable. Let $(\varphi_n)_{n \ge 1}$ be a dense sequence in $X_0^*$. By the Hahn–Banach theorem, for every $x \in X_0$,

$$
\|x\| = \sup \Big\{ \frac{|\varphi_n(x)|}{\|\varphi_n\|} : n \ge 1, \ \varphi_n \ne 0 \Big\} .
$$

*Step 2: the variation.* For $t \in [a,b]$ let $v(t)$ be the supremum of the sums $\sum_{i=1}^m \|f(t_i) - f(t_{i-1})\|$ over all $m \ge 1$ and $a = t_0 \le t_1 \le \dots \le t_m = t$. Choose $\delta$ for $\varepsilon = 1$ in the definition of absolute continuity, and divide $[a,b]$ into $M$ intervals of length less than $\delta$. By the triangle inequality a sum does not decrease when the division points are added to the $t_i$, and then the terms that belong to one of the $M$ intervals have a sum less than $1$. So $v(b) \le M$. If $s \le t$, then a sum for $s$ followed by $\|f(t) - f(s)\|$ is a sum for $t$, so

$$
\|f(t) - f(s)\| \le v(t) - v(s) \qquad (a \le s \le t \le b) .
$$

So $v$ is nondecreasing, and it has bounded variation. By Lebesgue's theorem $v$ is differentiable almost everywhere in $(a,b)$, and its derivative $v'$, which is nonnegative and is set to $0$ where it does not exist, is integrable over $[a,b]$.

Let $u$ be the real or the imaginary part of a function $\varphi_n \circ f$. Then $|u(t) - u(s)| \le \|\varphi_n\| \, \|f(t) - f(s)\| \le \|\varphi_n\| (v(t) - v(s))$ for $s \le t$. By the first inequality $u$ is absolutely continuous, because $f$ is. By the second, $\|\varphi_n\| v + u$ and $\|\varphi_n\| v - u$ are nondecreasing. Half their difference is $u$, so $u$ is differentiable almost everywhere in $(a,b)$. By the fundamental theorem of calculus for absolutely continuous functions,

$$
\varphi_n(f(t)) - \varphi_n(f(a)) = \int_a^t (\varphi_n \circ f)'(s)\,ds \qquad (n \ge 1, \ t \in [a,b]) .
$$

*Step 3: a weak derivative.* Let $N \subset [a,b]$ consist of $a$, $b$ and the points of $(a,b)$ at which $v$ or one of the functions $\varphi_n \circ f$ is not differentiable. It is a null set. Let $t \in [a,b] \setminus N$ and put $q_h = (f(t+h) - f(t))/h$ for $h \ne 0$ with $t + h \in [a,b]$. By step 2 we have $\|q_h\| \le (v(t+h) - v(t))/h$, and the right side tends to $v'(t)$ as $h \to 0$. So there are $C$ and $h_0 > 0$ such that $t + h \in [a,b]$ and $\|q_h\| \le C$ for $0 < |h| < h_0$. For $\varphi \in X_0^*$, for every $n$ and for $0 < |h|, |k| < h_0$,

$$
|\varphi(q_h) - \varphi(q_k)| \le |\varphi_n(q_h) - \varphi_n(q_k)| + 2 C \|\varphi - \varphi_n\| .
$$

Since $\varphi_n(q_h)$ converges as $h \to 0$ and $(\varphi_n)$ is dense, $\varphi(q_h)$ converges too. The limit is linear in $\varphi$ and of absolute value at most $v'(t) \|\varphi\|$. Since $X_0$ is reflexive, there is $g(t) \in X_0$ with

$$
\varphi(g(t)) = \lim_{h \to 0} \varphi(q_h) \quad \text{for every } \varphi \in X_0^* , \qquad \|g(t)\| \le v'(t) .
$$

Put $g(t) = 0$ for $t \in N$. In particular $\varphi_n(g(t)) = (\varphi_n \circ f)'(t)$ for $t \in [a,b] \setminus N$ and every $n$.

*Step 4: $g$ is Bochner integrable.* Extend $f$ by $f(t) = f(b)$ for $t > b$. For $t \in [a,b] \setminus N$ the number $\varphi_n(g(t))$ is the limit of $m\,(\varphi_n(f(t + 1/m)) - \varphi_n(f(t)))$ as $m \to \infty$ through the positive integers, and these are continuous functions of $t$. So $\varphi_n \circ g$ is Lebesgue measurable. By the formula of step 1, applied to $g(t) - x$, the function $t \mapsto \|g(t) - x\|$ is Lebesgue measurable for every $x \in X_0$, so the preimages under $g$ of the open balls of $X_0$ are measurable. Every open subset of the separable metric space $X_0$ is a countable union of open balls. So $g$ is measurable, and, having values in a separable metric space, it is a pointwise limit of measurable functions with finitely many values. Since $\|g\| \le v'$ outside $N$, the function $g$ is Bochner integrable.

*Step 5: the formula for $f$.* Continuous linear functionals commute with the integral. So for every $t \in [a,b]$ and every $n$

$$
\varphi_n \Big( \int_a^t g(s)\,ds \Big) = \int_a^t \varphi_n(g(s))\,ds = \int_a^t (\varphi_n \circ f)'(s)\,ds = \varphi_n(f(t) - f(a)) .
$$

By the formula of step 1 this gives $f(t) = f(a) + \int_a^t g(s)\,ds$. The integral of a Bochner integrable function has, at almost every point, a derivative in norm that is equal to the function. So $f$ is differentiable in norm at almost every $t \in (a,b)$, with derivative $g(t)$. The function $f'$ of the statement is therefore equal to $g$ almost everywhere, so it is Bochner integrable with the same integrals. This is the proof, and it is not part of the statement.

- Source-check: look in Diestel and Uhl's book for the differentiability almost everywhere of absolutely continuous functions with values in a reflexive space, compare the statement with it and give the place.

## Depends on

- [Absolutely continuous function on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Normed vector space](../../banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../../Topology/uniform-spaces/complete-space.md)
- [An integrable function](../../../MeasureTheory/integration/bochner-integration-and-integrability/bochner-integrability/an-integrable-function.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Absolute continuity implies continuity on the interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolute-continuity-implies-continuity.md)
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Norm-one annihilating functional outside a closed subspace](../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/exists-annihilating-of-not-mem.md): with the subspace $\{0\}$ of $X_0$, it gives for $x \ne 0$ a functional of norm $1$ with the value $\|x\|$ at $x$.
- [Lebesgue's theorem: a non-decreasing function on the real line is differentiable almost everywhere](../../real-functions/differential-calculus/almost-everywhere-differentiability/monotone-differentiable-almost-everywhere.md): for functions on $[a,b]$, extended by their values at $a$ and $b$.
- [An integrable derivative on the interval between two endpoints](../../real-functions/differential-calculus/almost-everywhere-differentiability/integrability-of-the-derivative-of-a-function-of/an-integrable-derivative-on-the-interval-between.md): for the function $v$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)
- [Pointwise limits of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Suprema of sequences of measurable functions are measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/i-sup.md)
- [Continuous linear maps commute with interval integrals](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/interval-integrals/continuous-linear-maps-commute-with-interval-integrals.md)
- [Almost-everywhere derivative of a Banach-valued interval integral](../../real-functions/integration/ae-derivative-of-a-banach-valued-interval-integral.md)

## Sources

- J. Diestel and J. J. Uhl, *Vector Measures*, Mathematical Surveys 15, American Mathematical Society, 1977 (not read; unverified).
