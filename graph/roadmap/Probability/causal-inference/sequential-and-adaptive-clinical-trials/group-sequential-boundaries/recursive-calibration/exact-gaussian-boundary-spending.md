# Existence and uniqueness of calibrated Gaussian boundaries

Fix $K\ge1$ and deterministic information times $0=t_0<t_1<\cdots<t_K\le1$. Let $(Z_1,\ldots,Z_K)$ have the centered canonical joint Gaussian law at those times. Let $\alpha^*:[0,1]\to[0,\alpha]$ be strictly increasing with $\alpha^*(0)=0$ and $0<\alpha<1$, and define $\pi_k=\alpha^*(t_k)-\alpha^*(t_{k-1})$.

Write $\mathbb{P}_0$ for this law, that is, for the null hypothesis $\theta = 0$. Every $\pi_k$ is positive.

**Theorem (Lan–DeMets recursive boundary calibration).** There exists a unique tuple of positive two-sided critical boundaries $(c_1, \dots, c_K) \in \mathbb{R}_{>0}^K$ solving recursively

$$
\mathbb{P}_0\bigl(|Z_1| \ge c_1\bigr) = \pi_1,
$$

$$
\mathbb{P}_0\bigl(|Z_1| < c_1, \dots, |Z_{k-1}| < c_{k-1}, |Z_k| \ge c_k\bigr) = \pi_k \qquad (k = 2, \dots, K).
$$

Under these boundaries, the overall Type I error probability is exactly

$$
\mathbb{P}_0\Bigl(\exists k \in \{1, \dots, K\},\ |Z_k| \ge c_k\Bigr) = \sum_{k=1}^K \pi_k = \alpha^*(t_K) \le \alpha.
$$

Moreover, the boundary $c_k$ depends only on $(t_1, \dots, t_k)$ and $(c_1, \dots, c_{k-1})$, not on future look times $t_{k+1}, \dots, t_K$. So recursively choosing each interim critical value to match the incremental exit probability controls overall Type I error at exactly $\alpha^*(t_K)$, without fixing the later look times in advance.

The remaining task is to establish that there exists a unique tuple of positive finite boundaries $c_1,\ldots,c_K$ with first-crossing probability $\pi_k$ at each look, and that $c_k$ only uses the information times through $t_k$. For a calibrated tuple the total rejection probability is $\sum_k\pi_k=\alpha^*(t_K)\le\alpha$. This task does not include a claim about observation times chosen from the same data.

## Depends on

- [Canonical joint-normal information-time test statistics](../canonical-joint-normal-information-time-statistics.md)
- [Alpha-spending function](../../../../hypothesis-testing/sequential-tests-and-quickest-change-detection/group-sequential-designs-and-alpha-spending/is-alpha-spending-function.md)

## Proof depends on

- [Gaussian recursion for the continuation density](gaussian-continuation-density-recursion.md)
- [Mass of the Gaussian continuation density](gaussian-continuation-density-mass.md)
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

## Expansion

Record a settling source or checked Lean statements for positivity of the recursively defined sub-density, continuity and strict decrease of its two-sided tail from full surviving mass to zero, and unique existence of a positive finite cutoff for every target in that open range. Use these to obtain the inductive construction and its dependence only on the time prefix. Do not infer an exact inverse-theorem statement from a numerical calibration procedure.

A complete expansion breaks this theorem into four leaf results: (1) Markov density propagation (Armitage–McPherson–Rowe recursive convolution integral) for the sub-density $f_k(z)$ of $Z_k$ on the continuation event $\{|Z_1| < c_1, \dots, |Z_{k-1}| < c_{k-1}\}$; (2) strict positivity of $f_k(z)$ on $\mathbb{R}$ and total mass $\int_{\mathbb{R}} f_k(z)\,dz = 1 - \alpha^*(t_{k-1}) > \pi_k$; (3) continuity and strict monotonicity of $c \mapsto \int_{|z| \ge c} f_k(z)\,dz$ from $1 - \alpha^*(t_{k-1})$ down to $0$, giving unique existence of $c_k > 0$; and (4) telescoping disjoint-event additivity over $k = 1, \dots, K$ yielding total Type I error $\alpha^*(t_K)$.

## Sources

- StataCorp, [*Stata 18 Adaptive Designs: Group Sequential Trials Reference Manual*](https://www.stata.com/manuals18/adapt.pdf), `gsbounds`, “Error-spending bounds,” p. 70, for the targets and sequential numerical calibration; not cited as a proof of the exact existence and uniqueness statement above.
- For the theorem itself: Lan and DeMets (1983), Armitage, McPherson and Rowe (1969), and Jennison and Turnbull (2000), listed with their places in the [overview of this folder](README.md) (not read; unverified).
