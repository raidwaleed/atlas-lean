# Elbers–Ridder theorem on identifiability of the proportional hazards model with frailty

Let $X$ be a set, the set of covariate values, and let $x_0 \in X$. Consider the triples $(\mu, \varphi, \Lambda)$ of the following kind:

- $\mu$ is a Borel probability measure on $[0, \infty)$ with $\int_{[0, \infty)} z\, \mu(dz) = 1$, the law of the frailty;
- $\varphi : X \to (0, \infty)$ is a function with $\varphi(x_0) = 1$ that takes at least two different values;
- $\Lambda : [0, \infty) \to [0, \infty)$ is continuous and nondecreasing, with $\Lambda(0) = 0$, and is not identically $0$.

Such a triple defines, for each $x \in X$, the survival function

$$
S(t \mid x) = \int_{[0, \infty)} e^{-z\, \varphi(x)\, \Lambda(t)}\, \mu(dz), \qquad t \ge 0,
$$

of a lifetime with values in $[0, \infty]$ that has the cumulative hazard $z\, \varphi(x)\, \Lambda(t)$ given the frailty $z$, where the law $\mu$ of the frailty is the same for every $x \in X$.

If two triples $(\mu, \varphi, \Lambda)$ and $(\tilde\mu, \tilde\varphi, \tilde\Lambda)$ of this kind define the same $S(t \mid x)$ for every $t \ge 0$ and every $x \in X$, then $\mu = \tilde\mu$, $\varphi = \tilde\varphi$ on $X$ and $\Lambda = \tilde\Lambda$ on $[0, \infty)$.

## Expansion

For $s \ge 0$ let $L(s) = \int_{[0, \infty)} e^{-sz}\, \mu(dz)$, and let $\tilde L$ be the same function for $\tilde\mu$. These functions are continuous, and strictly decreasing because the two laws have mean $1$ and so are not the point mass at $0$. By monotone convergence $(1 - L(s))/s \to 1$ and $(1 - \tilde L(s))/s \to 1$ as $s \downarrow 0$. The assumption says that $L(\varphi(x) \Lambda(t)) = \tilde L(\tilde\varphi(x) \tilde\Lambda(t))$ for $t \ge 0$ and $x \in X$.

*The function $\varphi$.* For $x = x_0$ the assumption shows that $\Lambda(t) = 0$ exactly if $\tilde\Lambda(t) = 0$. Let $t_0$ be the largest $t \ge 0$ with $\Lambda(t) = 0$. For $x \in X$ and $t \downarrow t_0$ the quotient $(1 - S(t \mid x))/(1 - S(t \mid x_0))$ converges to $\varphi(x)$, and by the same argument to $\tilde\varphi(x)$. So $\varphi = \tilde\varphi$.

*The function $\Lambda$.* The set $I = \Lambda([0, \infty))$ is an interval that contains $0$ and a positive number. For $u = \Lambda(t) \in I$ put $g(u) = \tilde\Lambda(t)$; this is the only number $v \ge 0$ with $\tilde L(v) = L(u)$, so it does not depend on the choice of $t$. As $u \downarrow 0$ in $I$, also $\tilde L(g(u)) = L(u) \to 1$ and hence $g(u) \to 0$; the two limits above then give $g(u)/u \to 1$. Choose $x \in X$ with $c = \varphi(x) \ne 1$, which is possible because $\varphi(x_0) = 1$ and $\varphi$ takes a second value. The assumption for this $x$ says that $L(cu) = \tilde L(c\, g(u))$ for $u \in I$. If $c < 1$, then $cu \in I$, and so $g(cu) = c\, g(u)$ for $u \in I$. If $c > 1$, then $u/c \in I$, and the equation at $u/c$ gives $g(u) = c\, g(u/c)$ for $u \in I$. With $q = \min(c, 1/c) \in (0, 1)$ this says in both cases that $g(qu) = q\, g(u)$ for $u \in I$. For $u \in I$ with $u > 0$ it follows that $g(u)/u = g(q^n u)/(q^n u)$ for every $n \ge 0$, and the right-hand side converges to $1$ as $n \to \infty$. So $g(u) = u$ on $I$, which means that $\Lambda = \tilde\Lambda$ on $[0, \infty)$ and $L = \tilde L$ on $I$.

*The law $\mu$.* The formulas for $L$ and $\tilde L$ define analytic functions on the half-plane $\{s \in \mathbb{C} : \operatorname{Re} s > 0\}$. They agree on the positive numbers in $I$, so they agree on the half-plane by the identity theorem, and $L(0) = \tilde L(0) = 1$. A finite measure on $[0, \infty)$ is determined by its Laplace transform, so $\mu = \tilde\mu$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Elbers and Ridder's article for the identifiability theorem, compare its conditions on the covariates, on the frailty and on the baseline hazard with the statement, and give the place.

## Depends on

None.

## Proof depends on

- [Identity theorem for analytic functions](../../../Analysis/complex-analysis/cauchy-theory/identity-theorem-for-analytic-functions.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transforms-at-the-nonnegative-integers/laplace-values-at-integers-determine-finite-measures.md)

## Sources

- C. Elbers and G. Ridder, "True and spurious duration dependence: the identifiability of the proportional hazard model", *The Review of Economic Studies* 49 (1982), 403–409 (not read; unverified).
