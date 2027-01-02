# Uniformly most powerful unbiased test of an interior point null hypothesis against two-sided alternatives in a one-parameter exponential family

Let $\mu$ be a $\sigma$-finite measure on a measurable space $\mathcal{X}$, let $T : \mathcal{X} \to \mathbb{R}$ be measurable, and let $\Theta \subseteq \mathbb{R}$ be an interval such that $0 < \int_{\mathcal{X}} e^{\theta T}\, d\mu < \infty$ for every $\theta \in \Theta$. For $\theta \in \Theta$ let $P_\theta$ be the probability measure on $\mathcal{X}$ with density

$$
p_\theta(x) = C(\theta)\, e^{\theta T(x)}, \qquad C(\theta) = \Bigl(\int_{\mathcal{X}} e^{\theta T}\, d\mu\Bigr)^{-1},
$$

with respect to $\mu$, and write $\mathbb{E}_\theta$ for the expectation under $P_\theta$. Let $\theta_0$ be an interior point of $\Theta$, so that $\mathbb{E}_{\theta_0}|T| < \infty$, and let $0 < \alpha < 1$. A test is a measurable function $\phi : \mathcal{X} \to [0, 1]$, where $\phi(x)$ is the probability of rejecting the null hypothesis at $x$. For testing $H_0 : \theta = \theta_0$ against $H_1 : \theta \in \Theta \setminus \{\theta_0\}$, a test $\phi$ is unbiased at level $\alpha$ if $\mathbb{E}_{\theta_0}\phi \le \alpha$ and $\mathbb{E}_\theta\phi \ge \alpha$ for every $\theta \in \Theta \setminus \{\theta_0\}$.

Then there are real numbers $c_1 \le c_2$ and $\gamma_1, \gamma_2 \in [0, 1]$, with $\gamma_1 = \gamma_2$ if $c_1 = c_2$, such that the test

$$
\phi^\ast(x) = \begin{cases} 1, & T(x) < c_1 \text{ or } T(x) > c_2, \\ \gamma_i, & T(x) = c_i, \ i = 1, 2, \\ 0, & c_1 < T(x) < c_2, \end{cases}
$$

satisfies

$$
\mathbb{E}_{\theta_0}\phi^\ast = \alpha, \qquad \mathbb{E}_{\theta_0}[T\phi^\ast] = \alpha\, \mathbb{E}_{\theta_0}T .
$$

Every test $\phi^\ast$ of this form that satisfies these two equations is uniformly most powerful unbiased at level $\alpha$: it is unbiased at level $\alpha$, and $\mathbb{E}_\theta\phi \le \mathbb{E}_\theta\phi^\ast$ for every test $\phi$ that is unbiased at level $\alpha$ and every $\theta \in \Theta \setminus \{\theta_0\}$.

## Remarks

[Uniformly most powerful unbiased tests in exponential families](umpu-tests-in-exponential-families.md) treats families with nuisance parameters, where the constants may depend on the statistics that belong to the nuisance parameters. This is not part of the statement.

## Expansion

*Existence.* Let $Q$ be the quantile function of $T$ under $P_{\theta_0}$. For $0 \le s \le \alpha$ put $g(s) = \int_0^s Q(u)\, du + \int_{1-\alpha+s}^1 Q(u)\, du$. The function $g$ is continuous on $[0, \alpha]$, and $g(0) \ge \alpha\,\mathbb{E}_{\theta_0}T \ge g(\alpha)$ because $Q$ is nondecreasing. If one of these two inequalities is an equality, then $Q$ is constant on $(0, 1)$, and so is $g$ on $[0, \alpha]$. In every case there is therefore an $s$ with $0 < s < \alpha$ and $g(s) = \alpha\,\mathbb{E}_{\theta_0}T$. Take $c_1 = Q(s)$ and $c_2 = Q(1 - \alpha + s)$, and let $V$ be uniform on $(0, 1)$, so that $Q(V)$ has the law of $T$ under $P_{\theta_0}$. The conditional probability of $\{V < s\} \cup \{V > 1 - \alpha + s\}$ given $Q(V) = t$ is $1$ for $t < c_1$ and for $t > c_2$, and $0$ for $c_1 < t < c_2$; take its value at $t = c_i$ for $\gamma_i$ if $c_i$ is an atom of this law, and $\gamma_i = 0$ otherwise. Then the two equations hold, with $\mathbb{E}_{\theta_0}[T\phi^\ast] = g(s)$.

*Optimality.* Let $\phi$ be unbiased at level $\alpha$. Its power function $\theta \mapsto \mathbb{E}_\theta\phi$ is differentiable at $\theta_0$, at most $\alpha$ there and at least $\alpha$ elsewhere on $\Theta$. So it equals $\alpha$ at $\theta_0$ and has a minimum there, its derivative $\mathbb{E}_{\theta_0}[T\phi] - \mathbb{E}_{\theta_0}[T]\,\mathbb{E}_{\theta_0}\phi$ at $\theta_0$ is zero, and $\phi$ satisfies the same two equations as $\phi^\ast$. Fix $\theta_1 \in \Theta \setminus \{\theta_0\}$. The function $h(t) = (C(\theta_1)/C(\theta_0))\, e^{(\theta_1 - \theta_0)t}$ is strictly convex on $\mathbb{R}$. Let $t \mapsto k_1 + k_2 t$ be the line through the points of its graph at $c_1$ and $c_2$, or its tangent at $c_1$ if $c_1 = c_2$. Then $h(t) > k_1 + k_2 t$ for $t < c_1$ and for $t > c_2$, and $h(t) < k_1 + k_2 t$ for $c_1 < t < c_2$. Part (i) of the generalized Neyman–Pearson lemma, for the functions $p_{\theta_0}$, $T p_{\theta_0}$ and $p_{\theta_1}$, gives $\mathbb{E}_{\theta_1}\phi \le \mathbb{E}_{\theta_1}\phi^\ast$. The constant test $\alpha$ satisfies the two equations, so the same inequality with $\phi = \alpha$ shows that $\phi^\ast$ is unbiased at level $\alpha$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lehmann and Romano's book for the two-sided unbiased test of a point null hypothesis in a one-parameter exponential family, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Generalized Neyman–Pearson lemma](generalized-neyman-pearson-lemma.md)

## Sources

- E. L. Lehmann and J. P. Romano, "Testing Statistical Hypotheses", *Springer*, 2005, <https://doi.org/10.1007/0-387-27605-X> (not read; unverified).
