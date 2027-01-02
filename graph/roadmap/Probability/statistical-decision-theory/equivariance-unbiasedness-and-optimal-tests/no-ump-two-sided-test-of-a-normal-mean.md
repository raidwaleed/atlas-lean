# No uniformly most powerful test at a level $0<\alpha<1$ for a normal mean with known positive variance against two-sided alternatives

Let $n \ge 1$ be an integer, let $\sigma > 0$ and $\mu_0 \in \mathbb{R}$ be known, and let $0 < \alpha < 1$. For $\mu \in \mathbb{R}$ write $\mathbb{E}_\mu$ for the expectation when $X = (X_1, \dots, X_n)$ consists of independent normal variables with mean $\mu$ and variance $\sigma^2$. A test is a measurable function $\phi : \mathbb{R}^n \to [0, 1]$, where $\phi(x)$ is the probability of rejecting the null hypothesis when $X = x$.

For testing $H_0 : \mu = \mu_0$ against $H_1 : \mu \ne \mu_0$ there is no uniformly most powerful test at level $\alpha$: there is no test $\phi$ with $\mathbb{E}_{\mu_0}\phi(X) \le \alpha$ such that

$$
\mathbb{E}_\mu\psi(X) \le \mathbb{E}_\mu\phi(X)
$$

for every $\mu \ne \mu_0$ and every test $\psi$ with $\mathbb{E}_{\mu_0}\psi(X) \le \alpha$.

## Remarks

For some other hypotheses, or for a smaller class of tests, there is a uniformly most powerful test. For the one-sided hypotheses $\mu \le \mu_0$ against $\mu > \mu_0$ the [Karlin–Rubin theorem](karlin-rubin-theorem.md) gives a uniformly most powerful test at level $\alpha$. For $\mu = \mu_0$ against $\mu \ne \mu_0$ there is a test that is [uniformly most powerful among the unbiased tests](umpu-two-sided-test-in-a-one-parameter-exponential-family.md) at level $\alpha$. This is not part of the statement.

## Expansion

Suppose that $\phi$ is uniformly most powerful at level $\alpha$. The constant test $\alpha$ has power $\alpha$ everywhere, so $\mathbb{E}_\mu\phi(X) \ge \alpha$ for $\mu \ne \mu_0$; the function $\mu \mapsto \mathbb{E}_\mu\phi(X)$ is continuous on $\mathbb{R}$, so $\mathbb{E}_{\mu_0}\phi(X) = \alpha$. Fix $\mu_1 > \mu_0$. Then $\phi$ maximises $\mathbb{E}_{\mu_1}\psi(X)$ over the tests $\psi$ with $\mathbb{E}_{\mu_0}\psi(X) = \alpha$, and $\alpha$ is an interior point of the set $[0, 1]$ of possible values of $\mathbb{E}_{\mu_0}\psi(X)$. So part (ii) of the generalized Neyman–Pearson lemma, with one side condition, says that for some constant $k$ almost everywhere $\phi = 1$ where the likelihood ratio of $\mu_1$ to $\mu_0$ exceeds $k$ and $\phi = 0$ where it is smaller than $k$. This ratio is a strictly increasing function of the mean $\bar x$ of the coordinates of $x$, and $0 < \alpha < 1$, so there is a real $c$ with $\phi = 1$ for almost every $x$ with $\bar x > c$ and $\phi = 0$ for almost every $x$ with $\bar x < c$. The same argument with $\mu_2 < \mu_0$ gives a real $c'$ with $\phi = 0$ for almost every $x$ with $\bar x > c'$. The two conclusions contradict each other on $\{x : \bar x > \max(c, c')\}$, a set of positive Lebesgue measure. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Lehmann and Romano's book for the two-sided problem for a normal mean with known variance, compare the statement with it and give the place.

## Depends on

None.

## Proof depends on

- [Generalized Neyman–Pearson lemma](generalized-neyman-pearson-lemma.md)

## Sources

- E. L. Lehmann and J. P. Romano, "Testing Statistical Hypotheses", *Springer*, 2005, <https://doi.org/10.1007/0-387-27605-X> (not read; unverified).
