# Riskiness is the reciprocal of the indifferent CARA coefficient

Let $\Omega$ be a finite probability space in which every point has positive probability, and let $g : \Omega \to \mathbb{R}$ be a gamble: $g$ takes a negative value and $\mathbb{E}[g] > 0$. Its [riskiness](riskiness-index-duality-characterization.md) $R(g)$ is the unique positive number with $\mathbb{E}[e^{-g/R(g)}] = 1$. For $\alpha > 0$ let $u_\alpha(x) = -e^{-\alpha x}$ be the [CARA (exponential) utility](../../arrow-pratt-measures-of-risk-aversion/cara-utility.md) with parameter $\alpha$; CARA stands for constant absolute risk aversion. An agent with utility $u$ accepts $g$ at wealth $w$ if $\mathbb{E}[u(w + g)] > u(w)$, rejects it otherwise, and is indifferent if $\mathbb{E}[u(w + g)] = u(w)$.

Then, for every wealth $w \in \mathbb{R}$:

1. for $\alpha > 0$, the agent $u_\alpha$ is indifferent at $w$ if and only if $\alpha = 1/R(g)$;
2. for $0 < \beta < 1/R(g)$, the agent $u_\beta$ accepts $g$ at $w$;
3. for $\beta > 1/R(g)$, one has $\mathbb{E}[u_\beta(w + g)] < u_\beta(w)$, so the agent $u_\beta$ rejects $g$ at $w$.

The utility $u_{1/R(g)}$ has the [coefficient of absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion.md) $1/R(g)$ at every wealth ([CARA utility has constant absolute risk aversion](../../arrow-pratt-measures-of-risk-aversion/absolute-risk-aversion-cara-utility.md)). So $R(g) = 1/\alpha$, where $\alpha$ is the coefficient of the one agent $u_\alpha$ with $\alpha > 0$ that is indifferent to $g$.

## Remarks

The source's claims beyond the statement above. The source takes for a gamble any real random variable with finitely many values, each with positive probability, at least one of them negative, and with positive expectation. The statement holds for these too. Derived here: every expectation above depends only on the distribution of the gamble, so one can take for $\Omega$ the set of its values.

## Proof sketch

For $a > 0$ one has $\mathbb{E}[u_a(w + g)] = u_a(w)\,\mathbb{E}[e^{-a g}]$, and $u_a(w) < 0$. So the agent $u_a$ is indifferent, accepts $g$, or has $\mathbb{E}[u_a(w + g)] < u_a(w)$ according as $f(a) = \mathbb{E}[e^{-a g}] - 1$ is zero, negative or positive. The function $f$ is strictly convex with $f(0) = 0$, $f'(0) = -\mathbb{E}[g] < 0$ and $f(1/R(g)) = 0$. So $f < 0$ on $(0, 1/R(g))$ and $f > 0$ beyond $1/R(g)$.

## Sources

- R. J. Aumann and R. Serrano, "An economic index of riskiness", *Journal of Political Economy* 116(5) (2008), 810–836, <https://doi.org/10.1086/591947>, Section IV.B (CARA utilities $u(w) = -e^{-aw}$ with $a > 0$; the cutoff parameter: the gamble is accepted by CARA agents with a smaller parameter and rejected by those with a larger one) and Theorem B with its proof from (3.1) and the form of CARA utilities. The accept/reject clause is (4.2.2) with the cutoff remark that follows it; its proof (Section X.F) uses that $f(a) = \mathbb E[e^{-ag}] - 1$ is convex with $f(0) = 0$, $f < 0$ on $(0, 1/R(g))$, $f(1/R(g)) = 0$ and $f > 0$ beyond, as shown at the start of the proof of Theorem A.
