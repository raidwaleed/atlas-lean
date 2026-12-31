# Hammersley–Chapman–Robbins inequality

Let $(P_\theta)_{\theta\in\Theta}$ be a family of probability measures on a measurable space $\mathcal X$, where $\Theta$ is any set, let $g:\Theta\to\mathbb R$, and let $t\in\Theta$. An observation $X$ with law $P_\theta$ gives a real estimate $T$ whose conditional law given $X$ is $K(X,\cdot)$, for one Markov kernel $K$ from $\mathcal X$ to $\mathbb R$ that does not depend on $\theta$. Write $\mathbb E_\theta$ for the expectation when $X$ has law $P_\theta$, with $\mathbb E_\theta T=0$ when $T$ is not integrable, and $\operatorname{Var}_\theta T=\mathbb E_\theta(T-\mathbb E_\theta T)^2\in[0,\infty]$. Then

$$
\sup_{s\in\Theta,\ s\ne t}\frac{(\mathbb E_sT-\mathbb E_tT)^2}{\chi^2(P_s\,\|\,P_t)}\ \le\ \operatorname{Var}_tT\ \le\ \mathbb E_t\bigl(T-g(t)\bigr)^2,
$$

where $\chi^2$ is the [Pearson divergence](pearson-divergence-between-probability-measures.md) and the last expectation is taken in $[0,\infty]$. A quotient with $\chi^2(P_s\,\|\,P_t)=\infty$ is $0$. If $\chi^2(P_s\,\|\,P_t)=0$, then $P_s=P_t$ and the quotient $0/0$ is read as $0$. The supremum is $0$ when $t$ is the only element of $\Theta$.

## Remarks

An estimate $T=h(X)$ with a measurable function $h:\mathcal X\to\mathbb R$ is the case in which $K(x,\cdot)$ is the point mass at $h(x)$.

If the estimate is unbiased for $g$, that is, $T$ is integrable under every $P_s$ and $\mathbb E_sT=g(s)$ for every $s\in\Theta$, then the numerators are $(g(s)-g(t))^2$.

This is not part of the formal statement.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, §29.1.1, Theorem 29.1, (29.2), for the estimation of the parameter itself.

## Related topics

- [Cramér–Rao inequality](cramer-rao.md)
