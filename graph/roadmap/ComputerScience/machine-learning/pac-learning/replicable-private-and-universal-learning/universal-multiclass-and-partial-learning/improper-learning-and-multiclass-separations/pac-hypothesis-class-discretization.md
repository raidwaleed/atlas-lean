# Discretization of a hypothesis class under a loss

Let $X$ and $Y$ be measurable spaces, $\mathcal D$ a family of probability measures on $X$, $H$ and $H'$ classes of measurable maps $X\to Y$, and $\ell:Y\times Y\to[0,\infty)$ a loss. For $\varepsilon>0$, call $H'$ an $\varepsilon$-discretization of $H$ relative to $\mathcal D$ and $\ell$ if all three conditions hold:

1. For every integer $n\ge 1$ and every $0<\delta<1$, there is an integer $M\ge 1$ such that for every $\mu\in\mathcal D$, a sample $(x_1,\ldots,x_n)$ of independent draws from $\mu$ has at most $M$ distinct vectors $(g(x_1),\ldots,g(x_n))$ as $g$ ranges over $H'$, with probability at least $1-\delta$. For every pair of integers $n,M\ge 1$, independently of $\mathcal D$ and $\delta$, the set of samples in $X^n$ giving at most $M$ such vectors is assumed measurable in the product $\sigma$-algebra.
2. For each $h\in H$, there is a $g\in H'$ with $\ell(g(x),h(x))\le\varepsilon$ for every $x\in X$.
3. For each $g\in H'$, there is an $h\in H$ with $\ell(g(x),h(x))\le\varepsilon$ for every $x\in X$.

In both pointwise conditions, the member of $H'$ occupies the first argument of the loss.

## Remarks

The events in this condition are assumed measurable.

This can also be read as requiring measurability only for the event at a bound $M$ chosen for each $n$ and $\delta$ to satisfy the probability bound for every $\mu\in\mathcal D$. The assumption in item 1 implies this weaker requirement because it covers every positive integer threshold, including the one chosen.

## Sources

- M. Hopkins, D. M. Kane, S. Lovett, and G. Mahajan, "Realizable learning is all you need", TheoretiCS 3 (2024), Article 2, doi:10.46298/theoretics.24.2, Section 6.1, Definition 6.2, p. 26.
