# Single-scale bound for function classes

Let $S = (z_1, \ldots, z_n)$ be a sample of size $n \ge 0$ in a set $Z$, and let
$\mathcal F$ be a class of functions $Z \to \mathbb R$ such that $|f(z_i)| \le 1$
for every $f \in \mathcal F$ and every $1 \le i \le n$. Write
$A = \{(f(z_1), \ldots, f(z_n)) : f \in \mathcal F\}$ for the set of
[sample value vectors](sample-values.md).

For a real scale $\alpha \ge 0$, let $N$ be the [empirical covering number](empirical-covering-number.md)
of $A$: the least number of closed Euclidean balls of radius $\alpha\sqrt n$ with
centres in $A$ that cover $A$, or $\infty$ if there is no finite such cover.
If $N$ is finite, the [empirical Rademacher complexity](rademacher-complexity.md) satisfies

$$
R(A) = \frac{1}{n}\,\mathbb E_\sigma\!\left[\sup_{a \in A} \sum_{i=1}^n \sigma_i a_i\right]
\le \alpha + \sqrt{\frac{2\log N}{n}}.
$$

Here the $\sigma_i$ are independent and uniform on $\{-1,1\}$, and $\log$ is the natural logarithm.
We take $\sup\varnothing = 0$, $\log 0 = 0$ and $x/0 = 0$ for real $x$.
If $\mathcal F$ is empty, then $A$ is empty and $N = 0$.
If $n = 0$ and $\mathcal F$ is nonempty, then $A$ consists of the empty vector and $N = 1$.
In either case $R(A)$ and the square-root term vanish, so the bound reads $0 \le \alpha$.

At scale $\alpha = 0$, $N$ is finite exactly when $A$ is finite, in which case $N = |A|$.
For finite nonempty $A$, the scale-zero bound is [Massart's finite-class lemma](rademacher-complexity-le-of-finite.md)
with Euclidean norm bound $\sqrt n$.
