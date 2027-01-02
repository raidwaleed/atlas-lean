# Values and partial derivatives of the multilinear extension of a set function

Let $E$ be a finite set, let $f$ be a real-valued function on the subsets of $E$, and let $F$ be its [multilinear extension](multilinear-extension-of-submodular-function.md), a polynomial with real coefficients in the variables $x_e$, $e \in E$. For $S \subseteq E$ let $\chi^S \in \{0, 1\}^E$ be the indicator vector of $S$.

1. The polynomial $F$ has degree at most $1$ in each variable and satisfies $F(\chi^S) = f(S)$ for every $S \subseteq E$. Every polynomial with real coefficients in the variables $x_e$ that has these two properties equals $F$.
2. The function $x \mapsto F(x)$ is infinitely differentiable on $\mathbb{R}^E$.
3. Let $x \in [0, 1]^E$, and let $R \sim x$ denote a random subset $R \subseteq E$ that contains each element $e \in E$ independently with probability $x_e$. Then

    $$
    F(x) = \mathbb{E}_{R \sim x}[f(R)] = \sum_{S \subseteq E} f(S) \prod_{e \in S} x_e \prod_{e \in E \setminus S} (1 - x_e),
    $$

    and for every $i \in E$ the partial derivative at $x$ of the function $F$ on $\mathbb{R}^E$ is

    $$
    \frac{\partial F}{\partial x_i}(x) = \mathbb{E}_{R \sim x}\bigl[ f(R \cup \{i\}) - f(R \setminus \{i\}) \bigr].
    $$

See [Monotonicity and directional concavity of the multilinear extension](multilinear-extension-monotonicity-and-directional-concavity.md) for monotone submodular functions, under the hypotheses stated there.

## Remarks

Unlike the [Lovász extension](lovasz-extension-of-set-function.md) in general, $F$ is smooth ($C^\infty$) on $[0, 1]^E$. The comparison with the Lovász extension is not part of the formal statement.

## Sources

- G. Calinescu, C. Chekuri, M. Pál, and J. Vondrák, "Maximizing a monotone submodular function subject to a matroid constraint", *SIAM Journal on Computing* 40(6) (2011), 1740–1766, §3.1, <https://doi.org/10.1137/080733991>
- J. Vondrák, "Optimal approximation for the submodular welfare problem in the value oracle model", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC)*, 2008, 67–74, <https://doi.org/10.1145/1374376.1374389>
