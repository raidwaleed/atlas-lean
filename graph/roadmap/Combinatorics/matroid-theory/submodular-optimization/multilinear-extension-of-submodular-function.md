# Multilinear extension of a set function

Let $E$ be a finite set and let $f$ be a real-valued function on the subsets of $E$, for example a [submodular set function](../../../ComputerScience/approximation-algorithms/maximum-n-times-coverage/is-submodular.md) (Chekuri–Vondrák–Zenklusen, §I-A). For $S \subseteq E$ let $\chi^S \in \{0, 1\}^E$ be the vector with coordinate $1$ at each element of $S$ and coordinate $0$ at each element of $E \setminus S$.

The **multilinear extension** of $f$ is the unique polynomial $F$ with real coefficients in the variables $x_e$, $e \in E$, that has degree at most $1$ in each variable and satisfies

$$
F(\chi^S) = f(S) \qquad (S \subseteq E).
$$

See [Existence and uniqueness of the multilinear extension](../../../ComputerScience/cryptography/signatures-and-protocols/plonkish-polynomial-iops/exists-unique-degree-of-le-one-eval-eq.md) for the existence and uniqueness of this polynomial.

See [Values and partial derivatives of the multilinear extension of a set function](values-and-partial-derivatives-of-the-multilinear-extension.md).

## Sources

- G. Calinescu, C. Chekuri, M. Pál, and J. Vondrák, "Maximizing a monotone submodular function subject to a matroid constraint", *SIAM Journal on Computing* 40(6) (2011), 1740–1766, §3.1, <https://doi.org/10.1137/080733991>
- J. Vondrák, "Optimal approximation for the submodular welfare problem in the value oracle model", *Proceedings of the 40th Annual ACM Symposium on Theory of Computing (STOC)*, 2008, 67–74, <https://doi.org/10.1145/1374376.1374389>
