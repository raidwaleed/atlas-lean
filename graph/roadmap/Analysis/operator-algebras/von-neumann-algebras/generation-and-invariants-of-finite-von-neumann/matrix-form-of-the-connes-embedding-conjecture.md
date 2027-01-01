# Matrix form of the Connes embedding conjecture

The [Connes embedding conjecture](../../../../QuantumInformation/quantum-foundations/tsirelson-problem-and-connes-embedding/connes-embedding-conjecture.md) holds if and only if, for every [von Neumann algebra](../concrete-von-neumann-algebras/a-star-subalgebra-equal-to-its-double-commutant.md) $M$ on a separable complex Hilbert space with a [faithful normal tracial state](faithful-normal-tracial-state.md) $\tau$, the moments of $(M, \tau)$ are approximated by those of matrices: for every integer $m \ge 0$, all self-adjoint $x_1, \dots, x_m \in M$, every integer $k \ge 0$ and every $\varepsilon > 0$ there are an integer $n \ge 1$ and self-adjoint matrices $X_1, \dots, X_m \in M_n(\mathbb{C})$ with operator norms $\|X_i\| \le \|x_i\|$ such that

$$
\Bigl| \frac1n \operatorname{Tr}(X_{i_1} X_{i_2} \cdots X_{i_l}) - \tau(x_{i_1} x_{i_2} \cdots x_{i_l}) \Bigr| < \varepsilon
$$

for every $l \in \{0, \dots, k\}$ and all indices $i_1, \dots, i_l \in \{1, \dots, m\}$. For $l = 0$ both products are the identity, and both values are $1$.

## Sources

- Narutaka Ozawa, "About the Connes embedding conjecture: algebraic approaches", Japanese Journal of Mathematics 8 (2013) (not read; unverified).
