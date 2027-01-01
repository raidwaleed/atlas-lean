# Jordan algebra of transposed commutants

For any fixed $D\in\mathrm{Mat}_n(\mathbb R)$, the linear subspace

$$\mathrm{Comm}^T(D)=\{A\in\mathrm{Mat}_n(\mathbb R): DA=A^TD\}$$

of $\mathrm{Mat}_n(\mathbb R)$ is a [Jordan algebra](is-jordan-algebra.md): if $A,B\in\mathrm{Comm}^T(D)$, then $AB+BA\in\mathrm{Comm}^T(D)$.

See [Jordan algebra of time-reversible zero row sum matrices](jordan-algebra-of-time-reversible-matrices.md).

## Proof sketch

For $A,B\in\mathrm{Comm}^T(D)$, $D(AB+BA)=(A^TB^T+B^TA^T)D=(AB+BA)^TD$.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Section 3 (Lemma 3.1).
