# Jordan algebra of time-reversible zero row sum matrices

Let $\pi=(\pi_1,\dots,\pi_n)$ be a strictly positive distribution, that is, $\pi_i>0$ for all $i$ and $\sum_i\pi_i=1$, and let $D(\pi)=\mathrm{diag}(\pi)$. The linear subspace

$$\mathrm{GTR}_\pi=\{Q\in\mathrm{Mat}_n(\mathbb R): D(\pi)Q=Q^TD(\pi)\ \text{and every row of}\ Q\ \text{sums to}\ 0\}$$

of $\mathrm{Mat}_n(\mathbb R)$ is a [Jordan algebra](is-jordan-algebra.md): if $A,B\in\mathrm{GTR}_\pi$, then $AB+BA\in\mathrm{GTR}_\pi$.

See [Uniformization stability of time-reversible models](time-reversible-models-are-uniformization-stable.md).

## Proof sketch

$\mathrm{GTR}_\pi$ is the intersection of $\mathrm{Comm}^T(D(\pi))$, a Jordan algebra by [Jordan algebra of transposed commutants](jordan-algebra-of-transposed-commutants.md), with the [zero row sum matrices](zero-row-sum.md), which are closed under the matrix product and under sums.

## Remarks

The source's claims beyond the statement above.

Every $Q\in\mathrm{GTR}_\pi$ can be written as $Q=SD(\pi)+\mathrm{diag}(Q)$ with $S$ symmetric with zero diagonal.

## Sources

- L. Cooper, J. Sumner, "Uniformization stable Markov models and their Jordan algebraic structure", arXiv:2105.03558 (2021), <https://doi.org/10.48550/arXiv.2105.03558>. Section 3 (Lemma 3.2).
