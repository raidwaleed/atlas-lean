# Kernelization and fixed-parameter tractability

Let $P$ be a [parameterized problem](param-problem.md), which gives a yes-or-no answer to each pair $(x, k)$ of a bitstring $x$ and a natural number $k$. A *kernelization* of $P$ is an algorithm that maps each pair $(x, k)$, in time polynomial in $|x| + k$, to a pair $(x', k')$ of a bitstring and a natural number with the same answer, such that

$$|x'| + k' \le g(k)$$

for a computable function $g \colon \mathbb{N} \to \mathbb{N}$ that does not depend on $x$.

Then $P$ is [fixed-parameter tractable](fpt.md) if and only if $P$ is decidable and has a kernelization.

## Expansion

If $P$ is decidable and has a kernelization, compute $(x', k')$ and decide it. There are finitely many pairs with $|x'| + k' \le g(k)$, so the time of the second step is bounded by a computable function of $k$. Conversely, suppose that an algorithm decides $P$ in time at most $F(k) \, p(|x|)$, with a computable function $F$ and a polynomial $p$. Run it on $(x, k)$ for at most $(|x| + 1) \, p(|x|)$ steps. If it stops, put out a fixed instance with the answer that it gave; such an instance exists, because $(x, k)$ is one. If it does not stop, then $|x| + 1 < F(k)$, and $(x, k)$ itself is small enough to be the output. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the book of Cygan and others for the equivalence of fixed-parameter tractability and the existence of a kernel, compare the definition of a kernel and the assumption of decidability with the statement and give the place.

## Depends on

- [Parameterized problems](param-problem.md)
- [Fixed-parameter tractable problems](fpt.md)

## Proof depends on

- [FPT time](fpttime.md)

## Sources

- L. Cai, J. Chen, R. G. Downey and M. R. Fellows, "Advice classes of parameterized tractability", *Annals of Pure and Applied Logic* 84 (1997), 119–138 (not read; unverified).
- M. Cygan et al., *Parameterized Algorithms*, Springer, 2015 (not read; unverified).
