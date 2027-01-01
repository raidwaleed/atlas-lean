# Kilian's argument: committing to a PCP proof with a Merkle tree

Let $V$ be a polynomial-time PCP verifier for a language $L$ with perfect completeness, a constant soundness error $s<1$, $r(n)=O(\log n)$ random bits and at most $q$ queries on inputs of length $n$, with $q$ constant; its proofs are bit strings of a length $N(n)\ge1$ with $\lceil\log_2N(n)\rceil\le b(n)$ for a polynomial $b$. Let $H$ be a collision-resistant keyed hash with security parameter $\lambda$. In Kilian's protocol the verifier sends a uniform hash key $k$; the prover sends $x$, the length $N=N(n)$ of its PCP proof and the Merkle root of this proof under $H_k$; the verifier sends $\lambda$ independent PCP random strings; the prover opens the queried positions, each with a bit and an authentication path; the verifier accepts iff $N\ge1$ and $\lceil\log_2N\rceil\le b(n)$ for the number $N$ that it received, all paths [verify](../merkle-trees/verify.md) for a tree with $N$ leaves, and $V$ accepts on every random string. Positions are counted from $0$, and a path for a position verifies only if the position is less than $N$.

The protocol is complete: for every $x\in L$, an honest prover with a proof that $V$ always accepts is accepted with probability $1$. It is an argument with negligible soundness error: for every prover that runs in probabilistic polynomial time in $\lambda$, the probability, over the hash key and all random choices, that it sends some $x\notin L$ and is accepted is negligible in $\lambda$.

Apart from $x$, the communication with the honest prover consists of the hash key, the number $N(n)$, the root, $\lambda\,r(n)$ random bits and at most $\lambda q$ proof bits with authentication paths of length at most $\lceil\log_2 N(n)\rceil$. So it is at most a polynomial in the security parameter times $1+r(n)+\log N(n)$. This is logarithmic in the proof length when $r(n)=O(1+\log N(n))$, and logarithmic in $n$ when $N(n)$ is bounded by a polynomial in $n$.

## Proof sketch

Completeness follows from the completeness of $V$ and of the authentication paths.

For soundness, fix the hash key and the state of an efficient prover after it has sent $x \notin L$, a number $N\ge1$ of leaves with $\lceil\log_2N\rceil\le b(n)$ and the root. The length of $x$ is at most a polynomial in $\lambda$, since the prover sends it. Before the verifier draws its random strings, run the prover from this state on polynomially many independent batches of $\lambda$ random strings, store for each position the value of its first opening that verifies, and read the value $0$ at every other position; this is the table. The number $N$ may differ from $N(n)$, but it is fixed before the random strings, so all these runs are about one tree. A position that is not less than $N$ is never opened and has the value $0$, and $V$ queries only positions less than $N(n)$. So for $V$ the table is a proof of length $N(n)$. By multi-opening extraction, which applies since all these runs together take polynomial time in $\lambda$, all verifying openings of a position, in these runs and on a fresh batch, have the same value, except with negligible probability (over the choice of the hash key too). The positions that $V$ can query are at most $q'\,2^{r(n)}$ for a constant $q'$, hence polynomially many in $\lambda$. So for every polynomial $p$ with positive values, with enough earlier runs, a fresh batch has a verifying opening at a position that had none before with probability at most $1/p(\lambda)$. In all other cases, if the prover is accepted on the fresh batch, then all its openings verify and their values are those of the table.

The table does not depend on the fresh batch. So the PCP soundness, amplified by the $\lambda$ independent repetitions, bounds by $s^\lambda$ the probability that $V$ accepts the table on all strings of the batch. So, over the hash key and all random choices, the probability that the prover sends $x\notin L$ and is accepted is at most $1/p(\lambda)+s^\lambda$ plus a negligible function, for every polynomial $p$ with positive values; hence it is negligible. This argument is derived here.

## Depends on

- [Interactive arguments](../../signatures-and-protocols/zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/interactive-arguments.md)
- [The PCP theorem: NP = PCP(O(log n), O(1))](../../../../TheoryOfComputation/pcp-and-inapproximability/pcp-theorem.md)
- [Merkle root](../merkle-trees/root.md)
- [Merkle verifier](../merkle-trees/verify.md)

## Proof depends on

- [Extraction from multi-opening Merkle commitments](merkle-tree-multi-opening-extraction.md)
- [Succinct arguments from probabilistically checkable proofs](../../signatures-and-protocols/zero-knowledge-and-sigma-protocols/zero-knowledge-and-arguments/succinct-arguments-from-probabilistically.md)

## Sources

- J. Kilian, "A Note on Efficient Zero-Knowledge Proofs and Arguments", Proceedings of the 24th Annual ACM Symposium on Theory of Computing (STOC), 1992.
- B. Barak and O. Goldreich, "Universal Arguments and their Applications", Proceedings of the 17th IEEE Conference on Computational Complexity (CCC), 2002.
