# The halting problem reduces to the entangled value gap problem

There is a polynomial-time computable map sending a Turing machine $M$, given by its description, to a two-prover one-round game $G_M$ (with conditionally linear questions), where the family $(G_M)_M$ indexed by these descriptions is uniformly generated, such that

- if $M$ halts on the empty input then $\omega^*(G_M) = 1$;
- if $M$ does not halt then $\omega^*(G_M) \le 1/2$.

## Proof sketch

By the recursion theorem build a normal form verifier $\mathcal{V}^M$ that on index $n$ runs $M$ for $n$ steps, accepts if $M$ has halted, and otherwise executes $\mathrm{Compress}(\mathcal{V}^M, \lambda)$ at index $n$, i.e. simulates its own behaviour at index $2^n$ (the parameter $\lambda$ is chosen below). Put $n_0 = C_0$, where $C_0$ is the universal constant of the compression theorem, and $n_{i+1} = 2^{n_i}$ for $i \ge 0$, and take $G_M = \mathcal{V}^M_{C_0}$. If $M$ halts at time $t$, then every index $n \ge t$ is accepting. Some $n_i$ is such an index, and a value-$1$ projective, consistent, commuting (PCC) strategy there propagates down to the index $n_0 = C_0$ by completeness of compression. If $M$ never halts, let $d_i$ be the least local dimension of a strategy with value at least $1/2$ at the index $n_i$, with $d_i = \infty$ if there is none. The entanglement bound of the compression theorem gives $d_i \ge d_{i+1}/2$ and $d_i \ge 2^{n_{i+1}^\lambda - 2}$ for every $i$, hence $d_0 \ge 2^{-i} d_i \ge 2^{n_{i+1}^\lambda - 2 - i}$ for every $i$, and no finite $d_0$ satisfies this. A value above $1/2$ at the index $C_0$ would make $d_0$ finite, so the index $C_0$ has value at most $1/2$. The parameter $\lambda$ of the compression is computed from the description of $M$ in polynomial time and is polynomial in its length, chosen so that $\mathcal{V}^M$ is $\lambda$-bounded (Lemma 12.5); the map $M \mapsto G_M$ and the sampler and decider of $G_M$ then run in time polynomial in that length (proof of Theorem 12.6).

## Depends on

- [Conditionally linear question distributions](conditionally-linear-question-distributions.md)
- [Uniformly generated families of two-prover one-round games](uniformly-generated-game-families.md)

## Proof depends on

- [Gap-preserving compression of normal form verifiers](gap-preserving-compression-of-normal-form-verifiers.md)
- [The halting problem is undecidable by multi-stack machines](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Parametrized s-m-n theorem](../../../../computability/exists-computable-code.md)
- [Rogers's fixed-point theorem for acceptable numberings](../../../../computability/undecidable-properties-of-programs/rice-s-theorem-for-acceptable-numberings/acceptable-numbering-fixed-point.md)

## Sources

- Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright, Henry Yuen, "MIP* = RE", Communications of the ACM 64(11) (2021) (not read; unverified); arXiv:2001.04383v4, Section 12.2: Figure 16, Lemmas 12.3 and 12.5 and Theorem 12.6 with its proof. The arXiv listing states the paper was accepted to Annals of Mathematics (arXiv:2001.04383v4, listing read 20 December 2026).
