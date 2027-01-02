# Verifying a multi-tape time bound below n+1 at some length is decidable

Let $T : \mathbb{N} \to \mathbb{R}_{\ge 0}$ satisfy $T(n_0) < n_0 + 1$ for some $n_0 \in \mathbb{N}$ (no computability or monotonicity of $T$ is assumed). Machines have a finite nonempty input alphabet. The cells of the input tape are numbered so that an input of length $n$ is on the cells $0, \dots, n - 1$, and the input head starts on cell $0$. One step is one application of the transition function.

Then the problem $\mathrm{HALT}_{T(n)}$ of [deciding whether a deterministic multi-tape Turing machine runs in time $T(n)$](turing-machines-running-within-a-time-bound.md) is decidable.

More precisely, a deterministic multi-tape Turing machine $M$ belongs to $\mathrm{HALT}_{T(n)}$ if and only if both of the following hold:

- for every $k \le n_0$, $M$ halts in at most $\lfloor T(k) \rfloor$ steps on every input of length $k$;
- the worst-case running time $T_*$ of $M$ over inputs of length $n_0$, finite by the first condition, satisfies $T_* \le \min_{n > n_0} \lfloor T(n) \rfloor$.

These conditions depend on $T$ only through the finite tuple $(n_0, \lfloor T(0) \rfloor, \dots, \lfloor T(n_0) \rfloor, \min_{n > n_0} \lfloor T(n) \rfloor)$ of natural numbers, which is hardcoded in the decider.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

- [The first n input letters determine a multi-tape run of at most n steps](short-multi-tape-runs-depend-on-an-input-prefix.md): since $\lfloor T(n_0) \rfloor \le n_0$, the first condition makes $T_*$ the worst-case running time at every length $n > n_0$ too.
- [Verifying multi-tape time bounds at finitely many input lengths is decidable](multi-tape-time-bounds-at-finitely-many-lengths-are-decidable.md): applied with $N = n_0$, $b_k = \lfloor T(k) \rfloor$ for $k < n_0$ and $b_{n_0} = \min_{n \ge n_0} \lfloor T(n) \rfloor$.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): Section 3, Lemma 3.1 and its proof (p. 5).
