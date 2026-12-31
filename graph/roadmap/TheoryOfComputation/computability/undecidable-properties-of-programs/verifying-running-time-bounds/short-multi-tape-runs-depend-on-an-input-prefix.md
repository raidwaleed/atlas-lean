# The first n input letters determine a multi-tape run of at most n steps

Let $M$ be a deterministic multi-tape Turing machine in the model of [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md), with a finite nonempty input alphabet. Number the cells of its input tape so that an input of length $n$ is on the cells $0, \dots, n - 1$ and the input head starts on cell $0$. When $M$ halts on an input $w$, write $t_M(w)$ for the number of steps it makes.

Let $u$ be an input on which $M$ halts in at most $|u|$ steps. Then, for every word $v$ over the input alphabet, $M$ halts on the input $uv$ in exactly $t_M(uv) = t_M(u)$ steps, and before it halts it reads no cell of the input tape with number $|u|$ or greater.

Consequently, let $n_0 \in \mathbb{N}$ and suppose that $M$ halts in at most $n_0$ steps on every input of length $n_0$. Then $M$ halts on every longer input too, and $\max_{|w| = n} t_M(w) = \max_{|u| = n_0} t_M(u) \le n_0$ for every $n \ge n_0$.

Since every machine makes at least one step on every input, no machine satisfies these hypotheses for the empty word $u$ or for $n_0 = 0$.

## Depends on

- [Turing machines running within a time bound](turing-machines-running-within-a-time-bound.md)

## Proof depends on

None.

## Sources

- D. Gajser, "Verifying time complexity of Turing machines", *Theoretical Computer Science* 600:86–97, 2015, doi:[10.1016/j.tcs.2015.07.028](https://doi.org/10.1016/j.tcs.2015.07.028). Numbering and printed page of the version read, arXiv:1307.3648v2 (titled "Verifying Time Complexity of Deterministic Turing Machines"): the correctness argument in the proof of Lemma 3.1 (p. 5), which treats the lengths from $n_0$ on.
- Lean: two private theorems in `library/CSLibExt/Computability/Machines/Turing/TimeVerification/Prefix.lean` (this repository, built by the required checks), whose hypotheses the proof of `MultiTape.constant_of_below_threshold` there checks for multi-tape machines. `LocalStep.iterate` gives that after each of their first $|u|$ steps the runs on $uv$ and on $u$ have the same state and the same work tapes, and `LocalStep.pos_le` that after $n$ steps the input head is on a cell with number at most $n$.
