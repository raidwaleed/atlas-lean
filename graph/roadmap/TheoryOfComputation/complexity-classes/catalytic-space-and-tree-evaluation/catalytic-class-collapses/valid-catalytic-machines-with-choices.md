# Valid catalytic machines with nondeterministic or random choices

Let $s,c:\mathbb{N}\to\mathbb{N}$. A catalytic Turing machine with choices is a deterministic Turing machine with finitely many states whose tape cells hold a bit or a blank. Besides a read-only input tape and a write-only output tape it has a read-write work tape, a read-write catalytic tape and a choice tape. On inputs of length $n$ its free space is $s=s(n)$ and its catalytic space is $c=c(n)$. Free space counts only work-tape cells.

For an input $x\in\{0,1\}^n$, a string $\tau\in\{0,1\}^{c}$ and a bit string $\rho$, the run of the machine on $x$ from $\tau$ with choices $\rho$ starts in the start state with the input head at the start of $x$, an empty output, the strings $0^{s}$, $\tau$ and $\rho$ on the work tape, the catalytic tape and the choice tape, each written from cell $0$ on with blanks in all other cells, and the heads of these three tapes on cell $0$. A halted machine stays as it is.

The machine is **valid** with free space $s$ and catalytic space $c$ when $c(n)\le 2^{s(n)}$ for every $n\ge0$ and, for every $n\ge0$, every input $x\in\{0,1\}^n$, every initial catalytic content $\tau\in\{0,1\}^{c(n)}$ and **every** infinite sequence of choices $\omega_0,\omega_1,\omega_2,\dots$ in $\{0,1\}$, there is a number $T\ge0$ such that the run on $x$ from $\tau$ with choices $\omega_0\omega_1\cdots\omega_T$ satisfies the following conditions.

- After $T$ steps the machine has halted and the catalytic tape is again equal to $\tau$, with blanks in all other cells.
- After every number of steps, the work tape holds a string of $s(n)$ bits in the cells $0,\dots,s(n)-1$ and blanks in all other cells, and its head is between cell $-1$ and cell $s(n)$, both included.
- After every number of steps, the catalytic tape holds a string of $c(n)$ bits in the cells $0,\dots,c(n)-1$ and blanks in all other cells, and its head is between cell $-1$ and cell $c(n)$, both included.
- The choices are read one way from a read-only tape: the choice tape never changes and its head never moves to the left.

See [Nondeterministic catalytic computation of a Boolean function](nondeterministic-catalytic-computation.md), [Co-nondeterministic catalytic computation of a Boolean function](co-nondeterministic-catalytic-computation.md), [Bounded-error catalytic computation of a Boolean function](bounded-error-catalytic-computation.md), [Unbounded-error catalytic computation of a Boolean function](unbounded-error-catalytic-computation.md) and [Zero-error catalytic computation of a Boolean function](zero-error-catalytic-computation.md) for five ways in which a valid machine computes a Boolean function.

See [Deterministic catalytic space (CSPACE)](../catalytic-randomness-and-time/cspace.md) for the classes of problems decided by catalytic machines without choices.

## Remarks

The source's claims beyond the statement above.

Restoration is required with certainty on every computation path, not merely with high probability.

Equivalently, instead of reading its choices from a choice tape, the machine has, at every step, two (not necessarily distinct) transitions, the $0$-choice and the $1$-choice.

These remarks are not part of the formal statement.

## Sources

- Michal Koucký, Ian Mertz, Edward Pyne and Sasha Sami, "Collapsing Catalytic Classes", FOCS (2025), arXiv:2504.08444, ECCC TR25-019.
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, "The Structure of Catalytic Space: Capturing Randomness and Time via Compression", STOC (2025), ECCC TR24-106.
- Harry Buhrman, Michal Koucký, Bruno Loff and Florian Speelman, "Catalytic Space: Non-determinism and Hierarchy", Theory of Computing Systems 62(1) (2018).
- Samir Datta, Chetan Gupta, Rahul Jain, Vimal Raj Sharma and Raghunath Tewari, "Randomized and Symmetric Catalytic Computation", CSR (2020), ECCC TR20-024.
