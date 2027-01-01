# Zero-error catalytic computation of a Boolean function

Let $M$ be a [valid catalytic machine with choices](valid-catalytic-machines-with-choices.md), with free space $s=s(n)$ and catalytic space $c=c(n)$, and let $f:\{0,1\}^*\to\{0,1\}$ be a Boolean function. The machine $M$ computes $f$ **with zero error** when, for every $n\ge0$, every input $x\in\{0,1\}^n$ and every initial catalytic content $\tau\in\{0,1\}^{c(n)}$, there is a number $T\ge0$ with the following properties. For $\rho\in\{0,1\}^{T+1}$ consider the run of $M$ on $x$ from $\tau$ with $0^{s(n)}$ on the work tape and the choices $\rho$ on the choice tape, and let $M_T(x,\tau,\rho)$ be its output after $T$ steps.

- For every $\rho\in\{0,1\}^{T+1}$ this run has halted after $T$ steps, and its output is the single bit $f(x)$ or empty. The empty output stands for the special symbol $\bot$.
- The output is $\bot$ for at most half of the strings $\rho$:

$$
\#\{\rho\in\{0,1\}^{T+1}:M_T(x,\tau,\rho)=\bot\}\ \le\ \tfrac12\cdot 2^{T+1}.
$$

Thus, for each $x$ and each $\tau$, the output is always $f(x)$ or $\bot$, and $\bot$ appears with probability at most $1/2$ over uniformly random choices.

See [Bounded-error catalytic computation of a Boolean function](bounded-error-catalytic-computation.md) and [Unbounded-error catalytic computation of a Boolean function](unbounded-error-catalytic-computation.md) for two other conditions on the error.

See [Nondeterministic, bounded-error, unbounded-error and zero-error catalytic space classes](catalytic-resource-classes.md) for the classes of languages defined in this way.

## Sources

- Michal Koucký, Ian Mertz, Edward Pyne and Sasha Sami, "Collapsing Catalytic Classes", FOCS (2025), arXiv:2504.08444, ECCC TR25-019.
- James Cook, Jiatu Li, Ian Mertz and Edward Pyne, "The Structure of Catalytic Space: Capturing Randomness and Time via Compression", STOC (2025), ECCC TR24-106.
- Samir Datta, Chetan Gupta, Rahul Jain, Vimal Raj Sharma and Raghunath Tewari, "Randomized and Symmetric Catalytic Computation", CSR (2020), ECCC TR20-024.
