# Minimal realizations are exactly the canonical ones

Let $\mathbb{K}$ be a field, let $m, p \ge 0$ be integers, and let $\mathcal{A} = (\mathcal{A}_i)_{i \ge 1}$ be a Markov sequence, that is, a sequence of matrices in $\mathbb{K}^{p \times m}$. A triple $(A, B, C)$ of dimension $n \ge 0$, with $A \in \mathbb{K}^{n \times n}$, $B \in \mathbb{K}^{n \times m}$ and $C \in \mathbb{K}^{p \times n}$, is a **realization** of $\mathcal{A}$ if $\mathcal{A}_i = C A^{i-1} B$ for every $i \ge 1$ (for $n = 0$ the triple is empty and realizes only the zero sequence). Let $R(A, B)$ be the matrix with the block columns $B, AB, \dots, A^{n-1}B$, and $O(A, C)$ the matrix with the block rows $C, CA, \dots, CA^{n-1}$. A realization is **canonical** if it is controllable and observable, $\operatorname{rank} R(A, B) = n$ and $\operatorname{rank} O(A, C) = n$, and **minimal** if every realization of $\mathcal{A}$ has dimension at least $n$. Then:

1. if $\mathcal{A}$ has a realization, it has a canonical realization;
2. a realization of $\mathcal{A}$ is minimal if and only if it is canonical.

## Remarks

This is not part of the formal statement. Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$. For the discrete-time system $x^+ = A x + B u$, $y = C x$, the Markov parameters are its impulse response: the zero-state output to a unit impulse in input channel $j$ at time $0$ is the $j$-th column of $C A^{i-1} B$ at time $i$. For the continuous-time system $\dot x = A x + B u$, $y = C x$, the impulse response for $t \ge 0$ is $C e^{tA} B$ instead, and the Markov parameters are its derivatives at $t = 0$, $C A^{i-1} B = \frac{d^{i-1}}{dt^{i-1}} C e^{tA} B \big|_{t=0}$; its Taylor coefficients are $C A^{i-1} B / (i-1)!$, since $C e^{tA} B = \sum_{i \ge 1} \frac{t^{i-1}}{(i-1)!}\, C A^{i-1} B$.

## Proof sketch

The reductions of [reachable and unobservable subspaces](reachable-and-unobservable-reductions.md) turn any realization into a canonical one with the same Markov parameters, of no larger dimension, and of smaller dimension if the given one is not canonical, which proves part 1 and shows that a minimal realization is canonical. Conversely, by [the Hankel factorization](hankel-factorization-of-markov-parameters.md) a canonical realization of dimension $n$ has $\operatorname{rank} H_{n,n}(\mathcal{A}) = n$ ($H_{0,0}$ is the empty matrix, of rank $0$), while every realization of dimension $k$ forces $\operatorname{rank} H_{n,n}(\mathcal{A}) \le k$. The two linked pages are written for $\mathbb{R}$ and $\mathbb{C}$, and the second one for $m, p \ge 1$; the arguments used here hold over every field and for all $m, p \ge 0$.

The proof uses [Hankel factorization of Markov parameters](hankel-factorization-of-markov-parameters.md).

## Sources

- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Texts in Applied Mathematics 6, Springer, 1998, <http://www.sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>, Section 6.5: Definition 6.5.3, Corollary 6.5.4, Definition 6.5.9 and Theorem 27, parts 1 and 2, with its proof (pp. 284–287).
