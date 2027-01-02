# Rational identifiability of the unbranched chain model from waiting times

**Setting.** A continuous-time Markov chain has $N$ unobservable states $1,\dots,N$ and one observable state $N+1$, which is entered only from state $N$ and left by a single return arc to a state $s\le N$. The waiting time $T$ from leaving $N+1$ until the next entry into $N+1$ (for example the time between transcription bursts) has a phase-type distribution when the return to $N+1$ is almost sure (assumed here; source not consulted), as it is for the strongly connected models below; otherwise $T$ can be infinite. If the generator restricted to the unobservable states is diagonalizable, for example if its eigenvalues are distinct (assumed here; source not consulted), the survival function is multi-exponential,

$$\mathbb{P}(T>t) = \sum_{j=1}^{N} A_j\, e^{\lambda_j t}, \qquad \sum_j A_j = 1,$$

with $\lambda_j$ the eigenvalues of this restricted generator (all with negative real part for ergodic models). The converse fails already for $N = 3$: a phase-type distribution with three exponentials may need more than three unobservable states. The *unbranched chain model* has forward rates $k_n^+$ ($n\to n+1$) and backward rates $k_n^-$ ($n+1\to n$) for $1\le n\le N-1$, and exit rate $k_N$ from state $N$ to $N+1$.

**Theorem.**

1. Call a model *solvable* if (i) its transition graph is strongly connected, (ii) it has exactly $2N-1$ transition rate parameters, counting the exit rate to $N+1$ but not the rate of the return arc, and (iii) the equations relating the rates to $(A_j,\lambda_j)$ have unique solutions up to discrete symmetries on an open domain of dimension $2N-1$. A solvable model necessarily returns to $s=N$. (The hypothesis matters: the chain $1\to2\to3$ with rates $a,b$ and return $3\to1$, $N=2$, has $s=1$ and $(a,b)$ determined up to swapping, but only two rates, so it is not solvable in this sense.)
2. For the unbranched chain with return to $s=N$ (assumed here; source not consulted) there is an algorithm producing rational functions $F_n^{\pm}$ with rational coefficients such that

$$k_n^{+} = F_n^{+}(A_1,\dots,A_{N-1},\lambda_1,\dots,\lambda_N), \qquad k_n^{-} = F_n^{-}(A_1,\dots,A_{N-1},\lambda_1,\dots,\lambda_N),$$

and $k_N=-\sum_jA_j\lambda_j$. So, on the open dense set where all rates are nonzero and the $\lambda_j$ are distinct, all rates $k_n^{\pm}$ and $k_N$ of the unobservable states are uniquely identifiable from the waiting-time distribution; the rate of the return arc from $N+1$ is not, since $T$ does not contain the time spent in $N+1$.
3. All solvable models generating the same phase-type distribution share the same lifetime of state $N$ (the mean duration of one visit), the same expected total time spent in state $N$ per excursion, which is $1/k_N$ with $k_N$ the rate from $N$ to $N+1$, and, if they also have the same mean sojourn time in the observable state (assumed here; source not consulted), the same stationary probability of state $N$, so the first two quantities are model-independent, and the third is once that sojourn time is fixed.

## Expansion

Vieta's formulas relate the elementary symmetric functions of the $\lambda_j$ to the coefficients of the characteristic polynomial of the restricted generator, while the amplitudes $A_j$ are determined by eigenvector components at the return state. For a chain the eigenvector components satisfy a three-term recursion, and solving the resulting triangular system alternately for $k^{-}$ and $k^{+}$ from state $N$ downwards expresses every rate as a rational function of the observables.

## Sources

- O. Radulescu, D. Grigoriev, M. Seiss, M. Douaihy, "Identifying Markov chain models from time-to-event data: an algebraic approach", *Bulletin of Mathematical Biology* 87(1) (2024), 11, Sections 2–4, Definition 4, Propositions 2, 5 and 16, Theorem 11 and Remark 12, <https://doi.org/10.1007/s11538-024-01385-y> (preprint arXiv:2311.03593).
