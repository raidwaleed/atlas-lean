# Lopsided set disjointness

Let $N$ and $B$ be natural numbers and $[N] = \{1, \dots, N\}$, $[B] = \{1, \dots, B\}$. *Lopsided set disjointness* $\mathrm{LSD}_{N,B}$ is the communication problem in which Alice holds a set $S$ of exactly $N$ elements of the universe $[N] \times [B]$, Bob holds an arbitrary set $T \subseteq [N] \times [B]$, and the value is $1$ if $S \cap T = \emptyset$ and $0$ otherwise. For $N = 0$ Alice's only set is $\emptyset$, and the value is $1$. For $B = 0 < N$ Alice has no possible input.

See also [Blocked lopsided set disjointness](blocked-lopsided-set-disjointness.md), [Reduction of lopsided set disjointness to blocked instances](reduction-of-lopsided-set-disjointness-to-blocked-instances.md) and [Communication lower bound for lopsided set disjointness](lsd-tradeoff.md).

## Remarks

The source's claims beyond the statement above. Alice has $\binom{NB}{N}$ possible inputs, and Bob has $2^{NB}$. These counts are not part of the formal definition.

## Sources

- Mihai Pătraşcu, "Unifying the Landscape of Cell-Probe Lower Bounds", SIAM Journal on Computing 40(3) (2011); FOCS (2008), arXiv:1010.3783, Section 1.2.
- Peter Bro Miltersen, Noam Nisan, Shmuel Safra, Avi Wigderson, "On Data Structures and Asymmetric Communication Complexity", Journal of Computer and System Sciences 57(1) (1998).
