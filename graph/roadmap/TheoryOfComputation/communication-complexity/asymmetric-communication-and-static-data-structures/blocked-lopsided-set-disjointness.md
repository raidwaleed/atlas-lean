# Blocked lopsided set disjointness

Let $N$ and $B$ be natural numbers and $[N] = \{1, \dots, N\}$, $[B] = \{1, \dots, B\}$. *Blocked lopsided set disjointness*, or *blocked* $\mathrm{LSD}_{N,B}$, is the restriction of [lopsided set disjointness](lopsided-set-disjointness.md) $\mathrm{LSD}_{N,B}$ to the sets $S$ that contain exactly one element of each of the $N$ blocks $\{i\} \times [B]$, $i \in [N]$. So Alice holds such a set $S$, Bob holds an arbitrary set $T \subseteq [N] \times [B]$, and the value is $1$ if $S \cap T = \emptyset$ and $0$ otherwise. For $N = 0$ Alice's only set is $\emptyset$, and the value is $1$. For $B = 0 < N$ Alice has no possible input.

See also [Reduction of lopsided set disjointness to blocked instances](reduction-of-lopsided-set-disjointness-to-blocked-instances.md).

## Remarks

The source's claims beyond the statement above. For $B \ge 1$ Alice has $B^N$ possible inputs, which is $N \log_2 B$ bits, and Bob has $2^{NB}$, which is $NB$ bits. These counts are not part of the formal definition.

## Sources

- Mihai Pătraşcu, "Unifying the Landscape of Cell-Probe Lower Bounds", SIAM Journal on Computing 40(3) (2011); FOCS (2008), arXiv:1010.3783, Section 3.
