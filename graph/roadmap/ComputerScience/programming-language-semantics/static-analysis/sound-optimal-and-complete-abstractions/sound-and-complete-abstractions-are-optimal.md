# Optimality and existence of sound and complete abstractions

Let $L_1,L_2,L'_1,L'_2$ be complete lattices. Take Galois connections $\alpha\dashv\gamma$ between $L_1$ and $L_2$, and $\alpha'\dashv\gamma'$ between $L'_1$ and $L'_2$, with the left adjoints going from the first lattice of each pair to the second. Let $c:L_1\to L'_1$ be monotone.

A monotone map $a:L_2\to L'_2$ is [sound and complete](sound-optimal-and-complete-abstractions.md) for $c$ when $a\circ\alpha=\alpha'\circ c$. Write $b=\alpha'\circ c\circ\gamma$ for the optimal abstraction of $c$.

1. If the first connection is a Galois insertion, so $\alpha\circ\gamma=\mathrm{id}_{L_2}$, every sound and complete abstraction of $c$ equals $b$.
2. Without the insertion assumption, a sound and complete abstraction of $c$ exists if and only if $b$ is sound and complete.

## Proof sketch

Given a sound and complete $a$, compose its defining equation on the right with $\gamma$. This gives $a\circ\alpha\circ\gamma=b$, which proves the first claim under the insertion assumption.

For the second claim, the adjunction alone gives $\alpha\circ\gamma\circ\alpha=\alpha$. Thus $b\circ\alpha=a\circ\alpha\circ\gamma\circ\alpha=a\circ\alpha=\alpha'\circ c$. Conversely, if $b$ is sound and complete, take $a=b$.

## Remarks

The following example is separate from the two claims. Take $L_1=L'_1$ to be a one-point lattice and $L_2=L'_2$ to be the chain $0 < 1$. Let both left adjoints take the value $0$ and both right adjoints be the unique map to $L_1$. With $c$ and $a$ the respective identities, the defining equation holds, but $a(1)=1$ and $b(1)=0$. Thus the first claim can fail without the insertion.

For the converse and the possibility of nonexistence, see [addition in sign analysis](optimal-but-incomplete-addition-in-sign-analysis.md).

## Sources

- A. Møller and M. I. Schwartzbach, *Static Program Analysis*, lecture notes, Aarhus University, version of October 15, 2026, <https://cs.au.dk/~amoeller/spa/>: Section 12.2 (the remark that $\alpha \circ \gamma$ is in many cases the identity function, and Exercise 12.14 for sign analysis); Section 12.5, Exercise 12.46 (sound and complete implies optimal, but not conversely, compare Exercises 12.36 and 12.43) and Exercise 12.47 (a sound and complete abstraction exists if and only if the optimal abstraction is sound and complete). The exercises are stated for Galois connections; the hypothesis $\alpha \circ \gamma = \mathrm{id}$ in part 1, the proofs and the counterexample above are written out here.
