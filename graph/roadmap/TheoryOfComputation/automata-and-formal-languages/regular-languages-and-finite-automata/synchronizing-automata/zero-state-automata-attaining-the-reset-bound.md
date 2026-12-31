# Automata with a zero state attaining the reset bound

For $n\ge1$ let $\mathcal Z_n$ be the total deterministic automaton with states $0,1,\dots,n-1$ and the following $n-1$ letters:

- if $n\ge2$, a letter $a$ with $1\cdot a=0$ that fixes every other state;
- for each $i$ with $1\le i\le n-2$, a letter $s_i$ that exchanges $i$ and $i+1$ and fixes every other state.

Every letter fixes $0$, so $0$ is a zero state. The automaton $\mathcal Z_n$ is [synchronizing](synchronizing-automata-and-reset-words.md), and its [reset threshold](reset-threshold.md) is exactly

$$
\frac{n(n-1)}{2}.
$$

A shortest reset word is $w_1w_2\cdots w_{n-1}$, where $w_k=s_{k-1}s_{k-2}\cdots s_1a$ has length $k$ and $w_1=a$. For $n=1$ there are no letters, and the empty word is a reset word.

So the bound for [automata with a zero state](reset-threshold-with-a-zero-state.md) is attained for every $n$. The number of letters of $\mathcal Z_n$ grows with $n$.

## Depends on

- [Synchronizing automata and reset words](synchronizing-automata-and-reset-words.md)
- [Reset threshold](reset-threshold.md)

## Proof depends on

None.

## Sources

- That the bound is attained is known; this family and its proof are written out here. M. V. Volkov, "List of results on the Černý conjecture and reset thresholds for synchronizing automata", arXiv:2508.15655v4, January 2026, <https://arxiv.org/abs/2508.15655v4>, Section 2 (not read; unverified), is cited as background on classes of automata.
