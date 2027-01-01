# Strict threshold emptiness for probabilistic finite automata

Let $M$ be a probabilistic finite automaton with alphabet $\Sigma$, finite state set $Q$, start state $s\in Q$, and a single accepting state $f\in Q$; the definition allows any set $\Sigma$, finite or not. For each $a\in\Sigma$, the transition matrix $P_a$ has nonnegative rational entries indexed by $Q\times Q$, each row sums to $1$, and $P_a(f,f)=1$. For a word $w=a_1\cdots a_n$ of length $n\ge 0$ over $\Sigma$, its acceptance probability is $p_M(w)=(P_{a_1}\cdots P_{a_n})_{s,f}$, with the identity matrix as the empty product.

Let $\lambda$ be a rational threshold. **Strict threshold emptiness** holds for $M$ and $\lambda$ when the strict cut-point language $\{w\in\Sigma^*:p_M(w)>\lambda\}$ is empty, where $\Sigma^*$ includes all finite words over $\Sigma$, including the empty word. The decision problem asks whether this holds.

See [Probabilistic automata and cut-point languages](../../../TheoryOfComputation/automata-and-formal-languages/tree-weighted-and-data-automata/weighted-automata-and-rational-series/part-01/probabilistic-automata-and-cut-point-languages.md) for automata with a set of accepting states.

## Remarks

The source's claims beyond the statement above. The input of the decision problem is $\lambda$ and an automaton $M$ with a finite alphabet. In string-existence form, the question is whether the strict cut-point language is nonempty.

## Sources

- O. Madani, S. Hanks, and A. Condon, "On the Undecidability of Probabilistic Planning and Infinite-Horizon Partially Observable Markov Decision Problems", AAAI (1999), §2, automaton and word-acceptance definitions preceding Definition 1, and Definition 1. <https://cdn.aaai.org/AAAI/1999/AAAI99-077.pdf>
