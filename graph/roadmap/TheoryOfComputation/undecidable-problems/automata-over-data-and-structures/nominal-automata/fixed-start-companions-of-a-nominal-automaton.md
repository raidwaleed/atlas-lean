# Fixed-start companions of a nominal automaton

Let $\mathcal A=(\Sigma,Q,I,F,\delta)$ be a nondeterministic [nominal automaton](nominal-automata-and-residual-nominal-automata.md). Let $\overline Q=\{\overline q:q\in Q\}$ be a copy of $Q$ with $\pi\overline q=\overline{\pi q}$ for every finite permutation $\pi$ of the atoms, and let $\diamond$ be a letter fixed by all these permutations. The *fixed-start companions* of $\mathcal A$ are two nominal automata $\mathcal A_1$ and $\mathcal A_2$ over the alphabet $\Sigma'=\Sigma\uplus\overline Q\uplus\{\diamond\}$, with new states $s$ and $\top$ fixed by all permutations:

- $\mathcal A_1$ has the states $Q\uplus\{s\}$, the initial states $I\cup\{s\}$, the final states $F$, and the transitions of $\delta$ together with $(s,\diamond,s)$ and $(s,\overline q,q)$ for all $q\in Q$;
- $\mathcal A_2$ has the states $Q\uplus\{s,\top\}$, the initial states $\{s,\top\}$, the final states $F\cup\{\top\}$, and the transitions of $\mathcal A_1$ together with $(\top,a,\top)$ for all $a\in\Sigma$.

So the states in $I$ are initial in $\mathcal A_1$ but not in $\mathcal A_2$. Finite representations of $\mathcal A_1$ and $\mathcal A_2$ can be computed from one of $\mathcal A$.

The [anchored companions](anchored-companions-of-a-nominal-automaton.md) $\mathcal A^{\mathrm{anc}}$ and $\mathcal A^{\top}$ have instead, for each $q\in Q$, a new initial state $\underline q$ and two new letters $\underline q$ and $\overline q$. If $Q\ne\emptyset$, identifying all the states $\underline q$ with $s$ and all the letters $\underline q$ with $\diamond$ turns $\mathcal A^{\mathrm{anc}}$ into $\mathcal A_1$ and $\mathcal A^{\top}$ into $\mathcal A_2$.

## Depends on

- [Nominal automata and residual nominal automata](nominal-automata-and-residual-nominal-automata.md)

## Proof depends on

None.

## Sources

- J. Moerman and M. Sammartino, "Residuality and learning for nondeterministic nominal automata", *Logical Methods in Computer Science* 18(1), paper 29, 2022, doi:10.46298/lmcs-18(1:29)2022; in the numbering of arXiv:1910.11666v7, Construction 5.2 (not read; unverified), for the idea of adding letters that lead to each state.
- The two automata above are defined here, and the statements about them are derived here.
