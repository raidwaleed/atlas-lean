# A nested data class memory automaton of level two for a two-counter machine

Let $\mathcal M=(P,p_0,\Delta)$ be a [two-counter machine](../../../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md), not necessarily deterministic, and let $H\subseteq P$. For a state $p$ let $N(p)$ be the set of the transitions of $\mathcal M$ that leave $p$, together with the symbol $e$ if $p\in H$. The following [nested data class memory automaton](nested-data-class-memory-automaton.md) $\mathcal A$ of level $2$ over an alphabet with one letter is computed from $\mathcal M$ and $H$.

**States.** The states are $s_1$, $s_2$, $e$, all transitions $t\in\Delta$, and a second copy $t^\circ$ of every transition $t$ with the instruction $\mathrm{zero}(1)$ or $\mathrm{zero}(2)$. The initial state is $s_1$, and $e$ is the only globally accepting state. All states are locally accepting except the transitions with the instruction $\mathrm{inc}(1)$ or $\mathrm{inc}(2)$.

For $j=1,2$ let $I_j$ be the set of the transitions with the instruction $\mathrm{inc}(j)$. Let $R_j$ consist of $s_j$, of the transitions with the instruction $\mathrm{inc}(j)$ or $\mathrm{dec}(j)$, and of the copies $t^\circ$ of the transitions with the instruction $\mathrm{zero}(j)$.

**Moves.** Each line gives the state, the data value that may be read, and the possible next states.

- $s_1$: a root with memory $\bot$; next $s_2$.
- $s_2$: a root with memory $\bot$; next any element of $N(p_0)$.
- $t=(p,\mathrm{inc}(j),p')$: a value of level $2$ with memory $\bot$ whose parent has a memory in $R_j$; next any element of $N(p')$.
- $t=(p,\mathrm{dec}(j),p')$: a value of level $2$ with a memory in $I_j$ whose parent has a memory in $R_j$; next any element of $N(p')$.
- $t=(p,\mathrm{zero}(j),p')$: a root with a memory in $R_j$; next $t^\circ$.
- $t^\circ$ with $t=(p,\mathrm{zero}(j),p')$: a root with memory $\bot$; next any element of $N(p')$.
- $e$: a value of level $2$ with a memory in $I_1\cup I_2$ whose parent has a memory in $R_1\cup R_2\cup\{e\}$; next $e$.

**Statement.** Call a value of level $2$ *live* if its memory is in $I_1\cup I_2$.

1. *(Invariant.)* Consider a run of $\mathcal A$, and a configuration in it whose state is in $\Delta$, or is $e$ for the first time. For $j=1,2$ exactly one root $r_j$ has a memory in $R_j$. Let $c_j$ be the number of the live children of $r_j$. The move from a state $t$ with the instruction $\mathrm{inc}(j)$ raises $c_j$ by $1$, and the move from one with $\mathrm{dec}(j)$ lowers it by $1$. The two moves from $t$ with $\mathrm{zero}(j)$ and from $t^\circ$ replace $r_j$ by a root without live children, and the memories of the old root $r_j$ and of its children do not change in the rest of the run. The other number does not change.
2. $\mathcal A$ accepts some data word if and only if $\mathcal M$ has a finite sequence of configurations, each one a successor of the one before it, that starts at $(p_0,0,0)$ and ends in a configuration with a state in $H$.

A zero test is not checked when it is made. If the counter is positive, then a live value is left below the old root for ever, and its memory is not locally accepting. So the run is not accepting.

## Depends on

- [Nested data class memory automaton](nested-data-class-memory-automaton.md)
- [Two-counter machines with increment, decrement and zero-test transitions](../../../../../equivalence-of-models/counter-machines/two-counter-machines-with-zero-test-transitions.md)

## Proof depends on

None.

## Expansion

Compare the automaton with the reduction in the article cited below.

## Sources

- C. Cotton-Barratt, A. S. Murawski and C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA 2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015, doi:10.1007/978-3-319-15579-1_14, Theorem 9: background, for the undecidability of emptiness.
- The automaton and the statement are derived here.
