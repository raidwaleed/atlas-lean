# Exact state cost of a marked sequence of intersections

Write $\mathrm{sc}(L)$ for the number of states in a smallest complete deterministic finite automaton (DFA) accepting a regular language $L$. Fix integers $m,r\ge 2$ and nonempty subsets $I_1,\ldots,I_r$ of $\{1,\ldots,m\}$. For regular languages $L_1,\ldots,L_m$ over a common finite alphabet $\Sigma$, put

$$B_j=\bigcap_{i\in I_j}L_i,\qquad C(L_1,\ldots,L_m)=B_1\sharp B_2\sharp\cdots\sharp B_r.$$

Here $\sharp$ is a single new letter. The words of the marked concatenation are $u_1\sharp\cdots\sharp u_r$ with $u_j\in B_j$. Each block uses distinct indices, but different blocks may use the same variable or even the same set of indices. Each occurrence of $L_i$ denotes the same language.

For every tuple of integers $n_1,\ldots,n_m\ge 1$, the result is regular and the exact worst-case state count is

$$\max_{\mathrm{sc}(L_i)=n_i\ (1\le i\le m)}\mathrm{sc}\bigl(C(L_1,\ldots,L_m)\bigr)=1+\sum_{j=1}^r\prod_{i\in I_j}n_i.$$

The maximum allows the common finite alphabet to vary with the tuple. The output DFA is complete over $\Sigma\cup\{\sharp\}$. The count includes one rejecting sink, even when all the input sizes are one.

## Depends on

- [Deterministic automata on words](../dfa.md): the transition function is total.
- [Language of a deterministic automaton](../dfa-accepts.md): acceptance includes the empty word when the initial state is accepting.
- [Regular languages](../regular-languages.md): the input languages admit finite automata.

## Proof depends on

- [Intersection by a product automaton](../dfa-intersection.md): simultaneous runs within each block.
- [Accessible separated DFAs are minimal](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/is-minimal-automaton-of-dfa-of-separated.md): minimality of the input automata and the marked witness.
- [Nerode classes bound the number of DFA states](../../automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/card-nerode-class-le-card-state.md): the lower bound for any other complete DFA of the same language.

## Expansion

Separate the upper bound for arbitrary inputs from the simultaneous witnesses for all the blocks, including repeated variables and one-state components.

## Sources

- Arto Salomaa, Kai Salomaa and Taylor J. Smith, [*Descriptional Complexity of Finite Automata – Selected Highlights*](https://doi.org/10.46298/fi.10876), *Fundamenta Informaticae* 191(3–4), 2024, paper 10876 (not read; unverified), for the state complexity upper-bound convention. The exact count is derived here.
