# Ground graph of a Markov logic network

Let $L$ be a [Markov logic network](markov-logic-network.md) with domain $C$ and formulas $F_i$ with $k_i$ free variables, where $i$ ranges over the finite index set $I$. A *ground atom* is a predicate of $L$ applied to a tuple of constants of the length given by its arity.

For $i\in I$ and a tuple $c\in C^{k_i}$, replace the free variables of $F_i$ by the entries of $c$. An atom under quantifiers counts with every choice of constants of $C$ for its bound variables, and equalities contribute no atom. The ground atoms obtained in this way are said to *occur* in the grounding of $F_i$ by $c$.

The *ground graph* of $L$ has the ground atoms as vertices. Two distinct ground atoms are adjacent when they occur together in the grounding of $F_i$ by $c$ for some $i\in I$ and some $c\in C^{k_i}$.

See [World probability in a Markov logic network](world-probability-in-a-markov-logic-network.md) for the distribution on possible worlds, and [Finite relational Markov logic networks](gibbs-factorization-probability.md) for its Gibbs factorization over the cliques of this graph.

## Remarks

The *ground Markov network* $M_{L,C}$ consists of this graph, with one binary variable for each vertex, equal to $1$ when the atom is true, and one feature for each grounding of each $F_i$, equal to $1$ when the ground formula is true and $0$ otherwise, with weight $w_i$, the log-weight of $F_i$. This is not part of the definition.

The ground atoms that occur in one grounding of a formula are pairwise adjacent, so they form a clique. The [probability of a world](world-probability-in-a-markov-logic-network.md) is a normalized product over the groundings of all formulas, in which a grounding of $F_i$ contributes the factor $e^{w_i}$ if it is true and $1$ if it is false. Each factor depends only on the atoms of one of these cliques. This is not part of the definition.

## Sources

- Richardson and Domingos, “Markov Logic Networks”, *Machine Learning* 62 (2006), Definition 4.1 (node-and-feature construction).
