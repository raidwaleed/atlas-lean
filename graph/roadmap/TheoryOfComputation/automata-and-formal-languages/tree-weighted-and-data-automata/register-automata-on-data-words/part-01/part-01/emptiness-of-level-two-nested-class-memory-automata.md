# Emptiness of nested data class memory automata of level two is undecidable

No algorithm decides, given a
[nested data class memory automaton](nested-data-class-memory-automaton.md) $\mathcal{A}$ over a nested data set of
level $2$, whether $\mathcal{A}$ accepts some data word. This holds already for automata over an alphabet with one
letter.

What changes if every state is locally accepting? Compare the [emptiness problem for the weak model](emptiness-of-weak-nested-class-memory-automata.md).

## Remarks

The source's claims beyond the statement above. Level-$1$ nested data class memory automata are ordinary class memory automata, whose emptiness is decidable, being equivalent to reachability in Petri nets (Cotton-Barratt, Murawski and Ong, Section 2) (not read; unverified).

## Proof sketch

The source's proof (Cotton-Barratt, Murawski and Ong, Example 8 and Theorem 9) (not read; unverified) takes another way than the reduction from two-counter machines used here. It encodes reachability in Petri nets with reset arcs, which is undecidable (Araki and Kasami). Tokens are encoded by data values whose remembered state records their location: each place has a level-$1$ data value acting as a bag, and its tokens are level-$2$ data values nested under it. A reset arc is simulated by moving the place's current level-$1$ data value to a dead state, from which neither it nor its children move again, and continuing with a fresh level-$1$ data value for the place.

## Expansion

The automaton that simulates a two-counter machine has a page, listed under Proof depends on, with the invariant that relates
the counters to the numbers of data values with a given memory. It remains to compare the statement with Theorem 9 of the
source.

## Depends on

- [Nested data class memory automaton](nested-data-class-memory-automaton.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [A nested data class memory automaton of level two for a two-counter machine](nested-automaton-of-level-two-for-a-two-counter-machine.md)
- [Two-counter machines are universal](../../../../../equivalence-of-models/counter-machines/two-counter-machines-are-universal.md), for the
  undecidability of the halting problem of two-counter machines started with zero counters

## Sources

- The result is derived here by a reduction from two-counter machines. C. Cotton-Barratt, A. S. Murawski and
  C.-H. L. Ong, "Weak and Nested Class Memory Automata", in *Language and Automata Theory and Applications (LATA
  2015)*, Lecture Notes in Computer Science 8977, pp. 188–199, 2015,
  doi:[10.1007/978-3-319-15579-1_14](https://doi.org/10.1007/978-3-319-15579-1_14), Theorem 9, state it for nested data
  class memory automata (not read; unverified).
