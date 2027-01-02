# A Turing machine with final states whose halting problem is undecidable

Some Turing machine with final states has an undecidable halting problem: no algorithm decides, given an input word, whether the machine halts when started on that word.

**Theorem.** There is a [Turing machine with final states](turing-machines-with-final-states.md) $M = (Q, q_0, F, \Gamma, \beta, \delta)$, together with a primitive recursive coding of its tape alphabet $\Gamma$ by natural numbers, such that the set of finite words $w = w_0 w_1 \cdots w_{k-1}$ over $\Gamma$ on which $M$ halts, started on the tape $T_w$ with $T_w(i) = w_i$ for $0 \le i \lt k$ and $T_w(n) = \beta$ for every other $n \in \mathbb{Z}$, is not [decidable by a multi-stack machine](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), the words being coded through the coding of $\Gamma$.

## Depends on

- [Turing machines with final states](turing-machines-with-final-states.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The halting problem for single-tape machines is undecidable](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/exists-not-tm2-decidable-tm0-halts-on.md): a write-or-move machine $M$ with a finite alphabet with a primitive recursive coding and a finite closed set of states containing the start state, whose set of halting input words is not decidable.
- [Machines with final states simulate write-or-move machines](machines-with-final-states-simulate-write-or-move-machines.md): a machine with final states $M'$ over the same alphabet that halts on $T_w$ exactly when $M$ halts on $w$, so the two sets of words, with the same coding, are equal.

## Expansion

- Formalize the statement, derived here.

## Sources

- H. Cairns, "Some Halting Problems for Abelian Sandpiles Are Undecidable in Dimension Three", *SIAM Journal on Discrete Mathematics* 32(4):2636–2666, 2018, doi:[10.1137/16M1091964](https://doi.org/10.1137/16M1091964); read in arXiv:1508.00161v2: Section 3.1, p. 14, for the machine model. The theorem as stated, for one fixed machine and its input words, is derived here from the undecidability of halting for single-tape machines.
