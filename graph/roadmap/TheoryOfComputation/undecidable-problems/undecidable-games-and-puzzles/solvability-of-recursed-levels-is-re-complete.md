# Solvability of Recursed levels is RE-complete

Whether a given level of the puzzle platform game Recursed, whose treasure chests open rooms the way function calls do, lets the player get to its crystal is RE-complete; no algorithm decides it.

**Theorem (Demaine, Kopinsky and Lynch).** The set of codes of [solvable levels of Recursed](solvable-levels-of-recursed.md) is [m-complete for the recursively enumerable sets](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md): it is recursively enumerable, and every recursively enumerable set of natural numbers many-one reduces to it. Moreover:

1. the set of solvable levels is recognizable by a multi-stack machine;
2. for every finite alphabet $\alpha$ with a primitive recursive coding of its letters by natural numbers, the modified Post correspondence problem on nonempty lists of dominoes over $\alpha$ many-one reduces to solvability of Recursed levels: some map $f$, computed on codes by a multi-stack machine, sends each nonempty list $P$ of dominoes over $\alpha$ to a level that is solvable exactly when $P$ has an [MPCP solution](../post-correspondence-problem/mpcp.md);
3. no multi-stack machine decides which levels are solvable.

## Depends on

- [Levels of Recursed](levels-of-recursed.md)
- [Solvable levels of Recursed](solvable-levels-of-recursed.md)
- [Domino (Post correspondence problem)](../post-correspondence-problem/domino.md)
- [The modified Post correspondence problem](../post-correspondence-problem/mpcp.md)
- [m-complete for the recursively enumerable sets](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-complete.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Solvable levels of Recursed are recognizable](solvable-levels-of-recursed-are-recognizable.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [The modified Post correspondence problem reduces to solvability of Recursed levels](mpcp-reduces-to-solvability-of-recursed-levels.md)
- [MPCP is undecidable](../post-correspondence-problem/exists-not-tm2-decidable-mpcp.md)
- [Decidability transfers along mapping reductions](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [The nonempty-words test is primitive recursive](../post-correspondence-problem/primrec-nonempty-words-b.md)
- [Multi-stack decidable predicates are exactly the computable predicates](../../computability/decidable-and-recognizable-predicates/tm2-decidable-iff-computable-pred.md)
- [Decidable predicates are closed under conjunction](../../computability/decidable-and-recognizable-predicates/and-3.md)

## Remarks

The source's claims beyond the statement above. The levels built by the reduction obey every constraint that the levels designed for the main game obey, the $15\times20$ room size included, and a person told which dominoes to place could in principle solve them (abstract, p. 50:1, and Section 1, p. 50:2). The level built from an instance with $k$ dominoes has a solution of length $O(L\log k)$, with $L$ the count of symbols that a solution of the instance has; combined with the usual reduction of the halting problem to the Post correspondence problem, a Turing machine with encoding size $k$, running time $T$ and space $S$ gives a level of size linear in $k$ with a solution of length $O(TS\log k)=O(T^2\log k)$; the source also states that deciding whether a level can be solved within polynomially many steps is NP-complete, and within exponentially many steps NEXPTIME-complete (Section 1, p. 50:2).

The source conjectures that the game with cauldrons but without jars is still undecidable (Conjecture 1), and that without cauldrons and jars it can be simulated by a pushdown automaton and is decidable (Conjecture 2) (Section 4, pp. 50:13–50:14).

## Expansion

A good expansion adds a page for a many-one reduction of the [halting set](../../degrees-and-hierarchies/turing-reducibility/halting-set.md) to MPCP; the source uses the standard reduction of the halting problem to the Post correspondence problem, crediting Sipser's textbook, with a forced first domino (Section 1, p. 50:2; Section 3, p. 50:6).

## Sources

- Erik D. Demaine, Justin Kopinsky and Jayson Lynch, "Recursed is not recursive: a jarring result", in *31st International Symposium on Algorithms and Computation (ISAAC 2020)*, Leibniz International Proceedings in Informatics 181, paper 50, pp. 50:1–50:15, 2020, doi:[10.4230/LIPIcs.ISAAC.2020.50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50); read in the open-access published version ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.50/LIPIcs.ISAAC.2020.50.pdf)), licensed CC BY: Theorem 3.1 and the paragraph after it, p. 50:6, with the reduction of Section 3, pp. 50:6–50:14; the abstract, p. 50:1, and Section 1, p. 50:2 (the practicality and efficiency of the reduction); Section 4, pp. 50:13–50:14 (the conjectures).
