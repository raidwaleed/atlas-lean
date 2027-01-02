# The modified Post correspondence problem reduces to solvability of Recursed levels

**Lemma.** Let $\alpha$ be a finite alphabet with a primitive recursive coding of its letters by natural numbers, and write $\langle x\rangle\in\mathbb N$ for the code of a list or a level $x$. The modified Post correspondence problem on nonempty lists of dominoes over $\alpha$ is many-one reducible to solvability of Recursed levels: there are a map $f$ from nonempty finite lists of [dominoes](../post-correspondence-problem/domino.md) over $\alpha$ to [levels of Recursed](levels-of-recursed.md) and a function $F:\mathbb N\to\mathbb N$, computed by a multi-stack machine on binary representations, such that for every nonempty list $P$ the level $f(P)$ is [solvable](solvable-levels-of-recursed.md) if and only if $P$ has an [MPCP solution](../post-correspondence-problem/mpcp.md), that is, some [PCP solution](../post-correspondence-problem/pcp.md) of $P$ starts with the first domino of $P$, and $F(\langle P\rangle)=\langle f(P)\rangle$.

## Depends on

- [Levels of Recursed](levels-of-recursed.md)
- [Solvable levels of Recursed](solvable-levels-of-recursed.md)
- [Domino (Post correspondence problem)](../post-correspondence-problem/domino.md)
- [The Post correspondence problem](../post-correspondence-problem/pcp.md)
- [The modified Post correspondence problem](../post-correspondence-problem/mpcp.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Proof sketch

The source's proof (Section 3, pp. 50:6–50:14) reduces the Post correspondence problem, with a prescribed first domino, by implementing a nondeterministic algorithm: repeatedly choose a domino and push its top half onto a stack $S_A$ and its bottom half onto a stack $S_B$, then pop both stacks symbol by symbol and check that they agree and empty together. In the level, $S_A$ is the call stack of rooms entered through chests and $S_B$ is a chain of nested jars that the player carries. In the pushing phase the player selects dominoes and adds the corresponding rooms and jars; in the checking phase the player climbs back up the chests, performing for each pair of top symbols a handshake between the matching rooms of the two stacks, and gets stuck if the symbols differ. A global-lock gadget, one-time-traversal gadgets and prove and verify gadgets enforce the intended order (Lemmas 3.2 and 3.3). Only when both stacks are emptied together does the player return to the start room carrying the initial block, which is needed to jump up to the crystal; so the crystal is reachable exactly when the instance has a solution.

## Expansion

A good expansion adds pages, with the source's locators, for:

- the nondeterministic algorithm that the level makes the player carry out, with a stack $S_A$ for top words and a stack $S_B$ for bottom words (Section 3, after Theorem 3.1);
- the layout of the level: $S_A$ as the stack of rooms entered through chests, $S_B$ as a chain of nested jars, and the starting room with the crystal, the Global-Lock chest and the block held by the innermost jar (Section 3.1, Figure 2);
- the gadgets of Section 3.2: One-Way (3.2.1), Proof-of-Holding (3.2.2), One-Time-Traversal (3.2.3) with Lemma 3.2, their combination at room entrances (Figure 3), Prove–Verify with its memory room (3.2.4) with Lemma 3.3, and Global-Lock (3.2.5);
- the rooms of Section 3.3: the Domino-Choice rooms (Figure 7), the rooms $A_{ij}$ with their pushing and popping steps (Section 3.3.1, Figure 8), and the rooms $B_{ij}$ (Figure 9);
- the correctness of the reduction in both directions, which the source sketches in Sections 3.1 and 3.3.1.

## Sources

- Erik D. Demaine, Justin Kopinsky and Jayson Lynch, "Recursed is not recursive: a jarring result", in *31st International Symposium on Algorithms and Computation (ISAAC 2020)*, Leibniz International Proceedings in Informatics 181, paper 50, pp. 50:1–50:15, 2020, doi:[10.4230/LIPIcs.ISAAC.2020.50](https://doi.org/10.4230/LIPIcs.ISAAC.2020.50); read in the open-access published version ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol181-isaac2020/LIPIcs.ISAAC.2020.50/LIPIcs.ISAAC.2020.50.pdf)), licensed CC BY: Section 3, pp. 50:6–50:14: the algorithm after Theorem 3.1, Section 3.1 with Figure 2, the gadgets of Section 3.2 with Lemmas 3.2 and 3.3 and Figures 3–6, and the construction sketch of Section 3.3 with Figures 7–9 (Figure 9 on p. 50:14).
