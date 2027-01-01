# APX-hardness of the tree augmentation problem

The *tree augmentation problem* (TAP) is the [weighted tree augmentation problem](weighted-tree-augmentation.md) with all weights equal to $1$: given a finite tree $G=(V,E)$ and a finite set $L$ of links whose paths together cover $E$, find a smallest set $F\subseteq L$ whose paths cover $E$.

**Theorem.** TAP is APX-hard. In particular, if $\mathrm P\ne\mathrm{NP}$, it has no polynomial-time approximation scheme.

## Expansion

- Find a source that proves the hardness, and state the notion of reduction that it uses.

## Depends on

- [Weighted tree augmentation problem (WTAP)](weighted-tree-augmentation.md)
- [Approximation algorithms and approximation ratios](../../approximation-ratios-and-guarantees/approximation-algorithms-and-approximation-ratios.md)

## Sources

- Greg N. Frederickson, Joseph JaJa, "Approximation Algorithms for Several Graph Augmentation Problems", SIAM Journal on Computing (1981) (not read; unverified).
- Vera Traub, Rico Zenklusen, "A Better-Than-2 Approximation for Weighted Tree Augmentation", FOCS (2021), arXiv:2104.07114 (not read; unverified).
