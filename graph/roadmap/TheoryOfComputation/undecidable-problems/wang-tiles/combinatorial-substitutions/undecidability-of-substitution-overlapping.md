# Overlapping of consistent two-dimensional combinatorial substitutions is undecidable

No algorithm decides, for a given two-dimensional combinatorial substitution that is known to be consistent, whether the images of two distinct cells can overlap.

**Theorem.** There is no algorithm that, given a finite alphabet $\mathcal{A}$ and a consistent two-dimensional [combinatorial substitution](combinatorial-substitutions-and-consistency.md) $\sigma$ on $\mathcal{A}$, presented by its base patterns and its finite list of concatenation rules, decides whether $\sigma$ is overlapping, that is, whether it fails to be non-overlapping. On substitutions that are not consistent, the algorithm may behave arbitrarily, even run forever.

## Remarks

The source's claims beyond the statement above. Its proof shows that the problem is undecidable already for consistent two-dimensional domino substitutions, and the source states, without proof, that it remains undecidable for consistent domino-to-domino substitutions (Remark 3.4, p. 8). The source notes, without proof, that its undecidability proofs adapt to higher dimensions but not to dimension one (Section 3, p. 6).

## Depends on

- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Wang-tile ouroboros problem on ℤ² is undecidable](../domino-problem-on-groups/wang-tile-ouroboros-problem-is-undecidable.md), for the undecidability of the weak cycle tiling problem, as stated by Jolivet and Kari, who credit it to Kari (Section 3, p. 6).
- [The shifted-pair substitutions of a Wang tile set detect tilings of cycles](shifted-pair-substitution-of-a-wang-tile-set.md)

## Sources

- T. Jolivet and J. Kari, "Consistency of multidimensional combinatorial substitutions", *Theoretical Computer Science* 454:178–188, 2012, doi:[10.1016/j.tcs.2012.03.050](https://doi.org/10.1016/j.tcs.2012.03.050); read in arXiv:1112.1841v2 ([arXiv](https://arxiv.org/abs/1112.1841v2)), whose numbering is used: Theorem 3.3 (Section 3.2, p. 8) with its proof (p. 8), which reduces the weak cycle tiling problem (Section 3, p. 6); Remark 3.4 (p. 8); the remark on dimension (Section 3, p. 6).
- J. Kari, "Infinite snake tiling problems", in *Developments in Language Theory (DLT 2002)*, Lecture Notes in Computer Science 2450, Springer, 2003, pp. 67–77, doi:[10.1007/3-540-45005-X_6](https://doi.org/10.1007/3-540-45005-X_6), for the undecidability of the weak cycle tiling problem, as cited in the paper above (not read; unverified).
