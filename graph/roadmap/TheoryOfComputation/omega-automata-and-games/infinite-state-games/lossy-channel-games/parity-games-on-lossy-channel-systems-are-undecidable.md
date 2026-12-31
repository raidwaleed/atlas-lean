# Parity games on lossy channel systems are undecidable

No algorithm decides whether the player with incomplete information wins a parity game on a lossy channel system with an observation-based strategy.

**Theorem (Dimitrova and Finkbeiner).** For [lossy channel games under incomplete information](lossy-channel-games-under-incomplete-information.md), the solving problem for parity games is [undecidable](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The input is a lossy channel system that is partially specified, a set of observable channels and a visible priority function.

## Depends on

- [Lossy channel games under incomplete information](lossy-channel-games-under-incomplete-information.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Weak parity games on lossy channel systems are undecidable](weak-parity-games-on-lossy-channel-systems-are-undecidable.md)

## Expansion

A good expansion adds and links a page, from a source that proves it, for the step from weak parity games to parity games (p. 51): a computable map from weak parity games to parity games that preserves whether player $\exists$ has an observation-based winning strategy. A priority can depend on the first letters of the observable channels and not only on the location of process $0$, so the page should say how the least priority met so far is kept, and why this leaves a lossy channel game in which player $\exists$ learns nothing more.

## Sources

- Rayna Dimitrova and Bernd Finkbeiner, "Lossy Channel Games under Incomplete Information", in *Proceedings of the 1st International Workshop on Strategic Reasoning (SR 2013)*, Electronic Proceedings in Theoretical Computer Science 112, 2013, pp. 43–51, doi:[10.4204/EPTCS.112.9](https://doi.org/10.4204/EPTCS.112.9), arXiv:1303.0790v1 ([arXiv](https://arxiv.org/abs/1303.0790v1)): Section 3, the step from weak parity games to parity games (p. 51).
