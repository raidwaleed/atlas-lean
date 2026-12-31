# Satisfiability of strategy logic on finite models is undecidable

No algorithm decides whether a strategy logic sentence holds in some finite concurrent game structure.

**Theorem (Mogavero, Murano, Perelli and Vardi).** For [strategy logic](strategy-logic.md), the satisfiability problem on finite models, whether a given SL sentence [holds in some concurrent game structure with finitely many states and actions](is-finitely-satisfiable.md), is [undecidable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Depends on

- [Strategy logic](strategy-logic.md)
- [Is Finitely Satisfiable](is-finitely-satisfiable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [ATL with strategy contexts](atl-with-strategy-contexts.md)

## Expansion

The theorem follows from Troquard and Walther's undecidability of finite satisfiability of ATL* with strategy contexts, which embeds into SL. A good expansion adds and links pages, each from a source that proves it, for:

- the undecidability of satisfiability of ATL* with strategy contexts on finite concurrent game structures, where every agent observes the whole history; the [undecidability under partial observation](atlsc-satisfiability-under-partial-observation/satisfiability-of-atlsc-over-cgsos-is-undecidable.md) allows more structures, so it does not give this directly;
- the embedding of ATL* with strategy contexts into SL, as a computable translation that preserves satisfiability on finite models.

## Sources

- F. Mogavero, A. Murano, G. Perelli and M. Y. Vardi, "Reasoning about strategies: on the satisfiability problem", *Logical Methods in Computer Science* 13(1), Paper 9, 2017, doi:10.23638/LMCS-13(1:9)2017, arXiv:1611.08541v3, <https://arxiv.org/abs/1611.08541v3>: Theorem 4.3 in Section 4.1.
