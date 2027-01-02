# Safety properties given by LTL formulas are accepted by safety automata

**Theorem (as stated by Beutner, Carral, Finkbeiner, Hofmann and Krötzsch, who credit it to Kupferman and Vardi).** Let $\mathrm{AP}$ be a finite set of atomic propositions and let $\phi$ be an [LTL formula](../../linear-temporal-logic/formula.md) over $\mathrm{AP}$ whose set of satisfying traces is a [safety property](temporal-safety-hyperltl-formulas.md). Then some [safety automaton](../../../../TheoryOfComputation/omega-automata-and-games/parity-game-algorithms/accepts-iff.md) over $2^{\mathrm{AP}}$ with a single initial state $q_0$ and no rejecting states accepts exactly the traces that [satisfy](../../linear-temporal-logic/satisfies.md) $\phi$.

## Depends on

- [Formulas of linear temporal logic](../../linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../linear-temporal-logic/satisfies.md)
- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [Safety automaton acceptance](../../../../TheoryOfComputation/omega-automata-and-games/parity-game-algorithms/accepts-iff.md)

## Proof depends on

None.

## Expansion

The source states this fact without proof and cites Kupferman and Vardi, *Model checking of safety properties*, CAV 1999, LNCS 1633, doi:10.1007/3-540-48683-6_17, its reference [30] (not read; unverified). A good expansion reads that paper and links pages for the construction of the automaton from the formula, including that the automaton can be computed from $\phi$, which the [first-order translation](first-order-sentences-for-temporally-safe-hyperltl.md) uses.

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, *Deciding hyperproperties combined with functional specifications*, 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), ACM, 2022, Article 56, doi:10.1145/3531130.3533369 (not read; unverified), read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1> (CC BY 4.0): §3.2, Definition 3.8 and the sentence after it, p. 6 of the arXiv PDF; Definition 2.1, p. 3 (safety properties). Definition 3.8's safety automata are the safety automata of Safety automaton acceptance with one initial state and no rejecting states. The source states the fact for every safety trace property; the page reads the property as given by an LTL formula, as its use in the proof of Proposition 3.9 does.
