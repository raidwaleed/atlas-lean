# Equisatisfiable first-order sentences for temporally safe HyperLTL

Each formula is over a finite set $\mathrm{AP}$ of atomic propositions taken from a fixed countably infinite supply, and $\mathrm{AP}$ is given as part of the input. Instances, each a formula together with its set $\mathrm{AP}$, and two-sorted first-order sentences are coded as natural numbers by codings computable in both directions, and computing $\Theta$ refers to these codes.

**Lemma (Beutner, Carral, Finkbeiner, Hofmann and Krötzsch).** From every closed [temporal safety HyperLTL formula](temporal-safety-hyperltl-formulas.md) $\varphi = Q_1\pi_1 \dots Q_n\pi_n.\,\phi$ one can compute a sentence $\Theta$ of two-sorted [first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md) such that $\Theta$ has a model, that is, some structure for its two-sorted vocabulary with both carriers nonempty makes $\Theta$ true, exactly when some nonempty set of traces [satisfies](../hyperltl.md) $\varphi$.

The two sorts are a sort of traces and a sort of time points. $\Theta$'s vocabulary is finite: it consists of a constant for the initial time point, a binary successor relation on time points, for each atomic proposition $a \in \mathrm{AP}$ a binary relation $P_a$ between traces and time points, and, for each state $q$ of a [safety automaton](../../../../TheoryOfComputation/omega-automata-and-games/parity-game-algorithms/accepts-iff.md) $\mathcal A_\phi$ over the alphabet $2^{\mathrm{AP}_{\pi_1} \cup \dots \cup \mathrm{AP}_{\pi_n}}$, with a single initial state and no rejecting states, that accepts exactly the words satisfying $\phi$ read as an LTL formula over $\mathrm{AP}_{\pi_1} \cup \dots \cup \mathrm{AP}_{\pi_n}$, an $(n + 1)$-ary relation $\mathrm{State}_q$ on $n$ traces and a time point. The sentence $\Theta$ begins with the trace quantifiers $Q_1 x_1 \dots Q_n x_n$ of the prefix of $\varphi$.

## Depends on

- [HyperLTL](../hyperltl.md)
- [Temporal safety HyperLTL formulas](temporal-safety-hyperltl-formulas.md)
- [Safety automaton acceptance](../../../../TheoryOfComputation/omega-automata-and-games/parity-game-algorithms/accepts-iff.md)
- [Background theories in typed first-order logic](../../../first-order-logic/background-theories-in-typed-first-order-logic.md)
- [Formulas of linear temporal logic](../../linear-temporal-logic/formula.md)
- [Satisfaction of LTL formulas on ω-words](../../linear-temporal-logic/satisfies.md)

## Proof depends on

- [Safety properties given by LTL formulas are accepted by safety automata](ltl-safety-properties-have-safety-automata.md)

## Sources

- R. Beutner, D. Carral, B. Finkbeiner, J. Hofmann and M. Krötzsch, *Deciding hyperproperties combined with functional specifications*, 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022), ACM, 2022, Article 56, doi:10.1145/3531130.3533369 (not read; unverified), read as arXiv:2205.15138v1, <https://arxiv.org/abs/2205.15138v1> (CC BY 4.0): the proof of Proposition 3.9, p. 6, and its completion in Appendix A, p. 15 of the arXiv PDF. The source fixes a finite set of atomic propositions (p. 3), while its proof of Lemma 3.10 (p. 15) uses one proposition for each state and each tape symbol of the machine; the page follows the proof, with propositions from a countably infinite supply.
