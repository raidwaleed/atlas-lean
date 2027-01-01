# Satisfiability of converse-PDL formulas

A [converse-PDL formula](converse-pdl.md) $\varphi$ is satisfiable when there are a set of worlds $W$, a [PDL model](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/model.md) $M$ on $W$ for the same atoms and atomic actions, and a world $x\in W$ such that $\varphi$ [holds at $x$](converse-pdl-satisfaction.md) in $M$.

The model gives a relation for each atomic action, and the backward literals have the [inverse relations](converse-pdl-literal-relations.md). The relations of the atomic actions and the valuation are arbitrary. The set $W$ may be any set of one universe, which is fixed independently of the universes of the atoms and of the atomic actions; it is nonempty, since it contains $x$.

## Remarks

The formula $\bot$ is not satisfiable, since it holds at no world. This follows at once from the definition and is not part of the formal statement.

## Sources

- R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with Converse”, *IJCAR 2010*, pp. 225–239, doi:10.1007/978-3-642-14203-1_20; arXiv:1002.0172v2, <https://arxiv.org/pdf/1002.0172v2>, §2, Definition 1 (p. 2); Definition 10 (not read; unverified).
