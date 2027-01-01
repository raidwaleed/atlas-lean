# Converse-PDL programs

Let a set of propositional atoms and a set of atomic actions be given; both are arbitrary. The programs of converse propositional dynamic logic are the [PDL programs](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/program.md) over the same atoms in which the atomic programs are literals. Each atomic action $a$ has two literals, the forward literal $a$ and the backward literal $a^{-}$, called the converse of $a$; all literals are distinct symbols. Sequential compositions $\alpha;\beta$, choices $\alpha\cup\beta$, iterations $\alpha^*$ and tests $\varphi?$ of a [converse-PDL formula](converse-pdl.md) $\varphi$ are formed as in PDL. Programs and formulas are defined by simultaneous induction. Only atomic actions have a converse: there is no converse operation on compound programs.

See [Relation denoted by a converse-PDL program](converse-pdl-program-relation.md) for the meaning of a program in a model.

## Remarks

If there are no atomic actions, then there are no literals, and every program is built from tests. This follows at once from the definition and is not part of the formal statement.

## Sources

- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, the discussion preceding Proposition 4, which restricts converse to atoms (p. 469).
- R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with Converse”, *IJCAR 2010*, pp. 225–239, doi:10.1007/978-3-642-14203-1_20; arXiv:1002.0172v2, <https://arxiv.org/pdf/1002.0172v2>, §2, Definition 1 (p. 2).
