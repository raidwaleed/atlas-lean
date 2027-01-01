# Converse-PDL formulas

Let a set of propositional atoms and a set of atomic actions be given; both are arbitrary. The formulas of converse propositional dynamic logic (CPDL) are the [PDL formulas](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/formula.md) over the same atoms in which the atomic programs are literals: an atomic action $a$ gives the atomic program $a$ and its converse $a^{-}$. So a formula is an atom $p$, falsity $\bot$, an implication $\varphi\to\psi$ of formulas, or a box $[\alpha]\varphi$ of a [converse-PDL program](converse-pdl-program.md) $\alpha$ and a formula $\varphi$. Formulas and programs are defined by simultaneous induction.

See [Satisfaction of converse-PDL formulas](converse-pdl-satisfaction.md) for truth at a world, and [Possibility in PDL](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/dia.md) for the diamond $\langle\alpha\rangle\varphi$.

## Sources

- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, §4, Theorem 2 and the converse relation (p. 468); the discussion preceding Proposition 4 restricts converse to atoms (p. 469).
- R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with Converse”, *IJCAR 2010*, pp. 225–239, doi:10.1007/978-3-642-14203-1_20; read as arXiv:1002.0172v2, <https://arxiv.org/pdf/1002.0172v2>, §2, Definition 1 (p. 2). The source takes diamonds and some Boolean connectives as primitive; here they are expressed using the linked PDL syntax.
