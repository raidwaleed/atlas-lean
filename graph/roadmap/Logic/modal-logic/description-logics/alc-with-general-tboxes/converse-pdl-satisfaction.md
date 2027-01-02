# Satisfaction of converse-PDL formulas

Let $M$ be a [PDL model](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/model.md) with a relation $R_a$ for each atomic action $a$, and let $x$ be a world of $M$. A [converse-PDL formula](converse-pdl.md) holds at $x$ in $M$ when it [holds at $x$ as a PDL formula](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/sat.md) in the [literal model](converse-pdl-literal-relations.md) of $M$. So truth is defined by the recursion of PDL, simultaneously with the relations of programs:

- an atom $p$ holds at $x$ exactly when the valuation of $M$ makes $p$ true at $x$;
- $\bot$ holds at no world;
- $\varphi\to\psi$ holds at $x$ exactly when $\psi$ holds at $x$ or $\varphi$ does not;
- $[\alpha]\varphi$ holds at $x$ exactly when $\varphi$ holds at every world $y$ with $(x,y)\in R_\alpha$, where $R_\alpha$ is the [relation denoted by $\alpha$](converse-pdl-program-relation.md) in $M$.

In particular, $[a^{-}]\varphi$ holds at $x$ exactly when $\varphi$ holds at every world $y$ with $(y,x)\in R_a$.

## Remarks

If no world $y$ satisfies $(x,y)\in R_\alpha$, then $[\alpha]\varphi$ holds at $x$ for every formula $\varphi$, also for $\bot$. This follows at once from the definition and is not part of the formal statement.

## Sources

- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, §4, Theorem 2 and the converse relation (p. 468).
- R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with Converse”, *IJCAR 2010*, pp. 225–239, doi:10.1007/978-3-642-14203-1_20; arXiv:1002.0172v2, <https://arxiv.org/pdf/1002.0172v2>, §2, Definition 1 (p. 2).
