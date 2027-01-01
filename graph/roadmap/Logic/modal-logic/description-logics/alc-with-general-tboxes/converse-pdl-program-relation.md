# Relation denoted by a converse-PDL program

Let $M$ be a [PDL model](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/model.md) with set of worlds $W$ and a relation $R_a$ on $W$ for each atomic action $a$. A [converse-PDL program](converse-pdl-program.md) $\alpha$ denotes in $M$ the binary relation $R_\alpha$ on $W$ that it denotes, as a [PDL program over the literals](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/prog-rel.md), in the [literal model](converse-pdl-literal-relations.md) of $M$. So these relations are defined by the recursion of PDL, simultaneously with the truth of formulas, with one more case for the backward literal:

- the forward literal $a$ denotes $R_a$, and $(x,y)\in R_{a^{-}}$ exactly when $(y,x)\in R_a$;
- $(x,z)\in R_{\alpha;\beta}$ exactly when $(x,y)\in R_\alpha$ and $(y,z)\in R_\beta$ for some world $y$;
- $R_{\alpha\cup\beta}=R_\alpha\cup R_\beta$;
- $R_{\alpha^*}$ is the reflexive-transitive closure of $R_\alpha$ on $W$;
- $(x,y)\in R_{\varphi?}$ exactly when $x=y$ and $\varphi$ [holds at $x$](converse-pdl-satisfaction.md) in $M$.

## Remarks

If $R_\alpha$ is empty, then $R_{\alpha^*}$ is the identity relation on $W$. The program $\bot?$ denotes the empty relation. Both follow at once from the definition and are not part of the formal statement.

## Sources

- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, §4, Theorem 2 and the converse relation (p. 468).
- R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with Converse”, *IJCAR 2010*, pp. 225–239, doi:10.1007/978-3-642-14203-1_20; arXiv:1002.0172v2, <https://arxiv.org/pdf/1002.0172v2>, §2, Definition 1 (p. 2).
