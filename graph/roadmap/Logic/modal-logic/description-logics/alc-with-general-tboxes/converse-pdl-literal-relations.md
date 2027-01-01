# Relations of the literals of converse PDL

Let $M$ be a [PDL model](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/model.md) with set of worlds $W$ and a binary relation $R_a$ on $W$ for each atomic action $a$. The literals of [converse-PDL programs](converse-pdl-program.md) have these relations in $M$: the forward literal $a$ has the relation $R_a$, and the backward literal $a^{-}$ has the inverse relation $R_{a^{-}}$, that is,

$$
(x,y)\in R_{a^{-}}\quad\text{exactly when}\quad (y,x)\in R_a .
$$

These relations, with the worlds and the valuation of $M$, form a PDL model whose atomic actions are the literals. It is called the literal model of $M$ here. The model $M$ gives only the relations $R_a$; those of the backward literals are determined by them.

See [Relation denoted by a converse-PDL program](converse-pdl-program-relation.md) for the relations of compound programs.

## Remarks

The relation $R_{a^{-}}$ is empty when $R_a$ is empty, and it equals $R_a$ exactly when $R_a$ is symmetric. Both follow at once from the definition and are not part of the formal statement.

## Sources

- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, §4, Theorem 2 and the converse relation (p. 468).
- R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with Converse”, *IJCAR 2010*, pp. 225–239, doi:10.1007/978-3-642-14203-1_20; arXiv:1002.0172v2, <https://arxiv.org/pdf/1002.0172v2>, §2, Definition 1 (p. 2).
