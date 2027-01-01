# Interval boundedness is strongly Weihrauch equivalent to interval choice

For real numbers $a\le b$, a *left name* of $a$ lists rationals $(q_n)_{n\in\mathbb N}$
with $\sup_n q_n=a$. A *right name* of $b$ lists rationals $(r_n)_{n\in\mathbb N}$
with $\inf_n r_n=b$. Use a fixed effective coding of rationals and the product
representation for the pair of names.

The interval boundedness problem $\mathrm B_I$ takes $a$ by a left name and $b$ by
a right name and returns any $x\in[a,b]$ by a Cauchy name. Write $\mathrm B_I'$ for
its restriction to $0<a\le b<1$. Neither problem excludes $a=b$.

Let $\mathrm C_I$ choose a point of a nonempty closed subinterval of $[0,1]$ given
by negative information. In the strong Weihrauch degrees,

$$
\mathrm B_I' \equiv_{sW} \mathrm B_I \equiv_{sW} \mathrm C_I.
$$

## Depends on

- [Represented space](represented-space.md)
- [Solving a multivalued problem](solving-a-multivalued-problem.md)
- [Product of representations](product-representation.md)
- [Cauchy representation](cauchy-representation.md)
- [Closed choice and interval choice](closed-choice-and-interval-choice.md)
- [Weihrauch reducibility](weihrauch-reducibility-of-problems.md)

## Proof depends on

- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)

## Sources

- [V. Brattka and G. Gherardi, *Effective choice and boundedness principles in computable analysis*][brattka2011effectivechoice], *Bull. Symbolic Logic* 17(1) (2011), 73–117. In arXiv:0905.4685v4: Definition 3.1(3) and Definition 3.2(2) with the naming conventions (p. 12), Lemma 3.5 (p. 14) and Proposition 3.6 (pp. 14–15).

[brattka2011effectivechoice]: https://arxiv.org/abs/0905.4685v4
