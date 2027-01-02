# Formulas positive in a relation variable define monotone operators

Let $\varphi$ be a formula of FO(LFP) over a finite relational signature $\sigma$ ([First-order logic with least fixed points on finite structures](first-order-logic-with-least-fixed-points-on-finite-structures.md)). It may itself contain least fixed points. Let $R$ be a relation variable of arity $k$ that occurs in $\varphi$ only positively, possibly not at all, and let $x_1, \dots, x_k$ be distinct variables. Let $\mathfrak A$ be a finite $\sigma$-structure with universe $A$, and fix the values of all free variables of $\varphi$ other than $R$ and $x_1, \dots, x_k$. Then the map

$$
F(S) = \{\bar a \in A^k : \mathfrak A \models \varphi \text{ with } R \text{ read as } S \text{ and } x_i \text{ as } a_i\}
$$

on the subsets of $A^k$ is monotone: if $S \subseteq S' \subseteq A^k$, then $F(S) \subseteq F(S')$.

## Depends on

- [First-order logic on finite structures and the queries it defines](first-order-logic-on-finite-structures.md)
- [First-order logic with least fixed points on finite structures](first-order-logic-with-least-fixed-points-on-finite-structures.md)

## Proof depends on

- [Least fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/lfp.md), for the least fixed points inside $\varphi$

## Related topics

- [Realize mono at](../../../../Logic/first-order-logic/unary-negation-fragment/realize-mono-at.md), for unary relation variables in unary negation fixpoint logic.
- [Least, inflationary and partial fixed point logics](../../../../ComputerScience/databases/query-language-expressiveness/fixpoint-and-while-queries/least-inflationary-and-partial-fixed-point-logics.md), where the formulas have no further free variables.

## Sources

- L. Libkin, *Elements of Finite Model Theory*, Springer, 2004, read in the author's online copy (PDF dated 7 February 2012): Section 10.2, Lemma 10.7 and the note on its proof, p. 182 (least fixed points inside $\varphi$ included; no free variables besides $R$ and $x_1, \dots, x_k$), and the remark on p. 184 (further free variables, whose values are fixed, reduced to that case by a relation variable of higher arity).
