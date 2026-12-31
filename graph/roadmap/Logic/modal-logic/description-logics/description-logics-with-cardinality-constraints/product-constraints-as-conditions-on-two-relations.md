# The inverse-role product constraints as conditions on two relations

Let $\mathcal I$ be a [finite interpretation](finite-interpretation.md) with domain $\Delta$ that interprets the concept names $A,B,C$ by $A_0,B_0,C_0\subseteq\Delta$ and the role names $r,s$ by $r_0,s_0\subseteq\Delta\times\Delta$. Write $s_0(d)=\{e\in\Delta:(d,e)\in s_0\}$ for $d\in\Delta$.

Then $\mathcal I$ satisfies the [inverse-role multiplication constraints](alciscc-cardinality-product-constraints.md) for $A,B,C$ with the auxiliary roles $r,s$ if and only if the following four conditions hold:

1. $r_0=A_0\times B_0$;
2. $A_0$ and $B_0$ are both empty or both not empty;
3. $|s_0(a)|=|B_0|$ for every $a\in A_0$, and $s_0(d)=\emptyset$ for every $d\in\Delta\setminus A_0$;
4. the sets $s_0(a)$ with $a\in A_0$ are pairwise disjoint, and their union is $C_0$.

In particular, the constraints imply $|C_0|=|A_0|\cdot|B_0|$.

## Depends on

- [Inverse-role constraints for multiplying concept cardinalities](alciscc-cardinality-product-constraints.md)
- [Finite interpretations](finite-interpretation.md)
- [Semantics](semantics.md)

## Proof depends on

- [Cardinality of a finite tagged union](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/cardinality-of-a-tagged-union.md) and [counting finite types by a bijection](../../../../SetTheory/finite-sets/cardinality-of-finite-sets/counting-using-a-bijection.md), for the last claim: by condition 4 the sets $s_0(a)$ are pairwise disjoint, so $C_0$ is in bijection with their tagged union

## Related results

- [Inverse-role multiplication constraints force the product cardinality](alciscc-product-constraints-cardinality.md), which states the last remark

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- F. Baader, B. Bednarczyk and S. Rudolph, *Satisfiability and Query Answering in Description Logics with Global and Local Cardinality Constraints*, in ECAI 2020, Frontiers in Artificial Intelligence and Applications 325, IOS Press, 2020, 616–623, <https://doi.org/10.3233/FAIA200146>, §5, Example 8, p. 620 (not read; unverified), for the constraints.
- The statement in this form and its proof are derived here.
