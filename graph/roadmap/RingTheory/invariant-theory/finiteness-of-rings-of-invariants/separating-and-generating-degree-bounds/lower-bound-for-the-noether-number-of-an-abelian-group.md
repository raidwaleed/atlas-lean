# Lower bound for the Noether number of an abelian group

Let $F$ be an algebraically closed field and $G$ a finite abelian group. Assume that $F$ has characteristic zero or prime characteristic not dividing $|G|$. Write $G\cong C_{n_1}\times\cdots\times C_{n_r}$ with $r\ge1$ and all $n_j>1$. Then there is a representation $V$ of $G$ of dimension $r+1$ over $F$ with an invariant monomial of degree $1+\sum_{j=1}^r(n_j-1)$ that is not a polynomial in invariants of lower degree. In particular the [Noether number](../../hilbert-ideal-and-top-degree-of-coinvariants/noether-numbers.md) satisfies

$$
\beta_F(G)\ge1+\sum_{j=1}^r(n_j-1).
$$

## Depends on

- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), for the hypothesis on the characteristic of $F$
- [Noether numbers for a representation and its group over a fixed field](../../hilbert-ideal-and-top-degree-of-coinvariants/noether-numbers.md)
- [The fixed subring of a group action](../../invariants-of-finite-groups/fixed-subring.md)

## Proof depends on

- [Separating monomials for a finite abelian group](separating-monomials-for-a-finite-abelian-group.md), for the fact that the invariant monomials span $F[V]^G$
- [A primitive element and a cyclic root subgroup](../../../../GroupTheory/semigroups-and-monoids/powers-torsion-and-roots-of-unity/enough-roots-of-unity/a-primitive-element-and-a-cyclic-root-subgroup.md), for the characters of the cyclic factors

## Expansion

The proof takes a character of order $n_j$ for each factor and their product as the last weight. An expansion compares the bound with (2) and (3) of the cited article, which pass through the [Davenport constant](../../../../Combinatorics/additive-combinatorics/zero-sum-subset-sums/weighted-davenport-constant/part-01/weighted-davenport.md) of $G$ with weight set $\{1\}$.

## Sources

- Mátyás Domokos, [*Degree bound for separating invariants of abelian groups*](https://doi.org/10.1090/proc/13534), *Proceedings of the American Mathematical Society* **145** (2017), no. 9, 3695–3708. Locators refer to [arXiv:1602.06597v1](https://arxiv.org/pdf/1602.06597v1): §1, (2), p. 3, and §3, (3), p. 6, for the inequality through the Davenport constant.

The proof without the Davenport constant is derived here.
