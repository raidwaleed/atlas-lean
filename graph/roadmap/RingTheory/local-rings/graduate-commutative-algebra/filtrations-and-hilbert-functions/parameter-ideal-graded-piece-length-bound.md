# Length bound for the graded pieces of a parameter ideal

**Lemma (Stacks Project, proof of Proposition 10.60.9; proof of Lemma 10.60.8 in dimension one).** Let $(R,\mathfrak m)$ be a Noetherian local ring of dimension $d\geq 1$. Let $x_1,\ldots,x_d$ be a system of parameters and put $I=(x_1,\ldots,x_d)$. For every integer $n\geq 0$,

$$
\operatorname{length}_R(I^n/I^{n+1})\leq \binom{n+d-1}{d-1}\operatorname{length}_R(R/I).
$$

## Depends on

- [System of parameters of a Noetherian local ring](system-of-parameters.md)
- [Length of a module](module-length.md)
- [Adic graded piece](../../filtrations-and-hilbert-samuel-functions/adic-associated-graded/adic-graded-piece.md), for $I^n/I^{n+1}$
- [Sum, intersection and product of two ideals](../../../commutative-rings/ideals-and-ideal-operations/operations-on-ideals/sum-intersection-product-of-ideals.md), for the powers of $I$

## Proof depends on

- [Length of a module](module-length.md), for the length of a quotient and of a finite direct sum

## Remarks

- In the proof of Proposition 10.60.9, each degree-$n$ monomial in the parameters gives a map from $R/I$ to $I^n/I^{n+1}$ by multiplication. The resulting map from the direct sum of these copies of $R/I$ to $I^n/I^{n+1}$ is surjective, although a single one of the maps need not be, so the length of the target is at most the number of monomials times the length of $R/I$. In dimension one the single monomial is $x_1^n$, as in the proof of Lemma 10.60.8.
- Since $I$ is an ideal of definition, $R/I$ has finite length by the observation immediately following Definition 10.59.1.

## Sources

The section and result numbers in the first two references, in Sections 10.60 and 10.59, follow revision `a04446e` of the Stacks Project (28 July 2026).

- The Stacks Project, proofs of Lemma 10.60.8 ([Tag 00KK](https://stacks.math.columbia.edu/tag/00KK)) and Proposition 10.60.9 ([Tag 00KQ](https://stacks.math.columbia.edu/tag/00KQ)), for the surjections from the monomials. The second gives only the degree of the bound in $n$.
- The Stacks Project, paragraph immediately following Definition 10.59.1 ([Tag 07DU](https://stacks.math.columbia.edu/tag/07DU)), for the finite length of $R/I$.
- The Stacks Project, [Tag 00IV](https://stacks.math.columbia.edu/tag/00IV), additivity of length, for the explicit coefficient.
