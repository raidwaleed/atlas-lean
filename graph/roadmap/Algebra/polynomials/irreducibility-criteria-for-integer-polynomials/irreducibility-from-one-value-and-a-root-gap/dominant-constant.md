# A dominant constant coefficient and a single integer value

Let $f(X)=\sum_{i=0}^n a_iX^i\in\mathbb Z[X]$ have degree $n\ge1$ and $a_0a_n\ne0$. Suppose $f(m)=pq$ for an integer $m$, a positive prime $p$ and a nonzero integer $q$. If

$$|a_0|>\sum_{i=1}^n |a_i|\,(|m|+|q|)^i,$$

then $f$ is irreducible in $\mathbb Q[X]$. Here there is no requirement that $|m|>|q|$.

## Related results

- [Cohn's irreducibility criterion](../cohn-criterion.md)
- [A dominant leading coefficient and a single integer value](dominant-leading.md)
- [Counting Eisenstein polynomials of bounded height](https://github.com/facebookresearch/atlas-lean/blob/e54a956697d102793857e72f8b71c23ca72d82d9/graph/roadmap/Algebra/polynomials/irreducibility-criteria-for-integer-polynomials/eisenstein-polynomials-of-bounded-height/README.md)

## Proof sketch

One proof uses:

- [An annulus without roots gives an irreducibility test](annulus.md), for the **factor-value argument in its proof**, not the hypothesis on the inner radius.
- Bonciocat–Bonciocat, proof of Proposition 1.4, p. 516: the triangle inequality excludes roots throughout the closed disk of radius $|m|+|q|$. The proof then uses the outer-root estimate from Lemma 1.1.

## Sources

- Anca Iuliana Bonciocat and Nicolae Ciprian Bonciocat, [*The Irreducibility of Polynomials That Have One Large Coefficient and Take a Prime Value*](https://doi.org/10.4153/CMB-2009-052-9), *Canadian Mathematical Bulletin* 52 (2009), 511–520, Proposition 1.4, p. 513, and its proof, p. 516.
