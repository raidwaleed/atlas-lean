# Factor parity from the discriminant of a monic lift

Let $F\in\mathbb Z[X]$ be any monic polynomial, and let $f\in\mathbb F_2[X]$ be its coefficientwise reduction modulo two. The discriminant of $f$ is nonzero exactly when $f$ has no repeated root over an algebraic closure. It is also nonzero exactly when $\operatorname{disc}(F)$ is odd; this second criterion is derived here.

Now let $f$ have nonzero discriminant. Write $t$ for the number of its monic irreducible factors over $\mathbb F_2$. Then

$$t\equiv\deg f\pmod2\quad\Longleftrightarrow\quad\operatorname{disc}(F)\equiv1\pmod8.$$

Here the discriminant of a monic polynomial with roots $r_i$ counted with multiplicity is $\prod_{i<j}(r_i-r_j)^2$. This parity comparison does not require the sparse support condition.

## Proof sketch

The proof is not given in the cited passage of Bluher.

## Informally uses

- [Polynomial rings over unique factorization domains](../../../../../RingTheory/factorization-domains/factorization-in-polynomial-rings/polynomial-ring-over-a-ufd-is-a-ufd.md), for factorization and polynomials over a field. See also §§6–7 of *Undergraduate ring theory: a reading guide*.
- [Double root criterion](../../../../../Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/eval-and-derivative-eval-eq-zero-iff.md), for repeated roots over a splitting field.

## Expansion

The parity theorem for a monic lift of a squarefree binary polynomial is recalled in Bluher, not proved there. Expanding its proof needs the link between the parity of the binary factor count and the lifted discriminant modulo eight; a congruence for the discriminant of a number field modulo four does not supply it.

## Related results

- [A basis of the fixed algebra counts irreducible factors](https://github.com/facebookresearch/atlas-lean/blob/e28ce4761f48ad0e462db9f5215d4e7e8ab34cce/graph/roadmap/FieldTheory/finite-fields/berlekamp-algebra-and-factorization/dimension-counts-the-factors.md)
- [Number-field discriminant modulo four (embedding determinant)](https://github.com/facebookresearch/atlas-lean/blob/234d589053365ddaab6c6ca9b649fc37e729bd1b/MathlibExt/NumberTheory/NumberField/StickelbergerDiscriminant.lean#L86-L87)
- [Number-field discriminant modulo four (integral basis)](https://github.com/facebookresearch/atlas-lean/blob/f7298b0b259af554aa51517f25db5cf80ed3f2fb/MathlibExt/NumberTheory/NumberField/StickelbergerFieldDiscriminant.lean#L46-L47)

## Sources

- A. W. Bluher, [*A Swan-like Theorem*](https://arxiv.org/pdf/math/0406538v2), Finite Fields and Their Applications 12 (2006), 128–138; arXiv:math/0406538v2, §2, p. 3: the Stickelberger–Swan theorem is recalled in Bluher, who attributes it to Swan, Corollary 3.
- R. G. Swan, *Factorization of polynomials over finite fields*, Pacific J. Math. 12 (1962), 1099–1106, Corollary 3, p. 1102 (not read; unverified).
