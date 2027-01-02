# Least abelian subvariety for a finite set of periods

Let $X$ be a positive-dimensional complex [abelian variety](../../abelian-schemes/abelian-scheme.md)
with tangent space $t_X$ at the origin and [period lattice](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md)
$\Omega_X$. For each finite set $S\subseteq\Omega_X$ there is a least
[abelian subvariety](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md)
$X_S\subseteq X$ whose tangent space contains $S$. More precisely, for every abelian subvariety
$B\subseteq X$,

$$X_S\subseteq B\quad\Longleftrightarrow\quad S\subseteq t_B.$$

Here $t_B$ is the tangent space at the origin, viewed inside $t_X$. Equivalently, $X_S$ is
the least abelian subvariety whose tangent space contains the
[complex span](../../../../LinearAlgebra/bases-and-dimension/span.md) $W$ of $S$.
For $S=\varnothing$, $X_S=0$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Abelian subvarieties](../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md)
- [The exponential and the lattice of periods](../autissier-matrix-lemma-proof/exponential-and-lattice-of-periods.md)
- [Span of a set of vectors](../../../../LinearAlgebra/bases-and-dimension/span.md)

## Proof depends on

- [Period lattice of an abelian subvariety](period-lattice-of-a-subvariety.md)
- [Abelian varieties are projective](../../rigidity-line-bundles-and-duality/abelian-varieties-are-projective.md)
- [Reduced identity component of a closed subgroup of an abelian variety](../complete-reducibility/reduced-identity-component-of-a-subgroup.md)

## Sources

- T.-C. Dinh and D.-V. Vu, [*Algebraic flows on commutative complex Lie groups*](https://arxiv.org/abs/1811.09823v1),
  arXiv:1811.09823v1 (2018), §1, pp. 1–2 (torus notation and algebraic closure in the
  semi-abelian case), and §5, Lemma 5.1 and its proof, pp. 28–29 (least closed complex Lie
  subgroup, here with $T=t_X/\Omega_X$ and $H=\exp_X(W)$). Journal edition:
  Comment. Math. Helv. 95 (2020), 421–460 (not read; unverified).
- J. S. Milne, [*Complex Multiplication*](https://www.jmilne.org/math/CourseNotes/CM.pdf),
  course notes, version 0.10 (14 July 2020), Chapter I, §2, proof of Theorem 2.12, pp. 26–27
  (subvarieties in tangent coordinates), and Chapter II, §6, Proposition 6.1 and footnote 1,
  p. 46 (complex tori and algebraicity of projective complex manifolds and their maps).
- J. S. Milne, [*Abelian Varieties*](https://www.jmilne.org/math/CourseNotes/AV.pdf),
  course notes, version 2.0 (16 March 2008), Chapter I, §2, Proposition 2.1(a), pp. 10–11
  (one-parameter subgroups and their tangent vectors).
