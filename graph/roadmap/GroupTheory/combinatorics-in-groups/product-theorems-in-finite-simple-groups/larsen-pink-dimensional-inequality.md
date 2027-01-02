# Larsen–Pink dimensional non-concentration inequality for symmetric subsets

For an algebraic group $\mathbf{G}$ of bounded complexity $M$ and positive dimension over an algebraically closed field and a symmetric subset $A \subseteq \mathbf{G}$, either $\mathbf{G}$ has a bounded-complexity normal subgroup, $A$ lies in a proper subvariety, or $|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}$.

Let $M \ge 1$, let $k$ be an algebraically closed field, and let $\mathbf{G}$ be an algebraic group over $k$ of complexity at most $M$ and positive dimension $\dim \mathbf{G} \ge 1$. Let $A \subseteq \mathbf{G}(k)$ be a finite symmetric subset ($A = A^{-1}$). Then at least one of the following three alternatives holds:

1. $\mathbf{G}$ contains a proper normal algebraic subgroup $H$ of complexity $O_M(1)$ and positive dimension;
2. $A$ is contained in a proper Zariski-closed subvariety of $\mathbf{G}$ of complexity $O_M(1)$ and dimension strictly less than $\dim \mathbf{G}$; or
3. There exists a constant $C = O_M(1)$ (depending only on $M$) such that for every Zariski-closed subvariety $V \subseteq \mathbf{G}$ of complexity at most $M$,

$$|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}.$$

When $A$ is a sufficiently Zariski-dense $K$-approximate subgroup of an almost simple algebraic group $\mathbf{G}$, $|A^C| \le K^{C - 1} |A|$, giving the non-concentration bound $|A \cap V| \le C K^{O_M(1)} |A|^{\dim V / \dim \mathbf{G}}$.

## Depends on

- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [Escape from proper algebraic subvarieties in algebraic groups](escape-from-subvarieties-lemma.md)
- [Tao's non-commutative tripling-to-approximate-subgroup theorem](tao-noncommutative-tripling-approximate-subgroup.md)
- [Product-conjugation phenomenon for varieties](product-conjugation-phenomenon-for-varieties.md)
- [Larsen–Pink inductive step for symmetric subsets](larsen-pink-inductive-step.md)

## Expansion

- Define varieties of complexity at most $M$: sets $V\setminus W\subseteq\mathbb P^n(k)$ where $V$ and $W$ are projective varieties of complexity at most $M$, that is, common zero sets in $\mathbb P^n(k)$ of $m$ homogeneous polynomials of degree at most $M$ with $0\le n,m\le M$ (Breuillard, Green and Tao, 2011, Section 3, definition of varieties).
- Define constructible sets of complexity at most $M$: Boolean combinations of at most $M$ projective varieties of complexity at most $M$ (Breuillard, Green and Tao, 2011, Section 3, definition of varieties).
- Define regular maps of complexity at most $M$: for varieties $V\subseteq\mathbb P^n(k)$ and $W\subseteq\mathbb P^m(k)$ of complexity at most $M$, maps $f:V\to W$ such that $V$ is covered by at most $M$ varieties $V_j$ of complexity at most $M$ that are open in $V$, each $f(V_j)$ lies in a standard affine chart of $\mathbb P^m(k)$, and on $V_j$ the map $f$ is $(P_{j,1}/Q_{j,1},\ldots,P_{j,m}/Q_{j,m})$ with homogeneous polynomials $P_{j,l},Q_{j,l}$ of equal degree at most $M$ and $Q_{j,l}$ nonvanishing on $V_j$ (Breuillard, Green and Tao, 2011, Section 3, definition of regular maps).
- Define algebraic groups of complexity at most $M$: varieties of complexity at most $M$ that are groups whose multiplication and inversion are regular maps of complexity at most $M$ (Breuillard, Green and Tao, 2011, Section 3, definition of algebraic groups).
- Prove that a $0$-dimensional constructible set of complexity at most $M$ is finite of cardinality $O_M(1)$ (Breuillard, Green and Tao, 2011, Section 3, Lemma [Weak Bezout]).
- Prove that for all subvarieties $V,W\subseteq\mathbf G$ of complexity at most $M$ and all $g\in\mathbf G$ the closure of $gVg^{-1}\cap W$ in projective space has $O_M(1)$ irreducible components, each of degree $O_M(1)$, with bounds that do not depend on $g$. Conjugation by $g$ is a regular map of complexity $O_M(1)$, uniformly in $g$, and Bézout's theorem bounds the sum of the degrees of the components (Breuillard, Green and Tao, 2011, Section 3, for the complexity of conjugates; degrees and components are not treated there).
- Prove that for $0<\dim V<\dim\mathbf{G}$ the [inductive step](larsen-pink-inductive-step.md), used $O_M(1)$ times and each time with its factor $4$, gives $|A \cap V| \le C |A^C|^{\dim V / \dim \mathbf{G}}$, unless one of the first two alternatives holds. Put $N=\dim\mathbf G$ and $d=\dim V$, and start with $N$ copies of $V$ and with $A_0=A$. As long as at least two of the $N$ varieties have a dimension strictly between $0$ and $N$, apply the inductive step to two of these and to the finite symmetric set $A_i$, replace both of them by the two varieties that it gives, keep the other $N-2$, and put $A_{i+1}=A_i^4$. Then the product of the $N$ numbers of points in $A_i$ is at most $4$ times the product of the $N$ new numbers of points in $A_{i+1}$. If $A$ is empty, the second alternative holds, and if one of these numbers is $0$, then $A\cap V$ is empty. Otherwise fix $g_0\in A$: the first step keeps the translate $Xg_0$ instead of a variety $X$, because $Ag_0\subseteq A^2\subseteq A^4$; the later steps can keep $X$ itself, because $A^{2m}\subseteq A^{2m+2}$. If some $A_i$ lies in a subvariety of smaller dimension than $\mathbf G$, then so does $A$, by a translation. Each step lowers the sum of the $N$ dimensions, or keeps it and raises the sum of their squares, so there are $O_M(1)$ steps. At the end at most one dimension lies strictly between $0$ and $N$, and their sum is at most $Nd$, so at most $d$ of them are positive. Bound the numbers of points of these varieties by $|A_i|$ and those of the others by $O_M(1)$, with the step on $0$-dimensional sets, and take the $N$-th root; $|A_i|\le|A^C|$ for every even $C\ge4^i$ (Breuillard, Green and Tao, 2011, Section 4, proof of Theorem 4.1 from Lemma 4.2, with two varieties instead of $N$).

## Sources

- E. Breuillard, B. Green, and T. Tao, *Approximate subgroups of linear groups*, Geom. Funct. Anal. 21(4) (2011), 774–819, Theorem 4.1, [DOI: 10.1007/s00039-011-0122-y](https://doi.org/10.1007/s00039-011-0122-y).
- M. J. Larsen and R. Pink, *Finite subgroups of algebraic groups*, J. Amer. Math. Soc. 24(4) (2011), 1105–1158, Theorem 4.2, [DOI: 10.1090/s0894-0347-2011-00695-4](https://doi.org/10.1090/s0894-0347-2011-00695-4).
- L. Pyber and E. Szabó, *Growth in finite simple groups of Lie type*, J. Amer. Math. Soc. 29(1) (2016), 95–146, Theorem 40, [DOI: 10.1090/s0894-0347-2014-00821-3](https://doi.org/10.1090/s0894-0347-2014-00821-3).
