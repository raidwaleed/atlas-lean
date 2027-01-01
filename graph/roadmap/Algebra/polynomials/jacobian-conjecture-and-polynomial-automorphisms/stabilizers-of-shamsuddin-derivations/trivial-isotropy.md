# A simple Shamsuddin derivation has trivial stabilizer

Let $K$ be a field of characteristic zero, let $n\ge1$, and put $R=K[X,Y_1,\ldots,Y_n]$.
Choose $a_i,b_i\in K[X]$ for each $1\le i\le n$. The **Shamsuddin derivation** $d$ is the
$K$-linear derivation of $R$ determined by

$$
d(X)=1,\qquad d(Y_i)=a_i(X)Y_i+b_i(X)\quad(1\le i\le n).
$$

The coefficients $a_i$ need not be pairwise distinct. An ideal $I$ is *stable under $d$*
if $d(f)\in I$ for every $f\in I$. The derivation is *simple* when the only such ideals are
$(0)$ and $R$.

The **isotropy group** of $d$ is its stabilizer under conjugation by $K$-algebra automorphisms
of $R$: an automorphism $\rho$ belongs to it precisely when $\rho d\rho^{-1}=d$, or equivalently
$\rho d=d\rho$.

If $d$ is simple, every $K$-algebra automorphism of $R$ commuting with $d$ is the identity on
$R$. Equivalently, each member fixes $X$ and every $Y_i$.

## Remarks

The source's claims beyond the statement above. For two variables ($n=1$), the authors credit Baltazar with the result for simple Shamsuddin derivations, and Mendes and Pan with its extension to every simple derivation of $K[X,Y]$ (arXiv:1608.04027v1, abstract and pp. 1–2) (not read; unverified).

## Informally uses

- [Coordinate equations for the isotropy group of a Shamsuddin derivation](isotropy-equations.md), for the equivalence of the two descriptions of the isotropy group.

## Sources

- [Bertoncello and Levcovitz](README.md#sources), Theorem 3.2 (not read; unverified).
