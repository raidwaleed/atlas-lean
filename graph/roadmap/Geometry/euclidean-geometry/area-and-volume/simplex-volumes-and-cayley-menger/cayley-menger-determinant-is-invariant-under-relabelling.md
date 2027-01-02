# The Cayley–Menger determinant does not depend on the order of the points

Let $n\ge0$, let $p_0,\dots,p_n\in\mathbb R^n$ be any $n+1$ points and let $\sigma$ be a permutation of $\{0,\dots,n\}$. Then

$$
\operatorname{CM}(p_{\sigma(0)},\dots,p_{\sigma(n)})=\operatorname{CM}(p_0,\dots,p_n),
$$

where $\operatorname{CM}$ is the Cayley–Menger determinant, the determinant of the $(n+2)\times(n+2)$ matrix of the squared distances $\lVert p_i-p_j\rVert^2$, bordered by a row and a column of ones with $0$ in their common corner.

## Proof sketch

Relabelling the vertices permutes the matching rows and columns of the matrix in the same way, so the two signs of the determinant cancel.

## Remarks

This is not a symmetry in all the edge lengths independently. See [Cayley–Menger formula for the volume of a simplex](cayley-menger-volume-formula.md) for the matrix written out and for two tetrahedra whose six edge lengths are the same numbers in another order and whose determinants differ.

## Sources

- Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne* (2025–26), [Exercise E.14(7)(i)–(iv), pp. 52, 67–68](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=67): the row and column calculation gives invariance under relabelling the vertices (not read; unverified).
