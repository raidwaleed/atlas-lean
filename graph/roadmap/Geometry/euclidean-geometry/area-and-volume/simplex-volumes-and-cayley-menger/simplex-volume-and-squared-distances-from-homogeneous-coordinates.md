# Simplex volume and squared distances from homogeneous coordinates

Let $n\ge1$ and let $p_0,\dots,p_n\in\mathbb R^n$ be any $n+1$ points. Let $V$ be the Lebesgue measure of their convex hull. Let $A$ and $B$ be the real $(n+1)\times(n+1)$ matrices with the rows $(p_i,1)$ and $(p_i,0)$, respectively, for $i=0,\dots,n$, and put $C=BB^{\mathsf T}$. Then

1. $\lvert\det A\rvert=n!\,V$;
2. $(AA^{\mathsf T})_{ij}=C_{ij}+1$ for all $i,j$;
3. $\lVert p_i-p_j\rVert^2=C_{ii}+C_{jj}-2C_{ij}$ for all $i,j$.

The numbers in item 3 are the entries of the Cayley–Menger matrix of the points in the rows and columns of the vertices. See [Cayley–Menger formula for the volume of a simplex](cayley-menger-volume-formula.md) for this matrix.

## Remarks

The Cayley–Menger matrix arises from $AA^{\mathsf T}$ and $BB^{\mathsf T}$ by bordering and elementary row and column operations. This is not part of the formal statement.

See [Volume of a simplex as a determinant](simplex-volume-determinant.md) for the volume from the edge vectors $p_i-p_0$.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, §41.6, proof of Theorem 34.5 (homogeneous vertex coordinates; not read; unverified).
- Frédéric Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne* (2025–26), [Exercise E.14(7)(i)–(iv), pp. 52, 67–68](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=67) (not read; unverified).
