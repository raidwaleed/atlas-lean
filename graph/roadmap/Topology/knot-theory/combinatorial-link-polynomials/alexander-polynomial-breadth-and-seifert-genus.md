# The breadth of the Alexander polynomial and the Seifert genus

Let $K$ be an oriented smooth knot in $S^3$. Let $g_3(K)$ be its Seifert genus, the smallest genus of a compact connected oriented smooth surface in $S^3$ with oriented boundary $K$. Let $\Delta_K(t) \in \mathbb{Z}[t, t^{-1}]$ be the Alexander polynomial of $K$, which is not zero and is defined up to multiplication by $\pm t^m$ with $m \in \mathbb{Z}$. The *breadth* of a nonzero Laurent polynomial is the difference between the largest and the smallest exponent of $t$ whose coefficient is not zero; it does not change under multiplication by $\pm t^m$. Then

$$\operatorname{breadth} \Delta_K(t) \le 2\, g_3(K).$$

## Expansion

Let $F$ be a Seifert surface of $K$ of the genus $g = g_3(K)$ and let $V$ be a Seifert matrix of $F$. The Alexander polynomial is, up to a unit, the determinant of the matrix $t V - V^{\mathsf T}$ with $2g$ rows and columns. Each entry of the matrix is a polynomial in $t$ of degree at most one, so the determinant is a polynomial in $t$ of degree at most $2g$. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in the article of Seifert and in the book of Lickorish for the lower bound for the genus of a knot by the degree of its Alexander polynomial, compare the statement with it and give the places.

## Depends on

- [Alexander module and Alexander polynomial of a knot](alexander-module-and-polynomial.md)
- [Oriented smooth knot](../knots-links-and-ambient-isotopy/knot.md)
- [Seifert surface, Seifert's algorithm, and three-ball Seifert genus](../slice-genus-and-categorified-applications/seifert-surface-and-three-genus.md)

## Proof depends on

- [The Alexander polynomial of a knot from a Seifert matrix](alexander-polynomial-from-a-seifert-matrix.md)

## Sources

- H. Seifert, *Über das Geschlecht von Knoten*, Mathematische Annalen 110 (1935), 571–592 (not read; unverified).
- W. B. R. Lickorish, *An Introduction to Knot Theory*, Graduate Texts in Mathematics 175, Springer, 1997 (not read; unverified).
