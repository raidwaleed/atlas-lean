# Reflection generators of the monomial groups

Choose positive integers $m,n,p$ with $p\mid m$. Denote by $\mu_j$ the complex $j$th roots of unity. The matrices of $G(m,p,n)$ permute the coordinate axes of $\mathbb C^n$ and scale them by elements of $\mu_m$; the product of the $n$ scalars must lie in $\mu_{m/p}$.

A complex reflection is a nonidentity group element whose fixed space has complex codimension one. The following list is exhaustive and generates $G(m,p,n)$:

- On one coordinate axis, multiply by a nonidentity element of $\mu_{m/p}$; act identically on all other axes. For index $i$ the fixed hyperplane is $x_i=0$.
- Choose $i<j$ and $z\in\mu_m$. Send $e_i\mapsto z e_j$ and $e_j\mapsto z^{-1}e_i$ while fixing the other standard basis vectors. Its fixed hyperplane is $x_j=z x_i$.

## Sources

Source: T. Douvropoulos, J. B. Lewis and A. H. Morales, *Hurwitz numbers for reflection groups III: Uniform formulas*, arXiv:2308.04751v1, [§2.2, p. 5](https://arxiv.org/pdf/2308.04751v1#page=5).

Source: F. Paulin, *Cours d’agrégation : algèbre et géométrie euclidienne et hermitienne*, Orsay, 2025–26, [Exercise E.56(4), pp. 142–143](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_Agregation.pdf#page=142), for generation by complex reflections, in the notation $m=de$, $p=e$.
