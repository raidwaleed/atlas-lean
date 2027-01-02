# Abelian varieties embedded by a fourth or higher power are intersections of quadrics

Let $A$ be an [abelian variety](../abelian-schemes/abelian-scheme.md) over $\mathbb{C}$, $L$ an ample
line bundle on $A$ and $n \ge 4$ an integer. Then $L^{\otimes n}$ is very ample. Let $s_0, \dots, s_N$ be
a basis of $\Gamma(A, L^{\otimes n})$ and $\iota \colon A \to \mathbb{P}^N_{\mathbb{C}}$, $x \mapsto
[s_0(x) : \dots : s_N(x)]$, the embedding that it defines. Then $\iota(A)$ is the set of common zeros of
the homogeneous polynomials of degree $2$ in $N + 1$ variables that vanish on $\iota(A)$.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties
- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Ampleness of a line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Projective space](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md)
- [Closed immersion of schemes](../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/closed-immersion-of-schemes.md)

## Proof depends on

- [Line bundles on abelian varieties](line-bundles-on-abelian-varieties.md)
- [Theorem of the cube, theorem of the square and the seesaw principle](theorem-of-the-cube.md)
- [Multiplication and very ampleness by one diagonal](multiplication-and-very-ampleness-by-one-diagonal.md)
- [Quadratic relations by two diagonals](quadratic-relations-by-two-diagonals.md)
- [Hilbert's Nullstellensatz](../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/hilbert-nullstellensatz.md), on reduced affine charts trivializing the bundle, to test vanishing of a section at complex points.

## Expansion

Compare the range and the stronger homogeneous ideal statement with the sources. Use one difference on $A^2$ for multiplication and very ampleness starting at the third power. On $A^3$, use two differences for relations starting at the fourth power. The polynomial ring in the basis sections is the symmetric algebra of the section space. A homogeneous polynomial restricts to the corresponding section of a power of $L^n$, so the degree-two relations cut out the closed image once they span the ideal by polynomial multiplication.

## Sources

- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer, 2004,
  Chapter 7, §7.4.
- D. Mumford, "Varieties defined by quadratic equations", in *Questions on Algebraic Varieties* (C.I.M.E.,
  III Ciclo, Varenna, 1969), Edizioni Cremonese, Rome, 1970, 29–100.
