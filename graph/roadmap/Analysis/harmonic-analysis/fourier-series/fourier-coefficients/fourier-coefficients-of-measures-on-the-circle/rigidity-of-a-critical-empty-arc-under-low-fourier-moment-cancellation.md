# Rigidity of a critical empty arc under low Fourier moment cancellation

Identify the unit circle $\mathbb T$ with $\mathbb R/2\pi\mathbb Z$ by $z=e^{i\theta}$. Let $N\ge 2$ be an integer and let $\mu$ be a nonzero finite positive Borel measure on $\mathbb T$ with

$$
\int_{\mathbb T} z^k\,d\mu(z)=0\qquad (1\le k < N).
$$

**Lemma.** Every open arc of angular length greater than $2\pi/N$ has positive $\mu$-mass. For each $w\in\mathbb T$, let $A_w$ be the open arc from $w$ to $we^{2\pi i/N}$ traversed counterclockwise through angle $2\pi/N$. Then

$$
\mu(A_w)=0\quad\Longleftrightarrow\quad
\mu=\frac{\mu(\mathbb T)}{N}\sum_{j=0}^{N-1}\delta_{w e^{2\pi i j/N}},
$$

where $\delta_z$ denotes unit mass at $z$. Thus the endpoints of a critical empty arc are adjacent vertices of the regular polygon and both carry mass. When $N=2$ the vertices are antipodal.

## Depends on

- [The circle $\mathbb R/2\pi\mathbb Z$](../convolutions-and-translates-on-the-circle/t.md)
- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md)

## Proof depends on

- [Fourier inversion on a finite abelian group](../../../discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-inversion.md)

## Expansion

Determine the support from the vanishing moments and the open gap before recovering the individual masses. The gap does not exclude atoms at its endpoints.

For the support, use a trigonometric polynomial of degree $N-1$ that vanishes at the vertices and is nonnegative outside the open gap.

## Sources

The arc bound and the equality characterization are derived here.
