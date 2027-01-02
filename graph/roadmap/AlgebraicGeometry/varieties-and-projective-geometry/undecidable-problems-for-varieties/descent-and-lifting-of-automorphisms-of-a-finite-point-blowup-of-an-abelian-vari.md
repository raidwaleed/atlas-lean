# Descent and lifting of automorphisms of a finite point blowup of an abelian variety

Let $k$ be $\mathbb Q$ or $\mathbb C$, and let $A$ be an abelian variety of dimension at least two over $k$.
Give a finite set $Z\subseteq A(k)$ its reduced closed subscheme structure and write
$\pi:Y=\operatorname{Bl}_Z A\to A$ for the blowup. Allow $Z$ to be empty, in which case $\pi$ is the identity.

The blowdown $\pi$ is an Albanese torsor map, with $A$ acting on itself by translation.
Explicitly, if $D$ is a torsor under an abelian variety $B$ over $k$, every $k$-morphism $f:Y\to D$
factors uniquely as $f=h\circ\pi$ with $h:A\to D$ a $k$-morphism. There is a unique homomorphism
$u:A\to B$ over $k$ such that $h(a)=h(0)+u(a)$, using the action of $B$ on $D$.
This includes the case $D=B$.

For an automorphism $\sigma$ of $Y$ over $k$, write $g$ for the morphism determined by
$\pi\circ\sigma=g\circ\pi$. Descent gives a group isomorphism

$$
\operatorname{Aut}_k(Y)\longrightarrow
\{g\in\operatorname{Aut}_k(A):g(Z)=Z\},\qquad \sigma\longmapsto g.
$$

Its inverse sends each such $g$ to its unique lift. These are automorphisms of varieties,
not necessarily automorphisms of algebraic groups. In particular $g$ need not fix the origin.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md)
- [Abelian scheme](../../abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties and homomorphisms
- [Torsor](../../group-schemes/torsors-and-quotients/group-torsor-geometry/torsor.md)
- [Simple normal crossing divisor](../../birational-geometry/simple-normal-crossing-divisor.md), for blowups and their exceptional divisors

## Proof depends on

- [Rational maps from a smooth variety to an abelian variety extend](../../abelian-varieties/rational-maps-to-abelian-varieties-extend.md)
- [Homomorphisms of abelian schemes and commutativity](../../abelian-varieties/homomorphisms-of-abelian-schemes.md)
- [Projective space](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/projective-space.md), for the fibers over the centers

## Sources

- B. Poonen, *Automorphisms mapping a point into a subvariety*, Journal of Algebraic Geometry 20(4):785–794, 2011, doi:10.1090/S1056-3911-2011-00543-2.
  Numbering follows [arXiv:0902.3571v1](https://arxiv.org/abs/0902.3571v1) (2009), §3 (pp. 2–3) (not read; unverified),
  for the setup of the blowup of an elliptic power, in particular the Albanese map (p. 3) (not read; unverified).
- The factorization and the automorphism correspondence for finite sets of rational points are derived here.
