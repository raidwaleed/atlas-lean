# A scalar power of supersingular Frobenius

Let $E$ be an elliptic curve over $\mathbb F_q$, where $q=p^n$, $p$ is
prime and $n\ge 1$ is an integer. Assume that $E$ is supersingular, so no
nonidentity point over $\overline{\mathbb F}_q$ is killed by $p$. Write
$\pi_q$ for the endomorphism given by raising coordinates to the $q$th
power, and $[a]$ for multiplication by an integer $a$ on $E$.

For $t=q+1-\#E(\mathbb F_q)$, take $m$ from the
[trace table](powers-of-supersingular-frobenius-roots.md) and $s$ to be the
common $m$th power of the complex roots of $T^2-tT+q$. Then

$$
\pi_q^m=[s]\quad\text{in }\operatorname{End}(E),\qquad
\deg(\pi_q^m)=s^2=q^m.
$$

This is equality of geometric endomorphisms, with composition as the product.
It includes the double root: if $t=\pm 2\sqrt q$, then $\pi_q=[t/2]$.

## Depends on

- [Supersingular elliptic curves](is-supersingular.md)
- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)
- [Common powers of the Frobenius roots](powers-of-supersingular-frobenius-roots.md), for the choices of $m$ and $s$
- [Isogenies of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for the multiplication maps and degree
- [Frobenius maps](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md)
- [Composition of isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp.md)

## Proof depends on

- [Integer powers of Frobenius when $t^2$ is $0$, $q$, $2q$ or $3q$](integer-powers-of-frobenius-with-distinct-roots.md), for the columns $m=2,3,4,6$
- [Frobenius with a repeated root is multiplication by half its trace](frobenius-with-a-repeated-root.md), for the column $m=1$
- [Degree of multiplication by an integer](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-of-multiplication-by-m.md), including multiples of the characteristic, for $\deg[s]=s^2$

## Sources

The scalar identity and degree formula are derived here, including the
double-root case. The notation follows these ATLAS pages:

- [Common powers of the Frobenius roots](powers-of-supersingular-frobenius-roots.md), for the conventions defining $m$ and $s$.
- [Isogenies of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for the definitions of degree and integer multiplication.
