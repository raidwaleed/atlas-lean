# Frobenius with a repeated root is multiplication by half its trace

Let $p$ be prime, $n\ge 1$ an integer, $q=p^n$ and $E$ an elliptic curve over
$\mathbb F_q$. Write $\pi_q$ for the endomorphism that raises both affine
coordinates to the $q$th power and fixes the origin, $[a]$ for multiplication
by an integer $a$ on $E$, and $t=q+1-\#E(\mathbb F_q)$.

If $t^2=4q$, so that $T^2-tT+q=(T-t/2)^2$ has a repeated root, then $t$ is
even and

$$
\pi_q=[t/2]\quad\text{in }\operatorname{End}(E).
$$

This is an equality of morphisms, not just of maps on the finite group
$E(\mathbb F_q)$.

## Depends on

- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md), for $t$
- [Isogenies of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for the multiplication maps $[a]$
- [Frobenius maps](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md), for $\pi_q$

## Proof depends on

- [The quadratic relation for Frobenius](frobenius-quadratic-relation.md), for $(\pi_q-[t/2])^2=0$
- [The isogenies between two elliptic curves form an abelian group](../../isogenies-and-endomorphisms/group-of-isogenies.md), items 1 and 3, for the endomorphism $\pi_q-[t/2]$ and for multiplying out its square
- [Nonzero isogenies have nonzero composite](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp-ne-zero.md), to conclude that $\pi_q-[t/2]=0$
- [The identity is a left unit](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/id-comp.md), for $[1]$ as the unit of the ring
- [The identity is a right unit](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp-id.md), for $[1]$ as the unit of the ring

## Sources

The identity is derived here from the quadratic relation for Frobenius and
the absence of nonzero endomorphisms with zero square.
