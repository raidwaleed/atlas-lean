# Integer powers of Frobenius when $t^2$ is $0$, $q$, $2q$ or $3q$

Let $p$ be prime, $n\ge 1$ an integer, $q=p^n$ and $E$ an elliptic curve over
$\mathbb F_q$. Write $\pi_q$ for the endomorphism that raises both affine
coordinates to the $q$th power and fixes the origin, $[a]$ for multiplication
by an integer $a$ on $E$, and

$$
t=q+1-\#E(\mathbb F_q).
$$

In the ring $\operatorname{End}(E)$ of geometric endomorphisms of $E$, with
pointwise addition and composition as product:

1. if $t=0$, then $\pi_q^2=[-q]$;
2. if $t^2=q$, then $\pi_q^3=[-tq]$;
3. if $t^2=2q$, then $\pi_q^4=[-q^2]$;
4. if $t^2=3q$, then $\pi_q^6=[-q^3]$.

These are equalities of morphisms, not just of maps on the finite group
$E(\mathbb F_q)$. No supersingularity hypothesis is needed.

## Depends on

- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md), for $t$
- [Isogenies of elliptic curves](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md), for the multiplication maps $[a]$
- [Frobenius maps](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/frobenius-factorization-of-an-isogeny.md), for $\pi_q$
- [Composition of isogenies](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp.md), for the powers of $\pi_q$
- [The isogenies between two elliptic curves form an abelian group](../../isogenies-and-endomorphisms/group-of-isogenies.md), for the ring $\operatorname{End}(E)$

## Proof depends on

- [The quadratic relation for Frobenius](frobenius-quadratic-relation.md), for the relation multiplied by an integer polynomial in $\pi_q$ in each case
- [The isogenies between two elliptic curves form an abelian group](../../isogenies-and-endomorphisms/group-of-isogenies.md), items 1 and 3, for the ring $\operatorname{End}(E)$ and for the maps $[a]$ commuting with every endomorphism
- [The identity is a left unit](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/id-comp.md), for $[1]$ as the unit of the ring
- [The identity is a right unit](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp-id.md), for $[1]$ as the unit of the ring
- [Composition of isogenies is associative](../../isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp-assoc.md), for the powers of $\pi_q$

## Sources

The four identities are derived here from the quadratic relation for
Frobenius by multiplying out integer polynomials in $\pi_q$.
