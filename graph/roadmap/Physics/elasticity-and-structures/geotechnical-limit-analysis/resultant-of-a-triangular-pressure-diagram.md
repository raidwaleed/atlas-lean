# Resultant of a triangular pressure diagram

Let $b>0$ be a length and let $P$ be a real number. Consider the signed pressure on $[0,b]$ that varies linearly from $P$ at $x=0$ to zero at $x=b$; for $P>0$ it is a triangular compression diagram:

$$
q(x)=P\left(1-\frac xb\right),\qquad 0\le x\le b.
$$

Its resultant force and its first moment about $x=0$, both per unit out-of-plane length, are

$$
\int_0^b q(x)\,dx=\frac{Pb}{2},\qquad \int_0^b x\,q(x)\,dx=\frac{Pb^2}{6}.
$$

So for $P\ne0$ the resultant acts at the distance $b/3$ from the end $x=0$ with the largest absolute pressure.

## Proof sketch

On $[0,b]$ both integrands are polynomials in $x$ of degree at most two, and [Integral quadratic](../../../Analysis/real-functions/integration/evaluations-of-definite-and-improper-integrals/definite-integrals-of-elementary-functions/integral-quadratic.md) gives their integrals.

## Related results

- [Closed form of the resultant force of a linear pressure](../../fluid-mechanics/hydrostatics/resultant-of-a-linear-pressure-distribution/linear-pressure-force-eq.md)
- [Closed form of the first moment of a linear pressure](../../fluid-mechanics/hydrostatics/resultant-of-a-linear-pressure-distribution/linear-pressure-moment-eq.md)

## Sources

- U.S. Army Corps of Engineers, [*Retaining and Flood Walls*](https://www.publications.usace.army.mil/portals/76/publications/engineermanuals/em_1110-2-2502.pdf), EM 1110-2-2502, 29 September 1989, §3-9a–b, pp. 3-9 and 3-11, for the triangular pressure diagram only. The two integrals are derived here.
