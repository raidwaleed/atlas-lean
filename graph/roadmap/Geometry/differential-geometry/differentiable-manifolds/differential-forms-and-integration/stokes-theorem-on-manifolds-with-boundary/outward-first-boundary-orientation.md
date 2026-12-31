# Outward-first orientation of the boundary

An orientation of a finite-dimensional real vector space gives each ordered basis a sign $\pm1$; two ordered bases have the same sign when the determinant of the change of basis is positive, and opposite signs when it is negative. In dimension zero the only basis is empty, and an orientation is a sign. A **smooth orientation** of a smooth manifold is a choice of an orientation of every tangent space such that each point has an open neighbourhood with a smooth frame of the tangent bundle whose sign is constant there.

Let $M$ be a Hausdorff, second-countable smooth real manifold of dimension $n\geq1$ with smooth boundary and a smooth orientation. Its charts take values in the half-space $\{x\in\mathbb R^n:x_1\geq0\}$; write $t\geq0$ for the first coordinate of a chart. Give $\partial M$, with the subspace topology, a structure of smooth $(n-1)$-manifold for which the inclusion $j:\partial M\to M$ is smooth, every differential $dj_p$ is injective, and the image of $dj_p$ is $\ker dt_p$ for every smooth chart of $M$ around $p$. Thus $T_p\partial M$ is identified with the subspace $\ker dt_p$ of $T_pM$.

For $p\in\partial M$, a vector $v\in T_pM$ is called **outward** when $dt_p(v)<0$ in a smooth chart around $p$. This condition does not depend on the chart: if it holds in one smooth chart around $p$, it holds in all of them.

There is exactly one smooth orientation of $\partial M$ with the following property. For every $p\in\partial M$, every ordered basis $(w_1,\ldots,w_{n-1})$ of $T_p\partial M$ and **every** outward vector $v\in T_pM$, the vectors $(v,w_1,\ldots,w_{n-1})$ form an ordered basis of $T_pM$, and its sign for the orientation of $M$ is the sign of $(w_1,\ldots,w_{n-1})$ for the orientation of $\partial M$. This orientation is called the **outward-first orientation** of $\partial M$, or the orientation **induced** by $M$. For $n=1$ the basis of $T_p\partial M$ is empty, so the orientation gives the point $p$ the sign of the one-vector basis $(v)$.

See [Is Smooth Orientation](../orientations-of-manifolds/is-smooth-orientation.md), [Basis Sign](../orientations-of-manifolds/basis-sign.md), [Inward Differential](../orientations-of-manifolds/inward-differential.md) and [Is Outward](../orientations-of-manifolds/is-outward.md) for the notions used here, and [Outward-first orientation in half-space coordinates](../orientations-of-manifolds/outward-first-boundary-orientation.md) for the determinants behind the rule.

## Remarks

With the usual smooth structure on $\partial M$, whose charts are the charts of $M$ around boundary points restricted to $\partial M$ and with the first coordinate left out, the inclusion $j$ has the properties required above. The rule needs no choice of metric: an outward vector need not be orthogonal to the boundary. This is not part of the formal statement.

For $H^n=\{x_n\geq0\}$ oriented by $(e_1,\ldots,e_n)$, use $v=-e_n$. Moving this vector from first to last place takes $n-1$ transpositions, and its minus sign contributes one more sign change. Thus the basis $(e_1,\ldots,e_{n-1})$ of the boundary has sign $(-1)^n$. The sign can change with the choice of the **normal coordinate**: for $\{x_1\geq0\}$ the frame $(-e_1,e_2,\ldots,e_n)$ has sign $-1$ in every dimension $n\geq1$. The convention in both cases is outward first. These examples are not part of the formal statement.

## Proof sketch

A change of charts around $p$ preserves the inward half-line in the quotient $T_pM/T_p\partial M$, hence also the outward half-line; so being outward does not depend on the chart. Since $dt_p(v)\neq0$ for an outward $v$, putting $v$ before a basis of $\ker dt_p$ gives a basis of $T_pM$. Two outward vectors differ, modulo the boundary tangent space, by a positive scalar: $v'=a v+w$ with $a>0$ and $w\in T_p\partial M$. In the augmented frame the tangential summand adds no determinant and the factor $a$ does not change its sign. For a fixed $v$, changing the basis $(w_1,\ldots,w_{n-1})$ multiplies the determinant of the augmented frame by the determinant of that change of basis. So the rule gives one orientation of each $T_p\partial M$, and it leaves no choice, because it fixes the sign of every basis. Near a boundary point take a smooth outward field from a boundary chart and put it before a smooth local frame of $\partial M$. The sign of this augmented frame is constant near the point, so the orientation of $\partial M$ is smooth.

## Sources

- R. Sjamaar, [*Manifolds and Differential Forms*](https://pi.math.cornell.edu/~sjamaar/manifolds/manifold.pdf), revised 2017, §9.1, including Example 9.6 for the last-coordinate half-space.
- L. Sadun, [*Notes on Differential Forms*](https://arxiv.org/abs/1604.07862v1), chapter 2, §1, p. 13.
- [Tau Ceti differential-geometry roadmap, §5.1](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/DifferentialGeometry/README.md#L1648-L1672), for the outward-first characterization, its first-coordinate model and the signs of interval endpoints.

## Related topics

- [Stokes’ theorem for a smooth manifold with boundary](stokes-for-a-smooth-manifold-with-boundary.md)
- [Stokes’ formula on a coordinate half-space](stokes-on-a-coordinate-half-space.md)
