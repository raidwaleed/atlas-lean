# The canonical form of a finite Coxeter group

Let $(W, S)$ be a [Coxeter system](../finite-generation-and-presentation/generators-and-relations/coxeter-system.md) with matrix $(m_{st})_{s,t \in S}$ in which the group $W$ is finite. Then $S$ is finite and every $m_{st}$ is finite. Let $V$ be the real vector space with basis $(e_s)_{s \in S}$, and let $B$ be the [canonical form](canonical-form-and-simple-reflections.md), the symmetric bilinear form on $V$ with

$$B(e_s, e_t) = -\cos(\pi / m_{st}) \qquad \text{for all } s, t \in S.$$

Then $B$ is positive definite: $B(v, v) > 0$ for every $v \in V$ with $v \ne 0$.

## Expansion

The group $W$ acts on $V$, where $s$ acts as $\sigma_s(v) = v - 2B(v, e_s)e_s$. Since $W$ is finite, averaging gives an inner product $(\cdot, \cdot)$ on $V$ that is invariant under $W$. Put $d_s = (e_s, e_s) > 0$. Since $\sigma_s(e_s) = -e_s$, the invariance under $\sigma_s$ gives $(v, e_s) = d_s B(v, e_s)$ for all $v \in V$. The symmetry of both forms shows that $d_s = d_t$ whenever $B(e_s, e_t) \ne 0$. So the linear map $D$ on $V$ with $D(e_s) = d_s^{-1/2} e_s$ satisfies $(D(v), D(v)) = B(v, v)$ for all $v \in V$. Since $D$ is injective, $B$ is positive definite. This is the idea of the proof, and it is not part of the statement.

- Source-check: look in Humphreys's book for the finiteness criterion for Coxeter groups in terms of the bilinear form, compare the statement with it and give the place.

## Depends on

- [Coxeter matrix, Coxeter group and Coxeter system](../finite-generation-and-presentation/generators-and-relations/coxeter-system.md)
- [The canonical form and simple reflections of a Coxeter matrix](canonical-form-and-simple-reflections.md)

## Proof depends on

- [Generators of a Coxeter group are distinct involutions and their products have the prescribed orders](../finite-generation-and-presentation/generators-and-relations/orders-of-generators-in-a-coxeter-group.md)
- [Length in a Coxeter group and the signs of the images of the simple roots](length-and-the-signs-of-roots.md), for the action of the group
- [Exists is Symm le isometry Units of finite](../../linear-groups/subgroups-of-linear-groups/invariant-inner-products-and-compact-linear-grou/exists-is-symm-le-isometry-units-of-fini.md), for the invariant inner product

## Related topics

- [A Coxeter group with positive definite canonical form is finite](positive-definite-form-gives-a-finite-group.md)
- [Vertex links of the Davis complex](../../../Geometry/geometric-group-theory/cat-0-groups/coxeter-groups-and-buildings/vertex-links-of-the-davis-complex.md)

## Sources

- James E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced Mathematics 29, Cambridge University Press, 1990 (not read; unverified).
