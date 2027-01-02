# Character orbits of a line stabilizer in a finite special linear group

Let $F$ be a finite field of order $q$ and characteristic $p$, and put $n=m+1$ with $m\ge 1$.
In $\mathrm{SL}_n(F)$ let $P$ be the stabilizer of the first coordinate line, acting on columns.
Write $U$ for its abelian normal subgroup of matrices $u(x)$, where

$$
g=\begin{pmatrix}a&w\\0&D\end{pmatrix}\in P,\qquad
u(x)=\begin{pmatrix}1&x\\0&I_m\end{pmatrix}.
$$

Here $a\in F^\times$, $D\in\mathrm{GL}_m(F)$, $a\det D=1$, $w,x\in F^{1\times m}$ and
$I_m$ is the identity matrix. The complex characters of $U$ are homomorphisms to
$\mathbb C^\times$. Let $P$ act on them by $(g\cdot\chi)(u)=\chi(g^{-1}ug)$.

Fix a primitive $p$th root of unity $\zeta\in\mathbb C$. Write $\operatorname{Tr}$ for the trace
from $F$ to $\mathbb F_p$, with exponents of $\zeta$ read modulo $p$. The assignment

$$
y\longmapsto\chi_y,\qquad \chi_y(u(x))=\zeta^{\operatorname{Tr}(xy)},
\qquad y\in F^{m\times 1},
$$

is a bijection from columns to characters, with $g\cdot\chi_y=\chi_{a^{-1}Dy}$.
The zero column gives the trivial character. The orbits on nontrivial characters are as follows:

- For $m\ge 2$ there is one orbit of size $q^m-1$.
- For $m=1$ the orbit of $\chi_y$ for $y\ne 0$ consists of the characters indexed by
  $y(F^\times)^2$. Each such orbit has size $(q-1)/\gcd(2,q-1)$.

The projection to $\mathrm{PSL}_n(F)$ identifies $U$ with its image. Under this identification
the image of $P$ has the same action on characters, with the same orbits.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md) and [finite type](../../../../SetTheory/finite-sets/finite-and-infinite-types/finite-and-infinite-types.md)
- [Projective special linear group](../../../orders-and-spectra/element-orders-of-extensions-of-projective-linea/psl.md)
- [Stabilizer](../../../permutation-groups/group-actions/stabilizer-group-action.md) and [orbit](../../../permutation-groups/group-actions/orbit.md)
- [Conjugate representation](../../../../RepresentationTheory/representations-of-groups/restriction-induction-and-coinduction-of-represe/clifford-theory/conjugate-representation.md), for the action on characters.
- [Primitive root of unity](../../../semigroups-and-monoids/powers-torsion-and-roots-of-unity/primitive-roots-of-unity/the-primitive-root-condition.md)
- [Algebra trace](../../../../RingTheory/algebras-and-differentials/norms-traces-and-discriminants/norm-and-trace-of-algebras/algebra-trace.md)

## Proof depends on

- [Nondegeneracy of the absolute trace](../../../../FieldTheory/finite-fields/berlekamp-algebra-and-factorization/finite-field-trace-nondegenerate.md)
- [Duality for finite abelian groups](../../../abelian-groups/dual-groups-of-finite-abelian-groups/finite-abelian-dual-iso.md), for the number of characters.
- [Elementary transvections](../../double-commutators-of-transvections/is-elementary-transvection.md), for the determinant-one block action when $m\ge 2$.
- [Cyclicity of the multiplicative group of a finite field](../../../group-basics/cyclic-groups/finite-subgroup-of-units-of-domain-is-cyclic.md), for the square subgroup when $m=1$.
- [Center of the special linear group](../centers-and-orders/special-linear-center.md)

## Sources

- The argument for this orbit calculation is ours. For the line action and the subgroup in degree at least three: K. Conrad, *Simplicity of $\mathrm{PSL}_n(F)$*, §4, proof of Theorem 4.1, (4.1), pp. 5–6 (not read; unverified).
- K. Conrad, *Characters of finite abelian groups*, Theorem 3.13 (not read; unverified), for duality.
- The Mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `FiniteField.trace_to_zmod_nondegenerate`, for the trace pairing.
