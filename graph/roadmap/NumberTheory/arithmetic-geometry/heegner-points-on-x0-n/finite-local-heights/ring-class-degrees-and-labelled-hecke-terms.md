# Ring class degrees and labelled Hecke terms

Let $K\subset\mathbb C$ be imaginary quadratic with ring of integers $O$,
$R_m=\mathbb Z+mO$, and $H_m$ the ring class field of $R_m$ for $m\ge1$.
Take $A,B,f,p,t,C,B_C,L,s$ as in [Conductors of quotients by subgroups of prime power order](conductors-of-quotients-by-prime-power-subgroups.md).
Let $d_s$ be the size of the orbit of
$L$ under $(O/p^tO)^\times$. Then

$$
K(j(B))=H_f,\qquad K(j(B_C))=H_{fp^s},\qquad
[H_{fp^s}:K]\,[R_f^\times:R_{fp^s}^\times]=d_s[H_f:K].
$$

The units $R_f^\times$ act on the subgroup labels $C$ by multiplication.
Within the residue unit orbit of $L$, transported to the labels by the
bijection, each $R_f^\times$-orbit has size $[R_f^\times:R_{fp^s}^\times]$.
The number of these smaller orbits is $[H_{fp^s}:K]/[H_f:K]$.
For $s\ge1$ the smaller orbits have size $\#O^\times/2$ if $f=1$ and
size one if $f>1$.

## Depends on

- [Conductors of quotients by subgroups of prime power order](conductors-of-quotients-by-prime-power-subgroups.md)
- [Residue unit orbits of sublattices of prime power index](residue-unit-orbits-of-prime-power-index.md)
- [Ring Class Field](../../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field.md)
- [Degree of a field extension](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/degree-of-a-field-extension.md)
- [Index of a subgroup](../../../../GroupTheory/group-basics/cosets-index-and-normality/subgroup-index.md)
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)
- [Orbit of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/orbit.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)

## Proof depends on

- [The j-invariant of a proper ideal generates the ring class field](../../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/j-generates-ring-class-field.md)
- [Galois group of a ring class field](../../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field-galois-group.md)
- [The class number formula for quadratic orders (Cox, Theorem 7.24)](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/nat-card-class-group-order-of-conductor.md)
- [The unit index of `ℤ + f𝒪_K` in an imaginary quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/index-units-order-of-conductor.md)
- [Units of the endomorphism ring](../../../../Analysis/special-functions/elliptic-functions/units-of-a-lattice-in-square-and-hexagonal-latti/is-unit-iff-smul-lattice-eq.md)
- [Indices multiply along a subgroup chain](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/multiplicativity-of-index-in-a-subgroup-chain/indices-multiply-along-a-subgroup-chain.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../../../GroupTheory/permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)

## Expansion

These are global degrees for the two $j$-invariants. Identifying the
field of a full isogeny diagram or an orbit under local inertia requires
further input. In particular the subgroup count retains multiplicities
that can disappear on passing to isomorphism classes.

## Sources

The argument is derived here.
