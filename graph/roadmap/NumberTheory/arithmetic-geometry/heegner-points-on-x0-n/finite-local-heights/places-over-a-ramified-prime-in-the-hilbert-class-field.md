# Places over a ramified prime in the Hilbert class field

Let $H$ be the Hilbert class field of an imaginary quadratic field $K$ and let $(p)=\mathfrak p^2$ for a rational prime $p$. Write $C$ for the ideal class group of $K$, $h=|C|$, $P=[\mathfrak p]$ and $f$ for the order of $P$. Once a place $v_0$ of $H$ over $p$ is chosen,

$$C/\langle P\rangle\longrightarrow\{v:v\mid p\text{ in }H\},\qquad x\langle P\rangle\longmapsto\operatorname{Art}_{H/K}(x)v_0$$

is a bijection. In particular $f\in\{1,2\}$ and there are $h/f$ places.

## Depends on

- [Hilbert class field of a number field](../../../algebraic-number-theory/adeles-class-field-theory/hilbert-class-field/is-hilbert-class-field.md)
- [Finite places lying over a finite place](../../../algebraic-number-theory/discriminants-ramification/completions-of-number-fields-at-finite-places/places-of-a-number-field-extension-lying-over-a/places-over.md)
- [Decomposition of rational primes in a quadratic field](../../../algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-field-prime-decomposition.md): the ramified case.
- [The class group of a number field is finite](../../../algebraic-number-theory/number-fields-embeddings/class-group-finite.md)
- [Artin map](../../../algebraic-number-theory/adeles-class-field-theory/artin-map/artin-map.md)
- [Order of an element of a group](../../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Cyclic subgroup](../../../../GroupTheory/group-basics/cyclic-subgroup.md)
- [Quotient group by a normal subgroup](../../../../GroupTheory/group-basics/quotient-group.md)
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

- [Galois group of a ring class field](../../../algebraic-number-theory/adeles-class-field-theory/ring-class-fields/ring-class-field-galois-group.md): the final assertion for the maximal order.
- [The Artin map at a prime](../../../algebraic-number-theory/adeles-class-field-theory/artin-map/artin-map-prime-coprime-unit.md)
- [Primes lying over a finite place](../../../algebraic-number-theory/adeles-class-field-theory/artin-conductors/exists-prime-over.md)
- [Integral closure of ℤ in a field and the ring of integers of a number field](../../../algebraic-number-theory/number-fields-embeddings/ring-of-integers.md)
- [The ring of integers of a number field is a Dedekind domain](../../../algebraic-number-theory/number-fields-embeddings/ring-of-integers-dedekind.md)
- [The order-reversing Galois correspondence](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)
- [Finitely generated torsion-free modules over a Dedekind domain are projective](../../../../RingTheory/modules/projective-of-is-dedekind-domain-of-is-t.md)
- [Projective semimodules are flat](../../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/projective-semimodules-are-flat.md)
- [Primes with the same contraction to an invariant ring are conjugate](../../../../RingTheory/invariant-theory/invariant-point-maps/exists-smul-eq-of-under-eq.md)
- [Decomposition group of a finite place](../../../algebraic-number-theory/galois-representations/semilocal-coinduced/decomp.md)
- [The Frobenius element generates the decomposition group at an unramified prime](../../../../RingTheory/ramification/frobenius-elements/frobenius-elements-and-complete-splitting/arith-frob-at-generates-stabilizer-of-is.md)
- [An orbit is in bijection with the cosets of the stabilizer](../../../../GroupTheory/permutation-groups/group-actions/orbit-in-bijection-with-cosets-of-stabilizer.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../GroupTheory/group-basics/lagrange-theorem.md)
- Mathlib, `NumberField.RingOfIntegers`: fraction field, finite generation over the integers and finiteness of nonzero quotients.

## Expansion

All these places lie over the same $\mathfrak p$. The Artin isomorphism identifies $C$ with $\operatorname{Gal}(H/K)$. Choose $v_0$ over $\mathfrak p$ using lying over. The action on the integer ring is faithful since $H$ is its fraction field. The invariant integers are exactly $\mathcal O_K$ by the fixed field description and integrality over $\mathbb Z$. Hence the primes over $\mathfrak p$ form one orbit.

The extension of integer rings is finite (integer generators as a module over $\mathbb Z$ suffice) and torsion free, hence projective and flat over $\mathcal O_K$. Its residue fields at nonzero primes are finite. Since $H/K$ is unramified here, Frobenius, the image of $P$, generates the stabilizer (the Artin map can use $v_0$ as its chosen prime). This gives the displayed parametrization by cosets. Finally $P^2=[(p)]=1$ and each coset has $f$ elements.

## Sources

- The argument is derived here.
- Mathlib, [fraction field](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Basic.lean#L276-L277), [finite generation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Basic.lean#L299-L303), [finite quotients](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/NumberField/Basic.lean#L321).
