# Detecting the kernel of a mod-three plane by split primes

Let $r,s:G_{\mathbb Q}\to\mathrm{GL}_2(\mathbb F_3)$ be continuous homomorphisms for the Krull and discrete topologies, with $s$ onto. Outside a finite set of rational primes suppose that at every place above such a prime and for every arithmetic Frobenius lift $F$ one has

$$r(F)=1\quad\Longrightarrow\quad s(F)\text{ fixes some nonzero vector}.$$

Then $\ker r=\ker s$, so $|r(J)|=|s(J)|$ for every subgroup $J\le G_{\mathbb Q}$. The fixed vector in the hypothesis may depend on $F$.

## Depends on

- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md)
- [Finite field with a prescribed prime power cardinality](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Valuation subrings over a prime](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/lies-over-prime.md)
- [Frobenius at a prescribed valuation](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-of-lies-over-prim.md)
- [Normal subgroup](../../../../GroupTheory/group-basics/normal-subgroup.md)
- [Arithmetic Frobenius conjugacy class](../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md)

## Proof depends on

- [Chebotarev density theorem](../../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/chebotarev-density-theorem.md)
- [Frobenius elements in prescribed cosets](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/chebotarev-frob.md), for the finite-exception formulation; use the conjugacy class in the joint quotient.
- [The density-one argument for a joint Galois quotient](../../../../NumberTheory/algebraic-number-theory/galois-representations/deligne-serre-theorem-on-weight-one-forms/image-of-galois-steps/equal-frobenius-polynomials-proof/frobenius-polynomials-on-a-density-one-set.md), for comparison with polynomial equality.
- Open normal subgroups cut out finite Galois extensions (Mathlib, `InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois`), with [the closure of a Galois subgroup is the fixing group of its fixed field](../../../../FieldTheory/galois-theory/infinite-galois-theory-and-absolute-galois-groups/topological-closure-eq-fixing-subgroup-f.md) and [the restriction to a normal subextension is onto](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixing-subgroup-restrict-surjective.md).
- [Existence of a place and Frobenius lift](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/frobenius-exists/exists-is-frobenius-at-rat.md)
- [Center of a valuation on the integers of a finite Galois field](../../../../RingTheory/valuation-rings/inertia-and-places-above-a-prime/inertia-and-the-cyclotomic-character/exists-is-maximal-inertia-eq-map-restric.md)
- [Normal subgroups under surjections](../../../../GroupTheory/soluble-finite-groups/fitting-and-frattini-subgroups/normal-subgroups-under-surjections.md)
- [First isomorphism theorem for groups](../../../../GroupTheory/group-basics/first-isomorphism-groups.md)
- [Induced homomorphism on a quotient](../../../../GroupTheory/group-basics/coset-spaces-and-quotient-groups/factoring-homomorphisms-through-quotients/inducing-a-homomorphism-on-a-quotient-group.md)
- [Order of the general linear group over a finite field](../../../../GroupTheory/linear-groups/card-general-linear-group-finite-field.md)

## Expansion

Use Chebotarev in the quotient by $\ker r\cap\ker s$. Every element of the normal subgroup $s(\ker r)$ must fix a nonzero vector. In a basis starting with such a vector, test the two possible determinants separately. In each nonidentity case multiply by a conjugate to contradict the fixed-vector condition. Finally use the equal sizes of the two ambient matrix groups, not a claim that the representations are conjugate.

## Sources

- The statement and argument are derived here.
