# Semisimple representations with the same characteristic polynomials are isomorphic

**Brauer–Nesbitt theorem.** Let $k$ be a field, $\Phi$ a group and $n$ a nonnegative integer. Let
$\varphi,\psi\colon\Phi\to\mathrm{GL}_n(k)$ be two semisimple representations.
Here each representation acts on column vectors in $k^n$ by
[matrix multiplication](../../../../../GroupTheory/linear-groups/general-linear-groups/std-rep.md).
For each action, [semisimplicity](../../../../../Algebra/modules/simple-and-semisimple-modules/complements.md)
means that every invariant subspace has an invariant complement.

Suppose that for every $s\in\Phi$ the following identity holds in the polynomial ring $k[T]$:

$$
\det(I_n-T\varphi(s))=\det(I_n-T\psi(s)),
$$

where $I_n$ is the identity matrix. Then the representations are isomorphic: there exists
$g\in\mathrm{GL}_n(k)$ such that $\psi(s)=g\varphi(s)g^{-1}$ for every $s\in\Phi$.

## Remarks

Deligne and Serre state that in characteristic zero, equality of the traces at every group
element suffices (proof of Lemme 3.2, p. 513). Equal traces are not enough in positive
characteristic: in characteristic $p$, the direct sum of $p$ copies of a representation has trace $0$.

Wiese proves the version for an algebra $A$ over $k$ and two $A$-modules of finite dimension over $k$:
if every $a \in A$ has the same characteristic polynomial on both, they have the same composition
factors (*Galois Representations*, Theorem 2.4.6, p. 36) (not read; unverified). By Remark 2.4.7 (iii)
there, p. 37 (not read; unverified), it is enough that the characteristic polynomials agree on a
spanning set of $A$, such as the elements of $\Phi$, which span $k[\Phi]$.

In the proof of
[realizability over a subfield](realizability-of-a-semisimple-representation-over-a-finite-subfield.md)
(Lemme 6.13, p. 523), Deligne and Serre apply the polynomial criterion to a semisimple
representation over a finite field and its Galois conjugates over the subfield.

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7
  (1974), 507–530, (3.1.1) and proof of Lemme 3.2, p. 513; proof of Lemme 6.13, p. 523;
  read in the Numdam copy, [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277).
- ATLAS, `MathlibExt.RepresentationTheory.BrauerNesbitt`, `Matrix.GeneralLinearGroup.exists_conj_eq_of_charpolyRev_eq`
  (also for monoids and matrices indexed by any finite set with decidable equality), `span_range_of`
  (the elements of $\Phi$ span the group algebra $k[\Phi]$), `charpoly_of` and `charpoly_eq_of_charpolyRev_eq`.
- ATLAS, `MathlibExt.RingTheory.SimpleModule.BrauerNesbittField`,
  [the semisimple module theorem](../../../../../Algebra/modules/simple-and-semisimple-modules/nonempty-linear-equiv-of-charpoly-eq.md) and
  [equality on a spanning set](../../../../../Algebra/modules/simple-and-semisimple-modules/charpoly-eq-of-charpoly-eq-of-span-eq-to.md);
  `MathlibExt.LinearAlgebra.Charpoly.CompositionSeries`,
  [the product over composition factors](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/charpoly-eq-prod-composition-series.md).
- ATLAS, `MathlibExt.RingTheory.SimpleModule.TraceLinearIndependent`,
  [independence of simple characters](../../../../../Algebra/modules/simple-and-semisimple-modules/linear-independent-trace-of-is-simple-mo.md);
  `MathlibExt.RingTheory.SimpleModule.BrauerNesbitt`,
  [equality of composition factors](../../../../../Algebra/modules/simple-and-semisimple-modules/exists-equiv-composition-series-of-charp.md) and
  [the multiplicity form](../../../../../Algebra/modules/simple-and-semisimple-modules/multiplicity-eq-of-charpoly-eq.md)
  over an algebraically closed field (`eq_of_prod_pow_eq`, cancellation of common factors,
  divisibility of the remaining multiplicities by $p$ and descent by $p$-th roots in characteristic $p>0$).
- G. Wiese, [*Galois Representations*](https://math.uni.lu/~wiese/notes/GalRep.pdf), Universität
  Duisburg-Essen, 2008, version of 13 February 2012, Theorems 2.4.4 and 2.4.6 and Remark 2.4.7 (iii),
  pp. 35–37 (not read; unverified).
- C. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  Interscience, 1962, Theorem 30.16 (not read; unverified).
