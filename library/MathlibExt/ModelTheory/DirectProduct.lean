/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.FiniteTypeAlgebra

/-!
# Direct products of algebras

For a family $(A_i)_{i \in I}$ of structures for a first-order language $L$, for instance algebras
of a finite type, the direct product $\prod_{i \in I} A_i$ is the structure on the functions $a$ on
$I$ with $a(i) \in A_i$ for every $i \in I$, whose operations are defined coordinatewise. When
$L$ is a finite type and every $A_i$ is an algebra of type $L$, the product is again an algebra of
type $L$; when $I$ is empty it has exactly one element, the empty function.
-/

namespace FirstOrder.Language

universe u v w x

/-- **Direct product of algebras.** Let $L$ be a first-order language, for instance a finite type,
and let $(A_i)_{i \in I}$ be a family of $L$-structures indexed by a type $I$, for instance
algebras of type $L$. The direct product $\prod_{i \in I} A_i$ has as universe the set of all
functions $a$ on $I$ with $a(i) \in A_i$ for every $i \in I$, and its operations are defined
coordinatewise: for each operation symbol $\omega$ of arity $n$ and all
$a_1, \dots, a_n \in \prod_{i \in I} A_i$,
$\omega^{\prod_i A_i}(a_1, \dots, a_n)(i) = \omega^{A_i}(a_1(i), \dots, a_n(i))$ for every
$i \in I$. A relation symbol, which an algebra does not have, holds of a tuple when it holds in
every coordinate. For $j \in I$, the projection $\pi_j$ is the map $a \mapsto a(j)$. When $I$ is
empty, the direct product has exactly one element, the empty function.

Source: as stated on the repository page `direct-products-of-algebras.md` under
`graph/roadmap/Algebra/algebraic-identities/undecidable-properties-of-finite-algebras`, which
credits [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition
(2012 update) (Chapter II, §7, Definition 7.8, p. 53)][burris2012universal] (not read; unverified).
-/
@[expose] public def DirectProduct {I : Type w} (A : I → Type x) : Type (max w x) :=
  ∀ i, A i

namespace DirectProduct

variable {L : Language.{u, v}} {I : Type w} (A : I → Type x) [∀ i, L.Structure (A i)]

/-- **Coordinatewise structure on a direct product.** Let $L$ be a first-order language, for
instance a finite type, and let $(A_i)_{i \in I}$ be a family of $L$-structures, for instance
algebras of type $L$. The direct product $\prod_{i \in I} A_i$, whose universe is the set of all
functions $a$ on $I$ with $a(i) \in A_i$ for every $i \in I$, carries the operations defined
coordinatewise: for each operation symbol $\omega$ of arity $n$ and all
$a_1, \dots, a_n \in \prod_{i \in I} A_i$,
$\omega^{\prod_i A_i}(a_1, \dots, a_n)(i) = \omega^{A_i}(a_1(i), \dots, a_n(i))$ for every
$i \in I$.

A relation symbol, which an algebra does not have, holds of a tuple when it holds in every
coordinate; this Lean form is introduced here.

Source: as defined on the repository page `direct-products-of-algebras.md` under
`graph/roadmap/Algebra/algebraic-identities/undecidable-properties-of-finite-algebras`, which
credits [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition
(2012 update) (Chapter II, §7, Definition 7.8, p. 53)][burris2012universal] (not read; unverified).
-/
public instance instStructure : L.Structure (DirectProduct A) where
  funMap f a i := Structure.funMap f fun k => (a k : ∀ i, A i) i
  RelMap r a := ∀ i, Structure.RelMap r fun k => (a k : ∀ i, A i) i

variable {A}

/-- **Operations of a direct product are coordinatewise.** Let $(A_i)_{i \in I}$ be a family of
structures for a first-order language, for instance algebras of a finite type. For each operation
symbol $\omega$ of arity $n$, all $a_1, \dots, a_n \in \prod_{i \in I} A_i$ and every $i \in I$,
$\omega^{\prod_i A_i}(a_1, \dots, a_n)(i) = \omega^{A_i}(a_1(i), \dots, a_n(i))$.

Source: as stated on the repository page `direct-products-of-algebras.md` under
`graph/roadmap/Algebra/algebraic-identities/undecidable-properties-of-finite-algebras`, which
credits [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition
(2012 update) (Chapter II, §7, Definition 7.8, p. 53)][burris2012universal] (not read; unverified).
-/
public theorem funMap_apply {n : ℕ} (f : L.Functions n) (a : Fin n → DirectProduct A) (i : I) :
    ((Structure.funMap f a : DirectProduct A) : ∀ i, A i) i =
      Structure.funMap f fun k => (a k : ∀ i, A i) i :=
  rfl

public theorem relMap_iff {n : ℕ} (r : L.Relations n) (a : Fin n → DirectProduct A) :
    Structure.RelMap r a ↔ ∀ i, Structure.RelMap r fun k => (a k : ∀ i, A i) i :=
  Iff.rfl

/-- **Projections of a direct product.** Let $(A_i)_{i \in I}$ be a family of structures for a
first-order language, for instance algebras of a finite type, and let $j \in I$. The direct product
$\prod_{i \in I} A_i$ is the structure on the functions $a$ on $I$ with $a(i) \in A_i$ for every
$i \in I$, with the operations taken coordinatewise, and its projection
$\pi_j \colon \prod_{i \in I} A_i \to A_j$ to the factor $A_j$ is the map $a \mapsto a(j)$.

Source: as defined on the repository page `direct-products-of-algebras.md` under
`graph/roadmap/Algebra/algebraic-identities/undecidable-properties-of-finite-algebras`, which
credits [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition
(2012 update) (Chapter II, §7, Definition 7.8, p. 53)][burris2012universal] (not read; unverified).
-/
@[expose] public def proj (j : I) (a : DirectProduct A) : A j :=
  (a : ∀ i, A i) j

/-- **Projections of a direct product commute with the operations.** Let $(A_i)_{i \in I}$ be a
family of structures for a first-order language, for instance algebras of a finite type, and let
$j \in I$. The direct product $\prod_{i \in I} A_i$ is the structure on the functions $a$ on $I$
with $a(i) \in A_i$ for every $i \in I$, with the operations taken coordinatewise, and its
projection $\pi_j$ to the factor $A_j$ is the map $a \mapsto a(j)$. For every operation symbol
$\omega$ of arity $n$ and all $a_1, \dots, a_n \in \prod_{i \in I} A_i$,
$\pi_j(\omega(a_1, \dots, a_n)) = \omega(\pi_j(a_1), \dots, \pi_j(a_n))$ in $A_j$.

Source: derived here, as `funMap_apply` at the coordinate $j$, from the definition on the
repository page `direct-products-of-algebras.md` under
`graph/roadmap/Algebra/algebraic-identities/undecidable-properties-of-finite-algebras`, which
credits [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition
(2012 update) (Chapter II, §7, Definition 7.8, p. 53)][burris2012universal] (not read; unverified).
-/
public theorem proj_funMap {n : ℕ} (j : I) (f : L.Functions n) (a : Fin n → DirectProduct A) :
    proj j (Structure.funMap f a) = Structure.funMap f fun k => proj j (a k) :=
  funMap_apply (L := L) f a j

/-- **The empty direct product.** Let $(A_i)_{i \in I}$ be a family of structures for a
first-order language, for instance algebras of a finite type, indexed by an empty set $I$. The
direct product $\prod_{i \in I} A_i$ has exactly one element, the empty function.

Source: as stated on the repository page `direct-products-of-algebras.md` under
`graph/roadmap/Algebra/algebraic-identities/undecidable-properties-of-finite-algebras`, which
credits [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition
(2012 update) (Chapter II, §7, Definition 7.8, p. 53)][burris2012universal] (not read; unverified).
-/
public instance instUnique [IsEmpty I] : Unique (DirectProduct A) :=
  inferInstanceAs (Unique (∀ i, A i))

variable (A) in
/-- **A direct product of algebras is an algebra of the same type.** Let $L$ be a finite type and
let $(A_i)_{i \in I}$ be a family of algebras of type $L$. The direct product
$\prod_{i \in I} A_i$, with the operations defined coordinatewise, is an algebra of type $L$.

The conditions that make $L$ a finite type are taken as hypotheses, so that the statement also
covers the empty family, which has no factor to supply them.

Source: as stated on the repository page `direct-products-of-algebras.md` under
`graph/roadmap/Algebra/algebraic-identities/undecidable-properties-of-finite-algebras`, which
credits [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition
(2012 update) (Chapter II, §7, Definition 7.8, p. 53)][burris2012universal] (not read; unverified).
-/
public theorem isFiniteTypeAlgebra (hL : L.IsAlgebraic) (hfin : Finite (Σ n, L.Functions n))
    [∀ i, Nonempty (A i)] : IsFiniteTypeAlgebra L (DirectProduct A) where
  isAlgebraic := hL
  finite_functions := hfin
  nonempty := inferInstanceAs (Nonempty (∀ i, A i))

/-- **A direct product of a nonempty family of algebras is an algebra of the same type.** Let $L$
be a finite type and let $(A_i)_{i \in I}$ be a family of algebras of type $L$ with $I$ nonempty.
The direct product $\prod_{i \in I} A_i$, with the operations defined coordinatewise, is an
algebra of type $L$.

Here $I$ is taken nonempty, so that the factors supply the conditions that make $L$ a finite type.

Source: as stated on the repository page `direct-products-of-algebras.md` under
`graph/roadmap/Algebra/algebraic-identities/undecidable-properties-of-finite-algebras`, which
credits [S. Burris and H. P. Sankappanavar, *A Course in Universal Algebra*, Millennium Edition
(2012 update) (Chapter II, §7, Definition 7.8, p. 53)][burris2012universal] (not read; unverified).
-/
public instance instIsFiniteTypeAlgebra [Nonempty I] [∀ i, IsFiniteTypeAlgebra L (A i)] :
    IsFiniteTypeAlgebra L (DirectProduct A) :=
  have i := Classical.arbitrary I
  have : ∀ j, Nonempty (A j) := fun j => IsFiniteTypeAlgebra.nonempty (L := L) (A := A j)
  isFiniteTypeAlgebra A (IsFiniteTypeAlgebra.isAlgebraic (A := A i))
    (IsFiniteTypeAlgebra.finite_functions (A := A i))

end DirectProduct

end FirstOrder.Language
