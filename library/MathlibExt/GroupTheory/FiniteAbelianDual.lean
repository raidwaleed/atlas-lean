/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.DirectSum.AddChar
public import Mathlib.Basic.Complex.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section

namespace MathlibExt.GroupTheory.FiniteAbelianDualWanted

open scoped DirectSum

/-!
# Dual groups of finite abelian groups

The dual-group cardinality, basis, and double-dual statements are
`AddChar.card_eq`, `AddChar.complexBasis`, and `AddChar.doubleDualEquiv`; the
(non-canonical) self-duality of a finite abelian group and the product
decomposition of the dual are recorded here.

Sources: `undergrad.yaml`, section "Representation theory of finite groups",
entry "dual groups" (reference-only, no Lean formalization);
J.-P. Serre, Linear Representations of Finite Groups, GTM 42 (listed by the
Wanted entry); K. Conrad, Characters of finite abelian groups,
https://kconrad.math.uconn.edu/blurbs/grouptheory/charthy.pdf, Lemma 3.12 and
Theorem 3.13.
-/

/--
**A finite abelian group is isomorphic to its dual group.** Every finite abelian group $A$ is
isomorphic to its dual group, the group of characters of $A$ under pointwise multiplication,
where a character of $A$ is a map $\chi : A \to \mathbb{C}$ with $\chi(0) = 1$ and
$\chi(a + a') = \chi(a)\chi(a')$ for all $a, a' \in A$.

Proof: Use the structure theorem to write $A$ as a direct sum of finite cyclic groups,
identify each cyclic group $\mathbb{Z}/n\mathbb{Z}$ with its dual group, and transport
characters along the decomposition. This is the proof of Conrad's Theorem 3.13: the cyclic
case, then products of cyclic groups.

Proves `Wanted` entry `finite_abelian_dual_iso`.

Sources: `undergrad.yaml`, section "Representation theory of finite groups",
entry "dual groups"; K. Conrad, Characters of finite abelian groups,
https://kconrad.math.uconn.edu/blurbs/grouptheory/charthy.pdf, Theorem 3.13.
-/
public theorem finite_abelian_dual_iso (α : Type*) [AddCommGroup α]
    [Finite α] : Nonempty (α ≃+ AddChar α ℂ) := by
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' α
  classical
  have hn' : ∀ i, NeZero (n i) := fun i => ⟨(zero_lt_one.trans (hn i)).ne'⟩
  let cyclic (i : ι) : ZMod (n i) ≃+ (ZMod (n i) →+ Additive ℂ) :=
    AddChar.zmodAddEquiv.trans AddChar.toAddMonoidAddEquiv
  let assemble : (∀ i, ZMod (n i)) ≃+ ((⨁ i, ZMod (n i)) →+ Additive ℂ) :=
    (AddEquiv.piCongrRight cyclic).trans DFinsupp.liftAddHom
  exact ⟨e.trans <| (DirectSum.addEquivProd _).trans <| assemble.trans <|
    e.symm.addMonoidHomCongrLeft.trans AddChar.toAddMonoidAddEquiv.symm⟩

/--
**Characters of a product of abelian groups.** For all abelian groups $A$ and $B$, the group of
characters of $A \times B$ is isomorphic to the product of the character groups of $A$ and $B$.
Here a character of $A$ is a map $\chi : A \to \mathbb{C}$ with $\chi(0) = 1$ and
$\chi(a + a') = \chi(a)\chi(a')$ for all $a, a' \in A$, and the characters of $A$ form a group
under pointwise multiplication.

Proof: Restrict a character along the two coordinate inclusions, with inverse
$(\chi_1, \chi_2) \mapsto ((x, y) \mapsto \chi_1(x)\chi_2(y))$. Conrad's Lemma 3.12 uses the
same restriction map for finite groups and concludes by counting; the explicit
inverse removes the finiteness assumption.

Proves `Wanted` entry `dual_prod`.

Sources: `undergrad.yaml`, section "Representation theory of finite groups",
entry "dual groups"; K. Conrad, Characters of finite abelian groups,
https://kconrad.math.uconn.edu/blurbs/grouptheory/charthy.pdf, Lemma 3.12.
-/
public theorem dual_prod (α β : Type*) [AddCommGroup α] [AddCommGroup β] :
    Nonempty (AddChar (α × β) ℂ ≃+ (AddChar α ℂ × AddChar β ℂ)) :=
  ⟨{ toFun := fun ψ => (ψ.compAddMonoidHom (.inl α β), ψ.compAddMonoidHom (.inr α β))
     invFun := fun χ => χ.1.compAddMonoidHom (.fst α β) + χ.2.compAddMonoidHom (.snd α β)
     left_inv := fun ψ => by ext ⟨x, y⟩; simp [← AddChar.map_add_eq_mul]
     right_inv := fun χ => by ext <;> simp
     map_add' := fun _ _ => rfl }⟩

end MathlibExt.GroupTheory.FiniteAbelianDualWanted
