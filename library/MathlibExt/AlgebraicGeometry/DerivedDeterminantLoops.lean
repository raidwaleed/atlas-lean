/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.StableDeterminantCharacters

/-!
# The determinant character of derived automorphisms

Let `A` be a bounded complex of finite projectives over a commutative ring `R` with
`ProjectiveSources R`. Every derived automorphism of `A` lifts along the first inclusion to
a cochain automorphism of `A × S` for some bounded complex `S` of finite projectives
representing zero. Comparing two lifts on the product with both summands shows that the
strict determinant character of the lift is independent of both choices.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] [ProjectiveSources R]
  {A B S T : Complex R} {u v : A.obj ≅ A.obj}

private def Lifts (A : Complex R) (u : A.obj ≅ A.obj) (S : Complex R)
    (a : (A.prod S).cochain ≅ (A.prod S).cochain) : Prop :=
  Q.map (A.incl S) ≫ Q.map a.hom = u.hom ≫ Q.map (A.incl S)

omit [ProjectiveSources R] in
private lemma Lifts.extend {a : (A.prod S).cochain ≅ (A.prod S).cochain}
    (ha : Lifts A u S a) (T : Complex R) :
    Lifts A u (S.prod T) (Complex.extend a T) :=
  Complex.incl_extend a T ha

private lemma character_extend (a : (A.prod S).cochain ≅ (A.prod S).cochain) (T : Complex R) :
    character (A.prod (S.prod T)) (Complex.extend a T) = character (A.prod S) a := by
  rw [Complex.extend, character_conj, character_prod, character_refl, mul_one]

omit [ProjectiveSources R] in
private lemma Lifts.conjugate {a : (A.prod S).cochain ≅ (A.prod S).cochain}
    (ha : Lifts A u S a) (e : A.obj ≅ B.obj) (s : (A.prod S).cochain ≅ (B.prod T).cochain)
    (hs : Q.map (A.incl S) ≫ Q.map s.hom = e.hom ≫ Q.map (B.incl T)) :
    Lifts B (e.symm ≪≫ u ≪≫ e) T (s.symm ≪≫ a ≪≫ s) := by
  unfold Lifts at *
  apply (cancel_epi e.hom).mp
  rw [← Category.assoc, ← hs, Iso.trans_hom, Iso.symm_hom, Iso.trans_hom, Functor.map_comp,
    Category.assoc, ← Category.assoc (Q.map s.hom), ← Functor.map_comp, s.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Functor.map_comp,
    ← Category.assoc, ha, Category.assoc, hs, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_hom, Category.assoc, e.hom_inv_id_assoc, Category.assoc]

private lemma Lifts.swap {a : (A.prod S).cochain ≅ (A.prod S).cochain} (ha : Lifts A u S a)
    (T : Complex R) :
    ∃ b : (A.prod (T.prod S)).cochain ≅ (A.prod (T.prod S)).cochain,
      Lifts A u (T.prod S) b ∧ character (A.prod (T.prod S)) b = character (A.prod S) a := by
  let s : (A.prod (S.prod T)).cochain ≅ (A.prod (T.prod S)).cochain :=
    Complex.prodIso (Iso.refl _) (S.swapIso T)
  have hs : Q.map (A.incl (S.prod T)) ≫ Q.map s.hom =
      (Iso.refl A.obj).hom ≫ Q.map (A.incl (T.prod S)) := by
    rw [← Functor.map_comp, show A.incl (S.prod T) ≫ s.hom = A.incl (T.prod S) from rfl,
      Iso.refl_hom, Category.id_comp]
  refine ⟨_, ?_, (character_conj _ _ s (Complex.extend a T)).trans (character_extend a T)⟩
  simpa using (ha.extend T).conjugate (Iso.refl _) s hs

private def Realizes (A : Complex R) (u : A.obj ≅ A.obj) (r : Rˣ) : Prop :=
  ∃ (S : Complex R) (_ : IsZero S.obj) (a : (A.prod S).cochain ≅ (A.prod S).cochain),
    Lifts A u S a ∧ character (A.prod S) a = r

private lemma common {r t : Rˣ} (hr : Realizes A u r) (ht : Realizes A v t) :
    ∃ (S : Complex R) (_ : IsZero S.obj) (a b : (A.prod S).cochain ≅ (A.prod S).cochain),
      Lifts A u S a ∧ character (A.prod S) a = r ∧
      Lifts A v S b ∧ character (A.prod S) b = t := by
  obtain ⟨S, hS, a, ha, rfl⟩ := hr
  obtain ⟨T, hT, b, hb, rfl⟩ := ht
  obtain ⟨c, hc, he⟩ := hb.swap S
  exact ⟨_, S.prod_zero T hS hT, _, c, ha.extend T, character_extend a T, hc, he⟩

private lemma unique {r t : Rˣ} (hr : Realizes A u r) (ht : Realizes A u t) : r = t := by
  obtain ⟨S, hS, a, b, ha, rfl, hb, rfl⟩ := common hr ht
  apply character_eq_of_map_eq
  apply (cancel_epi (A.stabilize S hS).hom).mp
  exact Eq.trans ha (Eq.symm hb)

variable (A) (u v)

private lemma exists_scalar : ∃ r, Realizes A u r := by
  obtain ⟨S, hS, a, ha⟩ := A.stableLoop u
  exact ⟨_, S, hS, a, ha, rfl⟩

/-- Let `A` be a bounded complex of finite projectives over a commutative ring `R` with
`ProjectiveSources R`. For a derived automorphism `u` of `A`, choose the unit realized as the
character of a strict automorphism of `A × S` for some such complex `S` representing zero. The
first inclusion must intertwine `u` and the strict automorphism in the derived category. -/
def derivedCharacter : Rˣ := (exists_scalar A u).choose

private lemma realizes : Realizes A u (derivedCharacter A u) :=
  (exists_scalar A u).choose_spec

/-- For a bounded complex of finite projectives over a commutative ring `R` with
`ProjectiveSources R`, composition of derived automorphisms multiplies their determinant
characters. -/
lemma derivedCharacter_trans :
    derivedCharacter A (u ≪≫ v) = derivedCharacter A u * derivedCharacter A v := by
  apply unique (realizes A _)
  obtain ⟨S, hS, a, b, ha, hr, hb, ht⟩ := common (realizes A u) (realizes A v)
  refine ⟨S, hS, a ≪≫ b, ?_, by rw [character_trans, hr, ht]⟩
  unfold Lifts at *
  rw [Iso.trans_hom, Functor.map_comp, ← Category.assoc, ha, Category.assoc, hb,
    Iso.trans_hom, Category.assoc]

/-- For a cochain automorphism of a bounded complex of finite projectives over a commutative
ring `R` with `ProjectiveSources R`, the character of its derived image equals its strict
determinant character. -/
lemma derivedCharacter_strict (e : A.cochain ≅ A.cochain) :
    derivedCharacter A (Q.mapIso e) = character A e := by
  apply unique (realizes A _)
  refine ⟨A.terms.disk, A.terms.disk_zero, Complex.prodIso e (Iso.refl _), ?_,
    by rw [character_prod, character_refl, mul_one]⟩
  rw [Lifts, ← Functor.map_comp, Complex.incl_prodIso, Functor.map_comp, Functor.mapIso_hom]

/-- For a bounded complex of finite projectives over a commutative ring `R` with
`ProjectiveSources R`, the identity derived automorphism has determinant character one. -/
lemma derivedCharacter_refl : derivedCharacter A (Iso.refl _) = 1 := by
  rw [← character_refl A, ← derivedCharacter_strict, Functor.mapIso_refl]

variable (B)

/-- For bounded complexes of finite projectives over a commutative ring `R` with
`ProjectiveSources R`, conjugating a derived automorphism by a derived isomorphism preserves its
determinant character. -/
lemma derivedCharacter_conj (e : A.obj ≅ B.obj) :
    derivedCharacter B (e.symm ≪≫ u ≪≫ e) = derivedCharacter A u := by
  apply unique (realizes B _)
  obtain ⟨K, hK, s, hs⟩ := A.stableComparison B e
  obtain ⟨S, hS, a, ha, hr⟩ := realizes A u
  obtain ⟨b, hb, ht⟩ := ha.swap K
  refine ⟨_, A.terms.disk.prod_zero S A.terms.disk_zero hS, _,
    hb.conjugate e (Complex.extend s S) (Complex.incl_extend s S hs), ?_⟩
  rw [character_conj, ht, hr]

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
