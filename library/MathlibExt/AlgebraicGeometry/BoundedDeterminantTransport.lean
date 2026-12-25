/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedDeterminantTransportModels
import MathlibExt.AlgebraicGeometry.DerivedDeterminantLoops

/-!
# Transport for bounded projective determinants

For every commutative ring `R`, construct determinant transport along derived isomorphisms
of bounded complexes of finite projective `R`-modules. Free completions supply
`ProjectiveSources R` for the character construction.

Choose a base complex in each derived isomorphism class. Identify each complex
and its determinant with the base and its determinant, making both choices first
on representatives of strict isomorphism classes. The derived character then
determines transport. Its conjugacy and strict comparison laws ensure that the
two choices agree with the prescribed transport on every strict isomorphism.
-/

noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

open CategoryTheory DerivedCategory ProjectiveDeterminantModules
open BoundedDeterminantTransportModels

attribute [local instance] HasDerivedCategory.standard determinantObject_invertible

variable {R : Type} [CommRing R] (A B C : Complex R)

private def strictSet : Set (Complex R) := {P | Nonempty (A.cochain ≅ P.cochain)}

private def derivedSet : Set (Complex R) := {H | Nonempty (A.obj ≅ H.obj)}

private lemma strict_nonempty : (strictSet A).Nonempty := ⟨A, ⟨Iso.refl _⟩⟩

private lemma derived_nonempty : (derivedSet A).Nonempty := ⟨A, ⟨Iso.refl _⟩⟩

private def strictRep : Complex R := (strict_nonempty A).choose

private def base : Complex R := (derived_nonempty A).choose

private def identify : A.cochain ≅ (strictRep A).cochain :=
  Classical.choice (strict_nonempty A).choose_spec

private lemma base_spec : Nonempty (A.obj ≅ (base A).obj) := (derived_nonempty A).choose_spec

private lemma choose_eq {s t : Set (Complex R)} (hs : s.Nonempty) (ht : t.Nonempty)
    (h : s = t) : hs.choose = ht.choose := by
  subst t
  rfl

private lemma strictRep_eq (e : A.cochain ≅ B.cochain) : strictRep A = strictRep B := by
  have h : strictSet A = strictSet B := by
    ext P
    exact ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩
  exact choose_eq (strict_nonempty A) (strict_nonempty B) h

private lemma base_eq (e : A.obj ≅ B.obj) : base A = base B := by
  have h : derivedSet A = derivedSet B := by
    ext P
    exact ⟨fun ⟨f⟩ => ⟨e.symm ≪≫ f⟩, fun ⟨f⟩ => ⟨e ≪≫ f⟩⟩
  exact choose_eq (derived_nonempty A) (derived_nonempty B) h

private def scale (L : ModuleCat.{0} R) (r : Rˣ) : L ≅ L :=
  (LinearEquiv.smulOfUnit r : L ≃ₗ[R] L).toModuleIso

private lemma scale_mul (L : ModuleCat.{0} R) (r t : Rˣ) :
    scale L (r * t) = scale L r ≪≫ scale L t := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (r.val * t.val) • x = t.val • r.val • x
  rw [mul_comm, mul_smul]

private lemma scale_natural {L M : ModuleCat.{0} R} (e : L ≅ M) (r : Rˣ) :
    e ≪≫ scale M r = scale L r ≪≫ e := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (map_smul e.hom.hom r.val x).symm

variable [ProjectiveSources R]

private lemma scale_character (e : A.cochain ≅ A.cochain) :
    scale (determinantObject R A) (character A e) = determinantIso R A A e := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun x => (lineScalar_apply (determinantIso R A A e).toLinearEquiv x).symm

private abbrev Frame (H : Complex R) :=
  (A.obj ≅ H.obj) × (determinantObject R A ≅ determinantObject R H)

private def through (H P : Complex R) (a : A.cochain ≅ P.cochain)
    (h : Nonempty (A.obj ≅ H.obj)) : Frame A H :=
  let hp : Nonempty (P.obj ≅ H.obj) := h.map fun f => Q.mapIso a.symm ≪≫ f
  let p := hp.some
  (Q.mapIso a ≪≫ p, determinantIso R A P a ≪≫ (nonempty_determinantIso P H p).some)

private def frame (H : Complex R) (h : Nonempty (A.obj ≅ H.obj)) : Frame A H :=
  through A H (strictRep A) (identify A) h

private def compareAt (H : Complex R) (x : Frame A H) (y : Frame B H) (f : A.obj ≅ B.obj) :
    determinantObject R A ≅ determinantObject R B :=
  x.2 ≪≫ scale _ (derivedCharacter H (x.1.symm ≪≫ f ≪≫ y.1)) ≪≫ y.2.symm

private lemma compareAt_trans (H : Complex R) (x : Frame A H) (y : Frame B H) (z : Frame C H)
    (f : A.obj ≅ B.obj) (g : B.obj ≅ C.obj) :
    compareAt A C H x z (f ≪≫ g) = compareAt A B H x y f ≪≫ compareAt B C H y z g := by
  have h : x.1.symm ≪≫ (f ≪≫ g) ≪≫ z.1 =
      (x.1.symm ≪≫ f ≪≫ y.1) ≪≫ (y.1.symm ≪≫ g ≪≫ z.1) := by simp
  rw [compareAt, h, derivedCharacter_trans, scale_mul]
  simp [compareAt]

private lemma compareAt_strict (H P : Complex R) (a : A.cochain ≅ P.cochain)
    (b : B.cochain ≅ P.cochain) (p : P.obj ≅ H.obj)
    (t : determinantObject R P ≅ determinantObject R H) (e : A.cochain ≅ B.cochain) :
    compareAt A B H (Q.mapIso a ≪≫ p, determinantIso R A P a ≪≫ t)
      (Q.mapIso b ≪≫ p, determinantIso R B P b ≪≫ t) (Q.mapIso e) =
      determinantIso R A B e := by
  have h : (Q.mapIso a ≪≫ p).symm ≪≫ Q.mapIso e ≪≫ Q.mapIso b ≪≫ p =
      p.symm ≪≫ Q.mapIso (a.symm ≪≫ e ≪≫ b) ≪≫ p := by
    simp only [Iso.trans_symm, Iso.trans_assoc, Functor.mapIso_trans, Functor.mapIso_symm]
  simp only [compareAt, h, derivedCharacter_conj, derivedCharacter_strict]
  rw [Iso.trans_symm, Iso.trans_assoc]
  rw [← Iso.trans_assoc t, scale_natural, scale_character, determinantIso_trans,
    determinantIso_trans, determinantIso_symm]
  simp

private lemma compare_through (H P P' : Complex R) (h : P = P')
    (a : A.cochain ≅ P.cochain) (b : B.cochain ≅ P'.cochain)
    (ha : Nonempty (A.obj ≅ H.obj)) (hb : Nonempty (B.obj ≅ H.obj))
    (e : A.cochain ≅ B.cochain) :
    compareAt A B H (through A H P a ha) (through B H P' b hb) (Q.mapIso e) =
      determinantIso R A B e := by
  subst P'
  let p := (ha.map fun f => Q.mapIso a.symm ≪≫ f).some
  exact compareAt_strict A B H P a b p (nonempty_determinantIso P H p).some e

private def transport (f : A.obj ≅ B.obj) : determinantObject R A ≅ determinantObject R B :=
  compareAt A B (base A) (frame A _ (base_spec A))
    (frame B _ ((base_spec A).map fun g => f.symm ≪≫ g)) f

private lemma transport_strict (e : A.cochain ≅ B.cochain) :
    transport A B (Q.mapIso e) = determinantIso R A B e :=
  compare_through A B _ _ _ (strictRep_eq A B e) (identify A) (identify B)
    (base_spec A) ((base_spec A).map fun g => (Q.mapIso e).symm ≪≫ g) e

private lemma transport_trans (f : A.obj ≅ B.obj) (g : B.obj ≅ C.obj) :
    transport A C (f ≪≫ g) = transport A B f ≪≫ transport B C g := by
  have hb := (base_spec A).map fun p => f.symm ≪≫ p
  have hc := hb.map fun p => g.symm ≪≫ p
  have h (H K : Complex R) (he : H = K) (ha : Nonempty (A.obj ≅ H.obj))
      (hb : Nonempty (B.obj ≅ H.obj)) (hc : Nonempty (C.obj ≅ H.obj))
      (hb' : Nonempty (B.obj ≅ K.obj)) (hc' : Nonempty (C.obj ≅ K.obj)) :
      compareAt A C H (frame A H ha) (frame C H hc) (f ≪≫ g) =
        compareAt A B H (frame A H ha) (frame B H hb) f ≪≫
          compareAt B C K (frame B K hb') (frame C K hc') g := by
    subst K
    exact compareAt_trans A B C _ _ _ _ f g
  exact h _ _ (base_eq A B f) (base_spec A) hb hc (base_spec B)
    ((base_spec B).map fun p => g.symm ≪≫ p)

variable (R)

private def normalized : TransportSystem R where
  map A B f := transport A.complex B.complex f
  identity A := by
    change transport A.complex A.complex (Iso.refl _) = _
    rw [← Q.mapIso_refl A.complex.cochain, transport_strict, determinantIso_refl]
  composition A B C f g := transport_trans A.complex B.complex C.complex f g
  cochain_normalization A B e := transport_strict A.complex B.complex e

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

namespace WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

open MathlibExt.AlgebraicGeometry.BoundedDeterminantTransportModels
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
open MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules

/-- Transport determinant modules on actual arbitrary-amplitude derived isomorphisms. -/
public def boundedTransport (R : Type) [CommRing R] : TransportSystem R := by
  letI : ProjectiveSources R :=
    ⟨fun M _ _ => Module.Invertible.left (complete R M).trivialization⟩
  exact normalized R

end WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
