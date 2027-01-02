/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.StableComplexIsomorphisms
public import MathlibExt.AlgebraicGeometry.ContractibleProjectiveSplittings

/-!
# Strict lifts of derived automorphisms

Let `A` be a bounded complex of finite projectives over a commutative ring. Suppose that
for bounded families `F` and `G` of finite projectives there is a cochain isomorphism
between `A × F.disk` and `A × G.disk`, with the same `A` on both sides. There exists a
bounded family of finite projectives whose addition to both `F` and `G` makes them
degreewise isomorphic.

Every derived automorphism of `A` lifts along the first inclusion to a strict automorphism
of `A × S` for some bounded complex `S` of finite projectives representing zero.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants

open CategoryTheory CategoryTheory.Limits DerivedCategory

attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R]

namespace Family

variable (A : Complex R) (F G : Family R)

private def regroup (C T M N : ModuleCat.{0} R) :
    (((C × T) × M) × N) ≃ₗ[R] T × C × M × N :=
  LinearEquiv.prodAssoc R _ _ _ ≪≫ₗ
    ((LinearEquiv.prodComm R C T).prodCongr (LinearEquiv.refl R _)) ≪≫ₗ
    LinearEquiv.prodAssoc R _ _ _

private lemma next_term (i : ℤ)
    (e : (A.prod F.disk).cochain ≅ (A.prod G.disk).cochain)
    (T : ModuleCat.{0} R) [Module.Finite R T] [Module.Projective R T]
    (f : (T × F.X i) ≃ₗ[R] T × G.X i) :
    ∃ S : ModuleCat.{0} R, Module.Finite R S ∧ Module.Projective R S ∧
      Nonempty ((S × F.X (i + 1)) ≃ₗ[R] S × G.X (i + 1)) := by
  let C := A.cochain.X i
  let s := LinearEquiv.prodAssoc R C T (F.X i) ≪≫ₗ
    ((LinearEquiv.refl R C).prodCongr f) ≪≫ₗ (LinearEquiv.prodAssoc R C T (G.X i)).symm
  let u := ((HomologicalComplex.eval _ _ i).mapIso e).toLinearEquiv
  refine ⟨ModuleCat.of R ((C × T) × G.X i), inferInstanceAs (Module.Finite R ((C × T) × G.X i)),
    inferInstanceAs (Module.Projective R ((C × T) × G.X i)), ⟨?_⟩⟩
  exact (s.symm.prodCongr (LinearEquiv.refl R (F.X (i + 1)))) ≪≫ₗ
    regroup C T (F.X i) (F.X (i + 1)) ≪≫ₗ
    ((LinearEquiv.refl R T).prodCongr u) ≪≫ₗ
    (regroup C T (G.X i) (G.X (i + 1))).symm

private lemma common_family (e : (A.prod F.disk).cochain ≅ (A.prod G.disk).cochain) :
    ∃ T : Family R, Nonempty (∀ i, (T.X i × F.X i) ≃ₗ[R] T.X i × G.X i) := by
  obtain ⟨a, b, hf⟩ := F.bounded
  obtain ⟨c, d, hg⟩ := G.bounded
  let out (i : ℤ) := i < min a c ∨ max b d < i
  let P (i : ℤ) := ∃ T : ModuleCat.{0} R, Module.Finite R T ∧ Module.Projective R T ∧
    (out i → IsZero T) ∧ Nonempty ((T × F.X i) ≃ₗ[R] T × G.X i)
  have outside (i : ℤ) (hi : out i) : P i := by
    unfold out at hi
    have := ModuleCat.isZero_iff_subsingleton.mp (hf i (by omega))
    have := ModuleCat.isZero_iff_subsingleton.mp (hg i (by omega))
    exact ⟨F.X i, inferInstance, inferInstance, fun _ => hf i (by omega),
      ⟨LinearEquiv.ofSubsingleton _ _⟩⟩
  have above (n : ℕ) : P (min a c - 1 + n) := by
    induction n with
    | zero => exact outside _ (Or.inl (by omega))
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      by_cases h : out (min a c - 1 + n + 1)
      · exact outside _ h
      obtain ⟨T, ht, hp, _, ⟨f⟩⟩ := ih
      obtain ⟨S, hs, hq, g⟩ := next_term A F G _ e T f
      exact ⟨S, hs, hq, fun ho => (h ho).elim, g⟩
  have all (i : ℤ) : P i := by
    by_cases hi : i < min a c
    · exact outside i (Or.inl hi)
    have he : min a c - 1 + ((i - (min a c - 1)).toNat : ℤ) = i := by omega
    exact he ▸ above (i - (min a c - 1)).toNat
  unfold P at all
  choose T ht hp hz he using all
  exact ⟨{ X := T, bounded := ⟨min a c, max b d, hz⟩, finite := ht, projective := hp },
    ⟨fun i => (he i).some⟩⟩

private def diskCongr (T : Family R) (f : ∀ i, (T.X i × F.X i) ≃ₗ[R] T.X i × G.X i) :
    (F.disk.prod T.disk).cochain ≅ (G.disk.prod T.disk).cochain := by
  let u (i : ℤ) := (LinearEquiv.prodComm R (F.X i) (T.X i)) ≪≫ₗ f i ≪≫ₗ
    (LinearEquiv.prodComm R (T.X i) (G.X i))
  let w (Z : Family R) (i : ℤ) :=
    LinearEquiv.prodProdProdComm R (Z.X i) (Z.X (i + 1)) (T.X i) (T.X (i + 1))
  let v (i : ℤ) := w F i ≪≫ₗ ((u i).prodCongr (u (i + 1))) ≪≫ₗ (w G i).symm
  refine HomologicalComplex.Hom.isoOfComponents (fun i => (v i).toModuleIso) ?_
  intro i j hij
  change i + 1 = j at hij
  subst j
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change (G.disk.cochain.d i (i + 1) (v i (x, y)).1,
    T.disk.cochain.d i (i + 1) (v i (x, y)).2) =
    v (i + 1) (F.disk.cochain.d i (i + 1) x, T.disk.cochain.d i (i + 1) y)
  erw [G.d_apply, T.d_apply, F.d_apply, T.d_apply]
  change _ = ((((u (i + 1)) (x.2, y.2)).1, ((u (i + 1 + 1)) 0).1),
    (((u (i + 1)) (x.2, y.2)).2, ((u (i + 1 + 1)) 0).2))
  rw [map_zero]
  rfl

end Family

namespace Complex

variable {A B K D : Complex R}

/-- For bounded complexes of finite projectives over a commutative ring, extend a
cochain isomorphism `A × K ≅ B × D` by the identity on another such complex `T` and
regroup the products. -/
@[expose] def extend (e : (A.prod K).cochain ≅ (B.prod D).cochain) (T : Complex R) :
    (A.prod (K.prod T)).cochain ≅ (B.prod (D.prod T)).cochain :=
  (A.assocIso K T).symm ≪≫ prodIso e (Iso.refl T.cochain) ≪≫ B.assocIso D T

/-- For bounded complexes of finite projectives over a commutative ring, suppose a
cochain isomorphism `A × K ≅ B × D` agrees with a derived morphism from `A` to `B` along
the first inclusions. Extending by the identity on another such complex and regrouping
preserves this agreement. -/
lemma incl_extend (e : (A.prod K).cochain ≅ (B.prod D).cochain) (T : Complex R)
    {u : A.obj ⟶ B.obj} (he : Q.map (A.incl K) ≫ Q.map e.hom = u ≫ Q.map (B.incl D)) :
    Q.map (A.incl (K.prod T)) ≫ Q.map (extend e T).hom = u ≫ Q.map (B.incl (D.prod T)) := by
  rw [← incl_assoc, ← incl_assoc B, extend, Iso.trans_hom, Iso.symm_hom, Iso.trans_hom,
    ← Functor.map_comp, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc ((A.prod K).incl T), incl_prodIso, Category.assoc e.hom,
    Functor.map_comp, Functor.map_comp, ← Category.assoc, he, Category.assoc,
    ← Functor.map_comp]

variable (A)

/-- Given a derived automorphism `u` of a bounded complex `A` of finite projectives over a
commutative ring, there exist a bounded complex `S` of finite projectives representing zero and
a cochain automorphism of `A × S` such that the first inclusion intertwines `u` and this
automorphism in the derived category. -/
theorem stableLoop (u : A.obj ≅ A.obj) :
    ∃ (S : Complex R) (_ : IsZero S.obj) (a : (A.prod S).cochain ≅ (A.prod S).cochain),
      Q.map (A.incl S) ≫ Q.map a.hom = u.hom ≫ Q.map (A.incl S) := by
  obtain ⟨K, hK, e, he⟩ := A.stableComparison A u
  let F := K.cycleFamily hK
  let G := A.terms
  let s : (A.prod F.disk).cochain ≅ (A.prod G.disk).cochain :=
    prodIso (Iso.refl A.cochain) (K.diskIso hK).symm ≪≫ e
  obtain ⟨T, ⟨f⟩⟩ := Family.common_family A F G s
  let t : (G.disk.prod T.disk).cochain ≅ (K.prod T.disk).cochain :=
    (Family.diskCongr F G T f).symm ≪≫ prodIso (K.diskIso hK).symm (Iso.refl T.disk.cochain)
  refine ⟨K.prod T.disk, K.prod_zero _ hK T.disk_zero,
    extend e T.disk ≪≫ prodIso (Iso.refl A.cochain) t, ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, ← Category.assoc, incl_extend e T.disk he,
    Category.assoc, ← Functor.map_comp, incl_prodIso, Iso.refl_hom, Category.id_comp]

end Complex

end MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
