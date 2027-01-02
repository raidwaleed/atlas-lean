/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.WaldhausenFlagParts

/-!
# Lifting chains of extensions to flags

Let `F` be an exact functor between abelian categories which sends the objects of `P` to objects of
`Q`, where `P` is stable under isomorphisms and cokernels, and let `x` be a flag over an exact flag
`W` with objects in `Q`. Every chain of extensions, with fixed image, of the last object of the
first row of `x` comes from an extension of `x` by vertices over the last vertex of `W`.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.WaldhausenExactFlags

open CategoryTheory CategoryTheory.Limits CategoryTheory.FunctorMix Opposite Simplicial
open MathlibExt.ArtinRees SSet.OrdinalSum
open MathlibExt.AlgebraicTopology.StableInfinityMultiSConstruction (interval_eq_of_endpoints)

universe u v

section Join

variable {C : Type u} [Category.{v} C] {n r : ℕ}

/-- The functor between finite ordinals given by a simplicial operator. -/
abbrev opFunctor {a b : ℕ} (θ : ⦋a⦌ ⟶ ⦋b⦌) : Fin (a + 1) ⥤ Fin (b + 1) := orderFunctor θ.toOrderHom

/-- The operator collapsing the back to the last front vertex. -/
private def collapseBack (n r : ℕ) : ⦋n + 1 + r⦌ ⟶ ⦋n⦌ :=
  glue (𝟙 _) (SimplexCategory.const _ _ (Fin.last n)) fun i _ => Fin.le_last i

/-- The simplicial operator from `[n + 1 + r]` to `[r]` which sends the first `n + 1` vertices to
zero and is the identity on the last `r + 1` vertices. -/
def collapseFront (n r : ℕ) : ⦋n + 1 + r⦌ ⟶ ⦋r⦌ :=
  glue (SimplexCategory.const _ _ 0) (𝟙 _) fun _ j => Fin.zero_le j

/-- The simplicial operator from `[n + 1 + r]` to `[1]` which sends the first `n + 1` vertices to
zero and the last `r + 1` vertices to one. -/
abbrev frontBack (n r : ℕ) : ⦋n + 1 + r⦌ ⟶ ⦋1⦌ := SimplexCategory.toMk₁ ⟨n + 1, by omega⟩

/-- The operator `frontBack n r` sends the first `n + 1` vertices to zero. This is a corollary of
`SimplexCategory.toMk₁_of_castSucc_lt`. -/
lemma frontBack_inl (i : Fin (n + 1)) : frontBack n r (inl n r i) = 0 :=
  SimplexCategory.toMk₁_of_castSucc_lt _ _ i.is_lt

/-- The operator `frontBack n r` sends the last `r + 1` vertices to one. This is a corollary of
`SimplexCategory.toMk₁_of_le_castSucc`. -/
lemma frontBack_inr (j : Fin (r + 1)) : frontBack n r (inr n r j) = 1 :=
  SimplexCategory.toMk₁_of_le_castSucc _ _ (Nat.le_add_left (n + 1) j)

private lemma collapseBack_inl (i : Fin (n + 1)) : collapseBack n r (inl n r i) = i :=
  glue_inl _ _ _ i

/-- The operator `collapseFront n r` is the identity on the last `r + 1` vertices. -/
lemma collapseFront_inr (j : Fin (r + 1)) : collapseFront n r (inr n r j) = j :=
  glue_inr _ _ _ j

/-- For a functor `G` from a category with at most one map between any two objects, the composite of
the images of `f : a ⟶ b` and `g : b ⟶ c` is the image of any map `h : a ⟶ c`. -/
@[reassoc]
private lemma map_thin {J : Type*} [Category J] [Quiver.IsThin J] (G : J ⥤ C)
    {a b c : J} (f : a ⟶ b) (g : b ⟶ c) (h : a ⟶ c) : G.map f ≫ G.map g = G.map h := by
  rw [← G.map_comp, Subsingleton.elim (f ≫ g) h]

/-- **Joining two chains along a map.** -/
private lemma exists_join (R : Fin (n + 1) ⥤ C) (S : Fin (r + 1) ⥤ C)
    (g : R.obj (Fin.last n) ⟶ S.obj 0) :
    ∃ (M : Fin (n + 1 + r + 1) ⥤ C) (φ₀ : opFunctor (inl n r) ⋙ M ≅ R)
      (φ₁ : opFunctor (inr n r) ⋙ M ≅ S), ∀ b,
        M.map (toBack n b) ≫ φ₁.hom.app b = φ₀.hom.app (Fin.last n) ≫ g ≫
          S.map (homOfLE (Fin.zero_le b)) := by
  let p₁ := opFunctor (collapseBack n r)
  let p₂ := opFunctor (collapseFront n r)
  let ν : p₁ ⋙ R ⟶ p₂ ⋙ S :=
    { app := fun j => R.map (homOfLE (Fin.le_last _)) ≫ g ≫ S.map (homOfLE (Fin.zero_le _))
      naturality := fun i j f => by
        change R.map _ ≫ R.map _ ≫ g ≫ S.map _ = (R.map _ ≫ g ≫ S.map _) ≫ S.map _
        simp only [Category.assoc]
        rw [map_thin_assoc, map_thin] }
  let χ : Fin (n + 1 + r + 1) → Fin 2 := fun j => frontBack n r j
  have hχ : ∀ {i j : Fin (n + 1 + r + 1)}, (i ⟶ j) → χ i ≤ χ j :=
    fun f => (frontBack n r).toOrderHom.monotone f.le
  let M := mix ν χ hχ
  have i₀ : IsIso (Functor.whiskerLeft (opFunctor (inl n r)) (fromSource ν χ hχ)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun i => by
      have h := frontBack_inl (n := n) (r := r) i
      change IsIso ((fromSource ν χ hχ).app (inl n r i))
      rw [fromSource_app_zero ν χ hχ h (pick_of_eq_zero h _ _).symm]
      infer_instance
  have i₁ : IsIso (Functor.whiskerLeft (opFunctor (inr n r)) (toTarget ν χ hχ)) :=
    (NatTrans.isIso_iff_isIso_app _).mpr fun i => by
      have h := frontBack_inr (n := n) (r := r) i
      change IsIso ((toTarget ν χ hχ).app (inr n r i))
      rw [toTarget_app_one ν χ hχ h (pick_of_eq_one h _ _)]
      infer_instance
  let ψ₀ : opFunctor (inl n r) ⋙ p₁ ⋙ R ≅ R :=
    Functor.isoWhiskerRight (NatIso.ofComponents (F := opFunctor (inl n r) ⋙ p₁) (G := 𝟭 _)
      fun i => eqToIso (collapseBack_inl (r := r) i)) R
  let ψ₁ : opFunctor (inr n r) ⋙ p₂ ⋙ S ≅ S :=
    Functor.isoWhiskerRight (NatIso.ofComponents (F := opFunctor (inr n r) ⋙ p₂) (G := 𝟭 _)
      fun i => eqToIso (collapseFront_inr (n := n) i)) S
  let e := asIso (Functor.whiskerLeft (opFunctor (inl n r)) (fromSource ν χ hχ))
  refine ⟨M, e.symm ≪≫ ψ₀,
    asIso (Functor.whiskerLeft (opFunctor (inr n r)) (toTarget ν χ hχ)) ≪≫ ψ₁, fun b => ?_⟩
  change M.map _ ≫ (toTarget ν χ hχ).app (inr n r b) ≫ S.map _ =
    (e.inv.app (Fin.last n) ≫ R.map _) ≫ g ≫ S.map _
  rw [Category.assoc, ← Iso.app_inv, Iso.eq_inv_comp]
  change (fromSource ν χ hχ).app (inl n r (Fin.last n)) ≫ _ = _
  rw [← Category.assoc, ← (fromSource ν χ hχ).naturality, Category.assoc, ← NatTrans.comp_app_assoc,
    fromSource_toTarget]
  change R.map _ ≫ (R.map _ ≫ g ≫ S.map _) ≫ S.map _ = R.map _ ≫ g ≫ S.map _
  simp only [Category.assoc]
  rw [map_thin_assoc, map_thin]

/-- The chain obtained by joining chains of monomorphisms consists of monomorphisms. -/
private lemma mono_join {R : Fin (n + 1) ⥤ C} {S : Fin (r + 1) ⥤ C}
    {g : R.obj (Fin.last n) ⟶ S.obj 0}
    {M : Fin (n + 1 + r + 1) ⥤ C} (φ₀ : opFunctor (inl n r) ⋙ M ≅ R)
    (φ₁ : opFunctor (inr n r) ⋙ M ≅ S)
    (hφ : ∀ b, M.map (toBack n b) ≫ φ₁.hom.app b = φ₀.hom.app (Fin.last n) ≫ g ≫
      S.map (homOfLE (Fin.zero_le b)))
    (hR : ∀ {i j} (f : i ⟶ j), Mono (R.map f)) (hS : ∀ {i j} (f : i ⟶ j), Mono (S.map f))
    [Mono g] {i j : Fin (n + 1 + r + 1)} (f : i ⟶ j) : Mono (M.map f) := by
  have h₀ {a a' : Fin (n + 1)} (f : a ⟶ a') : Mono (M.map ((opFunctor (inl n r)).map f)) := by
    have := hR f
    exact NatIso.naturality_2 φ₀ f ▸ inferInstance
  have h₁ {a a' : Fin (r + 1)} (f : a ⟶ a') : Mono (M.map ((opFunctor (inr n r)).map f)) := by
    have := hS f
    exact NatIso.naturality_2 φ₁ f ▸ inferInstance
  rcases sum_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases sum_cases j with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact h₀ (homOfLE f.le : a ⟶ b)
  · have h2 : Mono (M.map (toBack n b)) := by
      have := hS (homOfLE (Fin.zero_le b))
      have : Mono (M.map (toBack n b) ≫ φ₁.hom.app b) := by rw [hφ]; infer_instance
      exact mono_of_mono _ (φ₁.hom.app b)
    have h3 := h₀ (homOfLE (Fin.le_last a))
    rw [← map_thin M ((opFunctor (inl n r)).map (homOfLE (Fin.le_last a))) (toBack n b) f]
    infer_instance
  · exact absurd f.le (not_le.mpr (inl_lt_inr b a))
  · exact h₁ (homOfLE (Nat.le_of_add_le_add_right f.le) : a ⟶ b)

/-- The map to the intervals of `[n + 1 + r]` given by the intervals of the first `n + 1` vertices
and, for each of the last `r + 1` vertices, the interval from zero to it, is injective. -/
private lemma frontRow_injective : Function.Injective (Sum.elim (opFunctor (inl n r)).mapArrow.obj
    fun b => (rowInc (n + 1 + r)).obj (inr n r b)) :=
  Function.Injective.sumElim
    (fun a a' h => interval_eq_of_endpoints (leOfHom a.hom) (leOfHom a'.hom)
      (inl_injective n r (congrArg Comma.left h)) (inl_injective n r (congrArg Comma.right h)))
    (fun _ _ h => Fin.ext (Nat.add_right_cancel
      (congrArg (fun a : Arrow (Fin (n + 1 + r + 1)) => (a.right : ℕ)) h)))
    fun a b h => (inl_lt_inr a.right b).ne (congrArg Comma.right h)

/-- **Prescribing objects of a diagram.** Let `p` be an injective map to the objects of the source
of a functor `A`, and let `ε a` be an isomorphism from `A (p a)` to `X a` for every `a`. Then `A` is
isomorphic to a functor whose object at `p a` is `X a`, by an isomorphism given there by `ε a`. -/
private lemma exists_strictify {I J : Type*} [Category J] (A : J ⥤ C) {p : I → J}
    (hp : Function.Injective p) (X : I → C) (ε : ∀ a, A.obj (p a) ≅ X a) :
    ∃ (A' : J ⥤ C) (u : A ≅ A') (hf : ∀ a, A'.obj (p a) = X a),
      ∀ a, u.hom.app _ ≫ eqToHom (hf a) = (ε a).hom := by
  have hS (j : J) : ∃ (S : C) (e : A.obj j ≅ S), ∀ a (h : p a = j), ∃ h' : S = X a,
      eqToHom (congrArg A.obj h) ≫ e.hom ≫ eqToHom h' = (ε a).hom := by
    by_cases h₁ : ∃ a, p a = j
    · obtain ⟨a, rfl⟩ := h₁
      refine ⟨X a, ε a, fun a' h => ?_⟩
      obtain rfl := hp h
      exact ⟨rfl, by simp⟩
    · exact ⟨A.obj j, Iso.refl _, fun a h => (h₁ ⟨a, h⟩).elim⟩
  choose S e hf using hS
  exact ⟨A.copyObj S e, A.isoCopyObj S e, fun a => (hf _ a rfl).choose,
    fun a => (Category.id_comp _).symm.trans (hf _ a rfl).choose_spec⟩

end Join

section Lift

variable {C D : Type u} [Category.{v} C] [Abelian C] [Category.{v} D] [Abelian D]
  {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} {m : ℕ} {W : SLevel Q m}

/-- An exact flag sends the maps between intervals with the same left end to monomorphisms. -/
lemma mono_map_of_left (W : SLevel Q m) {a b : Arrow (Fin (m + 1))} (f : a ⟶ b)
    (h : a.left = b.left) : Mono (W.obj.map f) := by
  obtain ⟨i, j, h₁⟩ := a
  obtain ⟨i', k, h₂⟩ := b
  change i = i' at h
  subst h
  have h3 := (W.property.2.2 i j k (leOfHom h₁) (leOfHom f.right)).choose_spec.mono_f
  have h4 : W.obj.map f = W.obj.map (first (leOfHom h₁) (leOfHom f.right)) :=
    congrArg W.obj.map (Subsingleton.elim _ _)
  rw [h4]
  exact h3

variable [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (hF : ∀ X, P X → Q (F.obj X))

include hF in
private lemma isSFlag_comp {k : ℕ} {A : Arrow (Fin (k + 1)) ⥤ C} (hA : IsSFlag P k A) :
    IsSFlag Q k (A ⋙ F) := ((mapLevel P Q F hF k).obj ⟨A, hA⟩).property

include hF in
/-- Let `F` be an exact functor which sends the objects of `P` to objects of `Q`, and let `W` be an
exact flag with objects in `Q`. Two flags over `W` with the same vertices are equal if there is a
map between their underlying diagrams whose components are identities, along equalities of objects,
and which is compatible with the identifications of the images of the first rows after composition
with monomorphisms of `W`. -/
lemma FlagPart.ext_row {k : ℕ} {s t : FlagPart P F W ⦋k⦌} (hv : s.vertex = t.vertex)
    (e : s.flag.obj ⟶ t.flag.obj) (hobj : ∀ a, s.flag.obj.obj a = t.flag.obj.obj a)
    (happ : ∀ a, e.app a = eqToHom (hobj a)) {X : Fin (k + 1) → Arrow (Fin (m + 1))}
    (gs : ∀ b, (orderFunctor s.vertex).mapArrow.obj ((rowInc k).obj b) ⟶ X b)
    (gt : ∀ b, (orderFunctor t.vertex).mapArrow.obj ((rowInc k).obj b) ⟶ X b)
    (hg : ∀ b, Mono (W.obj.map (gt b)))
    (h : ∀ b, F.map (e.app ((rowInc k).obj b)) ≫ t.iso.hom.app ((rowInc k).obj b) ≫
      W.obj.map (gt b) = s.iso.hom.app ((rowInc k).obj b) ≫ W.obj.map (gs b)) : s = t := by
  obtain ⟨w, A, φ⟩ := s
  obtain ⟨w', A', φ'⟩ := t
  dsimp only at hv
  subst hv
  refine FlagPart.mk_ext w e hobj happ fun a => ?_
  have h1 : Functor.whiskerRight e F ≫ φ'.hom = φ.hom := by
    refine flag_hom_ext (isSFlag_comp hF A.property) fun b => ?_
    have := hg b
    rw [← cancel_mono (W.obj.map (gt b))]
    refine (Category.assoc _ _ _).trans ((h b).trans ?_)
    exact congrArg (φ.hom.app _ ≫ W.obj.map ·) (Subsingleton.elim _ _)
  exact congr(NatTrans.app $h1 a)

variable {n r : ℕ} (x : FlagPart P F W ⦋n⦌)

/-- The monotone sequence of vertices of `W` consisting of the vertices of `x` followed by `r + 1`
copies of the last vertex of `W`. -/
private def extVertex (r : ℕ) : ⦋n + 1 + r⦌ ⟶ ⦋m⦌ :=
  glue (SimplexCategory.mkHom x.vertex) (SimplexCategory.const _ _ (Fin.last m))
    fun i _ => Fin.le_last (x.vertex i)

omit [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- The first `n + 1` terms of the sequence `extVertex x r` are the vertices of `x`. -/
private lemma extVertex_inl (i : Fin (n + 1)) : extVertex x r (inl n r i) = x.vertex i :=
  glue_inl _ _ _ i

omit [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
private lemma extVertex_inr (j : Fin (r + 1)) : extVertex x r (inr n r j) = Fin.last m :=
  glue_inr _ _ _ j

/-- The map of intervals of `W` to the interval from the first vertex of `x` to the last vertex of
`W`, from the interval between the first and the `j`-th term of the sequence `extVertex x r`. -/
private def toLast (r : ℕ) (j : Fin (n + 1 + r + 1)) :
    (orderFunctor (extVertex x r).toOrderHom).mapArrow.obj ((rowInc _).obj j) ⟶
      interval (x.vertex 0) (Fin.last m) (Fin.le_last _) :=
  Arrow.homMk (homOfLE (extVertex_inl x (0 : Fin (n + 1))).le) (homOfLE (Fin.le_last _))

/-- The map of intervals of `W` to the interval from the first vertex of `x` to the last vertex of
`W`, from the interval between the first and the `i`-th vertex of `x`. -/
def rowToLast (i : Fin (n + 1)) : (orderFunctor x.vertex).mapArrow.obj ((rowInc n).obj i) ⟶
    interval (x.vertex 0) (Fin.last m) (Fin.le_last _) :=
  Arrow.homMk (𝟙 _) (homOfLE (Fin.le_last (x.vertex i)))

omit [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
private lemma mono_rowToLast (i : Fin (n + 1)) : Mono (W.obj.map (rowToLast x i)) :=
  mono_map_of_left W _ rfl

omit [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
private lemma mono_toLast (j : Fin (n + 1 + r + 1)) : Mono (W.obj.map (toLast x r j)) :=
  mono_map_of_left W _ (extVertex_inl x (0 : Fin (n + 1)))

include hF in
/-- **Lifting chains of extensions.** Let `F` be an exact functor between abelian categories which
sends the objects of `P` to objects of `Q`, where `P` is stable under isomorphisms and cokernels,
and let `x` be a flag over an exact flag `W` with objects in `Q`. Every chain of extensions, with
fixed image, of the last object of the first row of `x` is given by an extension of `x` by vertices
over the last vertex of `W`. -/
theorem exists_lift (hiso : ∀ {X Y : C}, (X ≅ Y) → P X → P Y)
    (hcok : ∀ {X Y : C} (f : X ⟶ Y), P X → P Y → P (cokernel f))
    (σ : Fin (r + 1) ⥤ ObjectExtension P F (lastMapHom x)) :
    ∃ z : (flagExtensions x) _⦋r⦌, total z = σ := by
  -- The chain of total objects.
  have hinc := (σ.obj 0).mono_inc
  obtain ⟨M, φ₀, φ₁, hφ⟩ := exists_join x.row (σ ⋙ ObjectExtension.forget P F _) (σ.obj 0).inc
  have hφ' (b : Fin (r + 1)) : M.map (toBack n b) ≫ φ₁.hom.app b =
      φ₀.hom.app (Fin.last n) ≫ (σ.obj b).inc := by
    rw [hφ]
    exact congrArg (_ ≫ ·) (σ.map (homOfLE (Fin.zero_le b))).inc_hom
  have hM {i j} (f : i ⟶ j) : Mono (M.map f) := mono_join φ₀ φ₁ hφ
    (fun f => mono_row x.isSFlag f) (fun f => (σ.map f).mono_hom) f
  have hPM (j) : P (M.obj j) := by
    rcases sum_cases j with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact hiso (φ₀.app a).symm (x.isSFlag.1 _)
    · exact hiso (φ₁.app b).symm (σ.obj b).prop
  have hM0 : IsZero (M.obj 0) := (isZero_row_zero x.isSFlag).of_iso (φ₀.app 0)
  -- The flag of cokernels, and its comparison with the front.
  let A := cokerFlag M
  have hA : IsSFlag P (n + 1 + r) A := isSFlag_cokerFlag M hM fun f => hcok _ (hPM _) (hPM _)
  let ρ : M ≅ rowInc (n + 1 + r) ⋙ A := cokerFlagRowIso M hM0
  let ι := opFunctor (inl n r)
  let ε₀ : rowInc n ⋙ ι.mapArrow ⋙ A ≅ rowInc n ⋙ x.flag.obj :=
    Functor.isoWhiskerLeft ι ρ.symm ≪≫ φ₀
  have hA₁ : IsSFlag P n (ι.mapArrow ⋙ A) :=
    restriction_isSFlag P (inl n r).toOrderHom A hA
  let ε : ι.mapArrow ⋙ A ≅ x.flag.obj := extendRowIso hA₁ x.isSFlag ε₀
  have hε (i : Fin (n + 1)) : ε.hom.app ((rowInc n).obj i) =
      ρ.inv.app (inl n r i) ≫ φ₀.hom.app i := extendRow_row hA₁ x.isSFlag ε₀.hom i
  obtain ⟨A', u, hf, hf'⟩ := exists_strictify A frontRow_injective
    (Sum.elim x.flag.obj.obj fun b => (σ.obj b).obj)
    (Sum.rec (fun a => ε.app a) fun b => ρ.symm.app (inr n r b) ≪≫ φ₁.app b)
  -- The comparison with the flag `W`, on the chain of total objects.
  let V := extVertex x r
  let top (j : Fin (n + 1 + r + 1)) : j ⟶ inr n r (Fin.last r) :=
    homOfLE (j.is_le.trans (Nat.add_comm _ _).le)
  let θ (j : Fin (n + 1 + r + 1)) : F.obj (M.obj j) ⟶ lastObj x :=
    F.map (M.map (top j) ≫ φ₁.hom.app (Fin.last r)) ≫ (σ.obj (Fin.last r)).iso.hom
  have hθ {i j} (f : i ⟶ j) : F.map (M.map f) ≫ θ j = θ i := by
    change _ ≫ F.map _ ≫ _ = F.map _ ≫ _
    rw [← Category.assoc, ← F.map_comp, ← Category.assoc, ← M.map_comp]
    rfl
  have hθ₁ (b : Fin (r + 1)) : θ (inr n r b) = F.map (φ₁.hom.app b) ≫ (σ.obj b).iso.hom := by
    let f : b ⟶ Fin.last r := homOfLE (Fin.le_last b)
    have h1 : M.map (top (inr n r b)) ≫ φ₁.hom.app (Fin.last r) =
        φ₁.hom.app b ≫ (σ.map f).hom := φ₁.hom.naturality f
    change F.map _ ≫ _ = _
    rw [h1, F.map_comp, Category.assoc, (σ.map f).map_hom]
  have hθ₀ (i : Fin (n + 1)) : θ (inl n r i) = F.map (φ₀.hom.app i) ≫
      x.iso.hom.app ((rowInc n).obj i) ≫ W.obj.map (rowToLast x i) := by
    let f : i ⟶ Fin.last n := homOfLE (Fin.le_last i)
    have h1 : M.map (ι.map f) ≫ φ₀.hom.app (Fin.last n) = φ₀.hom.app i ≫ x.row.map f :=
      φ₀.hom.naturality f
    rw [← hθ (ι.map f), ← hθ (toBack n (Fin.last r)), hθ₁, ← F.map_comp_assoc (M.map (toBack n _)),
      hφ', F.map_comp_assoc, (σ.obj _).fac, ← F.map_comp_assoc, h1, F.map_comp_assoc]
    refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
    rw [row_map_iso, Category.assoc]
    exact congrArg (_ ≫ ·) (map_thin _ _ _ _)
  have hγ (j : Fin (n + 1 + r + 1)) : ∃ γ : F.obj (M.obj j) ≅
      (restriction V.toOrderHom W.obj).obj ((rowInc _).obj j),
      γ.hom ≫ W.obj.map (toLast x r j) = θ j := by
    rcases sum_cases j with ⟨i, rfl⟩ | ⟨b, rfl⟩
    · have e : (orderFunctor x.vertex).mapArrow.obj ((rowInc n).obj i) =
          (orderFunctor V.toOrderHom).mapArrow.obj ((rowInc _).obj (inl n r i)) :=
        interval_eq_of_endpoints _ _ (extVertex_inl x 0).symm (extVertex_inl x i).symm
      refine ⟨F.mapIso (φ₀.app i) ≪≫ x.iso.app ((rowInc n).obj i) ≪≫ W.obj.mapIso (eqToIso e), ?_⟩
      rw [hθ₀]
      change (F.map _ ≫ x.iso.hom.app _ ≫ W.obj.map _) ≫ W.obj.map _ = _
      rw [Category.assoc, Category.assoc, map_thin _ _ _ (rowToLast x i)]
      rfl
    · have e : interval (x.vertex 0) (Fin.last m) (Fin.le_last _) =
          (orderFunctor V.toOrderHom).mapArrow.obj ((rowInc _).obj (inr n r b)) :=
        interval_eq_of_endpoints _ _ (extVertex_inl x 0).symm (extVertex_inr x b).symm
      refine ⟨F.mapIso (φ₁.app b) ≪≫ (σ.obj b).iso ≪≫ W.obj.mapIso (eqToIso e), ?_⟩
      rw [hθ₁]
      change (F.map _ ≫ (σ.obj b).iso.hom ≫ W.obj.map _) ≫ W.obj.map _ = _
      rw [Category.assoc, Category.assoc, map_thin _ _ _ (𝟙 _), W.obj.map_id, Category.comp_id]
      rfl
  choose γ hγ using hγ
  let Γ : M ⋙ F ≅ rowInc _ ⋙ restriction V.toOrderHom W.obj :=
      NatIso.ofComponents γ fun {i j} f => by
    have := mono_toLast x (r := r) j
    rw [← cancel_mono (W.obj.map (toLast x r j)), Category.assoc, Category.assoc, hγ]
    exact (hθ f).trans ((hγ i).symm.trans (congrArg (_ ≫ ·) (map_thin _ _ _ _).symm))
  -- The flag.
  have hA' : IsSFlag P (n + 1 + r) A' := hA.of_iso hiso u
  have hVW : IsSFlag Q (n + 1 + r) (restriction V.toOrderHom W.obj) :=
    restriction_isSFlag Q V.toOrderHom W.obj W.property
  let Φ : A ⋙ F ≅ restriction V.toOrderHom W.obj :=
    extendRowIso (isSFlag_comp hF hA) hVW (Functor.isoWhiskerRight ρ.symm F ≪≫ Γ)
  have hΦ (j) : Φ.hom.app ((rowInc _).obj j) = F.map (ρ.inv.app j) ≫ (γ j).hom :=
    extendRow_row (isSFlag_comp hF hA) hVW (Functor.isoWhiskerRight ρ.symm F ≪≫ Γ).hom j
  let s : FlagPart P F W ⦋n + 1 + r⦌ :=
    ⟨V.toOrderHom, ⟨A', hA'⟩, Functor.isoWhiskerRight u.symm F ≪≫ Φ⟩
  have hs (j) : s.iso.hom.app ((rowInc _).obj j) ≫ W.obj.map (toLast x r j) =
      F.map (u.inv.app _ ≫ ρ.inv.app j) ≫ θ j := by
    change (F.map _ ≫ Φ.hom.app _) ≫ _ = _
    rw [hΦ, Category.assoc, Category.assoc, hγ, F.map_comp, Category.assoc]
    rfl
  have hfu (a) : eqToHom (hf (.inl a)) = u.inv.app _ ≫ ε.hom.app a :=
    (u.app _).eq_inv_comp.mpr (hf' (.inl a))
  have hbu (b) : eqToHom (hf (.inr b)) = u.inv.app _ ≫ ρ.inv.app (inr n r b) ≫ φ₁.hom.app b :=
    (u.app _).eq_inv_comp.mpr (hf' (.inr b))
  have hfront : s.res (inl n r) = x := by
    refine FlagPart.ext_row hF (OrderHom.ext _ _ (funext fun i => extVertex_inl x i))
      (Functor.whiskerLeft ι.mapArrow u.inv ≫ ε.hom) (fun a => hf (.inl a)) (fun a => (hfu a).symm)
      (fun b => toLast x r (inl n r b)) (rowToLast x) (mono_rowToLast x) fun b => ?_
    refine Eq.trans ?_ (hs (inl n r b)).symm
    have h1 : (Functor.whiskerLeft ι.mapArrow u.inv ≫ ε.hom).app ((rowInc n).obj b) =
        (u.inv.app _ ≫ ρ.inv.app (inl n r b)) ≫ φ₀.hom.app b :=
      (congrArg (u.inv.app _ ≫ ·) (hε b)).trans (Category.assoc _ _ _).symm
    refine (congrArg (fun f => F.map f ≫ _) h1).trans ?_
    rw [hθ₀, F.map_comp, Category.assoc]
  let z : (flagExtensions x) _⦋r⦌ := ⟨s, hfront, fun j =>
    (vert_flagCut (P := P) (F := F) (W := W) s _).mpr (extVertex_inr x j)⟩
  have hinr {b : Fin (r + 1)} {j} (f : j ⟶ inr n r b) :
      A'.map ((rowInc _).map f) ≫ eqToHom (hf (.inr b)) =
        u.inv.app _ ≫ ρ.inv.app j ≫ M.map f ≫ φ₁.hom.app b := by
    rw [hbu, ← Category.assoc, u.inv.naturality, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (ρ.inv.naturality f)
  refine ⟨z, ObjectExtension.functor_ext (fun b => ObjectExtension.ext_of_eq (hf (.inr b)) ?_ ?_)
    fun {b b'} f => ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hinr (toBack n b))).trans ?_)
    rw [hφ']
    have h1 := (hfu _).trans (congrArg (u.inv.app _ ≫ ·) (hε (Fin.last n)))
    refine (congrArg (_ ≫ ·) (?_ : _ = eqToHom (hf (.inl _)) ≫ (σ.obj b).inc)).trans
      ((eqToHom_trans_assoc _ _ _).trans (Category.id_comp _))
    rw [h1]
    simp only [Category.assoc]
    rfl
  · refine Eq.trans ?_ ((hs (inr n r b)).symm.trans ?_)
    · rw [hθ₁, hbu, ← Category.assoc]
      exact (congrArg (· ≫ _) (F.map_comp _ _)).trans (Category.assoc _ _ _)
    · exact congrArg (_ ≫ W.obj.map ·) (Subsingleton.elim _ _)
  · refine (hinr _).trans ?_
    have h1 : M.map ((opFunctor (inr n r)).map f) ≫ φ₁.hom.app b' =
        φ₁.hom.app b ≫ (σ.map f).hom := φ₁.hom.naturality f
    refine (congrArg (_ ≫ _ ≫ ·) h1).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ _) (hbu b)).symm
    simp only [Category.assoc]

end Lift

end MathlibExt.AlgebraicGeometry.WaldhausenExactFlags
