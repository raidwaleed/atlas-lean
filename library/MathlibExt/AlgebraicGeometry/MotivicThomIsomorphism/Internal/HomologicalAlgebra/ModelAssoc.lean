/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.HomologicalAlgebra.ModelCup

/-!
# Associativity of products in the derived category

A `DerivedTensor` is a tensor product of complexes together with a functor of two variables on the
derived category which it computes on resolutions. Suppose that the tensor product of complexes
has a natural associativity map `α`. Then the maps of tensor products induced by maps in the
derived category are associative (`hom_assoc`), and so are products of classes, if the maps of
coefficients are associative (`prod_assoc`). The proofs replace two of the three complexes by
resolutions, so that all maps come from maps of complexes.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory

variable (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory A]

/- A tensor product of complexes and a functor of two variables on the derived category that it
computes on resolutions. -/
public structure DerivedTensor where
  /- The tensor product of two complexes. -/
  obj : CochainComplex A ℤ → CochainComplex A ℤ → CochainComplex A ℤ
  /- The tensor product of two maps. -/
  map : ∀ {X X' Y Y' : CochainComplex A ℤ} (_ : X ⟶ X') (_ : Y ⟶ Y'), obj X Y ⟶ obj X' Y'
  map_id : ∀ X Y : CochainComplex A ℤ, map (𝟙 X) (𝟙 Y) = 𝟙 _
  map_comp : ∀ {X X' X'' Y Y' Y'' : CochainComplex A ℤ} (f : X ⟶ X') (g : Y ⟶ Y') (f' : X' ⟶ X'')
    (g' : Y' ⟶ Y''), map f g ≫ map f' g' = map (f ≫ f') (g ≫ g')
  /- The functor on the derived category. -/
  functor : DerivedCategory A ⥤ DerivedCategory A ⥤ DerivedCategory A
  /- The comparison with the tensor product of complexes. -/
  cmp : ∀ X Y : CochainComplex A ℤ, (functor.obj (Q.obj X)).obj (Q.obj Y) ⟶ Q.obj (obj X Y)
  natural : ∀ {X X' Y Y' : CochainComplex A ℤ} (f : X ⟶ X') (g : Y ⟶ Y'),
    ((functor.map (Q.map f)).app (Q.obj Y) ≫ (functor.obj (Q.obj X')).map (Q.map g)) ≫ cmp X' Y' =
      cmp X Y ≫ Q.map (map f g)
  res₁ : ∀ X : CochainComplex A ℤ, ∃ (X' : CochainComplex A ℤ) (ρ : X' ⟶ X),
    QuasiIso ρ ∧ ∀ Y, IsIso (cmp X' Y)
  res₂ : ∀ Y : CochainComplex A ℤ, ∃ (Y' : CochainComplex A ℤ) (ρ : Y' ⟶ Y),
    QuasiIso ρ ∧ ∀ X, IsIso (cmp X Y')

namespace DerivedTensor
variable {A} (T : DerivedTensor A)

/- The map of the functor induced by two maps in the derived category. -/
@[expose] public noncomputable def dmap {X X' Y Y' : DerivedCategory A} (w : X ⟶ X') (v : Y ⟶ Y') :
    (T.functor.obj X).obj Y ⟶ (T.functor.obj X').obj Y' :=
  (T.functor.map w).app Y ≫ (T.functor.obj X').map v

private theorem dmap_comp {X X' X'' Y Y' Y'' : DerivedCategory A} (w : X ⟶ X') (v : Y ⟶ Y')
    (w' : X' ⟶ X'') (v' : Y' ⟶ Y'') : T.dmap w v ≫ T.dmap w' v' = T.dmap (w ≫ w') (v ≫ v') := by
  simp only [dmap, Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality_assoc]

private theorem dmap_id (X Y : DerivedCategory A) : T.dmap (𝟙 X) (𝟙 Y) = 𝟙 _ := by
  simp [dmap]

variable {X X' Y Y' W W' P L M R : CochainComplex A ℤ}

private theorem natural' (f : X ⟶ X') (g : Y ⟶ Y') :
    T.dmap (Q.map f) (Q.map g) ≫ T.cmp X' Y' = T.cmp X Y ≫ Q.map (T.map f g) := T.natural f g

/- The map of tensor products of complexes induced by two maps in the derived category. -/
@[expose] public noncomputable def hom (_h : IsIso (T.cmp X Y)) (w : Q.obj X ⟶ Q.obj P)
    (v : Q.obj Y ⟶ Q.obj L) : Q.obj (T.obj X Y) ⟶ Q.obj (T.obj P L) :=
  (asIso (T.cmp X Y)).inv ≫ T.dmap w v ≫ T.cmp P L

/- The defining property of the map of tensor products. -/
public theorem cmp_hom (h : IsIso (T.cmp X Y)) (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) :
    T.cmp X Y ≫ T.hom h w v = T.dmap w v ≫ T.cmp P L :=
  (asIso (T.cmp X Y)).hom_inv_id_assoc _

private theorem hom_unique (h : IsIso (T.cmp X Y)) (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L)
    (a : Q.obj (T.obj X Y) ⟶ Q.obj (T.obj P L))
    (ha : T.cmp X Y ≫ a = T.dmap w v ≫ T.cmp P L) : T.hom h w v = a := by
  apply (cancel_epi (T.cmp X Y)).mp
  rw [ha, cmp_hom]

private theorem hom_Q (h : IsIso (T.cmp X Y)) (g : X ⟶ P) (l : Y ⟶ L) :
    T.hom h (Q.map g) (Q.map l) = Q.map (T.map g l) :=
  T.hom_unique h _ _ _ (T.natural' g l).symm

private theorem hom_comp (h : IsIso (T.cmp X Y)) (h' : IsIso (T.cmp P L)) (w : Q.obj X ⟶ Q.obj P)
    (v : Q.obj Y ⟶ Q.obj L) (w' : Q.obj P ⟶ Q.obj R) (v' : Q.obj L ⟶ Q.obj M) :
    T.hom h w v ≫ T.hom h' w' v' = T.hom h (w ≫ w') (v ≫ v') := by
  refine (T.hom_unique h _ _ _ ?_).symm
  rw [← Category.assoc, cmp_hom, Category.assoc, cmp_hom, ← Category.assoc, dmap_comp]

private theorem hom_id (h : IsIso (T.cmp X Y)) : T.hom h (𝟙 (Q.obj X)) (𝟙 (Q.obj Y)) = 𝟙 _ := by
  apply T.hom_unique
  rw [dmap_id, Category.comp_id, Category.id_comp]

private theorem hom_isIso (h : IsIso (T.cmp X Y)) (h' : IsIso (T.cmp P L)) (w : Q.obj X ⟶ Q.obj P)
    (v : Q.obj Y ⟶ Q.obj L) [IsIso w] [IsIso v] : IsIso (T.hom h w v) :=
  ⟨T.hom h' (inv w) (inv v),
    by rw [hom_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, hom_id],
    by rw [hom_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, hom_id]⟩

private theorem hom_Q_comp (h : IsIso (T.cmp X Y)) (h' : IsIso (T.cmp X' Y')) (i : X' ⟶ X)
    (l : Y' ⟶ Y) (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) :
    Q.map (T.map i l) ≫ T.hom h w v = T.hom h' (Q.map i ≫ w) (Q.map l ≫ v) := by
  rw [← T.hom_Q h', hom_comp]

private theorem hom_comp_Q (h : IsIso (T.cmp X Y)) {P' L' : CochainComplex A ℤ}
    (w : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) (a : P ⟶ P') (b : L ⟶ L') :
    T.hom h (w ≫ Q.map a) (v ≫ Q.map b) = T.hom h w v ≫ Q.map (T.map a b) := by
  apply T.hom_unique
  rw [← Category.assoc, cmp_hom, Category.assoc, ← natural', ← Category.assoc, dmap_comp]

/- Every map in the derived category is a roof over a resolution for the first variable. -/
private theorem roof₁ (u : Q.obj X ⟶ Q.obj P) :
    ∃ (X' : CochainComplex A ℤ) (i : X' ⟶ X) (_ : IsIso (Q.map i)) (f : X' ⟶ P),
      (∀ Y, IsIso (T.cmp X' Y)) ∧ Q.map i ≫ u = Q.map f := by
  obtain ⟨X₁, s, hs, f, rfl⟩ := right_fac u
  obtain ⟨X', ρ, hρ, hX⟩ := T.res₁ X₁
  have : IsIso (Q.map ρ) := (isIso_Q_map_iff_quasiIso _ _).2 hρ
  refine ⟨X', ρ ≫ s, ?_, ρ ≫ f, hX, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]

/- Every map in the derived category is a roof over a resolution for the second variable. -/
private theorem roof₂ (v : Q.obj Y ⟶ Q.obj L) :
    ∃ (Y' : CochainComplex A ℤ) (l : Y' ⟶ Y) (_ : IsIso (Q.map l)) (g : Y' ⟶ L),
      (∀ X, IsIso (T.cmp X Y')) ∧ Q.map l ≫ v = Q.map g := by
  obtain ⟨Y₁, s, hs, g, rfl⟩ := right_fac v
  obtain ⟨Y', ρ, hρ, hY⟩ := T.res₂ Y₁
  have : IsIso (Q.map ρ) := (isIso_Q_map_iff_quasiIso _ _).2 hρ
  refine ⟨Y', ρ ≫ s, ?_, ρ ≫ g, hY, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · rw [Functor.map_comp, Functor.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]

/- The comparison is invertible at a retract in the first variable. -/
public theorem isIso_of_retract₁ (i : X ⟶ X') (r : X' ⟶ X) (hir : i ≫ r = 𝟙 X)
    (h : IsIso (T.cmp X' Y)) : IsIso (T.cmp X Y) := by
  have e₁ := T.natural' i (𝟙 Y)
  have e₂ := T.natural' r (𝟙 Y)
  refine ⟨Q.map (T.map i (𝟙 Y)) ≫ inv (T.cmp X' Y) ≫ T.dmap (Q.map r) (Q.map (𝟙 Y)), ?_, ?_⟩
  · rw [← Category.assoc, ← e₁, Category.assoc, IsIso.hom_inv_id_assoc, dmap_comp, ← Q.map_comp,
      ← Q.map_comp, hir, Category.comp_id, Q.map_id, Q.map_id, dmap_id]
  · rw [Category.assoc, Category.assoc, e₂, IsIso.inv_hom_id_assoc, ← Q.map_comp, T.map_comp, hir,
      Category.comp_id, T.map_id, Q.map_id]

/- The comparison is invertible at a retract in the second variable. -/
public theorem isIso_of_retract₂ (i : Y ⟶ Y') (r : Y' ⟶ Y) (hir : i ≫ r = 𝟙 Y)
    (h : IsIso (T.cmp X Y')) : IsIso (T.cmp X Y) := by
  have e₁ := T.natural' (𝟙 X) i
  have e₂ := T.natural' (𝟙 X) r
  refine ⟨Q.map (T.map (𝟙 X) i) ≫ inv (T.cmp X Y') ≫ T.dmap (Q.map (𝟙 X)) (Q.map r), ?_, ?_⟩
  · rw [← Category.assoc, ← e₁, Category.assoc, IsIso.hom_inv_id_assoc, dmap_comp, ← Q.map_comp,
      ← Q.map_comp, hir, Category.comp_id, Q.map_id, Q.map_id, dmap_id]
  · rw [Category.assoc, Category.assoc, e₂, IsIso.inv_hom_id_assoc, ← Q.map_comp, T.map_comp, hir,
      Category.comp_id, T.map_id, Q.map_id]

section Assoc
variable (α : ∀ X Y W : CochainComplex A ℤ, T.obj (T.obj X Y) W ⟶ T.obj X (T.obj Y W))
  (hα : ∀ {X X' Y Y' W W' : CochainComplex A ℤ} (f : X ⟶ X') (g : Y ⟶ Y') (h : W ⟶ W'),
    T.map (T.map f g) h ≫ α X' Y' W' = α X Y W ≫ T.map f (T.map g h))

include hα in
/- **Maps of tensor products induced by maps in the derived category are associative.** -/
private theorem hom_assoc (h₁₂ : IsIso (T.cmp X Y)) (h₂₃ : IsIso (T.cmp Y W))
    (h : IsIso (T.cmp (T.obj X Y) W)) (h' : IsIso (T.cmp X (T.obj Y W))) (u : Q.obj X ⟶ Q.obj P)
    (v : Q.obj Y ⟶ Q.obj L) (w : Q.obj W ⟶ Q.obj M) :
    T.hom h (T.hom h₁₂ u v) w ≫ Q.map (α P L M) =
      Q.map (α X Y W) ≫ T.hom h' u (T.hom h₂₃ v w) := by
  obtain ⟨X₀, i, hi, f, hX, ef⟩ := T.roof₁ u
  obtain ⟨Y₀, j, hj, g, -, eg⟩ := T.roof₁ v
  obtain ⟨W₀, l, hl, m, hW, em⟩ := T.roof₂ w
  have hij : IsIso (Q.map (T.map i j)) := by
    rw [← T.hom_Q (hX Y₀)]
    exact T.hom_isIso _ h₁₂ _ _
  have hE : IsIso (Q.map (T.map (T.map i j) l)) := by
    rw [← T.hom_Q (hW _)]
    exact T.hom_isIso _ h _ _
  have n₁ := congrArg Q.map (hα f g m)
  have n₂ := congrArg Q.map (hα i j l)
  rw [Q.map_comp, Q.map_comp] at n₁ n₂
  apply (cancel_epi (Q.map (T.map (T.map i j) l))).mp
  rw [← Category.assoc, T.hom_Q_comp h (hW _), T.hom_Q_comp h₁₂ (hX Y₀), ef, eg, em, T.hom_Q,
    T.hom_Q, n₁, ← Category.assoc, n₂, Category.assoc, T.hom_Q_comp h' (hX _),
    T.hom_Q_comp h₂₃ (hW _), ef, eg, em, T.hom_Q, T.hom_Q]

/- The product of two maps in the derived category, along maps `φ` of the sources and `τ` of the
targets. -/
@[expose] public noncomputable def prod (h : IsIso (T.cmp X Y)) (φ : W ⟶ T.obj X Y)
    (τ : T.obj P L ⟶ R) (u : Q.obj X ⟶ Q.obj P) (v : Q.obj Y ⟶ Q.obj L) : Q.obj W ⟶ Q.obj R :=
  Q.map φ ≫ T.hom h u v ≫ Q.map τ

variable {X₁₂ X₂₃ X₀ X₀' P₁ P₂ P₃ P₁₂ P₂₃ P₀ : CochainComplex A ℤ} (φ₁₂ : X₁₂ ⟶ T.obj X Y)
  (φ₂₃ : X₂₃ ⟶ T.obj Y W) (φ : X₀ ⟶ T.obj X₁₂ W) (φ' : X₀' ⟶ T.obj X X₂₃) (a : X₀ ⟶ X₀')
  (τ₁₂ : T.obj P₁ P₂ ⟶ P₁₂) (τ₂₃ : T.obj P₂ P₃ ⟶ P₂₃) (τ : T.obj P₁₂ P₃ ⟶ P₀)
  (τ' : T.obj P₁ P₂₃ ⟶ P₀)

include hα in
/- **Products are associative**, if the maps of the sources are coassociative and the maps of the
targets are associative. -/
public theorem prod_assoc (h₁₂ : IsIso (T.cmp X Y)) (h₂₃ : IsIso (T.cmp Y W))
    (h : IsIso (T.cmp X₁₂ W)) (h' : IsIso (T.cmp X X₂₃)) (k : IsIso (T.cmp (T.obj X Y) W))
    (k' : IsIso (T.cmp X (T.obj Y W)))
    (ha : φ ≫ T.map φ₁₂ (𝟙 W) ≫ α X Y W = a ≫ φ' ≫ T.map (𝟙 X) φ₂₃)
    (hτ : T.map τ₁₂ (𝟙 P₃) ≫ τ = α _ _ _ ≫ T.map (𝟙 P₁) τ₂₃ ≫ τ')
    (u : Q.obj X ⟶ Q.obj P₁) (v : Q.obj Y ⟶ Q.obj P₂) (w : Q.obj W ⟶ Q.obj P₃) :
    Q.map a ≫ T.prod h' φ' τ' u (T.prod h₂₃ φ₂₃ τ₂₃ v w) =
      T.prod h φ τ (T.prod h₁₂ φ₁₂ τ₁₂ u v) w := by
  have k₁ : T.hom h (T.prod h₁₂ φ₁₂ τ₁₂ u v) w =
      Q.map (T.map φ₁₂ (𝟙 W)) ≫ T.hom k (T.hom h₁₂ u v) w ≫ Q.map (T.map τ₁₂ (𝟙 P₃)) := by
    unfold prod
    rw [← T.hom_comp_Q, T.hom_Q_comp k h, Q.map_id, Q.map_id, Category.id_comp, Category.comp_id]
  have k₂ : T.hom h' u (T.prod h₂₃ φ₂₃ τ₂₃ v w) =
      Q.map (T.map (𝟙 X) φ₂₃) ≫ T.hom k' u (T.hom h₂₃ v w) ≫ Q.map (T.map (𝟙 P₁) τ₂₃) := by
    unfold prod
    rw [← T.hom_comp_Q, T.hom_Q_comp k' h', Q.map_id, Q.map_id, Category.id_comp, Category.comp_id]
  have key := T.hom_assoc α hα h₁₂ h₂₃ k k' u v w
  have ha' := congrArg Q.map ha
  have hτ' := congrArg Q.map hτ
  simp only [Q.map_comp] at ha' hτ'
  have e₁ : T.prod h' φ' τ' u (T.prod h₂₃ φ₂₃ τ₂₃ v w) =
      Q.map φ' ≫ T.hom h' u (T.prod h₂₃ φ₂₃ τ₂₃ v w) ≫ Q.map τ' := rfl
  have e₂ : T.prod h φ τ (T.prod h₁₂ φ₁₂ τ₁₂ u v) w =
      Q.map φ ≫ T.hom h (T.prod h₁₂ φ₁₂ τ₁₂ u v) w ≫ Q.map τ := rfl
  rw [e₁, e₂, k₁, k₂]
  simp only [Category.assoc]
  rw [hτ', reassoc_of% key, reassoc_of% ha']

end Assoc

/- The product of two classes, computed with a shift isomorphism `s` of the functor on the derived
category which comes from a map `σ` of complexes. -/
public theorem prod_of_shift (h : IsIso (T.cmp X Y)) (φ : W ⟶ T.obj X Y) (μ : T.obj P L ⟶ R)
    (p r : ℤ) (u : Q.obj X ⟶ (Q.obj P)⟦p⟧) (v : Q.obj Y ⟶ (Q.obj L)⟦r⟧)
    (s : (T.functor.obj ((Q.obj P)⟦p⟧)).obj ((Q.obj L)⟦r⟧) ⟶
      ((T.functor.obj (Q.obj P)).obj (Q.obj L))⟦p + r⟧)
    (σ : T.obj (P⟦p⟧) (L⟦r⟧) ⟶ (T.obj P L)⟦p + r⟧)
    (hs : s ≫ (T.cmp P L)⟦p + r⟧' =
      T.dmap ((Q.commShiftIso p).inv.app P) ((Q.commShiftIso r).inv.app L) ≫
        T.cmp (P⟦p⟧) (L⟦r⟧) ≫ Q.map σ ≫ (Q.commShiftIso (p + r)).hom.app (T.obj P L)) :
    Q.map φ ≫ (asIso (T.cmp X Y)).inv ≫ T.dmap u v ≫ s ≫ (T.cmp P L ≫ Q.map μ)⟦p + r⟧' =
      T.prod h φ (σ ≫ μ⟦p + r⟧') (unsh u) (unsh v) ≫ (Q.commShiftIso (p + r)).hom.app R := by
  have hc := Functor.commShiftIso_hom_naturality Q μ (p + r)
  have hd : T.dmap u v ≫ T.dmap ((Q.commShiftIso p).inv.app P) ((Q.commShiftIso r).inv.app L) =
      T.dmap (unsh u) (unsh v) := T.dmap_comp u v _ _
  unfold prod hom
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hs, reassoc_of% hd, hc]

end DerivedTensor

end MathlibExt.AlgebraicGeometry.MotivicThomIsomorphism.Internal.TensorCone
