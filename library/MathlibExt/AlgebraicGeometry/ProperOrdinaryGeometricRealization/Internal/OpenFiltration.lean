/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OpenCondition
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import MathlibExt.CategoryTheory.Triangulated.NatTransTriangle

/-!
# Detection along a finite sequence of nested open conditions

Suppose an object receives no maps from the specified tests on the largest open. At each
step, assume the tests on the smaller open are retracts of restrictions of the previous ones,
and vanishing on the previous tests implies vanishing from objects supported on the difference.
Then the object is zero. The two induction steps use the triangle from the smaller restriction
to the larger one and its shifts.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.Pretriangulated

universe u v w
attribute [local instance] HasDerivedCategory.standard

section Triangles

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ i : ℤ, (CategoryTheory.shiftFunctor D i).Additive] [Pretriangulated D]
    (F : D ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

private theorem third_zero (T : Triangle D) (ht : T ∈ distTriang D) (hf : IsIso (F.map T.mor₁)) :
    IsZero (F.obj T.obj₃) := by
  have h := F.map_distinguished T ht
  exact (Triangle.isZero₃_iff_isIso₁ _ h).mpr hf

private theorem third_fixed (a : F ⟶ 𝟭 _) [a.CommShift ℤ] (T : Triangle D) (ht : T ∈ distTriang D)
    (hx : IsIso (a.app T.obj₁)) (hy : IsIso (a.app T.obj₂)) : IsIso (a.app T.obj₃) := by
  exact isIso₃_of_isIso₁₂ (a.mapTriangle.app T) (F.map_distinguished T ht)
    ((𝟭 D).map_distinguished T ht) hx hy

/- All maps from `M` to the shifts of `N` vanish. -/
def Vanishes (N M : D) : Prop := ∀ (i : ℤ) (f : M ⟶ N⟦i⟧), f = 0

variable {N M L : D}

omit [HasZeroObject D] [∀ (i : ℤ), (shiftFunctor D i).Additive] [Pretriangulated D] in
/- If maps from `M` to the shifts of `N` vanish, so do those from a retract of `M`. -/
theorem Vanishes.retract (r : Retract L M) (h : Vanishes N M) : Vanishes N L := by
  intro i f
  rw [← Category.id_comp f, ← r.retract, Category.assoc, h i (r.r ≫ f), comp_zero]

omit [HasZeroObject D] [Pretriangulated D] in
/- If maps from `M` to the shifts of `N` vanish, so do those from a shift of `M`. -/
theorem Vanishes.shift (h : Vanishes N M) (j : ℤ) : Vanishes N (M⟦j⟧) := by
  intro i f
  let G := CategoryTheory.shiftFunctor D (-j)
  apply G.map_injective
  rw [G.map_zero]
  let a := (shiftFunctorCompIsoId D j (-j) (by omega)).app M
  let b := (shiftFunctorAdd D i (-j)).symm.app N
  rw [← cancel_epi a.inv, ← cancel_mono b.hom, comp_zero, zero_comp]
  exact h _ _

private theorem Vanishes.first (T : Triangle D) (ht : T ∈ distTriang D)
    (h₂ : Vanishes N T.obj₂) (h₃ : Vanishes N T.obj₃) : Vanishes N T.obj₁ := by
  intro i f
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ T.invRotate (inv_rot_of_distTriang _ ht) f
    ((h₃.shift (-1)) _ _)
  rw [h₂ i a, comp_zero] at ha
  exact ha

private theorem Vanishes.middle (T : Triangle D) (ht : T ∈ distTriang D)
    (h₁ : Vanishes N T.obj₁) (h₃ : Vanishes N T.obj₃) : Vanishes N T.obj₂ := by
  intro i f
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ T ht f (h₁ i _)
  rw [h₃ i a, comp_zero] at ha
  exact ha

end Triangles

variable {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (U : ℕ → Open C)
    (N : DerivedCategory (SheafOfModules.{u} R)) (T : ℕ → ObjectProperty (DerivedCategory
      (SheafOfModules.{u} R)))

/- On the tests of level `n`, maps from the cut-down object to `N` vanish. -/
def Detect (n : ℕ) : Prop := ∀ X, T n X → Vanishes N ((derived (U n) R).obj X)

/- An object of level `n` that is zero at level `n + 1` has no maps to `N`. -/
def Difference (n : ℕ) : Prop := ∀ X, Inside (U n) R X → IsZero ((derived (U (n + 1)) R).obj X) →
  Vanishes N X

/- The tests of level `n + 1` lift to tests of level `n`, up to retracts. -/
def LiftTests (n : ℕ) : Prop := ∀ X, T (n + 1) X → ∃ Y, T n Y ∧ Nonempty
  (Retract ((derived (U (n + 1)) R).obj X) ((derived (U (n + 1)) R).obj Y))

private theorem compare (n : ℕ) (hs : ∀ W, (U (n + 1)).holds W → (U n).holds W)
    (h : Difference R U N n)
    (X : DerivedCategory (SheafOfModules.{u} R)) :
    Vanishes N ((derived (U n) R).obj X) ↔ Vanishes N ((derived (U (n + 1)) R).obj X) := by
  let V := U (n + 1)
  let Y := (derived (U n) R).obj X
  let f := (counit V R).app Y
  obtain ⟨Z, g, k, hd⟩ := distinguished_cocone_triangle f
  let S := Triangle.mk f g k
  have hz : IsZero ((derived V R).obj Z) :=
    third_zero _ S hd (nested_derived R (U := V) (V := V) (fun _ a => a) Y)
  have hi : Inside (U n) R Z := third_fixed _ (counit (U n) R) S hd
    (derived_inside R hs Y) (inside (U n) R X)
  have hZ := h Z hi hz
  have he := nested_derived R hs X
  let e := asIso ((derived V R).map ((counit (U n) R).app X))
  exact ⟨fun a => (Vanishes.first S hd a hZ).retract (Retract.ofIso e.symm),
    fun a => Vanishes.middle S hd (a.retract (Retract.ofIso e)) hZ⟩

variable (hs : ∀ n W, (U (n + 1)).holds W → (U n).holds W)
    (hl : ∀ n, LiftTests R U T n) (hd : ∀ n, Detect R U N T n → Difference R U N n)
    (h₀ : Detect R U N T 0)

include hs hl hd h₀ in
private theorem detect_levels (n : ℕ) : Detect R U N T n := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    intro X hx
    obtain ⟨Y, hy, ⟨r⟩⟩ := hl n X hx
    exact ((compare R U N n (hs n) (hd n ih) Y).mp (ih Y hy)).retract r

include hs hl hd h₀ in
/- An object inside `U 0`, zero on `U b` and on the successive differences, is zero. -/
theorem filtered (b : ℕ) (hTop : IsIso ((counit (U 0) R).app N))
    (hBot : IsZero ((derived (U b) R).obj N)) : IsZero N := by
  have hv (n : ℕ) : Vanishes N ((derived (U n) R).obj N) ↔ Vanishes N ((derived
    (U 0) R).obj N) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h := detect_levels R U N T hs hl hd h₀ n
      exact (compare R U N n (hs n) (hd n h) N).symm.trans ih
  have h := (hv b).mp (fun _ _ => hBot.eq_of_src _ _)
  have hn := h.retract (Retract.ofIso (asIso ((counit (U 0) R).app N)).symm)
  rw [IsZero.iff_id_eq_zero, ← cancel_mono ((shiftFunctorZero _ ℤ).inv.app N), zero_comp]
  exact hn 0 _

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition
