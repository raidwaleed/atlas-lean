/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Faces
import MathlibExt.Algebra.BigOperators.CyclicAlternatingSum
import MathlibExt.Algebra.Homology.DGCyclicBarConstruction

/-!
# The horizontal differential with coefficients

We use the simplicial identities of the cyclic bar model for products entirely
within a word. The relations at the endpoints follow from the action laws and
the Koszul signs for moving the final letters to the front.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory MonoidalCategory HomologicalComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k)

variable (V : Coeff A) {p q r i j n m : ℤ}

/-- Tensoring with a fixed homogeneous first entry is additive in the second. -/
lemma tensor_add {K L : Cochains k} (h : p + q = n) (x : K.X p) (y z : L.X q) :
    tensorElement K L h x (y + z) = tensorElement K L h x y + tensorElement K L h x z :=
  map_add (pair K L h x) y z

private lemma snoc_add (l : ℕ) (h : p + q = n) (x y : (tensorPower A.X l).X p) (z : A.X.X q) :
    snoc A.X l h (x + y) z = snoc A.X l h x z + snoc A.X l h y z := by
  have e := map_add ((pair (tensorPower A.X l) A.X h).flip z) x y
  exact (congrArg ((splitEnd A.X l).inv.f n).hom e).trans (map_add _ _ _)

/-- Induction on words of positive length by a final homogeneous letter and addition. -/
lemma snoc_induction (l : ℕ) {motive : (tensorPower A.X (l + 1)).X n → Prop}
    (pure : ∀ (p q : ℤ) (h : p + q = n) (x : (tensorPower A.X l).X p) (y : A.X.X q),
      motive (snoc A.X l h x y))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (z : (tensorPower A.X (l + 1)).X n) : motive z := by
  obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective ((splitEnd A.X l).inv.f n)).mp inferInstance z
  refine tensor_induction (motive := fun w ↦ motive (((splitEnd A.X l).inv.f n).hom w))
    pure (fun x y hx hy ↦ ?_) w
  rw [map_add]
  exact add _ _ hx hy

private lemma internal_succ (l : ℕ) (t : Fin (l + 1)) :
    internalFace A (l + 1) t.succ = 𝟙 A.X ⊗ₘ internalFace A l t := by
  simp only [internalFace, Fin.cases_succ]

private lemma internal_rel (l : ℕ) (a b : Fin (l + 1)) (h : a ≤ b) :
    internalFace A (l + 1) b.succ ≫ internalFace A l a =
      internalFace A (l + 1) a.castSucc ≫ internalFace A l b := by
  let B := WantedExt.AlgebraicGeometry.DGCyclicBarModelsWanted.dg_cyclic_bar_model k A
  have e (m : ℕ) (t : Fin (m + 1)) :
      (B.termIso (m + 1)).hom ≫ internalFace A m t = B.simplicial.δ t.castSucc ≫
        (B.termIso m).hom := by
    simpa only [barFace, Fin.lastCases_castSucc] using (B.face_eq m t.castSucc).symm
  apply (cancel_epi (B.termIso (l + 2)).hom).mp
  simp only [← Category.assoc, e, Fin.castSucc_succ]
  simp only [Category.assoc, e]
  rw [← Category.assoc, B.simplicial.δ_comp_δ (show a.castSucc ≤ b.castSucc from h), Category.assoc]

private lemma initial_initial (l : ℕ) :
    (𝟙 (coeffValue A V) ⊗ₘ internalFace A l 0) ≫ initial A V l =
      initial A V (l + 1) ≫ initial A V l := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  refine tensor_ext fun p q h z w ↦ ?_
  induction w using tensor_induction (K := A.X) (L := tensorPower A.X (l + 1)) with
  | add _ _ hx hy => rw [tensor_add, map_add, map_add, hx, hy]
  | pure i j e a w =>
    induction w using tensor_induction (K := A.X) (L := tensorPower A.X l) with
    | add _ _ hx hy => rw [tensor_add, tensor_add, map_add, map_add, hx, hy]
    | pure s t d b y =>
      simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [tensor_map, id_f, ModuleCat.hom_id, LinearMap.id_apply]
      erw [head_apply A l rfl d e a b y]
      erw [initial_apply A V l (add_assoc p i s).symm _ h z _ y,
        initial_apply A V (l + 1) rfl e h z a (tensorElement A.X _ d b y),
        initial_apply A V l rfl d _ _ b y,
        right_right (point A) V z a b rfl rfl rfl, point_comp]

private lemma initial_internal (l : ℕ) (u : Fin (l + 1)) :
    (𝟙 (coeffValue A V) ⊗ₘ internalFace A (l + 1) u.succ) ≫ initial A V (l + 1) =
      initial A V (l + 2) ≫ (𝟙 (coeffValue A V) ⊗ₘ internalFace A l u) := by
  rw [internal_succ]
  simp only [initial, id_tensorHom, associator_inv_naturality_right_assoc,
    Category.assoc, tensorHom_id, whisker_exchange]

private lemma noncyclic_rel (l : ℕ) (a b : Fin (l + 1)) (h : a ≤ b) :
    straight A V (l + 1) b.succ ≫ straight A V l a =
      straight A V (l + 1) a.castSucc ≫ straight A V l b := by
  rw [straight_succ]
  induction a using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, straight_zero, straight_zero]
    cases l with
    | zero => exact initial_initial A V 0
    | succ l =>
      induction b using Fin.cases with
      | zero => exact initial_initial A V (l + 1)
      | succ t =>
        rw [straight_succ]
        exact initial_internal A V l t
  | succ a =>
    cases l with
    | zero => exact Fin.elim0 a
    | succ l =>
      induction b using Fin.cases with
      | zero => exact (not_lt_of_ge h (Fin.succ_pos _)).elim
      | succ b =>
        rw [straight_succ, Fin.castSucc_succ, straight_succ, straight_succ,
          tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          internal_rel A l a b (Fin.succ_le_succ_iff.mp h)]

/-- Appending to the generator of the empty word gives the one-letter word. -/
lemma snoc_zero (x : A.X.X p) :
    snoc A.X 0 (zero_add p) (emptyWord k) x =
      tensorElement A.X (tensorPower A.X 0) (add_zero p) x (emptyWord k) := by
  apply (ModuleCat.mono_iff_injective ((splitEnd A.X 0).hom.f p)).mp inferInstance
  change ((splitEnd A.X 0).hom.f p).hom _ = ((splitEnd A.X 0).hom.f p).hom _
  rw [splitEnd_snoc, splitEnd_zero]
  change _ = (((ρ_ A.X).hom ≫ (λ_ A.X).inv).f p).hom
    (tensorElement A.X (𝟙_ (Cochains k)) (add_zero p) x (emptyWord k))
  rw [← empty_right, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← comp_f, Iso.inv_hom_id_assoc, empty_left]
  rfl

/-- Let `f : S ⟶ U`, `s : U ⟶ T ⊗ A`, `t : S ⟶ U ⊗ A` and `m : A ⊗ A ⟶ A` be maps of cochain
complexes such that `f ≫ s` is `t`, then `s` on the left factor, reassociation, and `m` on the two
factors `A`. The same relation holds after tensoring on the left with `A` and reassociating. -/
private lemma last_cons {A S T U : Cochains k} {f : S ⟶ U} {s : U ⟶ T ⊗ A} {t : S ⟶ U ⊗ A}
    {m : A ⊗ A ⟶ A} (h : f ≫ s = t ≫ s ▷ A ≫ (α_ T A A).hom ≫ T ◁ m) :
    A ◁ f ≫ A ◁ s ≫ (α_ A T A).inv = (A ◁ t ≫ (α_ A U A).inv) ≫
      (A ◁ s ≫ (α_ A T A).inv) ▷ A ≫ (α_ (A ⊗ T) A A).hom ≫ (A ⊗ T) ◁ m := by
  rw [← whiskerLeft_comp_assoc, h]
  monoidal

/-- For every `l`, multiplying the last two letters of a word of length `l + 2` and then
separating the last letter equals separating the last two letters and multiplying them. -/
private lemma last_split (l : ℕ) :
    internalFace A l (Fin.last l) ≫ (splitEnd A.X l).hom =
      (splitEnd A.X (l + 1)).hom ≫ (splitEnd A.X l).hom ▷ A.X ≫ (α_ _ _ _).hom ≫
        tensorPower A.X l ◁ MonObj.mul (X := A.X) := by
  induction l with
  | zero =>
    rw [Fin.last_zero, internalFace_zero, splitEnd_succ, splitEnd_zero, id_tensorHom]
    change _ = _ ≫ _ ≫ _ ≫ 𝟙_ (Cochains k) ◁ _
    monoidal
  | succ l ih =>
    rw [← Fin.succ_last, internal_succ, splitEnd_succ A.X (l + 1), id_tensorHom, id_tensorHom]
    rw [splitEnd_succ A.X l, id_tensorHom] at ih ⊢
    exact last_cons ih

private lemma snoc_last (l : ℕ) (x : (tensorPower A.X l).X p) (a : A.X.X q)
    (b : A.X.X r) (h : p + q = i) (e : i + r = n) :
    ((internalFace A l (Fin.last l)).f n).hom (snoc A.X (l + 1) e (snoc A.X l h x a) b) =
      snoc A.X l (by omega : p + (q + r) = n) x (multiplyHomogeneous A a b rfl) := by
  apply (ModuleCat.mono_iff_injective ((splitEnd A.X l).hom.f n)).mp inferInstance
  have w := LinearMap.congr_fun (congrArg (fun f ↦ (f.f n).hom) (last_split A l))
    (snoc A.X (l + 1) e (snoc A.X l h x a) b)
  simp only [← id_tensorHom, ← tensorHom_id, comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    splitEnd_snoc, tensor_map, tensor_assoc h rfl] at w
  exact w.trans (splitEnd_snoc ..).symm

/-- For all maps of cochain complexes `m : A ⊗ A ⟶ A` and `s : S ⟶ T ⊗ A`, applying `m` to the
first two factors of `A ⊗ (A ⊗ S)` commutes with applying `s`, up to reassociation. -/
private lemma head_split {A S T : Cochains k} (m : A ⊗ A ⟶ A) (s : S ⟶ T ⊗ A) :
    ((α_ A A S).inv ≫ m ▷ S) ≫ A ◁ s ≫ (α_ A T A).inv =
      (A ◁ (A ◁ s ≫ (α_ A T A).inv) ≫ (α_ A (A ⊗ T) A).inv) ≫ ((α_ A A T).inv ≫ m ▷ T) ▷ A := by
  simp only [Category.assoc, ← whisker_exchange_assoc]
  monoidal

/-- If maps of cochain complexes `f : S ⟶ S'`, `s : S' ⟶ T' ⊗ A`, `t : S ⟶ T ⊗ A` and `g : T ⟶ T'`
satisfy `f ≫ s = t ≫ g ▷ A`, the same relation holds after tensoring on the left with `A` and
reassociating. -/
private lemma internal_cons {A S S' T T' : Cochains k} {f : S ⟶ S'} {s : S' ⟶ T' ⊗ A}
    {t : S ⟶ T ⊗ A} {g : T ⟶ T'} (h : f ≫ s = t ≫ g ▷ A) :
    A ◁ f ≫ A ◁ s ≫ (α_ A T' A).inv = (A ◁ t ≫ (α_ A T A).inv) ≫ (A ◁ g) ▷ A := by
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc, associator_inv_naturality_middle,
    Category.assoc]

/-- For every `l` and every `t` in `Fin (l + 1)`, multiplying letters `t` and `t + 1` of a word of
length `l + 3` commutes with separating the last letter. -/
private lemma internal_split (l : ℕ) (t : Fin (l + 1)) :
    internalFace A (l + 1) t.castSucc ≫ (splitEnd A.X (l + 1)).hom =
      (splitEnd A.X (l + 2)).hom ≫ internalFace A l t ▷ A.X := by
  induction t using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, internalFace_zero, internalFace_zero, splitEnd_succ, splitEnd_succ,
      splitEnd_succ, id_tensorHom, id_tensorHom]
    exact head_split _ _
  | succ u =>
    cases l with
    | zero => exact Fin.elim0 u
    | succ l =>
      rw [Fin.castSucc_succ, internal_succ, internal_succ, splitEnd_succ, splitEnd_succ A.X (l + 2),
        id_tensorHom, id_tensorHom, id_tensorHom, id_tensorHom]
      exact internal_cons (internal_split l u)

private lemma terminal_initial (l : ℕ) :
    terminalFace A V (l + 1) ≫ initial A V l =
      initial A V (l + 1) ≫ terminalFace A V l := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  refine tensor_ext fun p q h z w ↦ ?_
  induction w using snoc_induction A (l + 1) with
  | add _ _ hx hy => rw [tensor_add, map_add, map_add, hx, hy]
  | pure i j e x a =>
    induction x using tensor_induction (K := A.X) (L := tensorPower A.X l) with
    | add _ _ hx hy => rw [snoc_add, tensor_add, map_add, map_add, hx, hy]
    | pure s t d b y =>
      simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [terminal_apply A V (l + 1) rfl, map_zsmul_unit, snoc_cons A.X l d e rfl]
      erw [initial_apply A V l rfl d (by omega : j + p + i = n) (leftAct (point A) V a z rfl) b y,
        initial_apply A V (l + 1) rfl (by omega : s + (t + j) = q) h z b (snoc A.X l rfl y a)]
      rw [terminal_apply A V l (add_assoc j p s).symm,
        left_right (point A) V a z b rfl _ rfl]
      congr 1
      rw [← d, add_assoc p s t]

private lemma terminal_internal (l : ℕ) (u : Fin (l + 1)) :
    terminalFace A V (l + 2) ≫ (𝟙 (coeffValue A V) ⊗ₘ internalFace A l u) =
      (𝟙 (coeffValue A V) ⊗ₘ internalFace A (l + 1) u.castSucc) ≫ terminalFace A V (l + 1) := by
  simp only [terminalFace, id_tensorHom, tensorHom_id, Category.assoc, ← whiskerLeft_comp_assoc,
    internal_split]
  simp only [whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
    BraidedCategory.braiding_naturality_left_assoc, associator_inv_naturality_right_assoc,
    whisker_exchange]

private lemma terminal_terminal (l : ℕ) :
    terminalFace A V (l + 1) ≫ terminalFace A V l =
      (𝟙 (coeffValue A V) ⊗ₘ internalFace A l (Fin.last _)) ≫ terminalFace A V l := by
  refine HomologicalComplex.Hom.ext (funext fun n ↦ ?_)
  refine tensor_ext fun p q h z w ↦ ?_
  induction w using snoc_induction A (l + 1) with
  | add _ _ hx hy => rw [tensor_add, map_add, map_add, hx, hy]
  | pure i j e x a =>
    induction x using snoc_induction A l with
    | add _ _ hx hy => rw [snoc_add, tensor_add, map_add, map_add, hx, hy]
    | pure s t d y b =>
      simp only [comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
      rw [terminal_apply A V (l + 1) rfl, map_zsmul_unit, terminal_apply A V l rfl,
        tensor_map, id_f, ModuleCat.hom_id, LinearMap.id_apply, snoc_last,
        terminal_apply A V l (add_assoc t j p), left_left (point A) V b a z rfl rfl rfl,
        point_comp, smul_smul, ← Int.negOnePow_add]
      congr 1
      rw [Int.negOnePow_eq_iff]
      subst i
      exact ⟨t * j, by ring⟩

private lemma terminal_straight (l : ℕ) (a : Fin (l + 1)) :
    terminalFace A V (l + 1) ≫ straight A V l a =
      straight A V (l + 1) a.castSucc ≫ terminalFace A V l := by
  induction a using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, straight_zero, straight_zero, terminal_initial]
  | succ u =>
    cases l with
    | zero => exact Fin.elim0 u
    | succ l =>
      rw [straight_succ, Fin.castSucc_succ, straight_succ, terminal_internal]

/-- The coefficient faces satisfy the face relations in every length. -/
lemma face_rel (l : ℕ) (a b : Fin (l + 2)) (h : a ≤ b) :
    face A V (l + 1) b.succ ≫ face A V l a =
      face A V (l + 1) a.castSucc ≫ face A V l b := by
  induction b using Fin.lastCases with
  | last =>
    rw [Fin.succ_last, face_last, face_last, face_castSucc]
    induction a using Fin.lastCases with
    | last =>
      rw [face_last, ← Fin.succ_last, straight_succ, terminal_terminal]
    | cast u =>
      rw [face_castSucc, terminal_straight]
  | cast u =>
    obtain ⟨v, rfl⟩ : ∃ v : Fin (l + 1), a = v.castSucc :=
      ⟨⟨a.val, Nat.lt_of_le_of_lt h u.isLt⟩, rfl⟩
    rw [← Fin.castSucc_succ, face_castSucc, face_castSucc, face_castSucc, face_castSucc]
    exact noncyclic_rel A V l v u h

open Preadditive

/-- The alternating sum of the right action, internal products and cyclic left action. -/
def boundary (l : ℕ) : block A V (l + 1) ⟶ block A V l :=
  ∑ i : Fin (l + 2), (-1 : ℤ) ^ i.val • face A V l i

/-- Consecutive horizontal boundaries compose to zero. -/
lemma boundary_sq (l : ℕ) :
    boundary A V (l + 1) ≫ boundary A V l = 0 := by
  simp only [boundary, sum_comp, zsmul_comp]
  simp only [comp_sum, comp_zsmul]
  exact TauCeti.sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
    (fun i j ↦ face A V (l + 1) i ≫ face A V l j) (face_rel A V l)

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
