/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Periodicity
public import Mathlib.LinearAlgebra.Pi

/-!
# The actual finite nonpositive cyclic quotient

Cyclic coefficients are bounded-below Laurent coefficients with zero
positive part. Their support is therefore finite, in a genuine interval
[-k,0]. The differential is the original mixed differential followed by
projection to nonpositive exponents. The positive Laurent tail is stable
under the differential, so this projection is an actual cochain map.

The coordinate-zero inclusion is the original weight-p complex. It is
a chain map after the cyclic quotient, even though its Laurent image
can have an outgoing mixed term at exponent one.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.CyclicQuotient

variable {R : Type u} [CommRing R]

/-- Actual cyclic coefficients have no positive Laurent part. -/
def nonpositive (A : ℤ → ModuleCat.{u} R) : Submodule R (LaurentProduct.laurent A) where
  carrier := {x | ∀ j : ℤ, 0 < j → x.val j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy j hj
    change x.val j + y.val j = 0
    rw [hx j hj, hy j hj, add_zero]
  smul_mem' := by
    intro r x hx j hj
    change r • x.val j = 0
    rw [hx j hj, smul_zero]

variable (G : GradedMixed R) (p n : ℤ)

/-- The actual cyclic term contains only finitely many nonpositive Laurent coefficients. -/
def term : ModuleCat.{u} R := ModuleCat.of R (nonpositive (factors G p n))

/-- The cyclic coefficient vector includes into the Laurent module degreewise. -/
def «include» : term G p n ⟶ LaurentProduct.laurent (factors G p n) :=
  ModuleCat.ofHom (nonpositive (factors G p n)).subtype

/-- The actual Laurent-to-cyclic quotient discards the positive part. -/
def project : LaurentProduct.laurent (factors G p n) ⟶ term G p n :=
  let trim (x : LaurentProduct.laurent (factors G p n)) :
      LaurentProduct.laurent (factors G p n) :=
    ⟨fun j => if _hj : j ≤ 0 then x.val j else 0, by
      obtain ⟨k, hk⟩ := x.property
      refine ⟨k, fun j hj => ?_⟩
      by_cases h : j ≤ 0
      · exact (dite_eq_left h).trans (hk j hj)
      · exact dite_eq_right h⟩
  ModuleCat.ofHom
    { toFun x := ⟨trim x, by
        change ∀ j : ℤ, 0 < j → (trim x).val j = 0
        intro j hj
        change (if _h : j ≤ 0 then x.val j else 0) = 0
        exact dite_eq_right (not_le_of_gt hj)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        funext j
        change (if _h : j ≤ 0 then x.val j + y.val j else 0) =
          (if _h : j ≤ 0 then x.val j else 0) + (if _h : j ≤ 0 then y.val j else 0)
        by_cases h : j ≤ 0
        · simp only [dite_eq_left h]
        · simp only [dite_eq_right h, add_zero]
      map_smul' := by
        intro r x
        apply Subtype.ext
        apply Subtype.ext
        funext j
        change (if _h : j ≤ 0 then r • x.val j else 0) =
          r • (if _h : j ≤ 0 then x.val j else 0)
        by_cases h : j ≤ 0
        · simp only [dite_eq_left h]
        · simp only [dite_eq_right h, smul_zero] }

private theorem project_apply (x : LaurentProduct.laurent (factors G p n)) (j : ℤ) :
    ((project G p n).hom x).val.val j = (if _h : j ≤ 0 then x.val j else 0) := rfl

/-- The actual cyclic quotient has its original degreewise inclusion section. -/
@[reassoc (attr := simp)]
theorem include_project : «include» G p n ≫ project G p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  apply Subtype.ext
  funext j
  change ((project G p n).hom x.val).val.val j = x.val.val j
  have h := project_apply G p n x.val j
  by_cases hj : j ≤ 0
  · exact h.trans (dite_eq_left hj)
  · exact h.trans ((dite_eq_right hj).trans (x.property j (lt_of_not_ge hj)).symm)

/-- The actual Laurent-to-cyclic term quotient is a split epimorphism on underlying modules. -/
instance project_isSplitEpi : IsSplitEpi (project G p n) :=
  ⟨⟨{ section_ := «include» G p n, id := include_project G p n }⟩⟩

/-- The actual cyclic differential is the original mixed row followed by the cyclic quotient. -/
def differential : term G p n ⟶ term G p (n + 1) :=
  «include» G p n ≫ LaurentDifferential.differential G p n ≫ project G p (n + 1)

private theorem laurent_d_apply (x : LaurentProduct.laurent (factors G p n)) (j : ℤ) :
    ((LaurentDifferential.differential G p n).hom x).val j =
      ((G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j)).hom (x.val j) +
        (mixedEntry G p n j).hom (x.val (j - 1)) := rfl

/-- Lower triangularity makes the original Laurent quotient commute with the mixed differential. -/
@[reassoc]
theorem differential_project :
    LaurentDifferential.differential G p n ≫ project G p (n + 1) =
      project G p n ≫ differential G p n := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  apply Subtype.ext
  funext j
  let y := (project G p n).hom x
  let d := LaurentDifferential.differential G p n
  change ((project G p (n + 1)).hom (d.hom x)).val.val j =
    ((project G p (n + 1)).hom (d.hom y.val)).val.val j
  have hx := project_apply G p (n + 1) (d.hom x) j
  have hy := project_apply G p (n + 1) (d.hom y.val) j
  by_cases hj : j ≤ 0
  · have hj' : j - 1 ≤ 0 := by omega
    have h₀ : y.val.val j = x.val j :=
      (project_apply G p n x j).trans (dite_eq_left hj)
    have h₁ : y.val.val (j - 1) = x.val (j - 1) :=
      (project_apply G p n x (j - 1)).trans (dite_eq_left hj')
    have hc : (d.hom y.val).val j = (d.hom x).val j :=
      (laurent_d_apply G p n y.val j).trans
        ((congr(((G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j)).hom $h₀ +
          (mixedEntry G p n j).hom $h₁)).trans (laurent_d_apply G p n x j).symm)
    exact (hx.trans (dite_eq_left hj)).trans (hc.symm.trans (hy.trans (dite_eq_left hj)).symm)
  · exact (hx.trans (dite_eq_right hj)).trans (hy.trans (dite_eq_right hj)).symm

/-- The original coordinate-zero coefficient is the actual weight-p cell. -/
def first : (G.weight p).X n ⟶ term G p n :=
  let e : (G.weight p).X n ⟶ factors G p n 0 :=
    eqToHom (show (G.weight p).X n = factors G p n 0 from by simp [factors])
  let f : (G.weight p).X n →ₗ[R] (∀ j : ℤ, factors G p n j) :=
    (LinearMap.single R (fun j : ℤ => (factors G p n j : Type u)) (0 : ℤ)).comp e.hom
  have hzero (x : (G.weight p).X n) (j : ℤ) (hj : j ≠ 0) : f x j = 0 :=
    Pi.single_eq_of_ne (M := fun j : ℤ => (factors G p n j : Type u)) hj (e.hom x)
  let g : (G.weight p).X n →ₗ[R] LaurentProduct.laurent (factors G p n) :=
    LinearMap.codRestrict (LaurentProduct.boundedBelow (factors G p n)) f
      (fun x => ⟨0, fun j hj => hzero x j (by omega)⟩)
  ModuleCat.ofHom (LinearMap.codRestrict (nonpositive (factors G p n)) g (by
    intro x
    change ∀ j : ℤ, 0 < j → (g x).val j = 0
    intro j hj
    exact hzero x j (ne_of_gt hj)))

private theorem first_apply (x : (G.weight p).X n) (j : ℤ)
    (h : (G.weight p).X n = factors G p n 0) :
    ((first G p n).hom x).val.val j =
      Pi.single (M := fun j : ℤ => (factors G p n j : Type u)) (0 : ℤ) ((eqToHom h).hom x) j := rfl

private theorem first_apply_ne (x : (G.weight p).X n) (j : ℤ) (hj : j ≠ 0) :
    ((first G p n).hom x).val.val j = 0 :=
  let h : (G.weight p).X n = factors G p n 0 := by simp [factors]
  (first_apply G p n x j h).trans
    (Pi.single_eq_of_ne (M := fun j : ℤ => (factors G p n j : Type u)) hj ((eqToHom h).hom x))

/-- Read the original weight-p coefficient at exponent zero. -/
def readFirst : term G p n ⟶ (G.weight p).X n :=
  let e : factors G p n 0 ⟶ (G.weight p).X n :=
    eqToHom (show factors G p n 0 = (G.weight p).X n from by simp [factors])
  ModuleCat.ofHom
    { toFun x := e.hom (x.val.val 0)
      map_add' := by
        intro x y
        change e.hom (x.val.val 0 + y.val.val 0) = e.hom (x.val.val 0) + e.hom (y.val.val 0)
        exact e.hom.map_add _ _
      map_smul' := by
        intro r x
        change e.hom (r • x.val.val 0) = (RingHom.id R) r • e.hom (x.val.val 0)
        exact e.hom.map_smul' r _ }

/-- The original first coefficient has its actual degreewise readout. -/
@[reassoc (attr := simp)]
theorem first_readFirst : first G p n ≫ readFirst G p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  let h : (G.weight p).X n = factors G p n 0 := by simp [factors]
  change (eqToHom h.symm).hom (((first G p n).hom x).val.val 0) = x
  have h₀ := (first_apply G p n x 0 h).trans
    (Pi.single_eq_same (M := fun j : ℤ => (factors G p n j : Type u)) (0 : ℤ) ((eqToHom h).hom x))
  have h₁ : eqToHom h ≫ eqToHom h.symm = 𝟙 ((G.weight p).X n) :=
    (eqToHom_trans h h.symm).trans (eqToHom_refl ((G.weight p).X n) rfl)
  exact (congrArg (eqToHom h.symm).hom h₀).trans
    (congrArg (fun f : (G.weight p).X n ⟶ (G.weight p).X n => f.hom x) h₁)

variable {G} (M : ∀ q : ℤ, NegativeCyclicModel G q)

include M in
/-- The cyclic square follows from the original Laurent square and the quotient epimorphism. -/
theorem differential_square (p n : ℤ) : differential G p n ≫ differential G p (n + 1) = 0 := by
  apply (cancel_epi (project G p n)).1
  rw [← Category.assoc, ← differential_project, Category.assoc,
    ← differential_project, ← Category.assoc, LaurentDifferential.differential_square M p n,
    zero_comp, comp_zero]

include M in
/-- The actual finite-nonpositive cyclic cochain complex. -/
def complex (p : ℤ) : CochainComplex (ModuleCat.{u} R) ℤ :=
  CochainComplex.of (fun n => term G p n) (fun n => differential G p n)
    (fun n => differential_square M p n)

/-- The original Laurent-to-cyclic coefficient quotient is an actual cochain map. -/
def projection (p : ℤ) : LaurentDifferential.complex M p ⟶ complex M p :=
  CochainComplex.ofHom (fun n => project G p n) (fun n => by
    simp only [complex, LaurentDifferential.complex, CochainComplex.of_d]
    exact differential_project G p n)

/-- The actual Laurent-to-cyclic quotient is an epimorphism in every cochain degree. -/
instance projection_f_epi (p n : ℤ) : Epi ((projection M p).f n) :=
  inferInstanceAs (Epi (project G p n))

/-- The actual Laurent-to-cyclic quotient is an epimorphism of complexes. -/
instance projection_epi (p : ℤ) : Epi (projection M p) :=
  HomologicalComplex.epi_of_epi_f _ (fun _ => inferInstance)

/-- The original weight-p complex injects as the actual first cyclic coefficient. -/
def I (p : ℤ) : G.weight p ⟶ complex M p :=
  CochainComplex.ofHom (fun n => first G p n) (fun n => by
    simp only [complex, CochainComplex.of_d]
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    apply Subtype.ext
    apply Subtype.ext
    funext j
    let y := ((first G p n).hom x).val
    let z := (LaurentDifferential.differential G p n).hom y
    let d := (G.weight p).d n (n + 1)
    let dx := d.hom x
    let h₀ : (G.weight p).X n = factors G p n 0 := by simp [factors]
    let h₁ : (G.weight p).X (n + 1) = factors G p (n + 1) 0 := by simp [factors]
    have hOff (t : ℤ) (ht : t ≠ 0) : y.val t = 0 := first_apply_ne G p n x t ht
    symm
    change ((project G p (n + 1)).hom z).val.val j =
      ((first G p (n + 1)).hom dx).val.val j
    by_cases hj : j = 0
    · subst j
      let d₀ : factors G p n 0 ⟶ factors G p (n + 1) 0 :=
        (G.weight (p + 0)).d (n - 2 * 0) (n + 1 - 2 * 0)
      have hx : y.val 0 = (eqToHom h₀).hom x := (first_apply G p n x 0 h₀).trans
        (Pi.single_eq_same (M := fun j : ℤ => (factors G p n j : Type u)) 0 ((eqToHom h₀).hom x))
      have he : (mixedEntry G p n 0).hom (y.val (0 - 1)) = 0 :=
        (congrArg (mixedEntry G p n 0).hom (hOff (0 - 1) (by omega))).trans
          (mixedEntry G p n 0).hom.map_zero
      have hz : z.val 0 = d₀.hom ((eqToHom h₀).hom x) :=
        (laurent_d_apply G p n y 0).trans
          ((congr(d₀.hom $hx + $he)).trans (add_zero _))
      have ht : (p, n, n + 1) = (p + 0, n - 2 * 0, n + 1 - 2 * 0) := by simp
      have hChart : d ≫ eqToHom h₁ = eqToHom h₀ ≫ d₀ :=
        eqToHom_naturality (fun t : ℤ × ℤ × ℤ => (G.weight t.1).d t.2.1 t.2.2) ht
      have hd : (eqToHom h₁).hom dx = d₀.hom ((eqToHom h₀).hom x) :=
        congrArg (fun f : (G.weight p).X n ⟶ factors G p (n + 1) 0 => f.hom x) hChart
      have hFirst := (first_apply G p (n + 1) dx 0 h₁).trans
        (Pi.single_eq_same (M := fun j : ℤ => (factors G p (n + 1) j : Type u))
          0 ((eqToHom h₁).hom dx))
      exact (project_apply G p (n + 1) z 0).trans
        ((dite_eq_left (le_refl (0 : ℤ))).trans (hz.trans (hd.symm.trans hFirst.symm)))
    · have hFirst := first_apply_ne G p (n + 1) dx j hj
      by_cases hle : j ≤ 0
      · let dJ := ((G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j)).hom
        let eJ := (mixedEntry G p n j).hom
        have hd : dJ (y.val j) = 0 := (congrArg dJ (hOff j hj)).trans dJ.map_zero
        have he : eJ (y.val (j - 1)) = 0 :=
          (congrArg eJ (hOff (j - 1) (by omega))).trans eJ.map_zero
        have hz : z.val j = 0 :=
          (laurent_d_apply G p n y j).trans ((congr($hd + $he)).trans (add_zero _))
        exact (project_apply G p (n + 1) z j).trans
          ((dite_eq_left hle).trans (hz.trans hFirst.symm))
      · exact (project_apply G p (n + 1) z j).trans
          ((dite_eq_right hle).trans hFirst.symm))

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.CyclicQuotient
