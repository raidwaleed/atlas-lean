/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LocalizedStages
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Actual u-periodicity of weighted Laurent complexes

Multiplication by u moves exponent j-1 to exponent j. In the original
weighted convention it raises cochain degree by two and lowers the
weight parameter by one. Its inverse shifts the finite lower-support
bound by at most one. Both operations preserve the actual Laurent
carrier and the original mixed differential.

The degree-two shift is even, so its native cochain differential sign
is +1. The resulting native shift isomorphism is constructed from the
literal coefficient shifts; no periodicity or homology isomorphism is
supplied as an outcome hypothesis.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Periodicity

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

private theorem coordinate_eq {w w' a a' : ℤ} (hw : w = w') (ha : a = a') :
    (G.weight w).X a = (G.weight w').X a' :=
  congrArg (fun t : ℤ × ℤ => (G.weight t.1).X t.2)
    (show (w, a) = (w', a') from Prod.ext hw ha)

private theorem factor_eq (p n j q a i : ℤ) (hw : p + j = q + i)
    (hd : n - 2 * j = a - 2 * i) : factors G p n j = factors G q a i :=
  coordinate_eq G hw hd

/-- The original u action shifts the coefficient index, degree and weighted parameter together. -/
def uCoeff : LaurentProduct.laurent (factors G p n) ⟶
    LaurentProduct.laurent (factors G (p - 1) (n + 2)) :=
  let f (j : ℤ) : factors G p n (j - 1) ⟶ factors G (p - 1) (n + 2) j :=
    eqToHom (congrArg (fun t : ℤ × ℤ => (G.weight t.1).X t.2)
      (show (p + (j - 1), n - 2 * (j - 1)) = ((p - 1) + j, n + 2 - 2 * j) from
        Prod.ext (by omega) (by omega)))
  ModuleCat.ofHom
    { toFun x := ⟨fun j => (f j).hom (x.val (j - 1)), by
        obtain ⟨k, hk⟩ := x.property
        refine ⟨k, fun j hj => ?_⟩
        exact (congrArg (f j).hom (hk (j - 1) (by omega))).trans (f j).hom.map_zero⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext j
        change (f j).hom (x.val (j - 1) + y.val (j - 1)) =
          (f j).hom (x.val (j - 1)) + (f j).hom (y.val (j - 1))
        exact (f j).hom.map_add _ _
      map_smul' := by
        intro r x
        apply Subtype.ext
        funext j
        change (f j).hom (r • x.val (j - 1)) = (RingHom.id R) r • (f j).hom (x.val (j - 1))
        exact (f j).hom.map_smul' r _ }

/-- The actual inverse u action adds at most one permitted negative Laurent coefficient. -/
def uInvCoeff : LaurentProduct.laurent (factors G (p - 1) (n + 2)) ⟶
    LaurentProduct.laurent (factors G p n) :=
  let f (j : ℤ) : factors G (p - 1) (n + 2) (j + 1) ⟶ factors G p n j :=
    eqToHom (congrArg (fun t : ℤ × ℤ => (G.weight t.1).X t.2)
      (show ((p - 1) + (j + 1), n + 2 - 2 * (j + 1)) = (p + j, n - 2 * j) from
        Prod.ext (by omega) (by omega)))
  ModuleCat.ofHom
    { toFun x := ⟨fun j => (f j).hom (x.val (j + 1)), by
        obtain ⟨k, hk⟩ := x.property
        refine ⟨k + 1, fun j hj => ?_⟩
        exact (congrArg (f j).hom (hk (j + 1) (by omega))).trans (f j).hom.map_zero⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        funext j
        change (f j).hom (x.val (j + 1) + y.val (j + 1)) =
          (f j).hom (x.val (j + 1)) + (f j).hom (y.val (j + 1))
        exact (f j).hom.map_add _ _
      map_smul' := by
        intro r x
        apply Subtype.ext
        funext j
        change (f j).hom (r • x.val (j + 1)) = (RingHom.id R) r • (f j).hom (x.val (j + 1))
        exact (f j).hom.map_smul' r _ }

private theorem uCoeff_apply (x : LaurentProduct.laurent (factors G p n)) (j : ℤ)
    (h : factors G p n (j - 1) = factors G (p - 1) (n + 2) j) :
    ((uCoeff G p n).hom x).val j = (eqToHom h).hom (x.val (j - 1)) := rfl

private theorem uInvCoeff_apply (x : LaurentProduct.laurent (factors G (p - 1) (n + 2)))
    (j : ℤ) (h : factors G (p - 1) (n + 2) (j + 1) = factors G p n j) :
    ((uInvCoeff G p n).hom x).val j = (eqToHom h).hom (x.val (j + 1)) := rfl

private theorem index_roundtrip (F : ℤ → ModuleCat.{u} R) (x : ∀ j, F j)
    {i j : ℤ} (h : i = j) {Y : ModuleCat.{u} R} (h₀ : F i = Y) (h₁ : Y = F j) :
    (eqToHom h₁).hom ((eqToHom h₀).hom (x i)) = x j := by
  subst j
  subst Y
  rfl

/-- The inverse Laurent shift recovers every original coefficient after multiplication by u. -/
@[reassoc (attr := simp)]
theorem uCoeff_uInvCoeff : uCoeff G p n ≫ uInvCoeff G p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  funext j
  let h₀ := factor_eq G p n (j + 1 - 1) (p - 1) (n + 2) (j + 1) (by omega) (by omega)
  let h₁ := factor_eq G (p - 1) (n + 2) (j + 1) p n j (by omega) (by omega)
  change ((uInvCoeff G p n).hom ((uCoeff G p n).hom x)).val j = x.val j
  exact (uInvCoeff_apply G p n ((uCoeff G p n).hom x) j h₁).trans
    ((congrArg (eqToHom h₁).hom (uCoeff_apply G p n x (j + 1) h₀)).trans
      (index_roundtrip (factors G p n) x.val (by omega : j + 1 - 1 = j) h₀ h₁))

/-- Multiplication by u recovers every original coefficient after its actual Laurent inverse. -/
@[reassoc (attr := simp)]
theorem uInvCoeff_uCoeff : uInvCoeff G p n ≫ uCoeff G p n = 𝟙 _ := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  funext j
  let h₀ := factor_eq G (p - 1) (n + 2) (j - 1 + 1) p n (j - 1) (by omega) (by omega)
  let h₁ := factor_eq G p n (j - 1) (p - 1) (n + 2) j (by omega) (by omega)
  change ((uCoeff G p n).hom ((uInvCoeff G p n).hom x)).val j = x.val j
  exact (uCoeff_apply G p n ((uInvCoeff G p n).hom x) j h₁).trans
    ((congrArg (eqToHom h₁).hom (uInvCoeff_apply G p n x (j - 1) h₀)).trans
      (index_roundtrip (factors G (p - 1) (n + 2)) x.val
        (by omega : j - 1 + 1 = j) h₀ h₁))

/-- The u maps give the degreewise Laurent isomorphism in the original weighted convention. -/
def termIso : LaurentProduct.laurent (factors G p n) ≅
    LaurentProduct.laurent (factors G (p - 1) (n + 2)) where
  hom := uCoeff G p n
  inv := uInvCoeff G p n
  hom_inv_id := uCoeff_uInvCoeff G p n
  inv_hom_id := uInvCoeff_uCoeff G p n

private theorem transport_row {v v' w w' a a' b b' c c' : ℤ}
    (hv : v = v') (hw : w = w') (ha : a = a') (hb : b = b') (hc : c = c')
    (hvw : v + 1 = w) (hvw' : v' + 1 = w')
    (hac : a + (-1 : ℤ) = c) (hac' : a' + (-1 : ℤ) = c')
    (x : (G.weight w).X b) (y : (G.weight v).X a) :
    (eqToHom (coordinate_eq G hw hc)).hom
      (((G.weight w).d b c).hom x +
        (eqToHom (coordinate_eq G hvw rfl)).hom (((G.epsilon v).v a c hac).hom y)) =
      ((G.weight w').d b' c').hom ((eqToHom (coordinate_eq G hw hb)).hom x) +
        (eqToHom (coordinate_eq G hvw' rfl)).hom
          (((G.epsilon v').v a' c' hac').hom ((eqToHom (coordinate_eq G hv ha)).hom y)) := by
  cases hv
  cases hw
  cases ha
  cases hb
  cases hc
  simp only [eqToHom_refl, ModuleCat.hom_id, LinearMap.id_apply]

private theorem reindex_row (p n j q a i : ℤ)
    (hw : p + j = q + i) (hv : p + (j - 1) = q + (i - 1))
    (hb : n - 2 * j = a - 2 * i) (hc : n + 1 - 2 * j = a + 1 - 2 * i)
    (ha : n - 2 * (j - 1) = a - 2 * (i - 1))
    (x : factors G p n j) (y : factors G p n (j - 1)) :
    (eqToHom (coordinate_eq G hw hc)).hom
      (((G.weight (p + j)).d (n - 2 * j) (n + 1 - 2 * j)).hom x +
        (mixedEntry G p n j).hom y) =
      ((G.weight (q + i)).d (a - 2 * i) (a + 1 - 2 * i)).hom
        ((eqToHom (coordinate_eq G hw hb)).hom x) +
        (mixedEntry G q a i).hom ((eqToHom (coordinate_eq G hv ha)).hom y) := by
  have hvw : p + (j - 1) + 1 = p + j := by omega
  have hvw' : q + (i - 1) + 1 = q + i := by omega
  have hac : n - 2 * (j - 1) + (-1 : ℤ) = n + 1 - 2 * j := by omega
  have hac' : a - 2 * (i - 1) + (-1 : ℤ) = a + 1 - 2 * i := by omega
  exact transport_row G hv hw ha hb hc hvw hvw' hac hac' x y

private theorem laurent_cast_apply (q : ℤ) {a b : ℤ} (h : a = b)
    (x : LaurentProduct.laurent (factors G q a)) (j : ℤ) :
    ((eqToHom (congrArg (fun t => LaurentProduct.laurent (factors G q t)) h)).hom x).val j =
      (eqToHom (congrArg (fun t => factors G q t j) h)).hom (x.val j) := by
  subst b
  rfl

private theorem u_differential (h : n + 2 + 1 = n + 1 + 2) :
    uCoeff G p n ≫ LaurentDifferential.differential G (p - 1) (n + 2) ≫
        eqToHom (congrArg (fun t => LaurentProduct.laurent (factors G (p - 1) t)) h) =
      LaurentDifferential.differential G p n ≫ uCoeff G p (n + 1) := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  funext j
  let q := p - 1
  let a := n + 2
  let y := (uCoeff G p n).hom x
  let v := (LaurentDifferential.differential G p n).hom x
  let z := (LaurentDifferential.differential G q a).hom y
  have hw : p + (j - 1) = q + j := by dsimp [q]; omega
  have hv : p + (j - 1 - 1) = q + (j - 1) := by dsimp [q]; omega
  have hb : n - 2 * (j - 1) = a - 2 * j := by dsimp [a]; omega
  have ha : n - 2 * (j - 1 - 1) = a - 2 * (j - 1) := by dsimp [a]; omega
  have hc : n + 1 - 2 * (j - 1) = a + 1 - 2 * j := by dsimp [a]; omega
  have hd : n + 1 - 2 * (j - 1) = n + 1 + 2 - 2 * j := by omega
  let hout := coordinate_eq G hw hc
  let hfinal := coordinate_eq G hw hd
  let hnext := congrArg (fun t => factors G q t j) h
  have hy := uCoeff_apply G p n x j (coordinate_eq G hw hb)
  have hy' := uCoeff_apply G p n x (j - 1) (coordinate_eq G hv ha)
  have hrow := reindex_row G p n (j - 1) q a j hw hv hb hc ha
    (x.val (j - 1)) (x.val (j - 1 - 1))
  have hsum := congr(((G.weight (q + j)).d (a - 2 * j) (a + 1 - 2 * j)).hom $hy +
    (mixedEntry G q a j).hom $hy')
  have hvz : (eqToHom hout).hom (v.val (j - 1)) = z.val j := hrow.trans hsum.symm
  have hcast := laurent_cast_apply G q h z j
  have hcomp : eqToHom hout ≫ eqToHom hnext = eqToHom hfinal :=
    eqToHom_trans hout hnext
  have hread := congrArg
    (fun f : factors G p (n + 1) (j - 1) ⟶ factors G q (n + 1 + 2) j => f.hom (v.val (j - 1)))
    hcomp
  have hlast := uCoeff_apply G p (n + 1) v j hfinal
  change ((eqToHom (congrArg (fun t => LaurentProduct.laurent (factors G q t)) h)).hom z).val j =
    ((uCoeff G p (n + 1)).hom v).val j
  exact hcast.trans ((congrArg (eqToHom hnext).hom hvz.symm).trans (hread.trans hlast.symm))

variable {G} (M : ∀ q : ℤ, NegativeCyclicModel G q)

/-- The u action gives the native degree-two periodicity isomorphism of Laurent complexes. -/
def iso (p : ℤ) : LaurentDifferential.complex M p ≅
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj
      (LaurentDifferential.complex M (p - 1)) :=
  let C := LaurentDifferential.complex M p
  let K := LaurentDifferential.complex M (p - 1)
  let S := (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj K
  HomologicalComplex.Hom.isoOfComponents (C₁ := C) (C₂ := S)
    (fun n => termIso G p n) (by
      intro n m hnm
      change n + 1 = m at hnm
      subst m
      have hs : n + 2 + 1 = n + 1 + 2 := by omega
      let e := eqToHom (congrArg (fun t => LaurentProduct.laurent (factors G (p - 1) t)) hs)
      have hC : C.d n (n + 1) = LaurentDifferential.differential G p n := by
        simp only [C, LaurentDifferential.complex, CochainComplex.of_d]
      have hK : K.d (n + 2) (n + 1 + 2) =
          LaurentDifferential.differential G (p - 1) (n + 2) ≫ e := by
        change CochainComplex.of.d (fun t => LaurentProduct.laurent (factors G (p - 1) t))
          (fun t => LaurentDifferential.differential G (p - 1) t) (n + 2) (n + 1 + 2) = _
        unfold CochainComplex.of.d
        exact dite_eq_left hs
      have hS : S.d n (n + 1) = LaurentDifferential.differential G (p - 1) (n + 2) ≫ e :=
        (CochainComplex.shiftFunctor_obj_d' K 2 n (n + 1)).trans
          ((congrArg (fun z : ℤˣ => z • K.d (n + 2) (n + 1 + 2))
            (Int.negOnePow_even 2 ⟨1, rfl⟩)).trans
              ((one_smul ℤˣ (K.d (n + 2) (n + 1 + 2))).trans hK))
      change uCoeff G p n ≫ S.d n (n + 1) = C.d n (n + 1) ≫ uCoeff G p (n + 1)
      exact (congrArg (fun d : S.X n ⟶ S.X (n + 1) => uCoeff G p n ≫ d) hS).trans
        ((u_differential G p n hs).trans
          (congrArg (fun d : C.X n ⟶ C.X (n + 1) => d ≫ uCoeff G p (n + 1)) hC.symm)))

/-- The periodicity map has precisely the original degreewise coefficient shift. -/
@[simp]
theorem iso_hom_f (p n : ℤ) : (iso M p).hom.f n = uCoeff G p n := rfl

/-- The inverse periodicity map has the actual finite-tail Laurent inverse coefficients. -/
@[simp]
theorem iso_inv_f (p n : ℤ) : (iso M p).inv.f n = uInvCoeff G p n := rfl

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.Periodicity
