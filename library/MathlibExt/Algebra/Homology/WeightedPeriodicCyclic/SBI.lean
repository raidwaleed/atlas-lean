/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.CyclicQuotient
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The actual weighted SBI extension and native triangle

The first cyclic coefficient is the original weight-p complex. The S
map shifts Laurent exponent by one and discards the new positive part.
Its target is the native degree-two shift of the weight-(p-1) cyclic
complex. The actual first/S sequence is short exact; its connecting map
is native B. Native derived-category short-exact triangle construction
then gives the distinguished SBI triangle.

The S map is earned by native cokernel factorization of the actual
Laurent quotient. Its module inverse section is not asserted to be a
chain section, and no Milnor or homology-limit outcome is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Pretriangulated
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentDifferential

universe u w

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.SBI

variable {R : Type u} [CommRing R] (G : GradedMixed R) (p n : ℤ)

/-- The actual S coefficient map shifts the Laurent exponent and takes the cyclic quotient. -/
def termS : CyclicQuotient.term G p n ⟶ CyclicQuotient.term G (p - 1) (n + 2) :=
  CyclicQuotient.include G p n ≫ Periodicity.uCoeff G p n ≫ CyclicQuotient.project G (p - 1) (n + 2)

private theorem factor_eq (p n i q m j : ℤ) (hw : p + i = q + j)
    (hd : n - 2 * i = m - 2 * j) : factors G p n i = factors G q m j :=
  congrArg (fun t : ℤ × ℤ => (G.weight t.1).X t.2)
    (show (p + i, n - 2 * i) = (q + j, m - 2 * j) from Prod.ext hw hd)

private theorem project_read (p n : ℤ) (x : LaurentProduct.laurent (factors G p n))
    (j : ℤ) : ((CyclicQuotient.project G p n).hom x).val.val j =
      (if _h : j ≤ 0 then x.val j else 0) := rfl

private theorem u_read (x : LaurentProduct.laurent (factors G p n)) (j : ℤ)
    (h : factors G p n (j - 1) = factors G (p - 1) (n + 2) j) :
    ((Periodicity.uCoeff G p n).hom x).val j = (eqToHom h).hom (x.val (j - 1)) := rfl

private theorem termS_read (x : CyclicQuotient.term G p n) (j : ℤ) {i : ℤ}
    (hi : i = j - 1) (h : factors G p n i = factors G (p - 1) (n + 2) j) :
    ((termS G p n).hom x).val.val j =
      (if _h : j ≤ 0 then (eqToHom h).hom (x.val.val i) else 0) := by
  subst i
  rfl

private theorem first_read (x : (G.weight p).X n) (j : ℤ)
    (h : (G.weight p).X n = factors G p n 0) :
    ((CyclicQuotient.first G p n).hom x).val.val j =
      Pi.single (M := fun k : ℤ => (factors G p n k : Type u)) 0 ((eqToHom h).hom x) j := rfl

private theorem first_read_ne (x : (G.weight p).X n) (j : ℤ) (hj : j ≠ 0) :
    ((CyclicQuotient.first G p n).hom x).val.val j = 0 :=
  let h : (G.weight p).X n = factors G p n 0 := by simp [factors]
  (first_read G p n x j h).trans
    (Pi.single_eq_of_ne (M := fun k : ℤ => (factors G p n k : Type u)) hj ((eqToHom h).hom x))

private theorem cast_roundtrip {A B : ModuleCat.{u} R} (h : A = B) (x : A) :
    (eqToHom h.symm).hom ((eqToHom h).hom x) = x := by
  subst B
  rfl

private theorem eq_zero_of_cast {A B : ModuleCat.{u} R} (h : A = B) (x : A)
    (hx : (eqToHom h).hom x = 0) : x = 0 := by
  subst B
  exact hx

/-- The original Laurent periodicity map has the constructed cyclic S factorization on terms. -/
@[reassoc]
theorem termS_factorization : CyclicQuotient.project G p n ≫ termS G p n =
    Periodicity.uCoeff G p n ≫ CyclicQuotient.project G (p - 1) (n + 2) := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  apply Subtype.ext
  funext j
  let y := (CyclicQuotient.project G p n).hom x
  let z := (Periodicity.uCoeff G p n).hom x
  let e := factor_eq G p n (j - 1) (p - 1) (n + 2) j (by omega) (by omega)
  change ((termS G p n).hom y).val.val j =
    ((CyclicQuotient.project G (p - 1) (n + 2)).hom z).val.val j
  have hL := termS_read G p n y j rfl e
  have hR := project_read G (p - 1) (n + 2) z j
  by_cases hj : j ≤ 0
  · have hj' : j - 1 ≤ 0 := by omega
    have hy := (project_read G p n x (j - 1)).trans (dite_eq_left hj')
    have hz := (hR.trans (dite_eq_left hj)).trans (u_read G p n x j e)
    exact (hL.trans (dite_eq_left hj)).trans ((congrArg (eqToHom e).hom hy).trans hz.symm)
  · exact (hL.trans (dite_eq_right hj)).trans (hR.trans (dite_eq_right hj)).symm

/-- The original first cyclic coefficient is killed by the actual S map. -/
@[reassoc]
theorem first_termS : CyclicQuotient.first G p n ≫ termS G p n = 0 := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  apply Subtype.ext
  funext j
  let y := (CyclicQuotient.first G p n).hom x
  let e := factor_eq G p n (j - 1) (p - 1) (n + 2) j (by omega) (by omega)
  change ((termS G p n).hom y).val.val j = 0
  have h := termS_read G p n y j rfl e
  by_cases hj : j ≤ 0
  · have hzero : y.val.val (j - 1) = 0 := first_read_ne G p n x (j - 1) (by omega)
    exact (h.trans (dite_eq_left hj)).trans
      ((congrArg (eqToHom e).hom hzero).trans (eqToHom e).hom.map_zero)
  · exact h.trans (dite_eq_right hj)

/-- The degreewise section uses the Laurent inverse followed by cyclic projection. -/
def termSection : CyclicQuotient.term G (p - 1) (n + 2) ⟶ CyclicQuotient.term G p n :=
  CyclicQuotient.include G (p - 1) (n + 2) ≫
    Periodicity.uInvCoeff G p n ≫ CyclicQuotient.project G p n

/-- The actual degreewise S section is a right inverse on cyclic coefficients. -/
@[reassoc]
theorem termSection_termS : termSection G p n ≫ termS G p n = 𝟙 _ := by
  dsimp only [termSection]
  simp only [Category.assoc, termS_factorization,
    Periodicity.uInvCoeff_uCoeff_assoc,
    CyclicQuotient.include_project]

/-- The actual S coefficient quotient is degreewise a split epimorphism. -/
instance termS_isSplitEpi : IsSplitEpi (termS G p n) :=
  ⟨⟨{ section_ := termSection G p n, id := termSection_termS G p n }⟩⟩

/-- The actual kernel of S is exactly the original coordinate-zero cyclic coefficient. -/
theorem reconstruct_first (x : CyclicQuotient.term G p n) (hx : termS G p n x = 0) :
    CyclicQuotient.first G p n (CyclicQuotient.readFirst G p n x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  let y := (CyclicQuotient.readFirst G p n).hom x
  let e : (G.weight p).X n = factors G p n 0 := by simp [factors]
  change ((CyclicQuotient.first G p n).hom y).val.val j = x.val.val j
  by_cases hj : j = 0
  · subst j
    have hy : y = (eqToHom e.symm).hom (x.val.val 0) := rfl
    have hFirst := (first_read G p n y 0 e).trans
      (Pi.single_eq_same (M := fun k : ℤ => (factors G p n k : Type u))
        0 ((eqToHom e).hom y))
    exact hFirst.trans ((congrArg (eqToHom e).hom hy).trans (cast_roundtrip e.symm (x.val.val 0)))
  · have hzero : x.val.val j = 0 := by
      by_cases hle : j ≤ 0
      · have hle' : j + 1 ≤ 0 := by omega
        let e' := factor_eq G p n j (p - 1) (n + 2) (j + 1) (by omega) (by omega)
        have hr := congrArg
          (fun c : CyclicQuotient.term G (p - 1) (n + 2) => c.val.val (j + 1)) hx
        change ((termS G p n).hom x).val.val (j + 1) = 0 at hr
        have h := (termS_read G p n x (j + 1) (by omega : j = j + 1 - 1) e').trans
          (dite_eq_left hle')
        exact eq_zero_of_cast e' (x.val.val j) (h.symm.trans hr)
      · exact x.property j (lt_of_not_ge hle)
    exact (first_read_ne G p n y j hj).trans hzero.symm

/-- The original first/S cyclic coefficient short complex. -/
def termSequence : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (CyclicQuotient.first G p n) (termS G p n) (first_termS G p n)

/-- The actual first coefficient and S quotient give the earned degreewise SBI SES. -/
theorem termSequence_shortExact : (termSequence G p n).ShortExact where
  exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    change Function.Exact (CyclicQuotient.first G p n) (termS G p n)
    intro x
    constructor
    · intro hx
      exact ⟨CyclicQuotient.readFirst G p n x, reconstruct_first G p n x hx⟩
    · rintro ⟨y, rfl⟩
      have h := congrArg (fun f : (G.weight p).X n ⟶ CyclicQuotient.term G (p - 1) (n + 2) =>
        f.hom y) (first_termS G p n)
      exact h.trans (by simp only [ModuleCat.hom_zero, LinearMap.zero_apply])
  mono_f := by
    change Mono (CyclicQuotient.first G p n)
    apply (ModuleCat.mono_iff_injective _).2
    intro x y hxy
    let f := (CyclicQuotient.first G p n).hom
    let g := (CyclicQuotient.readFirst G p n).hom
    have hread (z : (G.weight p).X n) : g (f z) = z :=
      congrArg (fun a : (G.weight p).X n ⟶ (G.weight p).X n => a.hom z)
        (CyclicQuotient.first_readFirst G p n)
    have h := congrArg (fun z : CyclicQuotient.term G p n => g z) hxy
    exact (hread x).symm.trans (h.trans (hread y))
  epi_g := inferInstanceAs (Epi (termS G p n))

variable {G} (M : ∀ q : ℤ, NegativeCyclicModel G q)

/-- The actual Laurent-to-cyclic quotient has its native kernel sequence. -/
def quotientSequence (p : ℤ) : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (kernel.ι (CyclicQuotient.projection M p)) (CyclicQuotient.projection M p)
    (kernel.condition _)

/-- Native kernels and the actual quotient epimorphism earn the cyclic quotient SES. -/
theorem quotientSequence_shortExact (p : ℤ) : (quotientSequence M p).ShortExact where
  exact := ShortComplex.exact_kernel _
  mono_f := inferInstanceAs (Mono (kernel.ι (CyclicQuotient.projection M p)))
  epi_g := CyclicQuotient.projection_epi M p

/-- The actual Laurent u map followed by the native shifted cyclic quotient. -/
def LaurentS (p : ℤ) : LaurentDifferential.complex M p ⟶
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj (CyclicQuotient.complex M (p - 1)) :=
  (Periodicity.iso M p).hom ≫
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).map (CyclicQuotient.projection M (p - 1))

/-- The actual Laurent S composite factors through the original cyclic quotient in every degree. -/
theorem quotient_termS (p n : ℤ) :
    (CyclicQuotient.projection M p).f n ≫ termS G p n = (LaurentS M p).f n :=
  termS_factorization G p n

/-- The native cyclic quotient kernel is killed by the actual Laurent S composite. -/
theorem kernel_LaurentS (p : ℤ) : (quotientSequence M p).f ≫ LaurentS M p = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  let T := (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj
    (CyclicQuotient.complex M (p - 1))
  let f := ((quotientSequence M p).f).f n
  let q := (CyclicQuotient.projection M p).f n
  let a : (CyclicQuotient.complex M p).X n ⟶ T.X n := termS G p n
  let b : (LaurentDifferential.complex M p).X n ⟶ T.X n := (LaurentS M p).f n
  have hz : (quotientSequence M p).f ≫ CyclicQuotient.projection M p = 0 :=
    (quotientSequence M p).zero
  have hzero : f ≫ q = 0 :=
    (HomologicalComplex.comp_f (quotientSequence M p).f (CyclicQuotient.projection M p) n).symm.trans
      ((congrArg (fun g : (quotientSequence M p).X₁ ⟶ CyclicQuotient.complex M p => g.f n) hz).trans
        (HomologicalComplex.zero_f (quotientSequence M p).X₁ (CyclicQuotient.complex M p) n))
  have hfac : q ≫ a = b := quotient_termS M p n
  change f ≫ b = 0
  exact (congrArg (fun z : (LaurentDifferential.complex M p).X n ⟶ T.X n => f ≫ z) hfac.symm).trans
    ((Category.assoc f q a).symm.trans
      ((congrArg (fun z : (quotientSequence M p).X₁.X n ⟶ (CyclicQuotient.complex M p).X n =>
        z ≫ a) hzero).trans (by simp only [zero_comp])))

/-- Native cokernel factorization constructs the actual cochain S map. -/
def S (p : ℤ) : CyclicQuotient.complex M p ⟶
    (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj (CyclicQuotient.complex M (p - 1)) := by
  haveI : Epi (quotientSequence M p).g := CyclicQuotient.projection_epi M p
  exact (quotientSequence_shortExact M p).exact.desc (LaurentS M p) (kernel_LaurentS M p)

/-- The constructed S cochain map has its original Laurent quotient factorization. -/
@[reassoc]
theorem quotient_S (p : ℤ) : CyclicQuotient.projection M p ≫ S M p = LaurentS M p := by
  haveI : Epi (quotientSequence M p).g := CyclicQuotient.projection_epi M p
  exact (quotientSequence_shortExact M p).exact.g_desc _ _

/-- The native cochain S map has precisely the original Laurent coefficient formula. -/
@[simp]
theorem S_f (p n : ℤ) : (S M p).f n = termS G p n := by
  let T := (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj
    (CyclicQuotient.complex M (p - 1))
  let a : (CyclicQuotient.complex M p).X n ⟶ T.X n := termS G p n
  let q := (CyclicQuotient.projection M p).f n
  haveI : Epi q := CyclicQuotient.projection_f_epi M p n
  have hLeft : q ≫ (S M p).f n = (LaurentS M p).f n :=
    (HomologicalComplex.comp_f (CyclicQuotient.projection M p) (S M p) n).symm.trans
      (congrArg (fun f : LaurentDifferential.complex M p ⟶ T => f.f n) (quotient_S M p))
  have hRight : q ≫ a = (LaurentS M p).f n := quotient_termS M p n
  change (S M p).f n = a
  exact (cancel_epi q).1 (hLeft.trans hRight.symm)

/-- The original first cyclic cochain coefficient is killed by the native S map. -/
@[reassoc]
theorem I_S (p : ℤ) : CyclicQuotient.I M p ≫ S M p = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  let T := (shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj
    (CyclicQuotient.complex M (p - 1))
  have h : (CyclicQuotient.I M p).f n ≫ (S M p).f n = 0 :=
    (congrArg (fun a : (CyclicQuotient.complex M p).X n ⟶ T.X n =>
      (CyclicQuotient.I M p).f n ≫ a) (S_f M p n)).trans (first_termS G p n)
  exact (HomologicalComplex.comp_f (CyclicQuotient.I M p) (S M p) n).trans
    (h.trans (HomologicalComplex.zero_f (G.weight p) T n).symm)

/-- The actual weighted SBI cochain short complex. -/
def sequence (p : ℤ) : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ) :=
  ShortComplex.mk (CyclicQuotient.I M p) (S M p) (I_S M p)

/-- The actual first/S cyclic sequence is short exact, with the native degree-two target shift. -/
theorem sequence_shortExact (p : ℤ) : (sequence M p).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
  intro n
  let e : (sequence M p).map (HomologicalComplex.eval (ModuleCat R) (.up ℤ) n) ≅
      termSequence G p n :=
    ShortComplex.isoMk (Iso.refl ((G.weight p).X n)) (Iso.refl (CyclicQuotient.term G p n))
      (Iso.refl (CyclicQuotient.term G (p - 1) (n + 2)))
      (by
        change 𝟙 ((G.weight p).X n) ≫ CyclicQuotient.first G p n =
          CyclicQuotient.first G p n ≫ 𝟙 (CyclicQuotient.term G p n)
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
      (by
        change 𝟙 (CyclicQuotient.term G p n) ≫ termS G p n =
          (S M p).f n ≫ 𝟙 (CyclicQuotient.term G (p - 1) (n + 2))
        exact (Category.id_comp _).trans ((S_f M p n).symm.trans (Category.comp_id _).symm))
  exact ShortComplex.shortExact_of_iso e.symm (termSequence_shortExact G p n)

/-- The native cohomological B map of the actual weighted SBI extension. -/
def B (p n : ℤ) : ((shiftFunctor (CochainComplex (ModuleCat.{u} R) ℤ) (2 : ℤ)).obj
    (CyclicQuotient.complex M (p - 1))).homology n ⟶ (G.weight p).homology (n + 1) :=
  (sequence_shortExact M p).δ n (n + 1) (by rfl)

variable [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The actual SBI short exact sequence supplies its native derived-category triangle. -/
def triangle (p : ℤ) : CategoryTheory.Pretriangulated.Triangle (DerivedCategory (ModuleCat.{u} R)) :=
  DerivedCategory.triangleOfSES (sequence_shortExact M p)

/-- The SBI triangle is distinguished by the native short-exact triangle theorem. -/
theorem triangle_distinguished (p : ℤ) :
    triangle M p ∈ distTriang (DerivedCategory (ModuleCat.{u} R)) :=
  DerivedCategory.triangleOfSES_distinguished (sequence_shortExact M p)

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.SBI
