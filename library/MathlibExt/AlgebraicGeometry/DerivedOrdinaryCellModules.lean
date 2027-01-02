/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryModuleConstruction
public import MathlibExt.CategoryTheory.PerfectDGModuleModels

/-!
# Ordinary finite cell modules

A finite cell module over the ordinary coefficient algebra of a commutative `k`-algebra `A` is given
by finitely many shifted copies of `A` and a twisting matrix. We describe its complex of `A`-modules
in coordinates (`OrdinaryModuleSource.cellCoord`). The module
`MathlibExt.AlgebraicGeometry.DerivedOrdinaryStrictPerfect` deduces from this that it is a bounded
complex of finite free modules (`cellLinearEquiv`, `cellStrictPerfect`), and that, conversely, every
bounded complex of finite free modules is obtained in this way.
-/

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.PerfectDGModuleModels
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle
open MathlibExt.AlgebraicGeometry.DerivedQCohModuleFamilies
open MathlibExt.AlgebraicGeometry.DerivedDGModuli
open MathlibExt.AlgebraicGeometry.DerivedGlobalSectionBaseChange

universe u

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}

/-! ### Coefficients of homogeneous morphisms -/

section Coefficients

variable (C : OrdinaryCoefficientSource N A)
  {X Y Z : coefficientCategory N (ordinaryAlgebras.obj A)}

/-- The coefficient in the algebra of a homogeneous morphism of the coefficient category. It is zero
in nonzero degrees. -/
def coeff {m : ℤ} (f : DGHom k m X Y) : A :=
  if h : m = 0 then C.degreeZero (castDeg k h f) else 0

/-- The homogeneous morphism of degree `m` with a given coefficient, which is zero in nonzero
degrees. -/
def ofCoeff (X Y : coefficientCategory N (ordinaryAlgebras.obj A)) (m : ℤ) (a : A) :
    DGHom k m X Y :=
  if h : m = 0 then castDeg k h.symm (C.degreeZero.symm a) else 0

variable {C}

private theorem coeff_zero (f : DGHom k 0 X Y) : coeff C f = C.degreeZero f := by
  unfold coeff
  rw [dite_eq_left rfl, castDeg_self]

private theorem coeff_of_ne {m : ℤ} (h : m ≠ 0) (f : DGHom k m X Y) : coeff C f = 0 :=
  dite_eq_right fun h' ↦ (h h').elim

/-- Taking the coefficient of a homogeneous morphism preserves addition. -/
theorem coeff_add {m : ℤ} (f g : DGHom k m X Y) : coeff C (f + g) = coeff C f + coeff C g := by
  by_cases h : m = 0
  · subst h
    rw [coeff_zero, coeff_zero, coeff_zero]
    exact map_add C.degreeZero f g
  · rw [coeff_of_ne h, coeff_of_ne h, coeff_of_ne h, add_zero]

/-- The coefficient as an additive map. -/
def coeffHom (C : OrdinaryCoefficientSource N A)
    (X Y : coefficientCategory N (ordinaryAlgebras.obj A)) (m : ℤ) : DGHom k m X Y →+ A where
  toFun := coeff C
  map_zero' := by
    have h := coeff_add (C := C) (0 : DGHom k m X Y) 0
    rw [add_zero, left_eq_add] at h
    exact h
  map_add' := coeff_add

private theorem coeffHom_apply {m : ℤ} (f : DGHom k m X Y) : coeffHom C X Y m f = coeff C f := rfl

private theorem homogeneous_eq_zero (C : OrdinaryCoefficientSource N A) {n : ℤ} (hn : n ≠ 0)
    (f : DGHom k n X Y) : f = 0 := by
  have := ModuleCat.subsingleton_of_isZero (C.otherDegrees n hn)
  exact Subsingleton.elim (α := (N.functor.obj (ordinaryAlgebras.obj A)).X.X n) f 0

private theorem coeff_injective {m : ℤ} : Function.Injective (coeff C : DGHom k m X Y → A) := by
  intro f g hfg
  by_cases h : m = 0
  · subst h
    rw [coeff_zero, coeff_zero] at hfg
    exact C.degreeZero.injective hfg
  · rw [homogeneous_eq_zero C h f, homogeneous_eq_zero C h g]

private theorem coeff_ofCoeff (a : A) : coeff C (ofCoeff C X Y 0 a) = a := by
  rw [coeff_zero, ofCoeff, dite_eq_left rfl, castDeg_self]
  exact C.degreeZero.apply_symm_apply a

private theorem coeff_castDeg {m m' : ℤ} (h : m = m') (f : DGHom k m X Y) :
    coeff C (castDeg k h f) = coeff C f := by
  subst h
  rw [castDeg_self]

private theorem coeff_units_smul {m : ℤ} (e : ℤˣ) (f : DGHom k m X Y) :
    coeff C (e • f) = e • coeff C f := by
  rcases Int.units_eq_one_or e with h | h
  · rw [h, one_smul, one_smul]
  · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
    exact map_neg (coeffHom C X Y m) f

private theorem coeff_dgComp (V : OrdinaryModuleSource C) {p q n : ℤ} (f : DGHom k p X Y)
    (g : DGHom k q Y Z) (h : p + q = n) : coeff C (dgComp k f g h) = coeff C f * coeff C g := by
  by_cases hp : p = 0
  · by_cases hq : q = 0
    · subst hp hq
      obtain rfl : 0 = n := by omega
      have : Subsingleton (coefficientCategory N (ordinaryAlgebras.obj A)).carrier :=
        inferInstanceAs (Subsingleton PUnit)
      obtain rfl := Subsingleton.elim (unitObject N A) X
      obtain rfl := Subsingleton.elim (unitObject N A) Y
      obtain rfl := Subsingleton.elim (unitObject N A) Z
      obtain ⟨a, rfl⟩ := C.endo.surjective f
      obtain ⟨b, rfl⟩ := C.endo.surjective g
      have h₁ (c : A) : coeff C (C.endo c) = c :=
        (coeff_zero _).trans (C.degreeZero.apply_symm_apply c)
      rw [← V.endo_mul, h₁, h₁, h₁]
    · rw [homogeneous_eq_zero C hq g, dgComp_zero]
      have h₁ : coeff C (0 : DGHom k n X Z) = 0 := map_zero (coeffHom C X Z n)
      have h₂ : coeff C (0 : DGHom k q Y Z) = 0 := map_zero (coeffHom C Y Z q)
      rw [h₁, h₂, mul_zero]
  · rw [homogeneous_eq_zero C hp f, zero_dgComp]
    have h₁ : coeff C (0 : DGHom k n X Z) = 0 := map_zero (coeffHom C X Z n)
    have h₂ : coeff C (0 : DGHom k p X Y) = 0 := map_zero (coeffHom C X Y p)
    rw [h₁, h₂, zero_mul]

end Coefficients

/-! ### Coefficients of matrices of shifted morphisms -/

section Matrices

variable (C : OrdinaryCoefficientSource N A)
  {X Y Z : DGShiftClosure (coefficientCategory N (ordinaryAlgebras.obj A))}

/-- The coefficient of a homogeneous morphism of the shift closure of the coefficient category. -/
def shiftCoeff {m : ℤ} (f : DGHom k m X Y) : A :=
  coeff C (DGShiftClosure.dgHomEquiv k X Y m f)

variable {C}

/-- A homogeneous morphism between shifts is determined by its coefficient. -/
theorem shiftCoeff_injective {m : ℤ} : Function.Injective (shiftCoeff C : DGHom k m X Y → A) :=
  fun _ _ h ↦ (DGShiftClosure.dgHomEquiv k X Y m).injective (coeff_injective h)

/-- The coefficient of a sum of morphisms between shifts is the sum of their coefficients. -/
theorem shiftCoeff_add {m : ℤ} (f g : DGHom k m X Y) :
    shiftCoeff C (f + g) = shiftCoeff C f + shiftCoeff C g :=
  (congrArg (coeff C) (map_add (DGShiftClosure.dgHomEquiv k X Y m) f g)).trans (coeff_add _ _)

variable (C X Y) in
/-- The coefficient of a homogeneous morphism of the shift closure, as an additive map. -/
def shiftCoeffHom (m : ℤ) : DGHom k m X Y →+ A :=
  AddMonoidHom.mk' (shiftCoeff C) shiftCoeff_add

private theorem shiftCoeffHom_apply {m : ℤ} (f : DGHom k m X Y) :
    shiftCoeffHom C X Y m f = shiftCoeff C f := rfl

private theorem shiftCoeff_of_ne {m : ℤ} (h : m + (Y.shift - X.shift) ≠ 0) (f : DGHom k m X Y) :
    shiftCoeff C f = 0 :=
  coeff_of_ne h _

private theorem exists_shiftCoeff_eq (m : ℤ) (a : A) (ha : m + (Y.shift - X.shift) ≠ 0 → a = 0) :
    ∃ f : DGHom k m X Y, shiftCoeff C f = a := by
  by_cases h : m + (Y.shift - X.shift) = 0
  · obtain ⟨g, hg⟩ : ∃ g : DGHom k (m + (Y.shift - X.shift)) X.obj Y.obj, coeff C g = a :=
      ⟨castDeg k h.symm (ofCoeff C X.obj Y.obj 0 a), by rw [coeff_castDeg, coeff_ofCoeff]⟩
    obtain ⟨f, rfl⟩ := (DGShiftClosure.dgHomEquiv k X Y m).surjective g
    exact ⟨f, hg⟩
  · exact ⟨0, (map_zero (shiftCoeffHom C X Y m)).trans (ha h).symm⟩

private theorem shiftCoeff_dgDifferential {m : ℤ} (f : DGHom k m X Y) :
    shiftCoeff C (dgDifferential k m f) = 0 := by
  unfold shiftCoeff
  rw [DGShiftClosure.dgHomEquiv_dgDifferential, coeff_units_smul]
  have h : ((dgHomComplex k X.obj Y.obj).d (m + (Y.shift - X.shift))
      (m + 1 + (Y.shift - X.shift))).hom (DGShiftClosure.dgHomEquiv k X Y m f) = 0 := by
    by_cases h : m + (Y.shift - X.shift) = 0
    · exact homogeneous_eq_zero C (by omega) _
    · rw [homogeneous_eq_zero C h (DGShiftClosure.dgHomEquiv k X Y m f), map_zero]
  rw [h]
  exact (congrArg _ (map_zero (coeffHom C X.obj Y.obj _))).trans (smul_zero _)

private theorem shiftCoeff_dgComp (V : OrdinaryModuleSource C) {p q n : ℤ} (f : DGHom k p X Y)
    (g : DGHom k q Y Z) (h : p + q = n) :
    shiftCoeff C (dgComp k f g h) = shiftCoeff C f * shiftCoeff C g := by
  unfold shiftCoeff
  rw [DGShiftClosure.dgHomEquiv_dgComp, coeff_units_smul, coeff_dgComp V]
  by_cases hp : p + (Y.shift - X.shift) = 0
  · have hs : ((Z.shift - Y.shift) * (p + (Y.shift - X.shift))).negOnePow = 1 := by
      rw [hp, mul_zero, Int.negOnePow_zero]
    rw [hs, one_smul]
  · rw [coeff_of_ne hp, zero_mul, smul_zero]

variable {M M' M'' : DGAdditiveClosure (DGShiftClosure (coefficientCategory N
  (ordinaryAlgebras.obj A)))}

variable (C) in
/-- The matrix of coefficients of a homogeneous morphism between finite sums. -/
def matCoeff {m : ℤ} (f : DGHom k m M M') (i : M.ι) (j : M'.ι) : A :=
  shiftCoeff C (DGAdditiveClosure.dgHomEquiv k M M' m f i j)

/-- Equal matrix coefficients determine equal homogeneous morphisms in the additive closure. -/
theorem matCoeff_injective {m : ℤ} {f g : DGHom k m M M'}
    (h : ∀ i j, matCoeff C f i j = matCoeff C g i j) : f = g :=
  DGAdditiveClosure.dgHom_ext k fun i j ↦ shiftCoeff_injective (h i j)

/-- Each matrix coefficient is additive in the homogeneous morphism. -/
theorem matCoeff_add {m : ℤ} (f g : DGHom k m M M') (i : M.ι) (j : M'.ι) :
    matCoeff C (f + g) i j = matCoeff C f i j + matCoeff C g i j :=
  (congrArg (fun z : ∀ i j, DGHom k m (M.X i) (M'.X j) ↦ shiftCoeff C (z i j))
    (map_add (DGAdditiveClosure.dgHomEquiv k M M' m) f g)).trans (shiftCoeff_add _ _)

variable (C) in
/-- An entry of the matrix of coefficients, as an additive map. -/
def matCoeffHom (m : ℤ) (i : M.ι) (j : M'.ι) : DGHom k m M M' →+ A :=
  AddMonoidHom.mk' (fun f ↦ matCoeff C f i j) fun f g ↦ matCoeff_add f g i j

private theorem matCoeffHom_apply {m : ℤ} (f : DGHom k m M M') (i : M.ι) (j : M'.ι) :
    matCoeffHom C m i j f = matCoeff C f i j := rfl

private theorem matCoeff_of_ne {m : ℤ} (f : DGHom k m M M') (i : M.ι) (j : M'.ι)
    (h : m + ((M'.X j).shift - (M.X i).shift) ≠ 0) : matCoeff C f i j = 0 :=
  shiftCoeff_of_ne h _

/-- A matrix supported where the source shift minus the target shift is `m` represents a
homogeneous morphism of degree `m`. -/
theorem exists_matCoeff_eq (m : ℤ) (a : M.ι → M'.ι → A)
    (ha : ∀ i j, m + ((M'.X j).shift - (M.X i).shift) ≠ 0 → a i j = 0) :
    ∃ f : DGHom k m M M', ∀ i j, matCoeff C f i j = a i j := by
  choose g hg using fun i j ↦ exists_shiftCoeff_eq (C := C) (X := M.X i) (Y := M'.X j) m (a i j)
    (ha i j)
  obtain ⟨f, hf⟩ := (DGAdditiveClosure.dgHomEquiv k M M' m).surjective g
  refine ⟨f, fun i j ↦ ?_⟩
  unfold matCoeff
  rw [hf]
  exact hg i j

/-- Every matrix coefficient of the differential of a homogeneous morphism vanishes. -/
theorem matCoeff_dgDifferential {m : ℤ} (f : DGHom k m M M') (i : M.ι) (j : M'.ι) :
    matCoeff C (dgDifferential k m f) i j = 0 := by
  unfold matCoeff
  rw [DGAdditiveClosure.dgHomEquiv_dgDifferential, shiftCoeff_dgDifferential]

/-- Composition of homogeneous morphisms corresponds to matrix multiplication in source-to-target
order. -/
theorem matCoeff_dgComp (V : OrdinaryModuleSource C) {p q n : ℤ} (f : DGHom k p M M')
    (g : DGHom k q M' M'') (h : p + q = n) (i : M.ι) (j : M''.ι) :
    matCoeff C (dgComp k f g h) i j = ∑ l, matCoeff C f i l * matCoeff C g l j := by
  unfold matCoeff
  rw [DGAdditiveClosure.dgHomEquiv_dgComp, ← shiftCoeffHom_apply, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ shiftCoeff_dgComp V _ _ _

private theorem matCoeff_units_smul {m : ℤ} (e : ℤˣ) (f : DGHom k m M M') (i : M.ι) (j : M'.ι) :
    matCoeff C (e • f) i j = e • matCoeff C f i j := by
  rcases Int.units_eq_one_or e with h | h
  · rw [h, one_smul, one_smul]
  · rw [h, Units.neg_smul, one_smul, Units.neg_smul, one_smul]
    exact map_neg (matCoeffHom C m i j) f

end Matrices

/-! ### Coordinates of finite cell modules -/

namespace OrdinaryModuleSource

variable {C : OrdinaryCoefficientSource N A} (V : OrdinaryModuleSource C)
  (P : FiniteCellDG (coefficientCategory N (ordinaryAlgebras.obj A)))

variable (N A) in
/-- The unshifted unique object of the ordinary coefficient category. -/
abbrev shiftUnit : DGShiftClosure (coefficientCategory N (ordinaryAlgebras.obj A)) :=
  (DGShiftClosure.ι k).obj (unitObject N A)

variable (N A) in
/-- The unshifted unique object of the ordinary coefficient category as a finite sum. -/
abbrev sumUnit : DGAdditiveClosure (DGShiftClosure (coefficientCategory N
    (ordinaryAlgebras.obj A))) :=
  (DGAdditiveClosure.embedding k).obj (shiftUnit N A)

variable (N A) in
/-- The unshifted unique object of the ordinary coefficient category as a twisted complex. -/
abbrev cellUnit : TwistedCells (coefficientCategory N (ordinaryAlgebras.obj A)) :=
  (rawCellEmbedding (coefficientCategory N (ordinaryAlgebras.obj A))).obj (unitObject N A)

/-- The matrix of a homogeneous element of a finite cell module. -/
def cellMatrix (n : ℤ) : (moduleValue (cellModule P)).X n ≃ₗ[k]
    DGHom k n (sumUnit N A) P.obj.obj :=
  DGTwistedObject.dgHomEquiv k (cellUnit N A) P.obj n

variable (C) in
/-- The coordinates of a homogeneous element of a finite cell module. -/
def cellCoord (n : ℤ) (x : (moduleValue (cellModule P)).X n) (j : P.obj.obj.ι) : A :=
  matCoeff C (cellMatrix P n x) PUnit.unit j

variable {P}

/-- Cell coordinates determine each element of the module value in a fixed degree. -/
theorem cellCoord_injective (n : ℤ) : Function.Injective (cellCoord C P n) := by
  intro x y h
  exact (cellMatrix P n).injective (matCoeff_injective fun _ j ↦ congrFun h j)

/-- A degree `n` element has zero coordinate at every cell whose shift is not `-n`. -/
theorem cellCoord_eq_zero {n : ℤ} (x : (moduleValue (cellModule P)).X n) (j : P.obj.obj.ι)
    (h : n + (P.obj.obj.X j).shift ≠ 0) : cellCoord C P n x j = 0 := by
  refine matCoeff_of_ne _ _ _ ?_
  have h₀ : ((sumUnit N A).X PUnit.unit).shift = 0 := rfl
  rwa [h₀, sub_zero]

/-- Every coordinate family supported on cells of shift `-n` comes from a degree `n` element. -/
theorem exists_cellCoord_eq (n : ℤ) (a : P.obj.obj.ι → A)
    (ha : ∀ j, n + (P.obj.obj.X j).shift ≠ 0 → a j = 0) :
    ∃ x : (moduleValue (cellModule P)).X n, cellCoord C P n x = a := by
  obtain ⟨f, hf⟩ := exists_matCoeff_eq (C := C) (M := sumUnit N A) (M' := P.obj.obj) n
    (fun _ j ↦ a j) (fun i j h ↦ ha j (by
      have h₀ : ((sumUnit N A).X i).shift = 0 := rfl
      rwa [h₀, sub_zero] at h))
  obtain ⟨x, rfl⟩ := (cellMatrix P n).surjective f
  exact ⟨x, funext fun j ↦ hf PUnit.unit j⟩

/-- The cell coordinates of a sum are the pointwise sum of the coordinates. -/
theorem cellCoord_add (n : ℤ) (x y : (moduleValue (cellModule P)).X n) :
    cellCoord C P n (x + y) = cellCoord C P n x + cellCoord C P n y := by
  funext j
  exact (congrArg (fun z ↦ matCoeff C z PUnit.unit j) (map_add (cellMatrix P n) x y)).trans
    (matCoeff_add _ _ _ _)

/-- The coefficient of the image of an element of the algebra in the finite sums. -/
theorem matCoeff_dgMap (a : A) (i j : (sumUnit N A).ι) :
    matCoeff C (M := sumUnit N A) (M' := sumUnit N A) ((DGAdditiveClosure.embedding k).dgMap 0
      ((DGShiftClosure.ι k).dgMap 0 (C.endo a))) i j = a := by
  have h₁ : DGAdditiveClosure.dgHomEquiv k (sumUnit N A) (sumUnit N A) 0
      ((DGAdditiveClosure.embedding k).dgMap 0 ((DGShiftClosure.ι k).dgMap 0 (C.endo a))) i j =
        (DGShiftClosure.ι k).dgMap 0 (C.endo a) :=
    (congrArg (fun z ↦ DGAdditiveClosure.dgHomEquiv k (sumUnit N A) (sumUnit N A) 0 z i j)
      (DGAdditiveClosure.dgMap_embedding k _)).trans
        (DGAdditiveClosure.dgHomEquiv_embeddingHomEquiv k _ i j)
  have h₂ : DGShiftClosure.dgHomEquiv k (shiftUnit N A) (shiftUnit N A) 0
      ((DGShiftClosure.ι k).dgMap 0 (C.endo a)) = castDeg k (by omega) (C.endo a) := by
    rw [DGShiftClosure.dgMap_ι]
    exact (DGShiftClosure.dgHomEquiv_ιHomEquiv k _).trans (by rw [castDeg_def]; rfl)
  refine (congrArg (shiftCoeff C (X := shiftUnit N A) (Y := shiftUnit N A)) h₁).trans ?_
  refine (congrArg (coeff C) h₂).trans ((coeff_castDeg _ _).trans ?_)
  exact (coeff_zero _).trans (C.degreeZero.apply_symm_apply a)

variable (N A) in
/-- The unique object of the coefficient category as a finite cell object. -/
abbrev cellObject : FiniteCellDG (coefficientCategory N (ordinaryAlgebras.obj A)) :=
  (cellEmbedding (coefficientCategory N (ordinaryAlgebras.obj A))).obj (unitObject N A)

variable (C) in
/-- The endomorphism of the unit cell given by an element of the algebra. -/
def cellEndo (a : A) : DGHom k 0 (cellObject N A) (cellObject N A) :=
  (cellEmbedding (coefficientCategory N (ordinaryAlgebras.obj A))).dgMap 0 (C.endo a)

private theorem dgMap_cellModule (a : A) :
    (cellModule P).toEnrichedFunctor.dgMap 0 (C.endoOp (op (unitObject N A))
      (op (unitObject N A)) a) = dgPrecomp k P (Y := cellObject N A) (Z := cellObject N A) 0
        (cellEndo C a) := by
  refine (EnrichedFunctor.comp_dgMap _ _ _).trans ?_
  refine Eq.trans ?_ (dgRepresentable_dgMap k P (Y := cellObject N A) (Z := cellObject N A)
    (cellEndo C a))
  exact congrArg (fun z : DGHom k 0 (cellObject N A) (cellObject N A) ↦
    (dgRepresentable k P).dgMap 0 (X := op (cellObject N A)) (Y := op (cellObject N A)) z)
      (EnrichedFunctor.op_dgMap (cellEmbedding (coefficientCategory N (ordinaryAlgebras.obj A)))
        (X := op (unitObject N A)) (Y := op (unitObject N A)) 0 (C.endo a))

private theorem cellMatrix_dgComp (n : ℤ) (a : A) (y : (moduleValue (cellModule P)).X n) :
    cellMatrix P n (dgComp k (X := cellObject N A) (Y := cellObject N A) (Z := P) (cellEndo C a)
      y (zero_add n)) = dgComp k (X := sumUnit N A) (Y := sumUnit N A)
        ((DGAdditiveClosure.embedding k).dgMap 0 ((DGShiftClosure.ι k).dgMap 0 (C.endo a)))
          (cellMatrix P n y) (zero_add n) := by
  have h₁ := DGFullSubcategory.dgComp_eq k (X := cellObject N A) (Y := cellObject N A) (Z := P)
    (cellEndo C a) y (zero_add n)
  have h₂ := DGTwistedObject.dgHomEquiv_dgComp k (X := cellUnit N A) (Y := cellUnit N A)
    (Z := P.obj) (cellEndo C a) y (zero_add n)
  have h₀ : (cellEndo C a : DGHom k 0 (cellUnit N A) (cellUnit N A)) =
      (DGTwistedObject.embedding k).dgMap 0 ((DGAdditiveClosure.embedding k).dgMap 0
        ((DGShiftClosure.ι k).dgMap 0 (C.endo a))) := by
    have e₁ := EnrichedFunctor.dgMap_apply (cellEmbedding (coefficientCategory N
      (ordinaryAlgebras.obj A))) (C.endo a)
    have e₂ := EnrichedFunctor.dgMap_apply (rawCellEmbedding (coefficientCategory N
      (ordinaryAlgebras.obj A))) (C.endo a)
    have e₃ := EnrichedFunctor.comp_dgMap ((DGShiftClosure.ι k).comp (Cochains k)
      (DGAdditiveClosure.embedding k)) (DGTwistedObject.embedding k) (C.endo a)
    have e₄ := EnrichedFunctor.comp_dgMap (DGShiftClosure.ι k)
      (DGAdditiveClosure.embedding k) (C.endo a)
    exact (e₁.trans e₂.symm).trans (e₃.trans (congrArg _ e₄))
  have h₃ : DGTwistedObject.dgHomEquiv k (cellUnit N A) (cellUnit N A) 0 (cellEndo C a) =
      (DGAdditiveClosure.embedding k).dgMap 0 ((DGShiftClosure.ι k).dgMap 0 (C.endo a)) :=
    (congrArg (DGTwistedObject.dgHomEquiv k (cellUnit N A) (cellUnit N A) 0)
      (h₀.trans (DGTwistedObject.dgMap_embedding k _))).trans
        (DGTwistedObject.dgHomEquiv_embeddingHomEquiv k _)
  refine (congrArg (cellMatrix P n) h₁).trans (h₂.trans ?_)
  exact congrArg (fun z ↦ dgComp k (X := sumUnit N A) (Y := sumUnit N A) (Z := P.obj.obj) z
    (cellMatrix P n y) (zero_add n)) h₃

/-- Taking cell coordinates after the comparison with the module value respects scalar
multiplication. -/
theorem cellCoord_smul (n : ℤ) (a : A) (x : (V.functor.obj (cellModule P)).X n) :
    cellCoord C P n (V.toValue _ n (a • x)) = a • cellCoord C P n (V.toValue _ n x) := by
  have h : V.toValue (cellModule P) n (a • x) =
      dgComp k (X := cellObject N A) (Y := cellObject N A) (Z := P) (cellEndo C a)
        (V.toValue (cellModule P) n x) (zero_add n) := by
    refine (V.toValue_smul n a x).trans ?_
    exact (congrArg (fun z : Cochain (moduleValue (cellModule P)) (moduleValue (cellModule P)) 0 ↦
      (z.v n n (by omega)).hom (V.toValue (cellModule P) n x)) (dgMap_cellModule a)).trans
        (dgPrecomp_v k P (Y := cellObject N A) (Z := cellObject N A) (cellEndo C a) n n
          (by omega) (V.toValue (cellModule P) n x))
  funext j
  refine (congrArg (fun z ↦ matCoeff C z PUnit.unit j)
    ((congrArg (cellMatrix P n) h).trans (cellMatrix_dgComp n a _))).trans ?_
  have : Unique (sumUnit N A).ι := inferInstanceAs (Unique PUnit.{1})
  rw [matCoeff_dgComp V, Fintype.sum_unique, matCoeff_dgMap]
  rfl

variable (C P) in
/-- The coefficients of the twisting matrix of a finite cell module. -/
def twistCoord (i j : P.obj.obj.ι) : A :=
  matCoeff C P.obj.twist i j

include V in
/-- In degree `n` the differential multiplies the row of cell coordinates by the twist matrix
with sign `(-1)^n`. -/
theorem cellCoord_d (n : ℤ) (x : (moduleValue (cellModule P)).X n) (j : P.obj.obj.ι) :
    cellCoord C P (n + 1) ((moduleValue (cellModule P)).d n (n + 1) x) j =
      n.negOnePow • ∑ i, cellCoord C P n x i * twistCoord C P i j := by
  have h : cellMatrix P (n + 1) ((moduleValue (cellModule P)).d n (n + 1) x) =
      dgDifferential k n (cellMatrix P n x) +
        n.negOnePow • dgComp k (cellMatrix P n x) P.obj.twist rfl -
          dgComp k (X := sumUnit N A) (Y := sumUnit N A) (cellUnit N A).twist (cellMatrix P n x)
            (add_comm 1 n) :=
    DGTwistedObject.dgHomEquiv_dgDifferential k n x
  have h₀ : (cellUnit N A).twist = 0 := rfl
  unfold cellCoord
  rw [h, h₀, zero_dgComp, sub_zero, matCoeff_add, matCoeff_dgDifferential, zero_add,
    matCoeff_units_smul, matCoeff_dgComp V]
  rfl

end OrdinaryModuleSource

end MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
