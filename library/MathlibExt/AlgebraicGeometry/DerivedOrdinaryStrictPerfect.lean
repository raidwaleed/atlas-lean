/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryCellModules
public import MathlibExt.AlgebraicGeometry.DerivedOrdinaryCofibrantModules
public import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Strict perfect complexes and finite cell modules

A finite cell module over the ordinary coefficient algebra gives a bounded complex of finite free
modules. Conversely, every bounded complex of finite free modules is isomorphic to the complex of
a finite cell module. A strict perfect complex is a retract of such a complex, so its DG module
is perfect. We also show that this DG module is cofibrant.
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
open MathlibExt.AlgebraicGeometry.ClassicalComplexesSourceModels

universe u

variable {k : Type u} [CommRing k] {N : ShuffleAlgebraFunctor k} {A : CommAlgCat.{u} k}

namespace OrdinaryModuleSource

variable {C : OrdinaryCoefficientSource N A} (V : OrdinaryModuleSource C)

/-! ### The complex of a finite cell module -/

section Cell

variable (P : FiniteCellDG (coefficientCategory N (ordinaryAlgebras.obj A)))

/-- The coordinates of the complex of a finite cell module, as a linear map. -/
def cellLinearMap (n : ℤ) : (V.functor.obj (cellModule P)).X n →ₗ[A]
    ({j : P.obj.obj.ι // n + (P.obj.obj.X j).shift = 0} → A) where
  toFun x j := cellCoord C P n (V.toValue _ n x) j
  map_add' x y := by
    funext j
    rw [map_add, cellCoord_add]
    rfl
  map_smul' a x := by
    funext j
    rw [V.cellCoord_smul]
    rfl

/-- The linear map recording the coordinates of a cell module is bijective in each degree. -/
theorem cellLinearMap_bijective (n : ℤ) : Function.Bijective (V.cellLinearMap P n) := by
  constructor
  · intro x y h
    apply (V.toValue_bijective _ n).injective
    apply cellCoord_injective (C := C)
    funext j
    by_cases hj : n + (P.obj.obj.X j).shift = 0
    · exact congrFun h ⟨j, hj⟩
    · rw [cellCoord_eq_zero _ _ hj, cellCoord_eq_zero _ _ hj]
  · intro a
    classical
    obtain ⟨x, hx⟩ := exists_cellCoord_eq (C := C) (P := P) n
      (fun j ↦ if hj : n + (P.obj.obj.X j).shift = 0 then a ⟨j, hj⟩ else 0)
      (fun j hj ↦ dite_eq_right fun h ↦ (hj h).elim)
    obtain ⟨x, rfl⟩ := (V.toValue_bijective _ n).surjective x
    refine ⟨x, funext fun ⟨j, hj⟩ ↦ (congrFun hx j).trans ?_⟩
    exact dite_eq_left hj

/-- The terms of the complex of a finite cell module are finite free modules. -/
def cellLinearEquiv (n : ℤ) : (V.functor.obj (cellModule P)).X n ≃ₗ[A]
    ({j : P.obj.obj.ι // n + (P.obj.obj.X j).shift = 0} → A) :=
  LinearEquiv.ofBijective _ (V.cellLinearMap_bijective P n)

/-- The negatives of the shifts of the finitely many cells lie in a bounded interval. -/
theorem exists_bounds : ∃ a b : ℤ, ∀ j : P.obj.obj.ι,
    a ≤ -(P.obj.obj.X j).shift ∧ -(P.obj.obj.X j).shift ≤ b := by
  obtain ⟨a, ha⟩ := (Set.finite_range fun j ↦ -(P.obj.obj.X j).shift).bddBelow
  obtain ⟨b, hb⟩ := (Set.finite_range fun j ↦ -(P.obj.obj.X j).shift).bddAbove
  exact ⟨a, b, fun j ↦ ⟨ha ⟨j, rfl⟩, hb ⟨j, rfl⟩⟩⟩

/-- Each term of the complex associated to a finite cell module is finitely generated. -/
theorem finite_cell (n : ℤ) : Module.Finite A ((V.functor.obj (cellModule P)).X n) :=
  Module.Finite.equiv (V.cellLinearEquiv P n).symm

/-- Each term of the complex associated to a finite cell module is projective. -/
theorem projective_cell (n : ℤ) : Module.Projective A ((V.functor.obj (cellModule P)).X n) :=
  Module.Projective.of_equiv (V.cellLinearEquiv P n).symm

/-- **The complex of a finite cell module is a strict perfect complex.** -/
def cellStrictPerfect : StrictPerfectComplex (ordinaryRing A) where
  complex := V.functor.obj (cellModule P)
  lower := (exists_bounds P).choose
  upper := (exists_bounds P).choose_spec.choose
  outside n hn := by
    have h := (exists_bounds P).choose_spec.choose_spec
    have : IsEmpty {j : P.obj.obj.ι // n + (P.obj.obj.X j).shift = 0} :=
      ⟨fun ⟨j, hj⟩ ↦ by have := h j; omega⟩
    have := (V.cellLinearEquiv P n).toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _
  finite n := V.finite_cell P n
  projective n := V.projective_cell P n

end Cell

/-! ### Realization of bounded complexes of finite free modules -/

section Realization

variable (F : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) (r : ℤ → ℕ)
  (e : ∀ n, F.X n ≃ₗ[A] (Fin (r n) → A))

variable (N) in
/-- The finite sum of shifted copies of the unit underlying a bounded complex of finite free
modules. -/
def freeSum : DGAdditiveClosure (DGShiftClosure (coefficientCategory N
    (ordinaryAlgebras.obj A))) where
  ι := Σ n : Finset.Icc a b, Fin (r n)
  X i := ⟨unitObject N A, -(i.1 : ℤ)⟩

/-- The matrix of the differential of a bounded complex of finite free modules, with a sign. -/
def freeMatrix (i j : Σ n : Finset.Icc a b, Fin (r n)) : A :=
  (i.1 : ℤ).negOnePow • e j.1 (F.d i.1 j.1 ((e i.1).symm (Pi.single i.2 1))) j.2

variable {F a b r e}

/-- A matrix entry of the differential vanishes unless the target degree is one higher. -/
theorem freeMatrix_eq_zero (i j : Σ n : Finset.Icc a b, Fin (r n)) (h : (i.1 : ℤ) + 1 ≠ j.1) :
    freeMatrix F a b r e i j = 0 := by
  unfold freeMatrix
  rw [F.shape _ _ h]
  exact (congrArg (fun z ↦ (i.1 : ℤ).negOnePow • z j.2) (map_zero (e j.1))).trans (smul_zero _)

/-- A linear form on a finite free module in coordinates. -/
theorem sum_mul_apply_single {m : ℕ} (g : (Fin m → A) →ₗ[A] A) (c : Fin m → A) :
    ∑ l, c l * g (Pi.single l 1) = g c := by
  conv_rhs => rw [← Finset.univ_sum_single c, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  ext j
  by_cases h : j = l
  · subst h
    simp
  · simp [h]

/-- Every entry of the square of the differential matrix is zero. -/
theorem sum_freeMatrix (i j : Σ n : Finset.Icc a b, Fin (r n)) :
    ∑ l, freeMatrix F a b r e i l * freeMatrix F a b r e l j = 0 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  let g : (Fin (r n) → A) →ₗ[A] A := (LinearMap.proj j.2 ∘ₗ (e j.1).toLinearMap ∘ₗ
    (F.d n j.1).hom ∘ₗ (e n).symm.toLinearMap)
  have h := sum_mul_apply_single g (e n (F.d i.1 n ((e i.1).symm (Pi.single i.2 1))))
  have h₀ : g (e n (F.d i.1 n ((e i.1).symm (Pi.single i.2 1)))) = 0 := by
    change e j.1 (F.d n j.1 ((e n).symm (e n (F.d i.1 n ((e i.1).symm (Pi.single i.2 1)))))) j.2 = 0
    rw [LinearEquiv.symm_apply_apply, ← ConcreteCategory.comp_apply, F.d_comp_d]
    exact congrFun (map_zero (e j.1)) j.2
  rw [h₀] at h
  refine Eq.trans ?_ ((congrArg (fun z ↦ (i.1 : ℤ).negOnePow • ((n : ℤ).negOnePow • z)) h).trans
    (by rw [smul_zero, smul_zero]))
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change ((i.1 : ℤ).negOnePow • _) * ((n : ℤ).negOnePow • _) = _
  rw [smul_mul_assoc, mul_smul_comm]
  rfl

variable (F a b r e) in
/-- The differential matrix is represented by a degree-one endomorphism of the sum of shifts. -/
theorem exists_freeTwist (C : OrdinaryCoefficientSource N A) :
    ∃ t : DGHom k 1 (freeSum N a b r) (freeSum N a b r),
      ∀ i j, matCoeff C t i j = freeMatrix F a b r e i j :=
  exists_matCoeff_eq (M := freeSum N a b r) (M' := freeSum N a b r) 1 (freeMatrix F a b r e)
    fun i j h ↦ freeMatrix_eq_zero i j (by
      change 1 + (-(j.1 : ℤ) - -(i.1 : ℤ)) ≠ 0 at h
      omega)

variable (F a b r e) in
/-- The twist of the finite cell object of a bounded complex of finite free modules. -/
def freeTwist (C : OrdinaryCoefficientSource N A) :
    DGHom k 1 (freeSum (A := A) N a b r) (freeSum N a b r) :=
  (exists_freeTwist F a b r e C).choose

/-- The matrix coefficients of the chosen twist are the entries of the differential matrix. -/
theorem matCoeff_freeTwist (C : OrdinaryCoefficientSource N A)
    (i j : Σ n : Finset.Icc a b, Fin (r n)) :
    matCoeff C (freeTwist F a b r e C) i j = freeMatrix F a b r e i j :=
  (exists_freeTwist F a b r e C).choose_spec i j

variable (F a b r e) in
/-- The finite cell object of a bounded complex of finite free modules. -/
def freeCell (V : OrdinaryModuleSource C) :
    FiniteCellDG (coefficientCategory N (ordinaryAlgebras.obj A)) where
  obj :=
    { obj := freeSum N a b r
      twist := freeTwist F a b r e C
      dgDifferential_twist := by
        refine matCoeff_injective (C := C) fun i j ↦ ?_
        rw [matCoeff_dgDifferential, matCoeff_dgComp V]
        refine (sum_freeMatrix (F := F) (e := e) i j).symm.trans ?_
        exact Finset.sum_congr rfl fun l _ ↦ congrArg₂ (· * ·) (matCoeff_freeTwist C i l).symm
          (matCoeff_freeTwist C l j).symm }
  property := by
    refine (DGTwistedObject.isOneSided_iff _).2 ⟨fun i ↦ (b - i.1).toNat, fun i j h ↦
      shiftCoeff_injective (C := C) ?_⟩
    refine ((matCoeff_freeTwist C i j).trans (freeMatrix_eq_zero i j fun h' ↦ ?_)).trans
      (map_zero (shiftCoeffHom C _ _ 1)).symm
    have := (Finset.mem_Icc.1 j.1.2).2
    dsimp only at h
    omega

variable (hr : ∀ n, n ∉ Finset.Icc a b → r n = 0)

/-- If the ranks vanish outside the interval, any degree with a basis index lies inside it. -/
theorem mem_Icc_of_fin {n : ℤ} (hr : n ∉ Finset.Icc a b → r n = 0) (l : Fin (r n)) :
    n ∈ Finset.Icc a b := by
  by_contra h
  exact absurd l.pos (by rw [hr h]; exact lt_irrefl 0)

/-- The comparison of the complex of the finite cell module with the original complex. -/
def freeCellMap (n : ℤ) : (V.functor.obj (cellModule (freeCell F a b r e V))).X n →ₗ[A] F.X n :=
  (e n).symm.toLinearMap ∘ₗ
    { toFun := fun x l ↦ cellCoord C (freeCell F a b r e V) n (V.toValue _ n x)
        ⟨⟨n, mem_Icc_of_fin (hr n) l⟩, l⟩
      map_add' := fun x y ↦ by
        funext l
        rw [map_add, cellCoord_add]
        rfl
      map_smul' := fun c x ↦ by
        funext l
        rw [V.cellCoord_smul]
        rfl }

private theorem equiv_freeCellMap (n : ℤ)
    (x : (V.functor.obj (cellModule (freeCell F a b r e V))).X n)
    (l : Fin (r n)) : e n (freeCellMap V hr n x) l =
      cellCoord C (freeCell F a b r e V) n (V.toValue _ n x) ⟨⟨n, mem_Icc_of_fin (hr n) l⟩, l⟩ :=
  congrFun ((e n).apply_symm_apply _) l

private theorem cellCoord_freeCell_eq_zero {n : ℤ}
    (x : (moduleValue (cellModule (freeCell F a b r e V))).X n)
    (i : Σ n : Finset.Icc a b, Fin (r n)) (h : n ≠ i.1) :
    cellCoord C (freeCell F a b r e V) n x i = 0 := by
  refine cellCoord_eq_zero _ _ ?_
  change n + -(i.1 : ℤ) ≠ 0
  omega

private theorem freeCellMap_bijective (n : ℤ) :
    Function.Bijective (freeCellMap (F := F) (e := e) V hr n) := by
  constructor
  · intro x y h
    apply (V.toValue_bijective _ n).injective
    apply cellCoord_injective (C := C)
    funext i
    by_cases hi : n = i.1
    · obtain ⟨⟨m, hm⟩, l⟩ := i
      obtain rfl : n = m := hi
      have h₁ := equiv_freeCellMap V hr n x l
      rw [h, equiv_freeCellMap V hr n y l] at h₁
      exact h₁.symm
    · rw [cellCoord_freeCell_eq_zero V _ i hi, cellCoord_freeCell_eq_zero V _ i hi]
  · intro y
    obtain ⟨x, hx⟩ := exists_cellCoord_eq (C := C) (P := freeCell F a b r e V) n
      (fun i ↦ if h : n = i.1 then e i.1 ((F.XIsoOfEq h).hom y) i.2 else 0)
      (fun i hi ↦ dite_eq_right fun h ↦ (hi (by
        change n + -(i.1 : ℤ) = 0
        omega)).elim)
    obtain ⟨x, rfl⟩ := (V.toValue_bijective _ n).surjective x
    refine ⟨x, (e n).injective (funext fun l ↦ ?_)⟩
    refine (equiv_freeCellMap V hr n x l).trans ((congrFun hx _).trans ?_)
    refine (dite_eq_left rfl).trans ?_
    rw [HomologicalComplex.XIsoOfEq_rfl]
    rfl

private theorem freeCellMap_d (n : ℤ)
    (x : (V.functor.obj (cellModule (freeCell F a b r e V))).X n) :
    freeCellMap V hr (n + 1) ((V.functor.obj (cellModule (freeCell F a b r e V))).d n (n + 1) x) =
      F.d n (n + 1) (freeCellMap V hr n x) := by
  apply (e (n + 1)).injective
  funext j
  rw [equiv_freeCellMap, toValue_d]
  refine (V.cellCoord_d n (V.toValue _ n x) _).trans ?_
  by_cases hn : n ∈ Finset.Icc a b
  · have h₁ : ∑ i : (Σ n : Finset.Icc a b, Fin (r n)),
        cellCoord C (freeCell F a b r e V) n (V.toValue _ n x) i *
          twistCoord C (freeCell F a b r e V) i ⟨⟨n + 1, mem_Icc_of_fin (hr (n + 1)) j⟩, j⟩ =
        ∑ l : Fin (r n), e n (freeCellMap V hr n x) l * freeMatrix F a b r e ⟨⟨n, hn⟩, l⟩
          ⟨⟨n + 1, mem_Icc_of_fin (hr (n + 1)) j⟩, j⟩ := by
      rw [Fintype.sum_sigma]
      refine (Finset.sum_eq_single (⟨n, hn⟩ : Finset.Icc a b) (fun m _ hm ↦ ?_)
        (fun h ↦ (h (Finset.mem_univ _)).elim)).trans ?_
      · refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [cellCoord_freeCell_eq_zero V _ _ (fun h ↦ hm (Subtype.ext h.symm)), zero_mul]
      · refine Finset.sum_congr rfl fun l _ ↦ congrArg₂ (· * ·) ?_ (matCoeff_freeTwist C _ _)
        exact (equiv_freeCellMap V hr n x l).symm
    let g : (Fin (r n) → A) →ₗ[A] A := (LinearMap.proj j ∘ₗ (e (n + 1)).toLinearMap ∘ₗ
      (F.d n (n + 1)).hom ∘ₗ (e n).symm.toLinearMap)
    have h₂ := sum_mul_apply_single g (e n (freeCellMap V hr n x))
    have h₃ : g (e n (freeCellMap V hr n x)) = e (n + 1) (F.d n (n + 1) (freeCellMap V hr n x)) j :=
      congrArg (fun z ↦ e (n + 1) (F.d n (n + 1) z) j) ((e n).symm_apply_apply _)
    refine (congrArg (n.negOnePow • ·) h₁).trans ((?_ : _ = _).trans (h₂.trans h₃))
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    change n.negOnePow • (_ * (n.negOnePow • _)) = _
    rw [mul_smul_comm, smul_smul, Int.units_mul_self, one_smul]
    rfl
  · have h₁ : freeCellMap V hr n x = 0 := by
      have : Subsingleton (Fin (r n) → A) := by
        rw [hr n hn]
        infer_instance
      exact (e n).injective (Subsingleton.elim _ _)
    rw [h₁, map_zero, map_zero]
    refine (congrArg (n.negOnePow • ·) (Finset.sum_eq_zero fun i _ ↦ ?_)).trans (smul_zero _)
    have hi : n ≠ i.1 := fun h ↦ hn (by rw [h]; exact i.1.2)
    rw [cellCoord_freeCell_eq_zero V _ i hi, zero_mul]

private theorem exists_cellModule_iso (V : OrdinaryModuleSource C)
    (F : CochainComplex (ModuleCat.{u} A) ℤ) (a b : ℤ) (r : ℤ → ℕ)
    (e : ∀ n, F.X n ≃ₗ[A] (Fin (r n) → A)) (hr : ∀ n, n ∉ Finset.Icc a b → r n = 0) :
    ∃ P : FiniteCellDG (coefficientCategory N (ordinaryAlgebras.obj A)),
      Nonempty (V.functor.obj (cellModule P) ≅ F) :=
  ⟨freeCell F a b r e V, ⟨HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (LinearEquiv.ofBijective _ (freeCellMap_bijective V hr n)).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      ext x
      exact (freeCellMap_d V hr i x).symm⟩⟩

end Realization

/-! ### Strict perfect complexes are retracts of bounded complexes of finite free modules -/

section Retract

variable {R : Type u} [CommRing R]

/-- A strict perfect complex is a retract of a bounded complex of finite free modules. -/
theorem exists_free_retract (Q : CochainComplex (ModuleCat.{u} R) ℤ) (a b : ℤ)
    (h₀ : ∀ n, n ∉ Finset.Icc a b → IsZero (Q.X n)) (h₁ : ∀ n, Module.Finite R (Q.X n))
    (h₂ : ∀ n, Module.Projective R (Q.X n)) :
    ∃ (F : CochainComplex (ModuleCat.{u} R) ℤ) (r : ℤ → ℕ)
      (_ : ∀ n, F.X n ≃ₗ[R] (Fin (r n) → R)) (_ : ∀ n, n ∉ Finset.Icc a b → r n = 0)
      (i : Q ⟶ F) (p : F ⟶ Q), i ≫ p = 𝟙 Q := by
  have h (n : ℤ) : ∃ (m : ℕ) (i : Q.X n →ₗ[R] (Fin m → R)) (p : (Fin m → R) →ₗ[R] Q.X n),
      p ∘ₗ i = LinearMap.id ∧ (n ∉ Finset.Icc a b → m = 0) := by
    by_cases hn : n ∈ Finset.Icc a b
    · have := h₁ n
      have := h₂ n
      obtain ⟨m, p, i, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R (Q.X n)
      exact ⟨m, i, p, h, fun h ↦ (h hn).elim⟩
    · have := ModuleCat.subsingleton_of_isZero (h₀ n hn)
      exact ⟨0, 0, 0, LinearMap.ext fun x ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩
  choose r i p hip hr using h
  have hip' (n : ℤ) (y : Q.X n) : p n (i n y) = y := LinearMap.congr_fun (hip n) y
  let F : CochainComplex (ModuleCat.{u} R) ℤ :=
    { X := fun n ↦ ModuleCat.of R (Fin (r n) → R)
      d := fun m n ↦ ModuleCat.ofHom (i n ∘ₗ (Q.d m n).hom ∘ₗ p m)
      shape := fun m n hmn ↦ by
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        rw [Q.shape m n hmn]
        exact map_zero (i n)
      d_comp_d' := fun l m n _ _ ↦ by
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        change i n (Q.d m n (p m (i m (Q.d l m (p l x))))) = 0
        rw [hip', ← ConcreteCategory.comp_apply, Q.d_comp_d]
        exact map_zero (i n) }
  refine ⟨F, r, fun n ↦ LinearEquiv.refl _ _, hr,
    { f := fun n ↦ ModuleCat.ofHom (i n)
      comm' := fun m n _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_) },
    { f := fun n ↦ ModuleCat.ofHom (p n)
      comm' := fun m n _ ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_) }, ?_⟩
  · change i n (Q.d m n (p m (i m x))) = i n (Q.d m n x)
    rw [hip']
  · change Q.d m n (p m x) = p n (i n (Q.d m n (p m x)))
    rw [hip']
  · ext n x
    exact hip' n x

end Retract

/-! ### The DG module of a strict perfect complex -/

/-- **The DG module of a strict perfect complex is cofibrant.** -/
theorem isCofibrantModule_complexModule (Q : StrictPerfectComplex (ordinaryRing A)) :
    IsCofibrantModule (complexModule V Q.complex) := by
  have hQ (n : ℤ) : Projective (Q.complex.X n) :=
    have := Q.projective n
    ModuleCat.projective_of_categoryTheory_projective _
  have hQ' : CochainComplex.IsStrictlyLE Q.complex Q.upper :=
    (CochainComplex.isStrictlyLE_iff _ _).2 fun n hn ↦ Q.outside n (.inr hn)
  have := CochainComplex.isKProjective_of_projective Q.complex Q.upper
  have : (V.functor.obj (complexModule V Q.complex)).IsKProjective :=
    CochainComplex.isKProjective_of_iso (complexModuleIso V Q.complex).symm
  have (n : ℤ) : Projective ((V.functor.obj (complexModule V Q.complex)).X n) :=
    Projective.of_iso ((HomologicalComplex.eval _ _ n).mapIso
      (complexModuleIso V Q.complex)).symm (hQ n)
  exact isCofibrantModule_of_isKProjective V

/-- **The DG module of a strict perfect complex is perfect.** -/
theorem isPerfectModule_complexModule (Q : StrictPerfectComplex (ordinaryRing A)) :
    IsPerfectModule (coefficientCategory N (ordinaryAlgebras.obj A))
      (complexModule V Q.complex) := by
  obtain ⟨F, r, e, hr, i, p, hip⟩ := exists_free_retract (R := A) Q.complex Q.lower Q.upper
    (fun n hn ↦ Q.outside n (by rw [Finset.mem_Icc] at hn; omega)) Q.finite Q.projective
  obtain ⟨P, ⟨f⟩⟩ := exists_cellModule_iso V F Q.lower Q.upper r e hr
  let g := complexModuleIso V Q.complex
  obtain ⟨i', hi'⟩ := V.functor.map_surjective (g.hom ≫ i ≫ f.inv)
  obtain ⟨p', hp'⟩ := V.functor.map_surjective (f.hom ≫ p ≫ g.inv)
  have h : i' ≫ p' = 𝟙 _ := by
    apply V.functor.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hi', hp']
    simp [reassoc_of% hip]
  refine ⟨P, (moduleQ fun y ↦ canonicalEvaluation y).map i',
    (moduleQ fun y ↦ canonicalEvaluation y).map p', ?_⟩
  rw [← CategoryTheory.Functor.map_comp, h, CategoryTheory.Functor.map_id]

end OrdinaryModuleSource

end MathlibExt.AlgebraicGeometry.DerivedOrdinaryComplexModels
