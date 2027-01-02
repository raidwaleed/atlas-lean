/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Module.Basic
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Data.Fin.Parity
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Quotient.Basic
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.CoveringComplex
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.OpenDomain
public import MathlibExt.AlgebraicGeometry.ProperOrdinaryGeometricRealization.Internal.SliceModuleExtension

/-!
# Alternating chains on tuples

Alternating deletion, chains with coefficients, their sheafification, and the splitting by weights.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
## Alternating deletion on tuples

Deleting an entry with the sign of its position gives an operator on functions of tuples.
It preserves antisymmetry and vanishing on repetitions, including for groups with two-torsion.
The empty tuple gives the augmentation. Inserting a fixed entry contracts this complex.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open Equiv Equiv.Perm

universe v u

variable {L : Type u} {A : Type v} [AddCommGroup A] {n : ℕ}

private def sign (i : Fin n) : ℤˣ := (-1) ^ i.val

private def delete (x : Fin (n + 1) → L) (i : Fin (n + 1)) : Fin n → L := x ∘ i.succAbove

private def boundary (f : (Fin n → L) → A) (x : Fin (n + 1) → L) : A :=
  ∑ i, sign i • f (delete x i)

/- A family that changes by the sign under permutations and vanishes on repeated entries. -/
structure Alternates (f : (Fin n → L) → A) : Prop where
  /- Permuting the entries multiplies the value by the sign. -/
  perm : ∀ x (σ : Perm (Fin n)), f (x ∘ σ) = σ.sign • f x
  /- The value is zero on tuples with a repeated entry. -/
  repeated : ∀ x (i j : Fin n), i ≠ j → x i = x j → f x = 0

private theorem complement (σ : Perm (Fin (n + 2))) (i : Fin (n + 2)) :
    ∃ τ : Perm (Fin (n + 1)), (∀ j, σ (i.succAbove j) = (σ i).succAbove (τ j)) ∧
      sign i * τ.sign = σ.sign * sign (σ i) := by
  let ρ := σ * decomposeFin'Symm i 1
  obtain ⟨⟨l, τ⟩, h⟩ := (decomposeFin' (n := n)).symm.surjective ρ
  change decomposeFin'Symm l τ = σ * decomposeFin'Symm i 1 at h
  have hl : l = σ i := congrArg (fun p : Perm (Fin (n + 2)) => p 0) h
  subst l
  refine ⟨τ, fun j => (congrArg (fun p : Perm (Fin (n + 2)) => p j.succ) h).symm, ?_⟩
  have e := congrArg Equiv.Perm.sign h
  rw [sign_decomposeFin'Symm, map_mul, sign_decomposeFin'Symm, map_one, mul_one] at e
  change sign (σ i) * τ.sign = σ.sign * sign i at e
  have sq (a : ℤˣ) : a * a = 1 := by rcases Int.units_eq_one_or a with rfl | rfl <;> decide
  calc
    sign i * τ.sign = sign i * (sign (σ i) * (sign (σ i) * τ.sign)) := by
      rw [← mul_assoc (sign (σ i)), sq, one_mul]
    _ = σ.sign * sign (σ i) := by
      rw [e, ← mul_assoc, mul_comm _ (σ.sign * sign i), mul_assoc,
        ← mul_assoc (sign i), sq, one_mul]

private theorem perm_term {f : (Fin (n + 1) → L) → A} (h : Alternates f) (x : Fin (n + 2) → L)
    (σ : Perm (Fin (n + 2))) (i : Fin (n + 2)) :
    sign i • f (delete (x ∘ σ) i) = σ.sign • sign (σ i) • f (delete x (σ i)) := by
  obtain ⟨τ, ht, he⟩ := complement σ i
  have e : delete (x ∘ σ) i = delete x (σ i) ∘ τ := funext fun j => congrArg x (ht j)
  rw [e, h.perm, ← mul_smul, he, mul_smul]

private theorem perm_boundary {f : (Fin n → L) → A} (h : Alternates f) (x : Fin (n + 1) → L)
    (σ : Perm (Fin (n + 1))) : boundary f (x ∘ σ) = σ.sign • boundary f x := by
  cases n with
  | zero =>
    have he : σ = 1 := Equiv.ext fun i => by change σ i = i; omega
    rw [he, map_one, one_smul]
    rfl
  | succ n =>
    rw [boundary, boundary, Finset.smul_sum]
    exact Fintype.sum_equiv σ _ _ (perm_term h x σ)

private theorem repeat_boundary {f : (Fin n → L) → A} (h : Alternates f) (x : Fin (n + 1) → L)
    (i j : Fin (n + 1)) (hij : i ≠ j) (e : x i = x j) : boundary f x = 0 := by
  classical
  cases n with
  | zero => exact (hij (Fin.ext (by omega))).elim
  | succ n =>
    let a (k : Fin (n + 2)) := sign k • f (delete x k)
    have h₀ (k : Fin (n + 2)) (hi : k ≠ i) (hj : k ≠ j) : a k = 0 := by
      obtain ⟨p, hp⟩ := Fin.exists_succAbove_eq (Ne.symm hi)
      obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
      have hpq : p ≠ q := fun he => hij (hp.symm.trans ((congrArg _ he).trans hq))
      have eq : delete x k p = delete x k q := by simp only [delete, Function.comp_apply, hp, hq, e]
      unfold a
      rw [h.repeated _ p q hpq eq, smul_zero]
    have hs : x ∘ swap i j = x := by
      funext k
      by_cases hi : k = i
      · subst k; simp [e]
      by_cases hj : k = j
      · subst k; simp [e]
      simp [Equiv.swap_apply_of_ne_of_ne hi hj]
    have ha := perm_term h x (swap i j) i
    rw [hs, sign_swap hij, swap_apply_left, Units.neg_smul, one_smul] at ha
    change a i = -a j at ha
    change ∑ k, a k = 0
    rw [← Finset.add_sum_erase _ a (Finset.mem_univ i),
      Finset.sum_eq_single_of_mem j (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩), ha,
      neg_add_cancel]
    exact fun k hk hj => h₀ k (Finset.mem_erase.mp hk).1 hj

private theorem Alternates.boundary {f : (Fin n → L) → A} (h : Alternates f) :
    Alternates (TupleDeletion.boundary f) := ⟨perm_boundary h, repeat_boundary h⟩

private theorem delete_cons (a : L) (x : Fin (n + 1) → L) (i : Fin (n + 1)) :
    delete (Fin.cons a x) i.succ = Fin.cons a (delete x i) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [delete]
  | succ j => simp [delete]

private theorem boundary_cons (f : (Fin (n + 1) → L) → A) (a : L) (x : Fin (n + 1) → L) :
    boundary f (Fin.cons a x) = f x - boundary (fun y => f (Fin.cons a y)) x := by
  rw [boundary, Fin.sum_univ_succ, boundary]
  have he : delete (Fin.cons a x) 0 = x := by funext i; simp [delete]
  simp only [he, sign, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ,
    mul_neg, mul_one, Units.neg_smul, delete_cons, Finset.sum_neg_distrib, sub_eq_add_neg]

private theorem boundary_sub (f g : (Fin n → L) → A) (x : Fin (n + 1) → L) :
    boundary (fun y => f y - g y) x = boundary f x - boundary g x := by
  simp only [boundary, smul_sub, Finset.sum_sub_distrib]

private theorem boundary_single (f : (Fin 0 → L) → A) (x : Fin 1 → L) :
    boundary f x = f (Fin.elim0) := by
  have h : delete x 0 = Fin.elim0 := funext fun i => i.elim0
  simp [boundary, sign, h]

private theorem boundary_square (f : (Fin n → L) → A) (x : Fin (n + 2) → L) :
    boundary (boundary f) x = 0 := by
  induction n with
  | zero =>
    rw [boundary, Fin.sum_univ_two, boundary_single, boundary_single]
    simp [sign]
  | succ n ih =>
    let b := x 0
    let y (i : Fin (n + 2)) := x i.succ
    have e : x = Fin.cons b y := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [e, boundary_cons]
    have h : (fun z => boundary f (Fin.cons b z)) =
        fun z => f z - boundary (fun a => f (Fin.cons b a)) z := funext fun _ => boundary_cons _ _ _
    rw [h, boundary_sub, ih, sub_zero, sub_self]

private theorem Alternates.cons {f : (Fin (n + 1) → L) → A} (h : Alternates f) (a : L) :
    Alternates (fun y : Fin n → L => f (Fin.cons a y)) := by
  constructor
  · intro x σ
    cases n with
    | zero =>
      have e : σ = 1 := Equiv.ext fun i => i.elim0
      rw [e, map_one, one_smul]
      rfl
    | succ n =>
      have e : Fin.cons a (x ∘ σ) = (Fin.cons a x) ∘ decomposeFin'Symm 0 σ := by
        funext i
        cases i using Fin.cases <;> rfl
      rw [e, h.perm, sign_decomposeFin'Symm, Fin.val_zero, pow_zero, one_mul]
  · intro x i j hij e
    apply h.repeated _ i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
    exact e

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## Alternating chains with module coefficients

Take the sum of copies of a module indexed by ordered tuples, modulo the permutation and
repetition relations. Maps out are specified by alternating families. This universal property
also works over a restriction of scalars, as needed for the restriction maps of a presheaf.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Equiv

universe u v

variable {R : Type u} [Ring R] (L : Type u) (M : ModuleCat.{u} R) (n : ℕ)

/- The sum of copies of `M` indexed by the tuples of length `n`. -/
abbrev ordered := ∐ fun _ : Fin n → L => M

/- The inclusion of the copy of `M` at the tuple `x`. -/
abbrev inclusion (x : Fin n → L) : M ⟶ ordered L M n := Sigma.ι (fun _ : Fin n → L => M) x

/- The relations: a permutation acts by its sign, and repeated entries give zero. -/
inductive Relation : ordered L M n → Prop where
  | perm (x : Fin n → L) (σ : Perm (Fin n)) (m : M) :
      Relation ((inclusion L M n (x ∘ σ)).hom m - σ.sign • (inclusion L M n x).hom m)
  | repeated (x : Fin n → L) (i j : Fin n) (h : i ≠ j) (e : x i = x j) (m : M) :
      Relation ((inclusion L M n x).hom m)

/- The submodule spanned by the relations. -/
def relations : Submodule R (ordered L M n) := Submodule.span R {z | Relation L M n z}

/- The alternating chains on tuples of length `n` with coefficients in `M`. -/
abbrev chains : ModuleCat.{u} R := ModuleCat.of R (ordered L M n ⧸ relations L M n)

/- The quotient map from the ordered chains to the alternating chains. -/
def quotientMap : ordered L M n ⟶ chains L M n := ModuleCat.ofHom (relations L M n).mkQ

private instance quotient_epi : Epi (quotientMap L M n) :=
  (ModuleCat.epi_iff_surjective _).mpr (relations L M n).mkQ_surjective

variable {L n}

/- The map from `M` to the chains given by a tuple. -/
abbrev gen (x : Fin n → L) : M ⟶ chains L M n := inclusion L M n x ≫ quotientMap L M n

/- The value of `gen M x` at `m`. -/
abbrev vector (m : M) (x : Fin n → L) : chains L M n := (gen M x).hom m

private theorem sign_map {A B : Type*} [AddCommGroup A] [AddCommGroup B] {F : Type*}
    [FunLike F A B] [AddMonoidHomClass F A B] (f : F) (s : ℤˣ) (a : A) :
    f (s • a) = s • f a := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [Units.neg_smul]

/- The family `vector M m` is alternating. -/
theorem alternating (m : M) : Alternates (vector (L := L) (n := n) M m) := by
  constructor
  · intro x σ
    have h : (inclusion L M n (x ∘ σ)).hom m - σ.sign • (inclusion L M n x).hom m ∈
        relations L M n := Submodule.subset_span (Relation.perm x σ m)
    have e : (quotientMap L M n).hom _ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr h
    rw [map_sub, sign_map, sub_eq_zero] at e
    exact e
  · intro x i j h e
    exact (Submodule.Quotient.mk_eq_zero (relations L M n)).mpr
      (Submodule.subset_span (Relation.repeated x i j h e m))

variable {M} {N : ModuleCat.{u} R}

private theorem ext {a b : chains L M n ⟶ N}
    (h : ∀ (x : Fin n → L) (m : M), a.hom (vector M m x) = b.hom (vector M m x)) : a = b := by
  rw [← cancel_epi (quotientMap L M n)]
  apply Sigma.hom_ext
  intro x
  apply ModuleCat.hom_ext
  exact LinearMap.ext (h x)

variable (f : (Fin n → L) → (M ⟶ N))
    (hf : ∀ m : M, Alternates fun x => (f x).hom m)

private theorem desc_inclusion (x : Fin n → L) (m : M) :
    (Sigma.desc f).hom ((inclusion L M n x).hom m) = (f x).hom m :=
  congrArg (fun t : M ⟶ N => t.hom m) (Sigma.ι_comp_desc f x)

include hf in
/- The sum of an alternating family of maps kills the relations. -/
theorem vanishes : relations L M n ≤ LinearMap.ker (Sigma.desc f).hom := by
  apply Submodule.span_le.mpr
  intro z hz
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  cases hz with
  | perm x σ m =>
    rw [map_sub, sign_map, desc_inclusion, desc_inclusion, sub_eq_zero]
    exact (hf m).perm x σ
  | repeated x i j h e m =>
    rw [desc_inclusion]
    exact (hf m).repeated x i j h e

/- The map out of the chains given by an alternating family of maps. -/
def desc : chains L M n ⟶ N :=
  ModuleCat.ofHom ((relations L M n).liftQ (Sigma.desc f).hom (vanishes f hf))

@[simp]
private theorem desc_vector (x : Fin n → L) (m : M) :
    (desc f hf).hom (vector M m x) = (f x).hom m := desc_inclusion f x m

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## The augmented alternating complex

The term in degree zero, indexed by the empty tuple, is the coefficient module. Inserting
an element of the indexing type at the front gives a contraction when that type is nonempty.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits

universe u v

variable {R : Type u} [Ring R] (L : Type u) (M : ModuleCat.{u} R)

section Maps

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {F : Type*} [FunLike F A B]
    [AddMonoidHomClass F A B] {n : ℕ}

private theorem map_boundary (g : F) (f : (Fin n → L) → A) (x : Fin (n + 1) → L) :
    g (boundary f x) = boundary (fun t => g (f t)) x := by
  simp only [boundary, map_sum, sign_map]

/- The image of an alternating family under an additive map is alternating. -/
theorem Alternates.map {f : (Fin n → L) → A} (h : Alternates f) (g : F) :
    Alternates (fun t => g (f t)) where
  perm x σ := by rw [h.perm, sign_map]
  repeated x i j h' e := by rw [h.repeated x i j h' e, map_zero]

end Maps

private def empty : chains L M 0 ⟶ M :=
  desc (fun _ => 𝟙 M) (by
    intro m
    constructor
    · intro x σ
      have e : σ = 1 := Equiv.ext fun i => i.elim0
      rw [e, map_one, one_smul]
    · intro _ i; exact i.elim0)

@[simp]
private theorem empty_vector (x : Fin 0 → L) (m : M) : (empty L M).hom (vector M m x) = m :=
  desc_vector _ _ _ _

private def emptyIso : chains L M 0 ≅ M := by
  refine ⟨empty L M, gen M (Fin.elim0 : Fin 0 → L), ?_, ?_⟩
  · apply TupleDeletion.ext
    intro x m
    change vector M ((empty L M).hom (vector M m x)) Fin.elim0 = vector M m x
    rw [empty_vector, show x = Fin.elim0 from funext fun i => i.elim0]
  · apply ModuleCat.hom_ext
    exact LinearMap.ext fun m => empty_vector L M _ m

private def faces (n : ℕ) (x : Fin (n + 1) → L) : M ⟶ chains L M n := boundary (gen M) x

private theorem faces_apply (n : ℕ) (x : Fin (n + 1) → L) (m : M) :
    (faces L M n x).hom m = boundary (vector M m) x := by
  let g : (M ⟶ chains L M n) →+ chains L M n := AddMonoidHom.mk' (fun a => a.hom m) (fun _ _ => rfl)
  exact map_boundary L g (gen M) x

private def diff (n : ℕ) : chains L M (n + 1) ⟶ chains L M n :=
  desc (faces L M n) (by
    intro m
    rw [show (fun x => (faces L M n x).hom m) = boundary (vector M m) from
      funext fun x => faces_apply L M n x m]
    exact (alternating M m).boundary)

@[simp]
private theorem diff_vector (n : ℕ) (x : Fin (n + 1) → L) (m : M) :
    (diff L M n).hom (vector M m x) = boundary (vector M m) x :=
  (desc_vector _ _ _ _).trans (faces_apply L M n x m)

private theorem square (n : ℕ) : diff L M (n + 1) ≫ diff L M n = 0 := by
  apply TupleDeletion.ext
  intro x m
  change (diff L M n).hom ((diff L M (n + 1)).hom (vector M m x)) = 0
  rw [diff_vector, map_boundary]
  rw [show (fun t => (diff L M n).hom (vector M m t)) = boundary (vector M m) from
    funext fun t => diff_vector L M n t m, boundary_square]

private def insert (a : L) (n : ℕ) : chains L M n ⟶ chains L M (n + 1) :=
  desc (fun x => gen M (Fin.cons a x)) (fun m => (alternating M m).cons a)

@[simp]
private theorem insert_vector (a : L) (n : ℕ) (x : Fin n → L) (m : M) :
    (insert L M a n).hom (vector M m x) = vector M m (Fin.cons a x) := desc_vector _ _ _ _

private theorem contract (a : L) (n : ℕ) : insert L M a (n + 1) ≫ diff L M (n + 1) +
    diff L M n ≫ insert L M a n = 𝟙 _ := by
  apply TupleDeletion.ext
  intro x m
  change (diff L M (n + 1)).hom ((insert L M a (n + 1)).hom (vector M m x)) +
    (insert L M a n).hom ((diff L M n).hom (vector M m x)) = vector M m x
  rw [insert_vector, diff_vector, boundary_cons, diff_vector, map_boundary]
  rw [show (fun t => (insert L M a n).hom (vector M m t)) = (fun t => vector M m
    (Fin.cons a t)) from
    funext fun t => insert_vector L M a n t m, sub_add_cancel]

private theorem split (a : L) : insert L M a 0 ≫ diff L M 0 = 𝟙 _ := by
  apply TupleDeletion.ext
  intro x m
  change (diff L M 0).hom ((insert L M a 0).hom (vector M m x)) = vector M m x
  rw [insert_vector, diff_vector, boundary_single, show x = Fin.elim0 from funext fun i => i.elim0]

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## Alternating chains of arrows over a site

At each test take the alternating chains of arrows from that test to a fixed object. Restriction
acts both on the arrows and on their module coefficients. The boundary is natural for both
kinds of maps.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v

section Reindex

variable {R S : Type u} [Ring R] [Ring S] {L L' : Type u} {M : ModuleCat.{u} R}
    {N : ModuleCat.{u} S} (p : R →+* S) (f : L → L') (a : M ⟶ (ModuleCat.restrictScalars p).obj N)
    (n : ℕ)

/- The map of chains induced by a map of index sets and a semilinear map. -/
def reindex : chains L M n ⟶ (ModuleCat.restrictScalars p).obj (chains L' N n) :=
  desc (fun x => a ≫ (ModuleCat.restrictScalars p).map (gen N (f ∘ x))) (by
    intro m
    constructor
    · intro x σ
      exact (alternating N (show N from a.hom m)).perm (f ∘ x) σ
    · intro x i j h e
      exact (alternating N (show N from a.hom m)).repeated (f ∘ x) i j h (congrArg f e))

private theorem reindex_vector (x : Fin n → L) (m : M) :
    (reindex p f a n).hom (vector M m x) = vector N (a.hom m) (f ∘ x) := desc_vector _ _ _ _

private theorem reindex_diff :
    reindex p f a (n + 1) ≫ (ModuleCat.restrictScalars p).map (diff L' N n) =
    diff L M n ≫ reindex p f a n := by
  apply TupleDeletion.ext
  intro x m
  change (diff L' N n).hom ((reindex p f a (n + 1)).hom (vector M m x)) =
    (reindex p f a n).hom ((diff L M n).hom (vector M m x))
  rw [reindex_vector, diff_vector, diff_vector, map_boundary]
  unfold boundary
  exact Finset.sum_congr rfl fun i _ => congrArg ((sign i) • ·) (reindex_vector p f a n
    (delete x i) m).symm

end Reindex

variable {C : Type v} [Category.{u} C] {R : Cᵒᵖ ⥤ RingCat.{u}} (U : C)
    (M : PresheafOfModules.{u} R) (n : ℕ)

/- The presheaf of alternating chains on tuples of maps to `U`, with coefficients in `M`. -/
def arrows : PresheafOfModules.{u} R where
  obj W := chains (W.unop ⟶ U) (M.obj W) n
  map {W Z} g := reindex (R.map g).hom (fun t => g.unop ≫ t) (M.map g) n
  map_id W := by
    apply TupleDeletion.ext
    intro x m
    rw [reindex_vector, M.map_id]
    have e : ((fun t => (𝟙 W).unop ≫ t) ∘ x) = x := funext fun i => Category.id_comp _
    rw [e]
    rfl
  map_comp {W Z T} g h := by
    apply TupleDeletion.ext
    intro x m
    rw [reindex_vector, M.map_comp_apply]
    change _ = (reindex (R.map h).hom (fun t => h.unop ≫ t) (M.map h) n).hom
      ((reindex (R.map g).hom (fun t => g.unop ≫ t) (M.map g) n).hom (vector _ m x))
    rw [reindex_vector, reindex_vector]
    exact congrArg (vector (M.obj T) _) (funext fun i => Category.assoc _ _ _)

/- The map from `M` to the chains given by a tuple of maps. -/
abbrev generator {W : Cᵒᵖ} (x : Fin n → (W.unop ⟶ U)) : M.obj W ⟶ (arrows U M n).obj W :=
  gen (M.obj W) x

/- Restriction sends the generator at `x` to the one at the restricted tuple. -/
theorem restrict_generator {W Z : Cᵒᵖ} (g : W ⟶ Z) (x : Fin n → (W.unop ⟶ U)) (m : M.obj W) :
    ((arrows U M n).map g).hom ((generator U M n x).hom m) =
      (generator U M n (W := Z) (fun i => g.unop ≫ x i)).hom ((M.map g).hom m) :=
  reindex_vector (R.map g).hom (fun t => g.unop ≫ t) (M.map g) n x m

private def differential : arrows U M (n + 1) ⟶ arrows U M n where
  app W := diff (W.unop ⟶ U) (M.obj W) n
  naturality g := reindex_diff (R.map g).hom (fun t => g.unop ≫ t) (M.map g) n

private theorem differential_square : differential U M (n + 1) ≫ differential U M n = 0 := by
  apply PresheafOfModules.hom_ext
  exact fun W => square (W.unop ⟶ U) (M.obj W) n

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## Exactness of the sheafified alternating complex

The augmented complex evaluated at a test admitting a lift has a contraction. Hence the
presheaf homology vanishes at all such tests, and vanishes after sheafification if the tests
with lifts cover. The construction is natural in the original module.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.CoveringComplex
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition (associated)

universe u v

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (U : C)

/- Every object is covered by one that maps to `U`. -/
def Covered (J : GrothendieckTopology C) (U : C) : Prop := ∀ W : C, ∃ (V : C) (f : V ⟶ W),
  Nonempty (V ⟶ U) ∧ Sieve.ofArrows (fun _ : Unit => V) (fun _ => f) ∈ J W

private theorem sheafify_zero (h : Covered J U) (M : PresheafOfModules.{u} R.obj)
    (hz : ∀ W : C, (W ⟶ U) → IsZero (M.obj (op W))) : IsZero ((associated R).obj M) := by
  rw [IsZero.iff_id_eq_zero]
  let N := (associated R).obj M
  let F := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
  apply (F.homEquiv M N).injective
  suffices ∀ a b : M ⟶ N.val, a = b from this _ _
  intro a b
  apply (PresheafOfModules.toPresheaf R.obj).map_injective
  let A := (PresheafOfModules.toPresheaf R.obj).map a
  let B := (PresheafOfModules.toPresheaf R.obj).map b
  refine NatTrans.ext (funext fun W => ?_)
  obtain ⟨V, f, ⟨g⟩, hf⟩ := h W.unop
  refine Presheaf.IsSheaf.hom_ext_ofArrows N.isSheaf _ hf fun _ => ?_
  have e : A.app (op V) = B.app (op V) := congrArg
    (fun t => (forget₂ (ModuleCat (R.obj.obj (op V))) AddCommGrpCat).map t)
    ((hz V g).eq_of_src (a.app (op V)) (b.app (op V)))
  exact (A.naturality f.op).symm.trans ((congrArg (fun t => M.presheaf.map f.op ≫ t) e).trans
    (B.naturality f.op))

variable (M : PresheafOfModules.{u} R.obj) (n : ℕ)

private def short : ShortComplex (PresheafOfModules.{u} R.obj) :=
  ShortComplex.mk _ _ (differential_square U M n)

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
private theorem exact_evaluation (W : C) (a : W ⟶ U) :
    ((short R U M n).map (PresheafOfModules.evaluation _ (op W))).Exact := by
  exact ShortComplex.exact_of_middle_contraction _ (insert (W ⟶ U) (M.obj (op W)) a (n + 1))
    (insert (W ⟶ U) (M.obj (op W)) a n) (contract _ _ a n)

private theorem exact_sheaf (h : Covered J U) : ((short R U M n).map (associated R)).Exact := by
  let S := short R U M n
  rw [ShortComplex.exact_iff_isZero_homology]
  refine IsZero.of_iso ?_ (S.mapHomologyIso (associated R))
  apply sheafify_zero R U h
  intro W a
  let E := PresheafOfModules.evaluation.{u} R.obj (op W)
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (exact_evaluation R U M n W a)).of_iso
    (S.mapHomologyIso E).symm

private theorem epi_sheaf (h : Covered J U) : Epi ((associated R).map (differential U M 0)) := by
  let d := differential U M 0
  constructor
  intro N a b e
  let F := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
  apply (F.homEquiv _ _).injective
  have he := congrArg (F.homEquiv _ _) e
  rw [F.homEquiv_naturality_left, F.homEquiv_naturality_left] at he
  let c : arrows U M 0 ⟶ N.val := F.homEquiv _ _ a
  let c' : arrows U M 0 ⟶ N.val := F.homEquiv _ _ b
  change d ≫ c = d ≫ c' at he
  change c = c'
  apply (PresheafOfModules.toPresheaf R.obj).map_injective
  let A := (PresheafOfModules.toPresheaf R.obj).map c
  let B := (PresheafOfModules.toPresheaf R.obj).map c'
  refine NatTrans.ext (funext fun W => ?_)
  obtain ⟨V, f, ⟨g⟩, hf⟩ := h W.unop
  refine Presheaf.IsSheaf.hom_ext_ofArrows N.isSheaf _ hf fun _ => ?_
  have hd : Epi (d.app (op V)) := epi_of_epi_fac (split (V ⟶ U) (M.obj (op V)) g)
  have hx : c.app (op V) = c'.app (op V) :=
    (cancel_epi (d.app (op V))).mp (congrArg (fun t => t.app (op V)) he)
  have eq : A.app (op V) = B.app (op V) := congrArg
    (fun t => (forget₂ (ModuleCat (R.obj.obj (op V))) AddCommGrpCat).map t) hx
  exact (A.naturality f.op).symm.trans
    ((congrArg (fun t => (arrows U M 0).presheaf.map f.op ≫ t) eq).trans (B.naturality f.op))

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## Functoriality of alternating chains in their coefficients

Taking the alternating chains of arrows is an additive functor on module presheaves. The
empty tuple gives a natural isomorphism in degree zero, and the differentials are natural
transformations. Sheafification gives the corresponding augmented functors on sheaves.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite

universe u v

section Linear

variable {R : Type u} [Ring R] (L : Type u) {M N : ModuleCat.{u} R} (f : M ⟶ N) (n : ℕ)

/- The map of chains induced by a map of coefficients. -/
def change : chains L M n ⟶ chains L N n :=
  desc (fun x => f ≫ gen N x) fun m => alternating N (f.hom m)

private theorem change_vector (x : Fin n → L) (m : M) :
    (change L f n).hom (vector M m x) = vector N (f.hom m) x := desc_vector _ _ _ _

private theorem change_diff : change L f (n + 1) ≫ diff L N n = diff L M n ≫ change L f n := by
  apply TupleDeletion.ext
  intro x m
  change (diff L N n).hom ((change L f (n + 1)).hom (vector M m x)) =
    (change L f n).hom ((diff L M n).hom (vector M m x))
  rw [change_vector, diff_vector, diff_vector, map_boundary]
  rw [show (fun t => (change L f n).hom (vector M m t)) = vector N (f.hom m) from
    funext fun t => change_vector L f n t m]

end Linear

section Presheaves

variable {C : Type v} [Category.{u} C] (R : Cᵒᵖ ⥤ RingCat.{u}) (U : C) (n : ℕ)
    {M N : PresheafOfModules.{u} R}

/- The map of presheaves of chains induced by a map of coefficients. -/
def coefficients (f : M ⟶ N) : arrows U M n ⟶ arrows U N n where
  app W := change (W.unop ⟶ U) (f.app W) n
  naturality {W Z} g := by
    apply TupleDeletion.ext
    intro x m
    let k (t : W.unop ⟶ U) := g.unop ≫ t
    change (change (Z.unop ⟶ U) (f.app Z) n).hom
      ((reindex (R.map g).hom k (M.map g) n).hom (vector _ m x)) =
      (reindex (R.map g).hom k (N.map g) n).hom
        ((change (W.unop ⟶ U) (f.app W) n).hom (vector _ m x))
    rw [reindex_vector, change_vector, change_vector, reindex_vector,
      PresheafOfModules.naturality_apply f g]

/- The alternating chains on `U`, as a functor of the coefficients. -/
def functor : PresheafOfModules.{u} R ⥤ PresheafOfModules.{u} R where
  obj M := arrows U M n
  map := coefficients R U n
  map_id M := by
    apply PresheafOfModules.hom_ext
    intro W
    apply TupleDeletion.ext
    exact fun x m => change_vector (W.unop ⟶ U) (𝟙 (M.obj W)) n x m
  map_comp {M N P} f g := by
    apply PresheafOfModules.hom_ext
    intro W
    apply TupleDeletion.ext
    intro x m
    let L := W.unop ⟶ U
    change (change L (f.app W ≫ g.app W) n).hom (vector _ m x) =
      (change L (g.app W) n).hom ((change L (f.app W) n).hom (vector _ m x))
    rw [change_vector, change_vector, change_vector]
    rfl

/- The functor of alternating chains is additive in the coefficients. -/
instance functor_additive : (functor R U n).Additive where
  map_add {M N} f g := by
    apply PresheafOfModules.hom_ext
    intro W
    apply TupleDeletion.ext
    intro x m
    let L := W.unop ⟶ U
    change (change L (f.app W + g.app W) n).hom (vector _ m x) =
      (change L (f.app W) n).hom (vector _ m x) + (change L (g.app W) n).hom (vector _ m x)
    rw [change_vector, change_vector, change_vector]
    exact map_add (gen (N.obj W) x).hom _ _

private def delta : functor R U (n + 1) ⟶ functor R U n where
  app M := differential U M n
  naturality _ _ f := by
    apply PresheafOfModules.hom_ext
    exact fun W => change_diff _ (f.app W) n

private def augmentation (M : PresheafOfModules.{u} R) : arrows U M 0 ⟶ M where
  app W := empty (W.unop ⟶ U) (M.obj W)
  naturality {W Z} g := by
    apply TupleDeletion.ext
    intro x m
    change (empty (Z.unop ⟶ U) (M.obj Z)).hom
      ((reindex (R.map g).hom (fun t => g.unop ≫ t) (M.map g) 0).hom (vector _ m x)) =
      (M.map g).hom ((empty (W.unop ⟶ U) (M.obj W)).hom (vector _ m x))
    rw [reindex_vector, empty_vector, empty_vector]

private def augment : functor R U 0 ⟶ 𝟭 _ where
  app M := augmentation R U M
  naturality M N f := by
    apply PresheafOfModules.hom_ext
    intro W
    apply TupleDeletion.ext
    intro x m
    let L := W.unop ⟶ U
    change (empty L (N.obj W)).hom ((change L (f.app W) 0).hom (vector _ m x)) =
      (f.app W).hom ((empty L (M.obj W)).hom (vector _ m x))
    rw [change_vector, empty_vector, empty_vector]

private def augmentIso : functor R U 0 ≅ 𝟭 _ := by
  have h : IsIso (augment R U) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro M
    let e : arrows U M 0 ≅ M := PresheafOfModules.isoMk
      (fun W => emptyIso (W.unop ⟶ U) (M.obj W)) (fun ⦃_ _⦄ g => (augmentation R U M).naturality g)
    exact inferInstanceAs (IsIso e.hom)
  exact asIso (augment R U)

end Presheaves

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## The alternating resolution with complex coefficients

The augmented sequence is exact as a sequence of complexes: evaluation in a fixed degree
recovers the sheafified complex with that degree as coefficients. If a term vanishes, then
the original complex lies in every triangulated subcategory containing the positive terms.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open HomologicalComplex
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition (associated)

universe u v
attribute [local instance] HasDerivedCategory.standard

section Finite

variable {A : Type*} [Category* A] [Abelian A]
    (P : ObjectProperty (DerivedCategory A)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (T : ℕ → CochainComplex A ℤ) (d : ∀ n, T (n + 1) ⟶ T n)
    (sq : ∀ n, d (n + 1) ≫ d n = 0) (ex : ∀ n, (ShortComplex.mk _ _ (sq n)).Exact)
    (good : ∀ n, P (DerivedCategory.Q.obj (T (n + 1)))) (b : ℕ) (endAt : IsZero (T (b + 1)))

include ex good endAt in
private theorem by_kernels (i : ℕ) (hi : i ≤ b) : P (DerivedCategory.Q.obj (kernel (d i))) := by
  by_cases e : i = b
  · subst i
    have hz : IsZero (kernel (d b)) := (IsZero.iff_id_eq_zero _).2 (by
      rw [← cancel_mono (kernel.ι (d b))]
      exact endAt.eq_of_tgt _ _)
    exact P.prop_of_isZero (DerivedCategory.Q.map_isZero hz)
  let a := kernel.lift _ _ (sq i)
  let S := ShortComplex.mk (kernel.ι (d (i + 1))) a (by
    rw [← cancel_mono (kernel.ι (d i)), Category.assoc, kernel.lift_ι, kernel.condition, zero_comp])
  let S' := ShortComplex.mk _ _ (kernel.condition (d (i + 1)))
  have h' : S'.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel _)
  let φ : S ⟶ S' := ShortComplex.homMk (𝟙 _) (𝟙 _) (kernel.ι (d i)) (by simp [S, S'])
    (by simp [S, S', a])
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 (kernel (d (i + 1)))))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 (T (i + 2))))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (kernel.ι (d i)))
  have hs : S.ShortExact := {
    exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mpr h'
    mono_f := inferInstanceAs (Mono (kernel.ι (d (i + 1))))
    epi_g := (ex i).epi_kernelLift }
  exact P.ext_of_isTriangulatedClosed₃ _ (DerivedCategory.triangleOfSES_distinguished hs)
    (by_kernels (i + 1) (by omega)) (good (i + 1))
termination_by b - i
decreasing_by omega

include ex good endAt in
private theorem by_resolution (hd : Epi (d 0)) : P (DerivedCategory.Q.obj (T 0)) := by
  let S := ShortComplex.mk _ _ (kernel.condition (d 0))
  have hs : S.ShortExact := {
    exact := ShortComplex.exact_of_f_is_kernel S (kernelIsKernel _)
    mono_f := inferInstanceAs (Mono (kernel.ι (d 0)))
    epi_g := hd }
  exact P.ext_of_isTriangulatedClosed₃ _ (DerivedCategory.triangleOfSES_distinguished hs)
    (by_kernels P T d sq ex good b endAt 0 (Nat.zero_le _)) (good 0)

end Finite

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (U : C) (n : ℕ)

/- The sheafified alternating chains, as a functor of the coefficients. -/
abbrev withCoefficients : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R :=
  SheafOfModules.forget R ⋙ functor R.obj U n ⋙ associated R

private def sheafDelta : withCoefficients R U (n + 1) ⟶ withCoefficients R U n :=
  Functor.whiskerLeft (SheafOfModules.forget R) (Functor.whiskerRight (delta R.obj U n)
    (associated R))

private def sheafZero : withCoefficients R U 0 ≅ 𝟭 (SheafOfModules.{u} R) :=
  Functor.isoWhiskerLeft (SheafOfModules.forget R)
    (Functor.isoWhiskerRight (augmentIso R.obj U) (associated R)) ≪≫
    asIso (PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)).counit

variable (K : CochainComplex (SheafOfModules.{u} R) ℤ)

/- The sheafified alternating chains of a complex. -/
abbrev stage : CochainComplex (SheafOfModules.{u} R) ℤ :=
  ((withCoefficients R U n).mapHomologicalComplex (.up ℤ)).obj K

private def arrow : stage R U (n + 1) K ⟶ stage R U n K :=
  ((sheafDelta R U n).mapHomologicalComplex (.up ℤ)).app K

private theorem arrow_square : arrow R U (n + 1) K ≫ arrow R U n K = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  change (associated R).map (differential U (K.X i).val (n + 1)) ≫
    (associated R).map (differential U (K.X i).val n) = 0
  rw [← Functor.map_comp, differential_square, Functor.map_zero]

private theorem arrow_exact (h : Covered J U) :
    (ShortComplex.mk _ _ (arrow_square R U n K)).Exact :=
  exact_of_degreewise_exact _ fun i => exact_sheaf R U (K.X i).val n h

private def stageZero : stage R U 0 K ≅ K :=
  (NatIso.mapHomologicalComplex (sheafZero R U) (.up ℤ)).app K ≪≫
    (Functor.mapHomologicalComplexIdIso _ (.up ℤ)).app K

/- If the chains vanish above `b` and each stage lies in `P`, so does `K`. -/
theorem built (h : Covered J U) (b : ℕ) (endAt : IsZero (stage R U (b + 1) K))
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (good : ∀ n, P (DerivedCategory.Q.obj (stage R U (n + 1) K))) :
    P (DerivedCategory.Q.obj K) := by
  apply P.prop_of_iso (DerivedCategory.Q.mapIso (stageZero R U K))
  exact by_resolution P (fun n => stage R U n K) (fun n => arrow R U n K)
    (fun n => arrow_square R U n K) (fun n => arrow_exact R U n K h) good b endAt
    (epi_of_epi_f _ fun i => epi_sheaf R U (K.X i).val h)

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## Splitting alternating chains by weighted permutations

When a weighting vanishes on tuples with repetitions, the signed sum of the weighted
reorderings descends to alternating chains. Its composite with projection to chains is
multiplication by the sum of the weights over the permutation group.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits Equiv

universe u v

section Permutations

variable {L : Type u} {A : Type v} [AddCommGroup A] {n : ℕ}

/- The signed sum of the values of `f` on the permutations of a tuple. -/
def signed (f : (Fin n → L) → A) (x : Fin n → L) : A :=
  ∑ σ : Perm (Fin n), σ.sign • f (x ∘ σ)

private theorem signed_perm (f : (Fin n → L) → A) (x : Fin n → L) (σ : Perm (Fin n)) :
    signed f (x ∘ σ) = σ.sign • signed f x := by
  rw [signed, signed, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => ?_
  change τ.sign • f ((x ∘ σ) ∘ τ) = σ.sign • (σ * τ).sign • f (x ∘ ⇑(σ * τ))
  have e : σ.sign * σ.sign = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> rw [h] <;> decide
  rw [map_mul, ← mul_smul, ← mul_assoc, e, one_mul]
  rfl

private theorem signed_alternates (f : (Fin n → L) → A) (h : ∀ (x : Fin n → L) (i j : Fin n),
    i ≠ j → x i = x j → f x = 0) : Alternates (signed f) where
  perm := signed_perm f
  repeated x i j hij e := by
    apply Finset.sum_eq_zero
    intro σ _
    have he : (x ∘ σ) (σ.symm i) = (x ∘ σ) (σ.symm j) := by simp [e]
    rw [h _ _ _ (σ.symm.injective.ne hij) he, smul_zero]

private theorem map_signed {B : Type*} [AddCommGroup B] {F : Type*} [FunLike F A B]
    [AddMonoidHomClass F A B] (a : F) (f : (Fin n → L) → A) (x : Fin n → L) :
    a (signed f x) = signed (fun t => a (f t)) x := by
  simp only [signed, map_sum, sign_map]

end Permutations

section Split

variable {R : Type u} [Ring R] {L : Type u} {n : ℕ} (M : ModuleCat.{u} R)
    {N : ModuleCat.{u} R} (ι : (Fin n → L) → (M ⟶ N))
    (w : (Fin n → L) → R) (hw : ∀ (x : Fin n → L) (i j : Fin n), i ≠ j → x i = x j → w x = 0)
    (hc : ∀ r s : R, r * s = s * r)

/- The map `ι x` multiplied by the weight of `x`. -/
def weighted (x : Fin n → L) : M ⟶ N :=
  ModuleCat.ofHom {
    toFun := fun m => w x • (ι x).hom m
    map_add' := fun _ _ => by rw [map_add, smul_add]
    map_smul' := fun r m => by rw [map_smul, RingHom.id_apply, smul_smul, smul_smul, hc (w x)] }

private theorem signed_apply (x : Fin n → L) (m : M) :
    (signed (weighted M ι w hc) x).hom m = signed (fun y => w y • (ι y).hom m) x := by
  let g : (M ⟶ N) →+ N := AddMonoidHom.mk' (fun a => a.hom m) (fun _ _ => rfl)
  exact map_signed g _ x

/- The map out of the chains given by the signed sum of the weighted maps. -/
def symmetrize : chains L M n ⟶ N :=
  desc (signed (weighted M ι w hc)) (by
    intro m
    rw [show (fun x => (signed (weighted M ι w hc) x).hom m) =
      signed (fun y => w y • (ι y).hom m) from funext fun x => signed_apply M ι w hc x m]
    exact signed_alternates _ (fun x i j h e => by rw [hw x i j h e, zero_smul]))

private theorem symmetrize_apply (x : Fin n → L) (m : M) :
    (symmetrize M ι w hw hc).hom (vector M m x) = signed (fun y => w y • (ι y).hom m) x :=
  (desc_vector _ _ _ _).trans (signed_apply M ι w hc x m)

private theorem symmetrize_project (q : N ⟶ chains L M n) (hq : ∀ x, ι x ≫ q = gen M x)
    (x : Fin n → L) (m : M) :
    (symmetrize M ι w hw hc ≫ q).hom (vector M m x) =
      (∑ σ : Perm (Fin n), w (x ∘ σ)) • vector M m x := by
  change q.hom ((symmetrize M ι w hw hc).hom (vector M m x)) = _
  rw [symmetrize_apply, map_signed, signed, Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have he : q.hom ((ι (x ∘ σ)).hom m) = vector M m (x ∘ σ) :=
    congrArg (fun a : M ⟶ chains L M n => a.hom m) (hq (x ∘ σ))
  rw [map_smul, he, (alternating M m).perm]
  rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h, Units.neg_smul]

end Split

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## Projection from extensions of ordered tuples

Suppose an object `V` represents length `n` tuples of arrows to `U`. Extending a restricted
module from `V` then amounts to taking the ordered sum. There is a canonical projection to
alternating chains and a map back for each weighting vanishing on repetitions. Both are
natural in the module.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension

universe u v

variable {C : Type v} [Category.{u} C] {U V : C} {n : ℕ}

/- `V` represents tuples of `n` maps to `U`. -/
structure Tuples (U V : C) (n : ℕ) where
  /- The projections. -/
  leg : Fin n → (V ⟶ U)
  /- The map to `V` given by a tuple. -/
  assemble : ∀ {X : C}, (Fin n → (X ⟶ U)) → (X ⟶ V)
  /- The components of `assemble x` are the maps `x i`. -/
  project : ∀ {X : C} (x : Fin n → (X ⟶ U)) (i : Fin n), assemble x ≫ leg i = x i
  /- Maps to `V` are equal if their components are. -/
  unique : ∀ {X : C} (a b : X ⟶ V), (∀ i, a ≫ leg i = b ≫ leg i) → a = b

variable (t : Tuples U V n)

/- Assembling a tuple commutes with precomposition. -/
theorem Tuples.pre {X Y : C} (f : X ⟶ Y) (x : Fin n → (Y ⟶ U)) :
    f ≫ t.assemble x = t.assemble (fun i => f ≫ x i) := by
  apply t.unique
  intro i
  rw [Category.assoc, t.project, t.project]

variable {R : Cᵒᵖ ⥤ RingCat.{u}}

/- Central functions on tuples that vanish on repeated entries. -/
structure Weights (R : Cᵒᵖ ⥤ RingCat.{u}) (U : C) (n : ℕ) where
  /- The value on a tuple. -/
  value : ∀ (W : Cᵒᵖ), (Fin n → (W.unop ⟶ U)) → R.obj W
  /- The rings of `R` are commutative. -/
  comm : ∀ (W : Cᵒᵖ) (r s : R.obj W), r * s = s * r
  /- The value is zero on tuples with a repeated entry. -/
  repeated : ∀ (W : Cᵒᵖ) (x : Fin n → (W.unop ⟶ U)) (i j : Fin n),
    i ≠ j → x i = x j → value W x = 0
  /- The values are compatible with restriction. -/
  natural : ∀ {W Z : Cᵒᵖ} (f : W ⟶ Z) (x : Fin n → (W.unop ⟶ U)),
    (R.map f).hom (value W x) = value Z (fun i => f.unop ≫ x i)

/- Restriction to the slice over `V` followed by extension. -/
abbrev free (R : Cᵒᵖ ⥤ RingCat.{u}) (V : C) := restrict R V ⋙ extendFunctor R V

variable (M : PresheafOfModules.{u} R)

/- The value of the extension at a tuple. -/
abbrev atTuple (W : Cᵒᵖ) (x : Fin n → (W.unop ⟶ U)) : M.obj W ⟶ ((free R V).obj M).obj W :=
  leg ((restrict R V).obj M) (X := W) (t.assemble x)

private theorem atTuple_pre {W Z : Cᵒᵖ} (f : W ⟶ Z) (x : Fin n → (W.unop ⟶ U)) (m : M.obj W) :
    (((free R V).obj M).map f).hom ((atTuple t M W x).hom m) =
      (atTuple t M Z (fun i => f.unop ≫ x i)).hom ((M.map f).hom m) :=
  reindex_apply ((restrict R V).obj M) f (t.pre f.unop x) m

private theorem atTuple_map {N : PresheafOfModules.{u} R} (f : M ⟶ N) (W : Cᵒᵖ)
    (x : Fin n → (W.unop ⟶ U)) (m : M.obj W) :
    (((free R V).map f).app W).hom ((atTuple t M W x).hom m) =
      (atTuple t N W x).hom ((f.app W).hom m) :=
  congrArg (fun a : M.obj W ⟶ ((free R V).obj N).obj W => a.hom m)
    (leg_map ((restrict R V).map f) W (t.assemble x))

private theorem atTuple_ext (W : Cᵒᵖ) {N : ModuleCat.{u} (R.obj W)}
    {a b : ((free R V).obj M).obj W ⟶ N}
    (h : ∀ x (m : M.obj W), a.hom ((atTuple t M W x).hom m) =
      b.hom ((atTuple t M W x).hom m)) : a = b := by
  apply sum_ext ((restrict R V).obj M)
  intro g m
  have e : t.assemble (fun i => g ≫ t.leg i) = g := t.unique _ _ fun i => t.project _ i
  have he := h (fun i => g ≫ t.leg i) m
  unfold atTuple at he
  rwa [e] at he

/- The map from the extension to the chains given by the entries of a tuple. -/
def projectAt (W : Cᵒᵖ) : ((free R V).obj M).obj W ⟶ (arrows U M n).obj W :=
  Sigma.desc (f := part ((restrict R V).obj M) W) fun a => gen (M.obj W) (fun i => a ≫ t.leg i)

private theorem projectAt_leg (W : Cᵒᵖ) (x : Fin n → (W.unop ⟶ U)) :
    atTuple t M W x ≫ projectAt t M W = gen (M.obj W) x := by
  refine (Sigma.ι_comp_desc (f := part ((restrict R V).obj M) W)
    (fun a => gen (M.obj W) (fun i => a ≫ t.leg i)) (t.assemble x)).trans ?_
  exact congrArg (gen (M.obj W)) (funext (t.project x))

private theorem projectAt_apply (W : Cᵒᵖ) (x : Fin n → (W.unop ⟶ U)) (m : M.obj W) :
    (projectAt t M W).hom ((atTuple t M W x).hom m) = vector (M.obj W) m x :=
  congrArg (fun a : M.obj W ⟶ (arrows U M n).obj W => a.hom m) (projectAt_leg t M W x)

/- The maps `projectAt t M`, as a map of presheaves of modules. -/
def projection : (free R V).obj M ⟶ arrows U M n where
  app := projectAt t M
  naturality {W Z} f := by
    apply atTuple_ext t M W
    intro x m
    change (projectAt t M Z).hom ((((free R V).obj M).map f).hom ((atTuple t M W x).hom m)) =
      ((arrows U M n).map f).hom ((projectAt t M W).hom ((atTuple t M W x).hom m))
    rw [atTuple_pre, projectAt_apply, projectAt_apply]
    exact (restrict_generator U M n f x m).symm

/- The maps `projection t`, as a natural transformation. -/
def project (R : Cᵒᵖ ⥤ RingCat.{u}) : free R V ⟶ functor R U n where
  app := projection t
  naturality M N f := by
    apply PresheafOfModules.hom_ext
    intro W
    apply atTuple_ext t M W
    intro x m
    change (projectAt t N W).hom ((((free R V).map f).app W).hom ((atTuple t M W x).hom m)) =
      (change _ (f.app W) n).hom ((projectAt t M W).hom ((atTuple t M W x).hom m))
    rw [atTuple_map, projectAt_apply, projectAt_apply, change_vector]

variable (w : Weights R U n)

/- The map from chains to the extension given by the weights. -/
def liftAt (W : Cᵒᵖ) : (arrows U M n).obj W ⟶ ((free R V).obj M).obj W :=
  symmetrize (M.obj W) (atTuple t M W) (w.value W) (w.repeated W) (w.comm W)

private theorem liftAt_apply (W : Cᵒᵖ) (x : Fin n → (W.unop ⟶ U)) (m : M.obj W) :
    (liftAt t M w W).hom (vector (M.obj W) m x) =
      signed (fun y => w.value W y • (atTuple t M W y).hom m) x :=
  symmetrize_apply _ _ _ _ _ _ _

/- The maps `liftAt t M w`, as a map of presheaves of modules. -/
def lifting : arrows U M n ⟶ (free R V).obj M where
  app := liftAt t M w
  naturality {W Z} f := by
    apply TupleDeletion.ext
    intro x m
    change (liftAt t M w Z).hom ((reindex (R.map f).hom (fun a => f.unop ≫ a) (M.map f) n).hom
      (vector (M.obj W) m x)) = (((free R V).obj M).map f).hom
        ((liftAt t M w W).hom (vector (M.obj W) m x))
    rw [reindex_vector, liftAt_apply, liftAt_apply, map_signed]
    unfold signed
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only
    rw [map_smul, atTuple_pre]
    change _ = σ.sign • ((R.map f).hom (w.value W (x ∘ σ)) •
      (atTuple t M Z (fun i => f.unop ≫ x (σ i))).hom ((M.map f).hom m))
    rw [w.natural]
    rfl

/- The maps `lifting t M w`, as a natural transformation. -/
def lift : functor R U n ⟶ free R V where
  app M := lifting t M w
  naturality M N f := by
    apply PresheafOfModules.hom_ext
    intro W
    apply TupleDeletion.ext
    intro x m
    change (liftAt t N w W).hom ((change _ (f.app W) n).hom (vector (M.obj W) m x)) =
      (((free R V).map f).app W).hom ((liftAt t M w W).hom (vector (M.obj W) m x))
    rw [change_vector, liftAt_apply, liftAt_apply, map_signed]
    unfold signed
    exact Finset.sum_congr rfl fun σ _ => by dsimp only; rw [map_smul, atTuple_map]

private theorem lift_project (W : Cᵒᵖ) (x : Fin n → (W.unop ⟶ U)) (m : M.obj W) :
    (((lift t w ≫ project t R).app M).app W).hom (vector (M.obj W) m x) =
      (∑ σ : Equiv.Perm (Fin n), w.value W (x ∘ σ)) • vector (M.obj W) m x :=
  symmetrize_project _ _ _ (w.repeated W) (w.comm W) (projectAt t M W) (projectAt_leg t M W) x m

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## Splitting the sheafified alternating chains

The weight sum need only act as one after evaluation in a sheaf: vanishing on all tuples
with a repeated lift can hold locally without holding over the whole test. Under this condition
each term of the alternating resolution is a retract of an extension from the tuple chart.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.SliceModuleExtension
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition (associated)

universe u v

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C} {U V : C} {n : ℕ}
    (R : Sheaf J RingCat.{u}) (w : Weights R.obj U n)

/- After sheafification, the weights of the permuted tuples sum to one. -/
def Normalized : Prop := ∀ (M : PresheafOfModules.{u} R.obj) (N : SheafOfModules.{u} R)
    (a : arrows U M n ⟶ N.val) (W : Cᵒᵖ) (x : Fin n → (W.unop ⟶ U)) (m : M.obj W),
    (∑ σ : Equiv.Perm (Fin n), w.value W (x ∘ σ)) • (a.app W).hom (vector (M.obj W) m x) =
      (a.app W).hom (vector (M.obj W) m x)

variable [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (t : Tuples U V n)

private theorem sheafify_projection (h : Normalized R w) (M : PresheafOfModules.{u} R.obj) :
    (associated R).map ((lift t w).app M) ≫ (associated R).map ((project t R.obj).app M) = 𝟙 _ := by
  let A := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
  rw [← Functor.map_comp]
  apply (A.homEquiv _ _).injective
  rw [← Category.comp_id ((associated R).map _), A.homEquiv_naturality_left]
  let N := (associated R).obj (arrows U M n)
  let a : arrows U M n ⟶ N.val := A.homEquiv _ _ (𝟙 N)
  change ((lift t w ≫ project t R.obj).app M) ≫ a = a
  apply PresheafOfModules.hom_ext
  intro W
  apply TupleDeletion.ext
  intro x m
  change (a.app W).hom ((((lift t w ≫ project t R.obj).app M).app W).hom (vector (M.obj W) m x)) = _
  rw [lift_project, map_smul]
  exact h M N a W x m

private theorem zero_of_weight (h : Normalized R w) (hw : ∀ W x, w.value W x = 0)
    (M : PresheafOfModules.{u} R.obj) : IsZero ((associated R).obj (arrows U M n)) := by
  let A := PresheafOfModules.sheafificationAdjunction.{u} (R := R) (𝟙 R.obj)
  let N := (associated R).obj (arrows U M n)
  rw [IsZero.iff_id_eq_zero]
  apply (A.homEquiv _ _).injective
  suffices ∀ a : arrows U M n ⟶ N.val, a = 0 from (this _).trans (this _).symm
  intro a
  apply PresheafOfModules.hom_ext
  intro W
  apply TupleDeletion.ext
  intro x m
  have e := h M N a W x m
  simp only [hw, Finset.sum_const_zero, zero_smul] at e
  exact e.symm

/- Restriction to the slice over `V` followed by extension. -/
abbrev extension (V : C) := sheafRestrict R V ⋙ sheafExtend R V

/- The map from the sheafified chains to the extension given by the weights. -/
def inject : withCoefficients R U n ⟶ extension R V :=
  Functor.whiskerLeft (SheafOfModules.forget R) (Functor.whiskerRight (lift t w) (associated R))

/- The map from the extension to the sheafified chains. -/
def surject : extension R V ⟶ withCoefficients R U n :=
  Functor.whiskerLeft (SheafOfModules.forget R) (Functor.whiskerRight (project t R.obj)
    (associated R))

variable (K : CochainComplex (SheafOfModules.{u} R) ℤ)

/- For normalized weights, the sheafified chains are a retract of the extension. -/
def stageRetract [(extension R V).PreservesZeroMorphisms] (h : Normalized R w) :
    Retract (stage R U n K) (((extension R V).mapHomologicalComplex (.up ℤ)).obj K) where
  i := ((inject R w t).mapHomologicalComplex (.up ℤ)).app K
  r := ((surject R t).mapHomologicalComplex (.up ℤ)).app K
  retract := by
    apply HomologicalComplex.hom_ext
    exact fun i => sheafify_projection R w t h (K.X i).val

/- The stage of `K` is zero if the normalized weights vanish. -/
theorem stage_zero (h : Normalized R w) (hw : ∀ W x, w.value W x = 0) :
    IsZero (stage R U n K) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  exact fun i => (zero_of_weight R w h hw (K.X i).val).eq_of_src _ _

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end

/-!
## The alternating resolution on the image of a single test

For a test which need not cover, replace the augmentation term by extension by zero from
its image. The positive terms are unchanged, since all their tuples are nonempty. This
gives a finite resolution criterion for complexes supported on the image of the test.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Opposite
open MathlibExt.CategoryTheory.OrdinaryRealization.Internal.OpenCondition

universe u v
attribute [local instance] HasDerivedCategory.standard

variable {C : Type v} [Category.{u} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{u}) [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] (U : C)
    (M : PresheafOfModules.{u} R.obj) (n : ℕ)

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
private theorem no_tuples (W : Cᵒᵖ) (h : ¬ (domain U).holds W.unop) :
    IsZero ((arrows U M (n + 1)).obj W) := by
  rw [IsZero.iff_id_eq_zero]
  apply TupleDeletion.ext
  intro x _
  exact (h ⟨x 0⟩).elim

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
private theorem positive_iso (N : PresheafOfModules.{u} R.obj) (f : N ⟶ M)
    (h : ∀ W, (domain U).holds W.unop → IsIso (f.app W)) :
    IsIso ((functor R.obj U (n + 1)).map f) := by
  let a := (functor R.obj U (n + 1)).map f
  have hi (W : Cᵒᵖ) : IsIso (a.app W) := by
    by_cases hw : (domain U).holds W.unop
    · have := h W hw
      let g := inv (f.app W)
      refine ⟨change (W.unop ⟶ U) g (n + 1), ?_, ?_⟩
      · apply TupleDeletion.ext
        intro x m
        change (change _ g (n + 1)).hom ((change _ (f.app W) (n + 1)).hom (vector _ m x)) =
          vector _ m x
        rw [change_vector, change_vector]
        exact congrArg (fun t : N.obj W ⟶ N.obj W => vector (N.obj W) (t.hom m) x)
          (IsIso.hom_inv_id _)
      · apply TupleDeletion.ext
        intro x m
        change (change _ (f.app W) (n + 1)).hom ((change _ g (n + 1)).hom (vector _ m x)) =
          vector _ m x
        rw [change_vector, change_vector]
        exact congrArg (fun t : M.obj W ⟶ M.obj W => vector (M.obj W) (t.hom m) x)
          (IsIso.inv_hom_id _)
    · exact isIso_of_source_target_iso_zero _ (no_tuples R U N n W hw).isoZero
        (no_tuples R U M n W hw).isoZero
  let e := PresheafOfModules.isoMk (fun W => asIso (a.app W)) (fun ⦃_ _⦄ g => a.naturality g)
  exact inferInstanceAs (IsIso e.hom)

private abbrev trimmed := cut (domain U) M

omit [HasSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat] in
private theorem zero_coefficients (W : Cᵒᵖ) (h : ¬ (domain U).holds W.unop) :
    IsZero ((arrows U (trimmed R U M) n).obj W) := by
  rw [IsZero.iff_id_eq_zero]
  apply TupleDeletion.ext
  intro x m
  have hm : m = 0 := Subtype.ext (m.property h)
  rw [hm, vector, map_zero, map_zero, map_zero]

private theorem exact_trimmed : ((short R U (trimmed R U M) n).map (associated R)).Exact := by
  apply ShortComplex.Exact.map
  let S := short R U (trimmed R U M) n
  rw [ShortComplex.exact_iff_isZero_homology, IsZero.iff_id_eq_zero]
  apply PresheafOfModules.hom_ext
  intro W
  let F := PresheafOfModules.evaluation.{u} R.obj W
  have he : (S.map F).Exact := by
    by_cases hw : (domain U).holds W.unop
    · exact exact_evaluation R U (trimmed R U M) n W.unop hw.some
    · exact ShortComplex.exact_of_isZero_X₂ _ (zero_coefficients R U M (n + 1) W hw)
  have hz := ((ShortComplex.exact_iff_isZero_homology _).mp he).of_iso (S.mapHomologyIso F).symm
  exact hz.eq_of_src _ _

private theorem epi_trimmed : Epi ((associated R).map (differential U (trimmed R U M) 0)) := by
  let f := differential U (trimmed R U M) 0
  have he (W : Cᵒᵖ) : Epi (f.app W) := by
    by_cases hw : (domain U).holds W.unop
    · exact epi_of_epi_fac (split (W.unop ⟶ U) ((trimmed R U M).obj W) hw.some)
    · exact (zero_coefficients R U M 0 W hw).epi _
  have : Epi f := by
    constructor
    intro X a b e
    apply PresheafOfModules.hom_ext
    intro W
    exact (cancel_epi (f.app W)).mp (congrArg (fun t => t.app W) e)
  exact (associated R).map_epi f

section Complexes

private abbrev onOpen := SheafOfModules.forget.{u} R ⋙ trim (domain U) R.obj

private def forgetIso : SheafOfModules.forget.{u} R ≅ underlyingModules R := Iso.refl _

private abbrev onTerms := onOpen R U ⋙ functor R.obj U n ⋙ associated R

private def positive : onTerms R U (n + 1) ≅ withCoefficients R U (n + 1) := by
  let f : onTerms R U (n + 1) ⟶ withCoefficients R U (n + 1) :=
    { app N := (associated R).map ((functor R.obj U (n + 1)).map (OpenCondition.inclusion
      (domain U) N.val))
      naturality := by
        intro M N g
        let H := functor R.obj U (n + 1) ⋙ associated R
        exact (H.map_comp (onMap (domain U) g.val) (OpenCondition.inclusion
          (domain U) N.val)).symm.trans
          (H.map_comp (OpenCondition.inclusion (domain U) M.val) g.val) }
  have : IsIso f := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro N
    let g := OpenCondition.inclusion (domain U) N.val
    have hi := positive_iso R U N.val n (trimmed R U N.val) g (interior (domain U) N.val)
    exact (associated R).map_isIso ((functor R.obj U (n + 1)).map g)
  exact asIso f

private def zeroTerm : onTerms R U 0 ≅ extend (domain U) R :=
  Functor.isoWhiskerLeft (onOpen R U)
      (Functor.isoWhiskerRight (augmentIso R.obj U) (associated R) ≪≫ (associated R).leftUnitor) ≪≫
    Functor.associator (SheafOfModules.forget R) (trim (domain U) R.obj) (associated R) ≪≫
    Functor.isoWhiskerRight (forgetIso R) (trim (domain U) R.obj ⋙ associated R)

variable (K : CochainComplex (SheafOfModules.{u} R) ℤ)

private abbrev openStage := ((onTerms R U n).mapHomologicalComplex (.up ℤ)).obj K

private def openArrow : openStage R U (n + 1) K ⟶ openStage R U n K :=
  ((Functor.whiskerLeft (onOpen R U) (Functor.whiskerRight (delta R.obj U n)
    (associated R))).mapHomologicalComplex
    (.up ℤ)).app K

private theorem open_square : openArrow R U (n + 1) K ≫ openArrow R U n K = 0 := by
  apply HomologicalComplex.hom_ext
  intro i
  change (associated R).map (differential U (trimmed R U (K.X i).val) (n + 1)) ≫
    (associated R).map (differential U (trimmed R U (K.X i).val) n) = 0
  rw [← Functor.map_comp, differential_square, Functor.map_zero]

private theorem open_exact : (ShortComplex.mk _ _ (open_square R U n K)).Exact :=
  HomologicalComplex.exact_of_degreewise_exact _ fun i => exact_trimmed R U (K.X i).val n

private def positiveIso : openStage R U (n + 1) K ≅ stage R U (n + 1) K :=
  (NatIso.mapHomologicalComplex (positive R U n) (.up ℤ)).app K

private def openZeroIso : DerivedCategory.Q.obj (openStage R U 0 K) ≅
    (derived (domain U) R).obj (DerivedCategory.Q.obj K) :=
  DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex (zeroTerm R U) (.up ℤ)).app K) ≪≫
    ((extend (domain U) R).mapDerivedCategoryFactors.app K).symm

/- Without a covering, `K` cut down to `domain U` lies in `P` if the stages do. -/
theorem built_on_open (b : ℕ) (endAt : IsZero (stage R U (b + 1) K))
    (P : ObjectProperty (DerivedCategory (SheafOfModules.{u} R))) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (good : ∀ n, P (DerivedCategory.Q.obj (stage R U (n + 1) K))) :
    P ((derived (domain U) R).obj (DerivedCategory.Q.obj K)) := by
  apply P.prop_of_iso (openZeroIso R U K)
  exact by_resolution P (fun n => openStage R U n K) (fun n => openArrow R U n K)
    (fun n => open_square R U n K) (fun n => open_exact R U n K)
    (fun n => P.prop_of_iso (DerivedCategory.Q.mapIso (positiveIso R U n K).symm) (good n))
    b (endAt.of_iso (positiveIso R U b K))
    (HomologicalComplex.epi_of_epi_f _ fun i => epi_trimmed R U (K.X i).val)

end Complexes

end MathlibExt.CategoryTheory.OrdinaryRealization.Internal.TupleDeletion

end
