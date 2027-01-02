/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.HasLimits

/-!
# Bounded-below Laurent product coefficients

The Laurent module consists of integer-indexed coefficients with a lower
bound on their support. Each fixed lower bound retains the full product
tail to the right. The ambient bilateral product is only an indexing
space; a coefficient family nonzero at arbitrarily negative exponents
does not belong to the Laurent module.

The actual zero-extension stages form a direct system. The Laurent
module, with its original coefficient maps, is its native colimit. The
lift is defined on a chosen lower bound and proved independent of that
choice using the common larger bound. No homology outcome is involved.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentProduct

variable {R : Type u} [CommRing R] (A : ℤ → ModuleCat.{u} R)

/-- The actual lower-support condition; the positive product tail remains unrestricted. -/
def Supported (x : ∀ j : ℤ, A j) (k : ℕ) : Prop := ∀ j : ℤ, j < -(k : ℤ) → x j = 0

/-- The bounded-below Laurent coefficients form a submodule of the ambient indexing product. -/
def boundedBelow : Submodule R (∀ j : ℤ, A j) where
  carrier := {x | ∃ k : ℕ, Supported A x k}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨max k l, ?_⟩
    intro j hj
    have hk' : j < -(k : ℤ) := by have := Nat.le_max_left k l; omega
    have hl' : j < -(l : ℤ) := by have := Nat.le_max_right k l; omega
    simp only [Pi.add_apply, hk j hk', hl j hl', add_zero]
  smul_mem' := by
    rintro r x ⟨k, hk⟩
    exact ⟨k, fun j hj => by simp only [Pi.smul_apply, hk j hj, smul_zero]⟩

/-- The Laurent module has bounded negative powers and an unrestricted positive product tail. -/
def laurent : ModuleCat.{u} R := ModuleCat.of R (boundedBelow A)

/-- A fixed lower-bound stage is the actual product over the retained integer exponents. -/
def stage (k : ℕ) : ModuleCat.{u} R :=
  ModuleCat.of R (∀ j : {j : ℤ // -(k : ℤ) ≤ j}, A j.val)

/-- Increasing the permitted negative tail extends the actual old stage by zeros. -/
def extend {k l : ℕ} (h : k ≤ l) : stage A k ⟶ stage A l := ModuleCat.ofHom
  { toFun x j := if hj : -(k : ℤ) ≤ j.val then x ⟨j.val, hj⟩ else 0
    map_add' := by intro x y; funext j; by_cases hj : -(k : ℤ) ≤ j.val <;> simp [hj]
    map_smul' := by intro r x; funext j; by_cases hj : -(k : ℤ) ≤ j.val <;> simp [hj] }

/-- The fixed-bound product stage has its original zero-extension map into Laurent coefficients. -/
def embed (k : ℕ) : stage A k ⟶ laurent A := ModuleCat.ofHom
  { toFun x := ⟨fun j => if hj : -(k : ℤ) ≤ j then x ⟨j, hj⟩ else 0,
      ⟨k, fun j hj => by simp [show ¬ -(k : ℤ) ≤ j by omega]⟩⟩
    map_add' := by intro x y; apply Subtype.ext; funext j; by_cases hj : -(k : ℤ) ≤ j <;> simp [hj]
    map_smul' := by
      intro r x
      apply Subtype.ext
      funext j
      by_cases hj : -(k : ℤ) ≤ j <;> simp [hj] }

private theorem extend_apply {k l : ℕ} (h : k ≤ l) (x : stage A k)
    (j : {j : ℤ // -(l : ℤ) ≤ j}) :
    (extend A h).hom x j = (if hj : -(k : ℤ) ≤ j.val then x ⟨j.val, hj⟩ else 0) := rfl

private theorem embed_apply (k : ℕ) (x : stage A k) (j : ℤ) :
    ((embed A k).hom x).val j = (if hj : -(k : ℤ) ≤ j then x ⟨j, hj⟩ else 0) := rfl

/-- A fixed-bound stage embedding is injective on its actual retained coefficients. -/
instance embed_mono (k : ℕ) : Mono (embed A k) := by
  constructor
  intro Z f g hfg
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  refine funext fun (j : {j : ℤ // -(k : ℤ) ≤ j}) => ?_
  have h := congrArg (fun q : Z ⟶ laurent A => (q.hom x).val j.val) hfg
  change ((embed A k).hom (f.hom x)).val j.val =
    ((embed A k).hom (g.hom x)).val j.val at h
  simpa only [embed_apply, dite_eq_left j.property] using h

/-- Every stage embedding has its stated genuine lower-support bound. -/
theorem embed_supported (k : ℕ) (x : stage A k) : Supported A (embed A k x).val k := by
  intro j hj
  exact (embed_apply A k x j).trans (dite_eq_right (not_le_of_gt hj))

/-- Original stage embeddings commute with increasing the permitted finite negative tail. -/
@[reassoc]
theorem extend_embed {k l : ℕ} (h : k ≤ l) : extend A h ≫ embed A l = embed A k := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  apply Subtype.ext
  funext j
  change ((embed A l).hom ((extend A h).hom x)).val j = ((embed A k).hom x).val j
  by_cases hjl : -(l : ℤ) ≤ j
  · simp only [embed_apply, dite_eq_left hjl, extend_apply]
  · have hjk : ¬ -(k : ℤ) ≤ j := by omega
    simp only [embed_apply, dite_eq_right hjl, dite_eq_right hjk]

/-- The actual lower-bound stages and zero-extension maps form a direct system. -/
def system : ℕ ⥤ ModuleCat.{u} R where
  obj k := stage A k
  map f := extend A (leOfHom f)
  map_id k := by
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    refine funext fun (j : {j : ℤ // -(k : ℤ) ≤ j}) => ?_
    change (extend A (le_refl k)).hom x j = x j
    exact (extend_apply A (le_refl k) x j).trans (dite_eq_left j.property)
  map_comp {k l m} f g := by
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    refine funext fun (j : {j : ℤ // -(m : ℤ) ≤ j}) => ?_
    have hkl := leOfHom f
    have hlm := leOfHom g
    change (extend A (hkl.trans hlm)).hom x j = (extend A hlm).hom ((extend A hkl).hom x) j
    by_cases hjl : -(l : ℤ) ≤ j.val
    · simp only [extend_apply, dite_eq_left hjl]
    · have hjk : ¬ -(k : ℤ) ≤ j.val := by omega
      simp only [extend_apply, dite_eq_right hjk, dite_eq_right hjl]

/-- The actual Laurent stage embeddings give their native cocone. -/
def cocone : Cocone (system A) where
  pt := laurent A
  ι :=
    { app k := embed A k
      naturality k l f := by
        change extend A (leOfHom f) ≫ embed A l = embed A k ≫ 𝟙 _
        rw [extend_embed, Category.comp_id] }

/-- Any valid lower-support bound is also valid at a larger finite negative tail. -/
theorem supported_mono {x : ∀ j : ℤ, A j} {k l : ℕ} (hk : Supported A x k) (h : k ≤ l) :
    Supported A x l := fun j hj => hk j (by omega)

/-- Restrict an actual Laurent coefficient vector to a chosen fixed-bound product. -/
def representative (x : laurent A) (k : ℕ) : stage A k := fun j => x.val j.val

/-- A valid lower bound recovers the actual Laurent vector under its original stage embedding. -/
theorem embed_representative (x : laurent A) (k : ℕ) (hk : Supported A x.val k) :
    embed A k (representative A x k) = x := by
  apply Subtype.ext
  funext j
  change ((embed A k).hom (representative A x k)).val j = x.val j
  have h := embed_apply A k (representative A x k) j
  by_cases hj : -(k : ℤ) ≤ j
  · exact h.trans (dite_eq_left hj)
  · exact h.trans ((dite_eq_right hj).trans (hk j (by omega)).symm)

/-- Increasing a valid lower bound preserves the same original representative coefficients. -/
theorem extend_representative (x : laurent A) {k l : ℕ}
    (hk : Supported A x.val k) (hkl : k ≤ l) :
    extend A hkl (representative A x k) = representative A x l := by
  funext j
  change (extend A hkl).hom (representative A x k) j = x.val j.val
  have h := extend_apply A hkl (representative A x k) j
  by_cases hj : -(k : ℤ) ≤ j.val
  · exact h.trans (dite_eq_left hj)
  · exact h.trans ((dite_eq_right hj).trans (hk j.val (by omega)).symm)

/-- A chosen bound belongs to the actual Laurent support predicate. -/
def bound (x : laurent A) : ℕ := Classical.choose x.property

/-- The selected bound has the actual coefficient vanishing property. -/
theorem bound_supported (x : laurent A) : Supported A x.val (bound A x) :=
  Classical.choose_spec x.property

/-- Every compatible cocone reads a representative consistently after increasing its valid lower bound. -/
theorem cocone_value (s : Cocone (system A)) (x : laurent A) {k l : ℕ}
    (hk : Supported A x.val k) (hkl : k ≤ l) :
    s.ι.app l (representative A x l) = s.ι.app k (representative A x k) := by
  let qk : stage A k ⟶ s.pt := s.ι.app k
  let ql : stage A l ⟶ s.pt := s.ι.app l
  have hc : extend A hkl ≫ ql = qk ≫ 𝟙 s.pt := s.ι.naturality (homOfLE hkl)
  have hc' : extend A hkl ≫ ql = qk := hc.trans (Category.comp_id qk)
  have he := congrArg (fun q : stage A k ⟶ s.pt => q.hom (representative A x k)) hc'
  change ql.hom ((extend A hkl).hom (representative A x k)) =
    qk.hom (representative A x k) at he
  exact Eq.trans (congrArg (fun z : stage A l => ql.hom z)
    (extend_representative A x hk hkl).symm) he

/-- Read Laurent coefficients in a compatible cocone at the selected genuine lower bound. -/
def value (s : Cocone (system A)) (x : laurent A) : s.pt :=
  let q : stage A (bound A x) ⟶ s.pt := s.ι.app (bound A x)
  q.hom (representative A x (bound A x))

/-- The cocone value is independent of the choice of a genuine support bound. -/
theorem value_of_supported (s : Cocone (system A)) (x : laurent A) (k : ℕ)
    (hk : Supported A x.val k) : value A s x = s.ι.app k (representative A x k) := by
  have h₁ := cocone_value A s x (bound_supported A x) (Nat.le_max_left (bound A x) k)
  have h₂ := cocone_value A s x hk (Nat.le_max_right (bound A x) k)
  exact h₁.symm.trans h₂

/-- The compatible cocone lift is an actual linear map on Laurent coefficients. -/
def desc (s : Cocone (system A)) : laurent A ⟶ s.pt := ModuleCat.ofHom
  { toFun := value A s
    map_add' := by
      intro x y
      let k := max (bound A x) (bound A y)
      have hx : Supported A x.val k := supported_mono A (bound_supported A x) (Nat.le_max_left _ _)
      have hy : Supported A y.val k := supported_mono A (bound_supported A y) (Nat.le_max_right _ _)
      have hxy : Supported A (x + y).val k := by
        intro j hj
        simp only [Submodule.coe_add, Pi.add_apply, hx j hj, hy j hj, add_zero]
      rw [value_of_supported A s (x + y) k hxy,
        value_of_supported A s x k hx, value_of_supported A s y k hy]
      let q : stage A k ⟶ s.pt := s.ι.app k
      change q.hom (representative A x k + representative A y k) =
        q.hom (representative A x k) + q.hom (representative A y k)
      exact q.hom.map_add _ _
    map_smul' := by
      intro r x
      let k := bound A x
      have hx := bound_supported A x
      have hrx : Supported A (r • x).val k := by
        intro j hj
        simp only [Submodule.coe_smul, Pi.smul_apply, hx j hj, smul_zero]
      rw [value_of_supported A s (r • x) k hrx, value_of_supported A s x k hx]
      let q : stage A k ⟶ s.pt := s.ι.app k
      change q.hom (r • representative A x k) =
        (RingHom.id R) r • q.hom (representative A x k)
      exact q.hom.map_smul' r _ }

/-- The actual Laurent embeddings recover every cocone component under the constructed lift. -/
@[reassoc]
theorem embed_desc (s : Cocone (system A)) (k : ℕ) : embed A k ≫ desc A s = s.ι.app k := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  let q : stage A k ⟶ s.pt := s.ι.app k
  change value A s ((embed A k).hom x) = q.hom x
  have hr : representative A ((embed A k).hom x) k = x := by
    funext j
    change ((embed A k).hom x).val j.val = x j
    exact (embed_apply A k x j.val).trans (dite_eq_left j.property)
  exact Eq.trans (value_of_supported A s _ k (embed_supported A k x))
    (congrArg (fun z : stage A k => q.hom z) hr)

/-- Bounded-below Laurent coefficients are the native colimit of their actual fixed-bound products. -/
def isColimit : IsColimit (cocone A) where
  desc s := desc A s
  fac s k := embed_desc A s k
  uniq s m hm := by
    apply ModuleCat.hom_ext
    refine DFunLike.ext _ _ fun x => ?_
    let k := bound A x
    let a := representative A x k
    let f : laurent A ⟶ s.pt := m
    let q : stage A k ⟶ s.pt := s.ι.app k
    have h : embed A k ≫ f = q := hm k
    have he := congrArg (fun u : stage A k ⟶ s.pt => u.hom a) h
    change f.hom ((embed A k).hom a) = q.hom a at he
    change f.hom x = q.hom a
    exact Eq.trans (congrArg (fun z : laurent A => f.hom z)
      (embed_representative A x k (bound_supported A x))).symm he

end MathlibExt.Algebra.Homology.WeightedPeriodicCyclic.LaurentProduct
