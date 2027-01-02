/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PFun
public import Mathlib.Data.PNat.Defs
public import Mathlib.SetTheory.Cardinal.Cofinality.Club
public import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Clubs of ordinals closed under finitary partial operations

Below a regular uncountable cardinal `κ`, the ordinals containing a prescribed set of size
less than `κ` and closed under fewer than `κ` partial operations form a club. Each operation
has positive finite arity and nonempty domain.
-/

public section

namespace Ordinal

open Cardinal Set

universe u

/-- Let `κ` be regular and uncountable. Given a set `X` of fewer than `κ` ordinals below `κ`
and a set `F` of fewer than `κ` partial operations on the ordinals below `κ`, each with positive
finite arity and nonempty domain, the following ordinals `a < κ` form a club: every member of `X`
is strictly below `a`, and every defined output of an operation in `F` on a tuple of entries
strictly below `a` is itself strictly below `a`. Both `X` and `F` may be empty. We use
`κ.ord.ToType` for the ordinals below `κ`.

Source: derived here from Mathlib's `IsClub.diag`, `IsClub.iInter` and `isClub_Ioi`. -/
theorem isClub_closedUnder_finitary {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hunc : ℵ₀ < κ)
    {X : Set κ.ord.ToType} (hX : #X < κ)
    {F : Set (Σ m : ℕ+, {f : (Fin m → κ.ord.ToType) →. κ.ord.ToType // f.Dom.Nonempty})}
    (hF : #F < κ) :
    IsClub {a : κ.ord.ToType | X ⊆ Iio a ∧ ∀ g ∈ F, ∀ v : Fin g.1 → κ.ord.ToType,
      (∀ j, v j < a) → ∀ y ∈ g.2.val v, y < a} := by
  let A := κ.ord.ToType
  have hcof : Order.cof A = κ := (Ordinal.cof_toType _).trans hκ.cof_ord
  have hne : Order.cof A ≠ ℵ₀ := (hunc.trans_eq hcof.symm).ne'
  have : IsRegularCardinalOrder A := ⟨by rw [hcof, Ordinal.type_toType]⟩
  have : NoMaxOrder A := Cardinal.noMaxOrder hκ.aleph0_le
  -- A section of an operation can have empty domain, even if the operation does not.
  have single (m : ℕ) (f : (Fin m → A) →. A) :
      IsClub {a : A | ∀ v : Fin m → A, (∀ j, v j < a) → ∀ y ∈ f v, y < a} := by
    induction m with
    | zero =>
      simp only [Fin.forall_fin_zero_pi, IsEmpty.forall_iff, true_implies]
      rcases (f finZeroElim).eq_none_or_eq_some with h | ⟨y, h⟩
      · simp [h]
      · simpa [h, Ioi] using isClub_Ioi y
    | succ m ih =>
      have hd := IsClub.diag hne fun x => ih (fun v => f (Fin.cons x v))
      convert hd using 1
      ext a
      simp only [mem_ofPred_eq, Fin.forall_fin_succ_pi, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ, and_imp]
      exact ⟨fun h x hx v => h x v hx, fun h x v hx => h x hx v⟩
  have h₁ := IsClub.iInter hne (ι := X) (Cardinal.lift_lt.mpr (hX.trans_eq hcof.symm))
    fun x => isClub_Ioi (x : A)
  have h₂ := IsClub.iInter hne (ι := F) (Cardinal.lift_lt.mpr (hF.trans_eq hcof.symm))
    fun g => single g.val.1 g.val.2.val
  convert h₁.inter hne h₂ using 1
  ext a
  simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_Ioi, Subtype.forall, subset_def, mem_Iio]
  rfl

end Ordinal

end
