/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.FreeBurnside.Canonical.Action
import Mathlib.Tactic

/-!
# The canonical form of rank `r`

The definition of the canonical form of rank `r` of an arbitrary word from the choice of winner
sides on semicanonical words, and the induction hypotheses of rank `r` that follow from it
(Atkarskaya, Rips and Tent, arXiv:2303.15997v5, Section 6.1): IH 1, 2, 6, 7, 8 and 9.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeBurnside.Internal.Data

variable {D : Data} {n r : ℕ}

/- The data `D` with the canonical form of rank `r` replaced by `f`, and the canonical words of
rank `r` by the values of `f` on the canonical words of rank `r - 1`. -/
def setCan (D : Data) (r : ℕ) (f : Word → Word) : Data where
  Root := D.Root
  can := Function.update D.can r f
  Can := Function.update D.Can r (f '' D.Can (r - 1))

/- The new canonical form in rank `r`. -/
theorem setCan_can (D : Data) (r : ℕ) (f : Word → Word) : (D.setCan r f).can r = f :=
  Function.update_self ..

/- The new canonical words of rank `r`. -/
theorem setCan_Can (D : Data) (r : ℕ) (f : Word → Word) :
    (D.setCan r f).Can r = f '' D.Can (r - 1) :=
  Function.update_self ..

/- The canonical forms of the other ranks do not change. -/
theorem setCan_can_ne (D : Data) {r i : ℕ} (f : Word → Word) (h : i ≠ r) :
    (D.setCan r f).can i = D.can i :=
  Function.update_of_ne h ..

/- The canonical words of the other ranks do not change. -/
theorem setCan_Can_ne (D : Data) {r i : ℕ} (f : Word → Word) (h : i ≠ r) :
    (D.setCan r f).Can i = D.Can i :=
  Function.update_of_ne h ..

/- Changing the canonical form in a rank `r ≥ 1` keeps the base properties. -/
theorem Base.setCan (h : D.Base) (hr : 1 ≤ r) (f : Word → Word) : (D.setCan r f).Base :=
  ⟨(setCan_can_ne D f (by omega)).trans h.can_zero, (setCan_Can_ne D f (by omega)).trans h.Can_zero,
    h.Root_zero⟩

/- What the canonical form of rank `r` needs from the choice of winner sides `win` on the
semicanonical words `S`, for a relation `E` between these words. -/
structure WinnerSystem (D : Data) (n r : ℕ) (S : Set Word) (E : Word → Word → Prop)
    (win : Word → Word) : Prop where
  /-- Every canonical word of rank `r - 1` is equal to a word of `S` modulo the relators of ranks at
  most `r`. -/
  form : ∀ A ∈ D.Can (r - 1), ∃ A' ∈ S, D.Equiv n r A A'
  mem : ∀ A ∈ S, win A ∈ D.Can (r - 1)
  /-- A word of `S` is equal to its winner form modulo the relators of ranks at most `r`. -/
  coset : ∀ A ∈ S, D.Equiv n r A (win A)
  /-- Related words of `S` have the same winner form. -/
  const : ∀ A ∈ S, ∀ B ∈ S, E A B → win A = win B
  win_inv : ∀ A ∈ S, win (FreeGroup.invRev A) = FreeGroup.invRev (win A)

/- A semicanonical form of rank `r` of the canonical form of rank `r - 1` of `A`. -/
noncomputable def semiForm (D : Data) (n r : ℕ) (S : Set Word) (A : Word) : Word :=
  Classical.epsilon fun A' => A' ∈ S ∧ D.Equiv n r (D.can (r - 1) A) A'

/- **The canonical form of rank `r`** (Definition 6.21 of the source): the winner sides of a
semicanonical form of the canonical form of rank `r - 1`. -/
noncomputable def canForm (D : Data) (n r : ℕ) (S : Set Word) (win : Word → Word) (A : Word) :
    Word :=
  win (D.semiForm n r S A)

/- Equivalence is compatible with inverses. -/
theorem equiv_invRev {i : ℕ} {A B : Word} (h : D.Equiv n i A B) :
    D.Equiv n i (FreeGroup.invRev A) (FreeGroup.invRev B) := by
  have h1 := (N_normal i).conj_mem _ ((D.N n i).inv_mem h) (FreeGroup.mk A)⁻¹
  unfold Equiv
  rw [← FreeGroup.inv_mk, ← FreeGroup.inv_mk]
  convert (N_normal i).conj_mem _ h1 1 using 1
  group

namespace WinnerSystem

variable {S₀ S : Set Word} {E : Word → Word → Prop} {win : Word → Word}
  (W : D.WinnerSystem n r S E win) (T : D.TurnSystem n r S₀ S E) (h : D.IH n (r - 1))
  (hc : ∀ A, D.Equiv n (r - 1) (D.can (r - 1) A) A) (hm : ∀ A, D.can (r - 1) A ∈ D.Can (r - 1))

include W hm

/- The chosen semicanonical form lies in `S` and is equivalent to the canonical form of
rank `r - 1`. -/
theorem semiForm_spec (A : Word) :
    D.semiForm n r S A ∈ S ∧ D.Equiv n r (D.can (r - 1) A) (D.semiForm n r S A) := by
  obtain ⟨A', hA', hE⟩ := W.form _ (hm A)
  exact Classical.epsilon_spec (p := fun A' => A' ∈ S ∧ D.Equiv n r (D.can (r - 1) A) A')
    ⟨A', hA', hE⟩

include hc

private theorem equiv_semiForm (A : Word) : D.Equiv n r A (D.semiForm n r S A) :=
  equiv_trans (equiv_mono (Nat.sub_le r 1) (equiv_symm (hc A))) (W.semiForm_spec hm A).2

/- A word is equal to its canonical form of rank `r` modulo the relators of ranks at most `r`. -/
private theorem equiv_canForm (A : Word) : D.Equiv n r A (D.canForm n r S win A) :=
  equiv_trans (W.equiv_semiForm hc hm A) (W.coset _ (W.semiForm_spec hm A).1)

include T h

/- The canonical form of rank `r` can be computed from any semicanonical form. -/
theorem canForm_eq {A B : Word} (hB : B ∈ S) (hAB : D.Equiv n r A B) :
    D.canForm n r S win A = win B :=
  W.const _ (W.semiForm_spec hm A).1 _ hB (T.rel_of_equiv h hc (W.semiForm_spec hm A).1 hB
    (equiv_trans (equiv_symm (W.equiv_semiForm hc hm A)) hAB))

/- **The induction hypotheses 1, 2, 6, 7 and 8 of rank `r`** for the data whose canonical form of
rank `r` is `canForm`. -/
theorem step (hr : 2 ≤ r) :
    let D' := D.setCan r (D.canForm n r S win)
    (∀ A, D'.can r A = D'.can r (D'.can (r - 1) A)) ∧ D'.Can r = D'.can r '' D'.Can (r - 1) ∧
      D'.Can r ⊆ D'.Can (r - 1) ∧ (∀ A ∈ D'.Can r, D'.can r A = A) ∧
      (∀ A, D'.can r (FreeGroup.invRev A) = FreeGroup.invRev (D'.can r A)) ∧
      ∀ A B, D'.Equiv n r A B ↔ D'.can r A = D'.can r B := by
  intro D'
  have e1 : D'.can (r - 1) = D.can (r - 1) := setCan_can_ne D _ (by omega)
  have e2 : D'.Can (r - 1) = D.Can (r - 1) := setCan_Can_ne D _ (by omega)
  have e3 : D'.can r = D.canForm n r S win := setCan_can D r _
  have e4 : D'.Can r = D.canForm n r S win '' D.Can (r - 1) := setCan_Can D r _
  have hiff : ∀ A B, D.Equiv n r A B ↔ D.canForm n r S win A = D.canForm n r S win B := by
    refine fun A B => ⟨fun hAB => ?_, fun hAB => ?_⟩
    · exact W.canForm_eq T h hc hm (W.semiForm_spec hm B).1
        (equiv_trans hAB (W.equiv_semiForm hc hm B))
    · have := W.equiv_canForm hc hm A
      rw [hAB] at this
      exact equiv_trans this (equiv_symm (W.equiv_canForm hc hm B))
  rw [e1, e2, e3, e4]
  refine ⟨fun A => ?_, rfl, ?_, ?_, fun A => ?_, hiff⟩
  · exact (hiff _ _).mp (equiv_mono (Nat.sub_le r 1) (equiv_symm (hc A)))
  · rintro _ ⟨A, -, rfl⟩
    exact W.mem _ (W.semiForm_spec hm A).1
  · rintro _ ⟨A, -, rfl⟩
    exact ((hiff _ _).mp (W.equiv_canForm hc hm A)).symm
  · have hs := W.semiForm_spec hm A
    rw [W.canForm_eq T h hc hm (T.inv_mem _ hs.1) (equiv_invRev (W.equiv_semiForm hc hm A)),
      W.win_inv _ hs.1]
    rfl

end WinnerSystem

end MathlibExt.GroupTheory.FreeBurnside.Internal.Data
