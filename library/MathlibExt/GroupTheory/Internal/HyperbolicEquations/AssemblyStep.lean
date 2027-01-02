/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.AssemblyCriterion

/-!
# Refinement of assembling families by restriction
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Filter Set

namespace MathlibExt.GroupTheory.Shortening.Internal

open Approx

variable {G : Type*} [Group G] {A B : Subgroup G} {M : Set (Subgroup G)}

-- Generation by a finite set and finitely many abelian subgroups.
def RelativeFG (B : Subgroup G) : Prop :=
  ∃ (S : Set G) (D : Set (Subgroup G)), S.Finite ∧ D.Finite ∧
    (∀ A ∈ D, Approx.IsAbelian A) ∧ Subgroup.closure S ⊔ sSup D = B

-- Finite generation implies relative finite generation.
theorem RelativeFG.of_fg (h : A.FG) : RelativeFG A := by
  obtain ⟨S, hs, hf⟩ := (Subgroup.fg_iff _).mp h
  exact ⟨S, ∅, hf, finite_empty, by simp, by simp [hs]⟩

-- An abelian subgroup is relatively finitely generated.
theorem RelativeFG.of_abelian (h : Approx.IsAbelian A) : RelativeFG A :=
  ⟨∅, {A}, finite_empty, finite_singleton _, by simpa, by simp⟩

-- Relative finite generation is finite generation if every abelian subgroup
-- is finitely generated.
theorem RelativeFG.fg_below (h : RelativeFG A)
    (ha : ∀ E ≤ A, Approx.IsAbelian E → E.FG) : A.FG := by
  obtain ⟨S, D, hs, hf, hab, he⟩ := h
  have h₁ : (Subgroup.closure S).FG := (Subgroup.fg_iff _).mpr ⟨S, rfl, hs⟩
  have h₂ : (sSup D).FG := by
    have : Finite D := hf.to_subtype
    rw [sSup_eq_iSup']
    exact Subgroup.FG.iSup _ fun E => ha _ ((le_sup_of_le_right (le_sSup E.2)).trans he.le)
      (hab _ E.2)
  exact he ▸ h₁.sup h₂

-- Assembly of compatible lifts on the specified ambient subgroup.
def AssemblesAt (A : Subgroup G) (M : Set (Subgroup G)) : Prop :=
  ∀ N : Approx G, ∀ a : ∀ B : M, N.Lift B.val, (∀ B C, Compatible (a B) (a C)) →
    ∃ b : N.Lift A, ∀ B : M, ∀ᶠ i in N.l, ∀ x ∈ B.val, b.val x i = (a B).val x i

-- A finite family of relatively finitely generated marks supporting assembly, with a testable
-- member if `SmallAbelian G` fails.
def Usable (M : Set (Subgroup G)) : Prop :=
  M.Finite ∧ Assembles M ∧ (∀ A ∈ M, RelativeFG A) ∧
    (¬ SmallAbelian G → ∃ A ∈ M, Testable A)

private theorem Usable.basis (h : Usable M) : BasisFamily M := by
  refine ⟨h.1, h.2.1, fun hs A ha => (h.2.2.1 A ha).fg_below fun E _ => hs E, fun hn => ?_⟩
  obtain ⟨A, ha, ht, hfg, -⟩ := h.2.2.2 hn
  exact ⟨A, ha, ht, hfg⟩

-- Families obtained by pulling usable marks back from the quotient.
def GoodOver (K : Subgroup G) [K.Normal] : Set (Set (Subgroup G)) :=
  pullMarks K '' {M | Usable M}

-- The good families admit simultaneous finite refinements.
theorem good_refinable {κ : Type*} [Finite κ] (K : Subgroup (FreeGroup κ)) [K.Normal]
    (hn : ∃ M : Set (Subgroup (FreeGroup κ ⧸ K)), Usable M) :
    Refinable K {H | Allows K (GoodOver K) H} := by
  obtain ⟨M, hm⟩ := hn
  refine refinable_allows ⟨_, M, hm, rfl⟩ ?_
  rintro _ ⟨B, hb, rfl⟩
  exact (Usable.basis hb).alternative

-- An allowed quotient refinement gives an allowed family of preimages.
theorem allows_pull {K : Subgroup G} [K.Normal] {H : Set (Subgroup (G ⧸ K))}
    (h : ∀ M, Usable M → ∃ B, Usable B ∧ Below B M ∧ Below B H) :
    Allows K (GoodOver K) (pullMarks K H) := by
  rintro _ ⟨M, hm, rfl⟩
  obtain ⟨B, hb, hM, hH⟩ := h M hm
  exact ⟨_, ⟨B, hb, rfl⟩, refines_pull.mpr hM, refines_pull.mpr hH⟩

end MathlibExt.GroupTheory.Shortening.Internal
