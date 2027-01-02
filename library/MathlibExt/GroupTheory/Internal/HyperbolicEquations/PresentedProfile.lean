/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.QuotientProfile

/-!
# Assembly steps for finitely presented subgroups
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set Filter

namespace MathlibExt.GroupTheory.Shortening.Internal

open Approx

variable {G : Type*} [Group G] {A : Subgroup G} {M H : Set (Subgroup G)}

private theorem lift_presented [Group.IsFinitelyPresented A] (hd : Detects G) (N : Approx G) :
    Nonempty (N.Lift A) := by
  have h : (MonoidHom.id A).ker.map A.subtype = ⊥ := by rw [MonoidHom.ker_id, Subgroup.map_bot]
  have hfg : RelativeFG ((MonoidHom.id A).ker.map A.subtype) := by
    rw [h]; exact RelativeFG.of_fg ((Subgroup.fg_iff _).mpr ⟨∅, by simp, finite_empty⟩)
  let a : N.Lift ((MonoidHom.id A).ker.map A.subtype) := {
    val := fun _ _ => 1
    mul := by intros; exact (one_mul _).symm
    near := by
      intro g hg
      rw [h, Subgroup.mem_bot] at hg
      subst g; exact N.one.mono fun _ hi => hi.symm }
  have hc : Compatible a a := by
    intro g E he hl _
    rw [h, le_bot_iff] at hl
    exact (he.2.1 (hl.symm ▸ (Subgroup.fg_iff _).mpr ⟨∅, by simp, finite_empty⟩)).elim
  obtain ⟨c, -⟩ := extend_quotient (q := MonoidHom.id A) hd Function.surjective_id hfg a hc
  exact ⟨c⟩

-- Under `Detects G`, a finite family of finitely generated subgroups of a finitely presented
-- subgroup whose abelian subgroups are finitely generated gives an assembly step.
theorem step_presented [Group.IsFinitelyPresented A] (hd : Detects G)
    (hab : ∀ E ≤ A, Approx.IsAbelian E → E.FG) (hf : M.Finite)
    (hm : ∀ B ∈ M, B ≤ A ∧ B.FG) : Step A M := by
  refine ⟨hf, fun B hb => (hm B hb).1, fun B hb => RelativeFG.of_fg (hm B hb).2,
    fun E he hE => (he.2.1 (hab E hE he.1)).elim, fun N a _ => ?_⟩
  obtain ⟨c⟩ := lift_presented (A := A) hd N
  refine ⟨c, fun B => ?_⟩
  obtain ⟨hle, hfg⟩ := hm _ B.2
  obtain ⟨S, hs, hS⟩ := (Subgroup.fg_iff _).mp hfg
  have hh : FiniteOver B.val ⊥ := ⟨S, hS, by rw [Subgroup.closure_union, Subgroup.closure_eq,
    sup_bot_eq, hs]⟩
  refine hh.agree hle c (a B) (Eventually.of_forall fun i x hx => ?_)
  rw [Subgroup.mem_bot.mp hx, c.one, (a B).one]

end MathlibExt.GroupTheory.Shortening.Internal
