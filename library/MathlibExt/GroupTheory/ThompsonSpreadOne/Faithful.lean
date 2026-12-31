/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.ThompsonSpreadOne.TreeAction
import MathlibExt.GroupTheory.HigmanInfiniteSimple.Codes
import MathlibExt.GroupTheory.HigmanInfiniteSimple.Families
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Faithfulness of ordered tree-pair diagrams

A diagram carries both a word in the two-generator presentation and an action on its leaf
cones. Splitting matching carets leaves the word unchanged, so common refinement multiplies
these certificates. A word acting trivially has the same source and target tree.
-/

@[expose] public noncomputable section
namespace ThompsonSpreadOne

open ThompsonV ThompsonV.PrefixTree ThompsonV.Cantor CannonFloydParry
open MathlibExt.GroupTheory.ThompsonGroupHowsonKourovka19Problem40Wanted
open scoped commutatorElement

private abbrev s : ThompsonGroupF := PresentedGroup.of 0
private abbrev b : ThompsonGroupF := PresentedGroup.of 1
private abbrev gen : Gens ThompsonGroupF := ⟨s⁻¹, b⁻¹, 1, 1, 1, 1⟩
private abbrev phi := Phi0 gen

private theorem base_commute (n : ℕ) (hn : n = 1 ∨ n = 2) :
    Commute (s * b⁻¹) (s⁻¹ ^ n * b * s ^ n) := by
  let S := FreeGroup.of (0 : Fin 2)
  let B := FreeGroup.of (1 : Fin 2)
  have hrel : ⁅S * B⁻¹, S⁻¹ ^ n * B * S ^ n⁆ ∈ thompsonRelators := by
    rcases hn with rfl | rfl <;> simp [S, B, commutatorElement_def, thompsonRelators]
  have he := PresentedGroup.one_of_mem hrel
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at he
  simpa only [S, B, s, b, PresentedGroup.of, map_mul, map_inv, map_pow] using he

private theorem split_phi (T : PrefixTree) {i : ℕ} (hi : i < T.size) :
    phi (T.split i) = phi T * gen.E T.size i := by
  apply Phi0_split (gen.rotation_relations_of_commute _ _) _ _ hi
  · simpa [gen, Gens.x, Gens.shiftSeq, mul_assoc] using (base_commute 1 (Or.inl rfl)).inv_right
  · simpa [gen, Gens.x, Gens.shiftSeq, pow_two, mul_assoc] using
      (base_commute 2 (Or.inr rfl)).inv_right

private structure Diagram (g : ThompsonGroupF) (A B : PrefixTree) : Prop where
  branches : TreeRule (treeAction g) A B
  word : g = phi B * (phi A)⁻¹

private theorem Diagram.inv {g : ThompsonGroupF} {A B : PrefixTree} (h : Diagram g A B) :
    Diagram g⁻¹ B A := by
  constructor
  · rw [map_inv]
    exact List.Forall₂.flip (h.branches.imp fun _ _ hr => hr.inv)
  · rw [h.word]; simp

private theorem Diagram.mul {g h : ThompsonGroupF} {A B C : PrefixTree}
    (d : Diagram g B C) (e : Diagram h A B) : Diagram (g*h) A C := by
  constructor
  · rw [map_mul]; exact d.branches.mul e.branches
  · rw [d.word, e.word]; group

private theorem Diagram.split {g : ThompsonGroupF} {A B : PrefixTree} (h : Diagram g A B)
    {i : ℕ} (hi : i < A.size) : Diagram g (A.split i) (B.split i) := by
  refine ⟨h.branches.split hi, ?_⟩
  rw [split_phi A hi, split_phi B (h.branches.size_eq ▸ hi), h.branches.size_eq]
  simpa [mul_assoc] using h.word

private theorem Diagram.refine {g : ThompsonGroupF} {A B U : PrefixTree} (h : Diagram g A B)
    (hu : SplitReach A U) : ∃ V, Diagram g U V := by
  induction hu with
  | refl => exact ⟨B, h⟩
  | step _ i hi ih => obtain ⟨V, hv⟩ := ih; exact ⟨V.split i, hv.split hi⟩

private def represented : Subgroup ThompsonGroupF where
  carrier := {g | ∃ A B, Diagram g A B}
  one_mem' := ⟨leaf, leaf, by simp [TreeRule.one, Diagram.mk]⟩
  inv_mem' := by rintro g ⟨A, B, h⟩; exact ⟨B, A, h.inv⟩
  mul_mem' := by
    rintro f g ⟨A, B, hf⟩ ⟨C, D, hg⟩
    obtain ⟨T, hT⟩ := hf.refine (.of_refines (join_refines_left A D))
    obtain ⟨S, hS⟩ := hg.inv.refine (.of_refines (join_refines_right A D))
    exact ⟨S, T, hT.mul (by simpa using hS.inv)⟩

private theorem all_represented (g : ThompsonGroupF) : g ∈ represented := by
  apply PresentedGroup.generated_by _ represented _ g
  intro i
  fin_cases i
  · refine ⟨vine 2, (vine 1).split 0, ?_, ?_⟩
    · have hr := treeRule_E (g := modelGens) (φ := MonoidHom.id _) rfl (k := 2) (j := 0)
        (by decide)
      simpa [treeAction, liftPair_of, Gens.E, Gens.x, Gens.shiftSeq] using hr
    · rw [split_phi _ (by decide)]
      simp only [phi, Phi0_vine]
      simp [Gens.E, Gens.x, Gens.shiftSeq, s]
  · refine ⟨vine 3, (vine 2).split 1, ?_, ?_⟩
    · have hr := treeRule_E (g := modelGens) (φ := MonoidHom.id _) rfl (k := 3) (j := 1)
        (by decide)
      simpa [treeAction, liftPair_of, Gens.E, Gens.x, Gens.shiftSeq] using hr
    · rw [split_phi _ (by decide)]
      simp only [phi, Phi0_vine]
      simp [Gens.E, Gens.x, Gens.shiftSeq, b]

/-- A word in the finite presentation acting trivially on binary sequences is the identity. -/
theorem treeAction_injective : Function.Injective treeAction := by
  apply treeAction.ker_eq_bot_iff.mp
  apply bot_unique
  intro g hg
  obtain ⟨A, B, h⟩ := all_represented g
  have hb := h.branches
  rw [MonoidHom.mem_ker.mp hg] at hb
  have hl : A.leaves = B.leaves := by
    rw [← List.forall₂_eq_eq_eq]
    exact hb.imp fun w v hr => rule_unique (f := (1 : Equiv.Perm Cantor)) (fun _ => rfl) hr
  have he : A = B := PrefixTree.eq_of_perm (by rw [hl])
  simpa [he] using h.word

/-- The existing finite presentation is isomorphic to the group of ordered tree pairs. -/
def treeEquiv : ThompsonGroupF ≃* treeGroup :=
  (MonoidHom.ofInjective treeAction_injective).trans (MulEquiv.subgroupCongr range_treeAction)

end ThompsonSpreadOne
