/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.CutSize
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Group.Pointwise.Set.Finite

/-!
# Finiteness of crossings of almost invariant sets
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {G : Type u} [Group G]

open EndAlg

/- The points of a set and of its complement which a generator moves across. -/
def frontierPoints (T : Set G) (A : Set G) : Set G := {x | ∃ s ∈ T, ¬ (x ∈ A ↔ x * s ∈ A)}

/- For finite `T`, an almost invariant set has only finitely many `T`-frontier points. -/
theorem frontierPoints_finite {T : Set G} (hT : T.Finite) {A : Set G} (hA : AlmostInvariant A) :
    (frontierPoints T A).Finite := by
  refine (hT.biUnion fun s _ => hA.symmDiff_finite s).subset ?_
  rintro x ⟨s, hs, hx⟩
  refine Set.mem_biUnion hs ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  tauto

/- A finite set of group elements is contained in a finite connected set. -/
private theorem exists_finite_connected {T : Set G} (hT : ∀ s ∈ T, s⁻¹ ∈ T)
    (hgen : Subgroup.closure T = ⊤) {F : Set G} (hF : F.Finite) :
    ∃ K : Set G, K.Finite ∧ F ⊆ K ∧ 1 ∈ K ∧
      ∀ Y : Set G, (∀ x ∈ K, x ∉ frontierPoints T Y) → ∀ x ∈ K, x ∈ Y ↔ 1 ∈ Y := by
  have one (x : G) : ∃ K : Set G, K.Finite ∧ x ∈ K ∧
      ∀ Y : Set G, (∀ x ∈ K, x ∉ frontierPoints T Y) → ∀ x ∈ K, x ∈ Y ↔ 1 ∈ Y := by
    have hx : x ∈ Subgroup.closure T := by rw [hgen]; trivial
    have step (x s : G) (hs : s ∈ T) (h : ∃ K : Set G, K.Finite ∧ x ∈ K ∧
        ∀ Y : Set G, (∀ x ∈ K, x ∉ frontierPoints T Y) → ∀ x ∈ K, x ∈ Y ↔ 1 ∈ Y) :
        ∃ K : Set G, K.Finite ∧ x * s ∈ K ∧
          ∀ Y : Set G, (∀ x ∈ K, x ∉ frontierPoints T Y) → ∀ x ∈ K, x ∈ Y ↔ 1 ∈ Y := by
      obtain ⟨K, hK, hxK, h⟩ := h
      refine ⟨insert (x * s) K, hK.insert _, Or.inl rfl, fun Y hY => ?_⟩
      have h' := h Y fun y hy => hY y (Or.inr hy)
      rintro y (rfl | hy)
      · rw [← h' x hxK]
        by_contra hne
        exact hY x (Or.inr hxK) ⟨s, hs, fun h => hne h.symm⟩
      · exact h' y hy
    induction hx using Subgroup.closure_induction_right with
    | one => exact ⟨{1}, Set.finite_singleton _, rfl, fun Y _ y hy => by
        rw [Set.mem_singleton_iff.mp hy]⟩
    | mul_right x _ y hy ih => exact step x y hy ih
    | mul_inv_cancel x _ y hy ih => exact step x y⁻¹ (hT y hy) ih
  choose K hK hmem hconn using one
  refine ⟨insert 1 (⋃ x ∈ F, K x), (hF.biUnion fun x _ => hK x).insert _, ?_, Or.inl rfl, ?_⟩
  · exact fun x hx => Or.inr (Set.mem_biUnion hx (hmem x))
  · rintro Y hY y (rfl | hy)
    · exact Iff.rfl
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp hy
    exact hconn x Y (fun z hz => hY z (Or.inr (Set.mem_biUnion hx hz))) y hy

/- For a symmetric generating set `T`, the sets `A` and `B` cover the group if `1 ∈ A` and
each set contains the `T`-frontier of the other. -/
theorem mem_or_mem_of_frontierPoints {T : Set G} (hT : ∀ s ∈ T, s⁻¹ ∈ T)
    (hgen : Subgroup.closure T = ⊤) {A B : Set G} (hA : ∀ x ∈ frontierPoints T A, x ∈ B)
    (hB : ∀ x ∈ frontierPoints T B, x ∈ A) (h₁ : (1 : G) ∈ A) (x : G) : x ∈ A ∨ x ∈ B := by
  by_contra hx
  have step (x s : G) (hs : s ∈ T) (h : ¬ (x ∈ A ∨ x ∈ B)) : ¬ (x * s ∈ A ∨ x * s ∈ B) := by
    rintro (h' | h')
    · exact h (Or.inr (hA x ⟨s, hs, fun e => h (Or.inl (e.mpr h'))⟩))
    · exact h (Or.inl (hB x ⟨s, hs, fun e => h (Or.inr (e.mpr h'))⟩))
  have all (g : G) : ¬ (x * g ∈ A ∨ x * g ∈ B) := by
    have hg : g ∈ Subgroup.closure T := by rw [hgen]; trivial
    induction hg using Subgroup.closure_induction_right with
    | one => simpa using hx
    | mul_right g _ y hy ih => rw [← mul_assoc]; exact step _ y hy ih
    | mul_inv_cancel g _ y hy ih => rw [← mul_assoc]; exact step _ y⁻¹ (hT y hy) ih
  exact all x⁻¹ (Or.inl (by rwa [mul_inv_cancel]))

/- A set and its complement have the same frontier points. -/
theorem frontierPoints_compl (T A : Set G) : frontierPoints T Aᶜ = frontierPoints T A := by
  ext x
  simp only [frontierPoints, Set.mem_ofPred_eq, Set.mem_compl_iff, not_iff_not]

/- Translations preserve frontier points. -/
theorem mem_frontierPoints_preimage {T A : Set G} (g x : G) :
    x ∈ frontierPoints T ((fun y => g * y) ⁻¹' A) ↔ g * x ∈ frontierPoints T A := by
  simp only [frontierPoints, Set.mem_ofPred_eq, Set.mem_preimage, mul_assoc]

/- A finite symmetric generating set of a finitely generated group. -/
theorem exists_symmetric_generators (G : Type u) [Group G] [Group.FG G] :
    ∃ T : Set G, T.Finite ∧ (∀ s ∈ T, s⁻¹ ∈ T) ∧ Subgroup.closure T = ⊤ := by
  obtain ⟨T, hgen, hfin⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  refine ⟨T ∪ (fun x => x⁻¹) ⁻¹' T, hfin.union (hfin.preimage inv_injective.injOn), ?_,
    top_unique (hgen ▸ Subgroup.closure_mono Set.subset_union_left)⟩
  rintro s (hs | hs)
  · exact Or.inr (by simpa using hs)
  · exact Or.inl hs

/- Only finitely many translates cross a given almost invariant set. -/
private theorem finite_crossing_sets [Group.FG G] {A B : Set G} (hA : AlmostInvariant A)
    (hB : AlmostInvariant B) :
    {g : G | ¬ ((fun x => g⁻¹ * x) ⁻¹' A ⊆ B ∨ (fun x => g⁻¹ * x) ⁻¹' A ⊆ Bᶜ ∨
      ((fun x => g⁻¹ * x) ⁻¹' A)ᶜ ⊆ B ∨ ((fun x => g⁻¹ * x) ⁻¹' A)ᶜ ⊆ Bᶜ)}.Finite := by
  obtain ⟨T, hfin, hT, hgen⟩ := exists_symmetric_generators G
  obtain ⟨K, hK, hsub, h₁, hconn⟩ := exists_finite_connected hT hgen
    ((frontierPoints_finite hfin hA).union (frontierPoints_finite hfin hB))
  refine ((hK.prod hK).image fun p : G × G => p.2 * p.1⁻¹).subset ?_
  intro g hg
  by_contra hno
  have hno' : ∀ x ∈ K, g * x ∉ K := fun x hx hx' => hno ⟨(x, g * x), ⟨hx, hx'⟩, by simp⟩
  apply hg
  have e₁ : ∀ x ∈ K, x ∈ (fun x => g⁻¹ * x) ⁻¹' A ↔ 1 ∈ (fun x => g⁻¹ * x) ⁻¹' A := by
    refine hconn _ fun x hx hx' => ?_
    rw [mem_frontierPoints_preimage] at hx'
    exact hno' _ (hsub (Or.inl hx')) (by simpa using hx)
  have e₂ : ∀ x ∈ K, x ∈ (fun x => g * x) ⁻¹' B ↔ 1 ∈ (fun x => g * x) ⁻¹' B := by
    refine hconn _ fun x hx hx' => ?_
    rw [mem_frontierPoints_preimage] at hx'
    exact hno' _ hx (hsub (Or.inr hx'))
  have f₁ : ∀ x ∈ frontierPoints T ((fun x => g⁻¹ * x) ⁻¹' A), x ∈ B ↔ g ∈ B := by
    intro x hx
    rw [mem_frontierPoints_preimage] at hx
    simpa using e₂ _ (hsub (Or.inl hx))
  have f₂ : ∀ x ∈ frontierPoints T B,
      x ∈ (fun x => g⁻¹ * x) ⁻¹' A ↔ 1 ∈ (fun x => g⁻¹ * x) ⁻¹' A :=
    fun x hx => e₁ x (hsub (Or.inr hx))
  have cover {P Q : Set G} (hPQ : ∀ x ∈ frontierPoints T P, x ∈ Q)
      (hQP : ∀ x ∈ frontierPoints T Q, x ∈ P) (h : (1 : G) ∈ P) : Pᶜ ⊆ Q := fun x h₁ =>
    (mem_or_mem_of_frontierPoints hT hgen hPQ hQP h x).resolve_left h₁
  by_cases c₁ : (1 : G) ∈ (fun x => g⁻¹ * x) ⁻¹' A <;> by_cases c₂ : g ∈ B
  · exact Or.inr (Or.inr (Or.inl (cover (fun x hx => (f₁ x hx).mpr c₂)
      (fun x hx => (f₂ x hx).mpr c₁) c₁)))
  · refine Or.inr (Or.inr (Or.inr (cover
      (fun x hx => fun h => c₂ ((f₁ x hx).mp h)) (fun x hx => ?_) c₁)))
    rw [frontierPoints_compl] at hx
    exact (f₂ x hx).mpr c₁
  · have := cover (P := ((fun x => g⁻¹ * x) ⁻¹' A)ᶜ) (Q := B)
      (fun x hx => by rw [frontierPoints_compl] at hx; exact (f₁ x hx).mpr c₂)
      (fun x hx => fun h => c₁ ((f₂ x hx).mp h)) c₁
    rw [compl_compl] at this
    exact Or.inl this
  · have := cover (P := ((fun x => g⁻¹ * x) ⁻¹' A)ᶜ) (Q := Bᶜ)
      (fun x hx => by rw [frontierPoints_compl] at hx; exact fun h => c₂ ((f₁ x hx).mp h))
      (fun x hx => by rw [frontierPoints_compl] at hx; exact fun h => c₁ ((f₂ x hx).mp h)) c₁
    rw [compl_compl] at this
    exact Or.inr (Or.inl this)

/- In a finitely generated group, only finitely many translates of a class cross a given class. -/
theorem finite_crossing [Group.FG G] (a b : EndAlg G) : {g : G | ¬ Nested (g • a) b}.Finite := by
  obtain ⟨A, hA, rfl⟩ := exists_rep a
  obtain ⟨B, hB, rfl⟩ := exists_rep b
  refine (finite_crossing_sets hA hB).subset fun g hg h => hg ?_
  have le {X Y : Set G} (h : X ⊆ Y) : (X \ Y).Finite := by
    rw [Set.sdiff_eq_empty.mpr h]; exact Set.finite_empty
  rcases h with h | h | h | h
  · exact Or.inl (le h)
  · exact Or.inr (Or.inl (le h))
  · exact Or.inr (Or.inr (Or.inl (le h)))
  · exact Or.inr (Or.inr (Or.inr (le h)))

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
