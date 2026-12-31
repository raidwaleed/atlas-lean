/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.EndAlgebra
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sizes of almost invariant sets
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

universe u v

variable {G : Type u} [Group G]

/- Edges with two generalized endpoints, given by ultrafilters on the group. The group permutes
the edges and an almost invariant set separates the endpoints of only finitely many edges. -/
structure EdgeSystem (G : Type u) [Group G] where
  /- The edges. -/
  E : Type v
  [act : MulAction G E]
  /- The first endpoint of an edge. -/
  src : E → Ultrafilter G
  /- The second endpoint of an edge. -/
  tgt : E → Ultrafilter G
  src_smul : ∀ (g : G) (e : E) (A : Set G), AlmostInvariant A →
    (A ∈ src (g • e) ↔ (fun x => g * x) ⁻¹' A ∈ src e)
  tgt_smul : ∀ (g : G) (e : E) (A : Set G), AlmostInvariant A →
    (A ∈ tgt (g • e) ↔ (fun x => g * x) ⁻¹' A ∈ tgt e)
  finite : ∀ A : Set G, AlmostInvariant A → {e | ¬ (A ∈ src e ↔ A ∈ tgt e)}.Finite

attribute [instance] EdgeSystem.act

namespace EdgeSystem

variable (S : EdgeSystem.{u, v} G)

/- The edges whose endpoints are separated by a set. -/
def cut (A : Set G) : Set S.E := {e | ¬ (A ∈ S.src e ↔ A ∈ S.tgt e)}

/- The edges with both endpoints in `A` which are separated by `B`. -/
def inner (A B : Set G) : Set S.E := {e | A ∈ S.src e ∧ A ∈ S.tgt e ∧ e ∈ S.cut B}

/- The number of edges separated by a set. -/
noncomputable def size (A : Set G) : ℕ := (S.cut A).ncard

variable {S} {A B C : Set G}

/- The edges of `B` inside `A` are edges separated by `B`. -/
private theorem inner_subset : S.inner A B ⊆ S.cut B := fun _ h => h.2.2

/- A set and its complement separate the same edges. -/
theorem cut_compl : S.cut Aᶜ = S.cut A := by
  ext e
  simp only [cut, Set.mem_ofPred_eq, Ultrafilter.compl_mem_iff_notMem]
  tauto

/- A set and its complement have the same edges inside `A`. -/
theorem inner_compl : S.inner A Bᶜ = S.inner A B := by
  simp only [inner, cut_compl]

/- A set and its complement have the same size. -/
theorem size_compl : S.size Aᶜ = S.size A := by rw [size, cut_compl, size]

omit [Group G] in
private theorem inter_mem {U : Ultrafilter G} : A ∩ B ∈ U ↔ A ∈ U ∧ B ∈ U :=
  Filter.inter_mem_iff (f := (U : Filter G))

private theorem ncard_add_le {E : Type*} {X Y Z W : Set E} (hZ : Z.Finite) (hW : W.Finite)
    (h₁ : X ∪ Y ⊆ Z ∪ W) (h₂ : X ∩ Y ⊆ Z ∩ W) :
    X.ncard + Y.ncard ≤ Z.ncard + W.ncard := by
  have hf := hZ.union hW
  have hX : X.Finite := hf.subset (Set.subset_union_left.trans h₁)
  have hY : Y.Finite := hf.subset (Set.subset_union_right.trans h₁)
  rw [← Set.ncard_union_add_ncard_inter X Y hX hY, ← Set.ncard_union_add_ncard_inter Z W hZ hW]
  exact add_le_add (Set.ncard_le_ncard h₁ hf) (Set.ncard_le_ncard h₂ (hZ.inter_of_left W))

/- An almost invariant set separates finitely many edges. -/
theorem cut_finite (hA : AlmostInvariant A) : (S.cut A).Finite := S.finite A hA

/- An almost invariant set has finitely many edges inside another set. -/
theorem inner_finite (hB : AlmostInvariant B) : (S.inner A B).Finite :=
  (cut_finite hB).subset inner_subset

/- Submodularity. -/
theorem size_inter_add_size_union (hA : AlmostInvariant A) (hB : AlmostInvariant B) :
    S.size (A ∩ B) + S.size (A ∪ B) ≤ S.size A + S.size B := by
  refine ncard_add_le (cut_finite hA) (cut_finite hB) ?_ ?_ <;> intro e <;>
    simp only [cut, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Ultrafilter.union_mem_iff, inter_mem] <;> tauto

/- Both parts of `A` cut out by `B` together cost at most the size of `A` and twice the number
of edges of `B` inside `A`. -/
theorem size_inter_add_size_inter_compl (hA : AlmostInvariant A) (hB : AlmostInvariant B) :
    S.size (A ∩ B) + S.size (A ∩ Bᶜ) ≤ S.size A + 2 * (S.inner A B).ncard := by
  have hI := inner_finite (S := S) (A := A) hB
  have h := ncard_add_le (X := S.cut (A ∩ B)) (Y := S.cut (A ∩ Bᶜ))
    (Z := S.cut A ∪ S.inner A B) (W := S.inner A B) ((cut_finite hA).union hI) hI
    (by
      intro e
      simp only [cut, inner, Set.mem_union, Set.mem_ofPred_eq, inter_mem,
        Ultrafilter.compl_mem_iff_notMem]
      tauto)
    (by
      intro e
      simp only [cut, inner, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, inter_mem,
        Ultrafilter.compl_mem_iff_notMem]
      tauto)
  have h' := Set.ncard_union_le (S.cut A) (S.inner A B)
  unfold size
  omega

/- Two disjoint parts of `A` cut out by `B` and `C` together cost at most the size of `A` and
the numbers of edges of `B` and of `C` inside `A`. -/
theorem size_inter_diff_add (hA : AlmostInvariant A) (hB : AlmostInvariant B)
    (hC : AlmostInvariant C) :
    S.size (A ∩ (B ∩ Cᶜ)) + S.size (A ∩ (C ∩ Bᶜ)) ≤
      S.size A + ((S.inner A B).ncard + (S.inner A C).ncard) := by
  have hI := inner_finite (S := S) (A := A) hB
  have hJ := inner_finite (S := S) (A := A) hC
  have h := ncard_add_le (X := S.cut (A ∩ (B ∩ Cᶜ))) (Y := S.cut (A ∩ (C ∩ Bᶜ)))
    (Z := S.cut A ∪ (S.inner A B ∪ S.inner A C)) (W := S.inner A B ∩ S.inner A C)
    ((cut_finite hA).union (hI.union hJ)) (hI.inter_of_left _)
    (by
      intro e
      simp only [cut, inner, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, inter_mem,
        Ultrafilter.compl_mem_iff_notMem]
      tauto)
    (by
      intro e
      simp only [cut, inner, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, inter_mem,
        Ultrafilter.compl_mem_iff_notMem]
      tauto)
  have h' := Set.ncard_union_le (S.cut A) (S.inner A B ∪ S.inner A C)
  have h'' := Set.ncard_union_add_ncard_inter (S.inner A B) (S.inner A C) hI hJ
  unfold size
  omega

/- Edges of `C` inside two disjoint sets are different. -/
theorem ncard_inner_add_le (hC : AlmostInvariant C) (h : A ∩ B = ∅) :
    (S.inner A C).ncard + (S.inner B C).ncard ≤ S.size C := by
  rw [← Set.ncard_union_eq _ (inner_finite hC) (inner_finite hC)]
  · exact Set.ncard_le_ncard (Set.union_subset inner_subset inner_subset) (cut_finite hC)
  rw [Set.disjoint_left]
  intro e h₁ h₂
  have h₃ : A ∩ B ∈ S.src e := inter_mem.mpr ⟨h₁.1, h₂.1⟩
  rw [h] at h₃
  exact Ultrafilter.empty_notMem h₃

/- The edges of a set inside `A` are among those inside a larger set. -/
theorem inner_mono (h : A ⊆ B) : S.inner A C ⊆ S.inner B C := fun _ he =>
  ⟨Filter.mem_of_superset he.1 h, Filter.mem_of_superset he.2.1 h, he.2.2⟩

/- Translations preserve cuts. -/
theorem mem_cut_smul (hA : AlmostInvariant A) (g : G) (e : S.E) :
    g • e ∈ S.cut ((fun x => g⁻¹ * x) ⁻¹' A) ↔ e ∈ S.cut A := by
  have h : (fun x => g * x) ⁻¹' ((fun x => g⁻¹ * x) ⁻¹' A) = A := by ext x; simp
  simp only [cut, Set.mem_ofPred_eq]
  rw [S.src_smul g e _ (hA.translate g), S.tgt_smul g e _ (hA.translate g), h]

/- Translations preserve the edges of a set inside another one. -/
private theorem mem_inner_smul (hA : AlmostInvariant A) (hB : AlmostInvariant B) (g : G) (e : S.E) :
    g • e ∈ S.inner ((fun x => g⁻¹ * x) ⁻¹' A) ((fun x => g⁻¹ * x) ⁻¹' B) ↔ e ∈ S.inner A B := by
  have h : (fun x => g * x) ⁻¹' ((fun x => g⁻¹ * x) ⁻¹' A) = A := by ext x; simp
  have h' := mem_cut_smul hB g e
  simp only [inner, Set.mem_ofPred_eq]
  rw [S.src_smul g e _ (hA.translate g), S.tgt_smul g e _ (hA.translate g), h, h']

private theorem ncard_smul {E : Type*} [MulAction G E] (g : G) {X Y : Set E}
    (h : ∀ e, g • e ∈ Y ↔ e ∈ X) : Y.ncard = X.ncard := by
  have he : Y = (fun e => g • e) '' X := by
    ext e
    constructor
    · intro he
      exact ⟨g⁻¹ • e, (h _).mp (by rwa [smul_inv_smul]), smul_inv_smul _ _⟩
    · rintro ⟨e, he, rfl⟩
      exact (h _).mpr he
  rw [he, Set.ncard_image_of_injective _ (MulAction.injective g)]

/- Translations preserve the size. -/
theorem size_translate (hA : AlmostInvariant A) (g : G) :
    S.size ((fun x => g⁻¹ * x) ⁻¹' A) = S.size A := ncard_smul g (mem_cut_smul hA g)

/- Translations preserve the number of edges of a set inside another one. -/
theorem ncard_inner_translate (hA : AlmostInvariant A) (hB : AlmostInvariant B) (g : G) :
    (S.inner ((fun x => g⁻¹ * x) ⁻¹' A) ((fun x => g⁻¹ * x) ⁻¹' B)).ncard =
      (S.inner A B).ncard := ncard_smul g (mem_inner_smul hA hB g)

variable (S) in
/- The minimal size of a representative of a class. -/
noncomputable def level (a : EndAlg G) : ℕ :=
  sInf {n | ∃ A hA, EndAlg.mk A hA = a ∧ S.size A = n}

/- The minimal size of a class is at most the size of each representative. -/
theorem level_le (hA : AlmostInvariant A) : S.level (EndAlg.mk A hA) ≤ S.size A :=
  Nat.sInf_le ⟨A, hA, rfl, rfl⟩

/- Every class has a representative of minimal size. -/
theorem exists_level_eq (S : EdgeSystem.{u, v} G) (a : EndAlg G) :
    ∃ A hA, EndAlg.mk A hA = a ∧ S.size A = S.level a := by
  obtain ⟨A, hA, h⟩ := EndAlg.exists_rep a
  exact Nat.sInf_mem (s := {n | ∃ A hA, EndAlg.mk A hA = a ∧ S.size A = n}) ⟨_, A, hA, h, rfl⟩

/- A class and its complement have the same minimal size. -/
theorem level_compl (a : EndAlg G) : S.level aᶜ = S.level a := by
  have le (a : EndAlg G) : S.level aᶜ ≤ S.level a := by
    obtain ⟨A, hA, rfl, h⟩ := S.exists_level_eq a
    rw [← h, ← size_compl, EndAlg.compl_mk]
    exact level_le _
  exact (le a).antisymm (by simpa using le aᶜ)

/- Translations preserve the minimal size. -/
theorem level_smul (g : G) (a : EndAlg G) : S.level (g • a) = S.level a := by
  have le (g : G) (a : EndAlg G) : S.level (g • a) ≤ S.level a := by
    obtain ⟨A, hA, rfl, h⟩ := S.exists_level_eq a
    rw [← h, ← size_translate hA g, EndAlg.smul_mk]
    exact level_le _
  exact (le g a).antisymm (by simpa using le g⁻¹ (g • a))

/- Submodularity of the minimal size. -/
theorem level_inf_add_level_sup (a b : EndAlg G) :
    S.level (a ⊓ b) + S.level (a ⊔ b) ≤ S.level a + S.level b := by
  obtain ⟨A, hA, rfl, h⟩ := S.exists_level_eq a
  obtain ⟨B, hB, rfl, h'⟩ := S.exists_level_eq b
  rw [← h, ← h', EndAlg.mk_inf_mk, EndAlg.mk_sup_mk]
  exact (add_le_add (level_le _) (level_le _)).trans (size_inter_add_size_union hA hB)

end EdgeSystem

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
