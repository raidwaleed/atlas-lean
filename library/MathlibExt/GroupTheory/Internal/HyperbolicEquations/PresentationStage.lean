/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.ApproximationNet

/-!
# A net of presentations by tables, finite relations and links
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set Filter

namespace MathlibExt.GroupTheory.Shortening.Internal

open Words Approx

variable {F : Type*} [Group F] (K : Subgroup F) [K.Normal] (H : Set (Subgroup F))

namespace Presentation

-- The subgroup and equation requirements for an admissible link.
def Valid (e : Link H) : Prop :=
  e.rel '' e.pairs ⊆ K.comap (Words.read H) ∧
  ∃ a : F, (∀ p ∈ e.pairs, (p.1 : F) * a * (a * p.1)⁻¹ ∈ K) ∧
    ∃ L : Subgroup (F ⧸ K), Testable L ∧ L ≤ e.source.val.map (QuotientGroup.mk' K) ∧
      L.map (MulAut.conj (QuotientGroup.mk' K (Words.read H e.connector))).toMonoidHom ≤
        e.target.val.map (QuotientGroup.mk' K) ∧
      QuotientGroup.mk' K a ∈ L ∧ ¬ IsOfFinOrder (QuotientGroup.mk' K a)

-- A finite choice of relations and links.
abbrev Stage := Finset (K.comap (Words.read H)) × Finset {e : Link H // Valid K H e}

variable {K H}

-- The additional relations at a stage.
def rels (s : Stage K H) : Set (Words H) :=
  (fun w : K.comap (Words.read H) => w.val) '' (s.1 : Set (K.comap (Words.read H)))

-- The links chosen at a stage.
def links (s : Stage K H) : Set (Link H) :=
  Subtype.val '' (s.2 : Set {e : Link H // Valid K H e})

-- The normal subgroup imposed by the stage data.
def kernel (s : Stage K H) : Subgroup (Words H) :=
  Subgroup.normalClosure (tables K H ∪ rels s ∪ ⋃ e ∈ links s, e.rel '' e.pairs)

-- The subgroup imposed by the stage data is normal.
instance instNormalKernel (s : Stage K H) : (kernel s).Normal := Subgroup.normalClosure_normal

private theorem kernel_le (s : Stage K H) : kernel s ≤ K.comap (Words.read H) := by
  refine Subgroup.normalClosure_le_normal (Set.union_subset (Set.union_subset ?_ ?_) ?_)
  · rintro w (⟨-, he⟩ | ⟨A, -, hw⟩)
    · rw [SetLike.mem_coe, Subgroup.mem_comap, he]; exact K.one_mem
    · exact hw
  · rintro w ⟨u, -, rfl⟩; exact u.2
  · intro w hw
    obtain ⟨_, ⟨e, -, rfl⟩, hp⟩ := mem_iUnion₂.mp hw
    exact e.2.1 hp

private theorem valid_of_mem {s : Stage K H} {e : Link H} (he : e ∈ links s) : Valid K H e := by
  obtain ⟨e, -, rfl⟩ := he
  exact e.2

-- A sufficient stage gives a supported presentation.
theorem supported_of_stage {s : Stage K H} (h : K.comap (Words.read H) ≤ kernel s) :
    Supported K H := by
  let D : Linked K H := ⟨rels s, links s, s.1.finite_toSet.image _, s.2.finite_toSet.image _,
    le_antisymm h (kernel_le s)⟩
  choose a ha hb using fun e : D.links => (valid_of_mem (s := s) e.2).2
  refine ⟨D, a, ha, fun e => ?_⟩
  obtain ⟨L, ht, hl⟩ := hb e
  exact ⟨L, ht.2.1, hl⟩

-- If `H` is finite and the quotient has no testable subgroups, a sufficient stage gives a
-- presentation.
theorem presented_of_stage {s : Stage K H} (h : K.comap (Words.read H) ≤ kernel s)
    (hf : H.Finite) (hn : ∀ E : Subgroup (F ⧸ K), ¬ Testable E) : PresentedOver K H := by
  have he : links s = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨_, -, L, ht, -⟩ := (valid_of_mem he).2
    exact hn L ht
  refine ⟨hf, rels s, s.1.finite_toSet.image _, ?_⟩
  have hh := le_antisymm h (kernel_le s)
  simpa only [kernel, he, biUnion_empty, union_empty] using hh

-- The evaluation map to the stage quotient.
abbrev evalAt (s : Stage K H) := QuotientGroup.mk' (kernel s)

-- Table relations hold in every stage quotient.
theorem table {w : Words H} (hw : w ∈ tables K H) (s : Stage K H) : evalAt s w = 1 :=
  (QuotientGroup.eq_one_iff w).mpr (Subgroup.subset_normalClosure (Or.inl (Or.inl hw)))

private theorem eventually_rel {w : Words H} (hw : w ∈ K.comap (Words.read H)) :
    ∀ᶠ s : Stage K H in atTop, evalAt s w = 1 := by
  classical
  filter_upwards [eventually_ge_atTop (({⟨w, hw⟩}, ∅) : Stage K H)] with s hs
  refine (QuotientGroup.eq_one_iff w).mpr (Subgroup.subset_normalClosure (Or.inl (Or.inr ?_)))
  exact ⟨⟨w, hw⟩, hs.1 (Finset.mem_singleton_self _), rfl⟩

-- A valid link is enforced at all sufficiently large stages.
theorem eventually_link {e : Link H} (he : Valid K H e) :
    ∀ᶠ s : Stage K H in atTop, ∀ p ∈ e.pairs, evalAt s (e.rel p) = 1 := by
  classical
  filter_upwards [eventually_ge_atTop ((∅, {⟨e, he⟩}) : Stage K H)] with s hs p hp
  refine (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Or.inr ?_))
  exact mem_iUnion₂.mpr ⟨e, ⟨⟨e, he⟩, hs.2 (Finset.mem_singleton_self _), rfl⟩, p, hp, rfl⟩

-- Equalities in the intended quotient hold eventually at finite stages.
theorem eventually_eq {x y : Words H}
    (h : QuotientGroup.mk' K (Words.read H x) = QuotientGroup.mk' K (Words.read H y)) :
    ∀ᶠ s : Stage K H in atTop, evalAt s x = evalAt s y := by
  have hm : x⁻¹ * y ∈ K.comap (Words.read H) := by
    rw [Subgroup.mem_comap, map_mul, map_inv]; exact QuotientGroup.eq.mp h
  filter_upwards [eventually_rel hm] with s hs
  rwa [map_mul, map_inv, inv_mul_eq_one] at hs

variable (K H)

-- A representative in the original group for each quotient element.
noncomputable def rep (x : F ⧸ K) : F := Function.surjInv (QuotientGroup.mk'_surjective K) x

-- The chosen representative maps to the prescribed quotient element.
theorem rep_eq (x : F ⧸ K) : QuotientGroup.mk' K (rep K x) = x :=
  Function.surjInv_eq (QuotientGroup.mk'_surjective K) x

-- The approximation by the finite stages of the presentation.
noncomputable abbrev net : Approx (F ⧸ K) where
  I := Stage K H
  l := atTop
  ne := by classical exact (inferInstance : (atTop : Filter (Stage K H)).NeBot)
  U s := Words H ⧸ kernel s
  group _ := inferInstance
  rep x s := evalAt s (base H (rep K x))
  mul := by
    intro x y
    have he : QuotientGroup.mk' K (Words.read H (base H (rep K (x * y)))) =
        QuotientGroup.mk' K (Words.read H (base H (rep K x) * base H (rep K y))) := by
      rw [map_mul, read_base, read_base, read_base, map_mul, rep_eq, rep_eq, rep_eq]
    filter_upwards [eventually_eq he] with i hi
    rwa [map_mul] at hi

end Presentation

end MathlibExt.GroupTheory.Shortening.Internal
