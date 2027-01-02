/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.KernelSteps

/-!
# Assembly for subgroups of an extension with a small quotient
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Filter Set

namespace MathlibExt.GroupTheory.Shortening.Internal

open Approx

variable {G Q T : Type*} [Group G] [Group Q] {A B K : Subgroup G}
  {M H : Set (Subgroup G)} {q : A →* Q}

-- Images of groups generated over a subgroup need only the images of the extra generators.
theorem _root_.MathlibExt.GroupTheory.TreeAction.Internal.FiniteOver.images
    (h : FiniteOver B K) (p : G →* Q) :
    FiniteOver (B.map p) (K.map p) := by
  obtain ⟨S, hf, rfl⟩ := h
  exact ⟨_, hf.image p, by rw [MonoidHom.map_closure, image_union]; rfl⟩

-- The kernel on a subgroup is the intersection with the original kernel.
private theorem restricted_kernel (q : A →* Q) (h : B ≤ A) :
    (q.comp (Subgroup.inclusion h)).ker.map B.subtype = B ⊓ q.ker.map A.subtype := by
  apply le_antisymm (le_inf (Subgroup.map_subtype_le _) (by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨Subgroup.inclusion h x, hx, rfl⟩))
  rintro g ⟨hg, x, hx, rfl⟩
  exact ⟨⟨x.val, hg⟩, hx, rfl⟩

private theorem step_quotient (hd : Detects G) (hq : Function.Surjective q)
    [Group.IsFinitelyPresented Q] (hg : ∀ E : Subgroup Q, E.FG)
    (hk : RelativeFG (q.ker.map A.subtype)) (hm : q.ker.map A.subtype ∈ M) (hf : M.Finite)
    (hle : ∀ B ∈ M, q.ker.map A.subtype ≤ B ∧ B ≤ A) : Step A M := by
  refine step_of_kernel hd hk hm hf hle ?_ (fun _ _ => extend_quotient hd hq hk _)
  intro B hB
  have hh := (finiteOver_of_map (B := B.subgroupOf A) q (hg _)).images A.subtype
  rw [Subgroup.map_inf _ _ _ A.subtype_injective, Subgroup.map_subgroupOf_eq_of_le hB] at hh
  exact hh

-- Subgroups of the kernel supply hereditary assembly when quotient subgroups are finitely
-- presented and finitely generated.
private theorem hereditary_quotient (hd : Detects G) (q : A →* Q)
    (hg : ∀ E : Subgroup Q, E.FG) (hp : ∀ E : Subgroup Q, Group.IsFinitelyPresented E)
    (hk : ∀ E ≤ q.ker.map A.subtype, RelativeFG E ∧ E ∈ H) : Hereditary A H := by
  intro B hB _
  let t := q.comp (Subgroup.inclusion hB)
  let p := t.rangeRestrict
  have he : p.ker.map B.subtype ≤ q.ker.map A.subtype := by
    rw [show p.ker = t.ker from t.ker_rangeRestrict, restricted_kernel]; exact inf_le_right
  have : Group.IsFinitelyPresented t.range := hp _
  have hf (F : Subgroup t.range) : F.FG := by
    let e := F.equivMapOfInjective t.range.subtype t.range.subtype_injective
    have := (Group.fg_iff_subgroup_fg _).mpr (hg (F.map t.range.subtype))
    exact (Group.fg_iff_subgroup_fg _).mp (Group.fg_of_surjective (f := e.symm.toMonoidHom)
      e.symm.surjective)
  obtain ⟨hfg, hh⟩ := hk _ he
  refine ⟨{p.ker.map B.subtype}, step_quotient hd t.rangeRestrict_surjective hf hfg
    (mem_singleton _) (finite_singleton _) ?_, singleton_subset_iff.mpr hh⟩
  rintro _ h
  rw [mem_singleton_iff.mp h]
  exact ⟨le_rfl, Subgroup.map_subtype_le _⟩

-- Assume `Detects G` and a surjection from `A` to a finitely presented group whose subgroups are
-- finitely generated and finitely presented. Suppose every subgroup of the kernel is relatively
-- finitely generated and belongs to `H`. A finite subfamily of `H` between the kernel and `A`,
-- containing the kernel, gives `Profile A H` if each member of `H` contained in `A` lies in a
-- conjugate of a member of that subfamily.
theorem profile_quotient (hd : Detects G) (hq : Function.Surjective q)
    [Group.IsFinitelyPresented Q] (hg : ∀ E : Subgroup Q, E.FG)
    (hp : ∀ E : Subgroup Q, Group.IsFinitelyPresented E)
    (hk : ∀ E ≤ q.ker.map A.subtype, RelativeFG E ∧ E ∈ H)
    (hm : q.ker.map A.subtype ∈ M) (hf : M.Finite) (hh : M ⊆ H)
    (hle : ∀ B ∈ M, q.ker.map A.subtype ≤ B ∧ B ≤ A)
    (hc : ∀ E ∈ H, E ≤ A → ∃ C ∈ M, ∃ g : G, E ≤ C.map (MulAut.conj g).toMonoidHom) :
    Profile A H :=
  ⟨⟨M, step_quotient hd hq hg (hk _ le_rfl).1 hm hf hle, hh, hc⟩,
    hereditary_quotient hd q hg hp hk⟩

-- Any elliptic subgroup admits hereditary assembly relative to elliptic subgroups.
theorem hereditary_fixed [MulAction G T] (h : A ∈ Elliptic G T) : Hereditary A (Elliptic G T) := by
  obtain ⟨t, ht⟩ := h
  exact fun B hb hf => ⟨{B}, Step.singleton hf, singleton_subset_iff.mpr ⟨t, hb.trans ht⟩⟩

-- A relatively finitely generated elliptic subgroup has a complete step over the elliptic
-- subgroups.
theorem complete_fixed [MulAction G T] (h : A ∈ Elliptic G T) (hf : RelativeFG A) :
    CompleteStep A (Elliptic G T) := by
  refine ⟨{A}, Step.singleton hf, singleton_subset_iff.mpr h,
    fun E _ he => ⟨A, mem_singleton _, 1, ?_⟩⟩
  intro x hx
  exact ⟨x, he hx, by simp⟩

end MathlibExt.GroupTheory.Shortening.Internal
