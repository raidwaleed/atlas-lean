/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.PresentationSymbols

/-!
# Extracting a supported presentation from the assembly property
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Set Filter

namespace MathlibExt.GroupTheory.Shortening.Internal.Presentation

open Words Approx

variable {F : Type*} [Group F] {K : Subgroup F} [K.Normal] {H : Set (Subgroup F)}

private theorem base_mul (s : Stage K H) (x y : F) :
    evalAt s (base H (x * y)) = evalAt s (base H x) * evalAt s (base H y) := by
  have ht (a : F) : base H a ∈ Subgroup.closure (range (base H)) :=
    Subgroup.subset_closure (mem_range_self _)
  have hm : (base H (x * y))⁻¹ * (base H x * base H y) ∈ tables K H := by
    refine Or.inl ⟨Subgroup.mul_mem _ (Subgroup.inv_mem _ (ht _))
      (Subgroup.mul_mem _ (ht _) (ht _)), ?_⟩
    rw [map_mul, map_inv, map_mul, read_base, read_base, read_base, inv_mul_cancel]
  have h := table hm s
  rwa [map_mul, map_inv, map_mul, inv_mul_eq_one] at h

private theorem eventually_base [Group.FG F] (b : (net K H).Lift ⊤) :
    ∀ᶠ s in (net K H).l, ∀ x : F, evalAt s (base H x) = b.val (QuotientGroup.mk' K x) s := by
  let q := QuotientGroup.mk' K
  obtain ⟨S, hs, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG F)
  have h (x : F) : ∀ᶠ s in (net K H).l, evalAt s (base H x) = b.val (q x) s := by
    have he : ∀ᶠ s : Stage K H in atTop,
        evalAt s (base H x) = evalAt s (base H (rep K (q x))) := by
      apply eventually_eq; rw [read_base, read_base, rep_eq]
    filter_upwards [b.near (q x) (Subgroup.mem_top _), he] with s hb hs
    exact hs.trans hb.symm
  have he : ∀ᶠ s in (net K H).l, ∀ x ∈ S, evalAt s (base H x) = b.val (q x) s :=
    hf.eventually_all.mpr fun x _ => h x
  filter_upwards [he] with s ht x
  let r : F →* Words H ⧸ kernel s := MonoidHom.mk' (fun a => evalAt s (base H a)) (base_mul s)
  let p : F →* Words H ⧸ kernel s := MonoidHom.mk' (fun a => b.val (q a) s) (by
    intro x y; rw [map_mul]; exact b.mul _ (Subgroup.mem_top _) _ (Subgroup.mem_top _) _)
  exact DFunLike.congr_fun (show r = p from MonoidHom.eq_of_eqOn_dense hs (fun x hx => ht x hx)) x

private theorem stage_of_lift [Group.FG F] (hf : H.Finite) (b : (net K H).Lift ⊤)
    (h : ∀ A : H, ∀ᶠ s in (net K H).l, ∀ x ∈ A.val.map (QuotientGroup.mk' K),
      b.val x s = (mark K A).val x s) : ∃ s : Stage K H, K.comap (Words.read H) ≤ kernel s := by
  have : Finite H := hf.to_subtype
  have : (net K H).l.NeBot := (net K H).ne
  obtain ⟨s, hs, ht⟩ := ((eventually_base b).and (eventually_all.mpr h)).exists
  let q := QuotientGroup.mk' K
  let p : (F ⧸ K) →* Words H ⧸ kernel s := MonoidHom.mk' (fun x => b.val x s)
    (fun x y => b.mul x (Subgroup.mem_top _) y (Subgroup.mem_top _) s)
  have he : evalAt s = p.comp (q.comp (Words.read H)) := by
    refine FreeGroup.ext_hom _ _ ?_
    rintro (x | ⟨A, x⟩)
    · change evalAt s (base H x) = p (q (Words.read H (base H x)))
      rw [read_base]; exact hs x
    · change evalAt s (letter A x) = p (q (Words.read H (letter A x)))
      rw [read_letter]
      exact (mark_at s A x).symm.trans (ht A _ (Subgroup.mem_map_of_mem q x.2)).symm
  refine ⟨s, ?_⟩
  intro w hw
  apply (QuotientGroup.eq_one_iff _).mp
  have hq : q (Words.read H w) = 1 := (QuotientGroup.eq_one_iff _).mpr hw
  change evalAt s w = 1
  rw [he, MonoidHom.comp_apply, MonoidHom.comp_apply, hq, map_one]

-- In a finitely generated group, assembly over a finite family with distinct images provides a
-- sufficient finite stage.
theorem exists_stage [Group.FG F] (hf : H.Finite) (h : Assembles (images K H))
    (hi : InjOn (fun A : Subgroup F => A.map (QuotientGroup.mk' K)) H) :
    ∃ s : Stage K H, K.comap (Words.read H) ≤ kernel s := by
  let q := QuotientGroup.mk' K
  have hchoose (A : images K H) : ∃ a : (net K H).Lift A.val, ∃ B : H,
      B.val.map q = A.val ∧ a.val = (mark K B).val := by
    obtain ⟨_, B, hB, rfl⟩ := A
    exact ⟨mark K ⟨B, hB⟩, ⟨B, hB⟩, rfl, rfl⟩
  choose a B hB he using hchoose
  have hc (A A' : images K H) : Compatible (a A) (a A') := by
    intro g E ht ha hb
    rw [← hB] at ha hb
    unfold Align
    rw [he, he]
    exact compatible (B A) (B A') K g E ht ha hb
  obtain ⟨b, hb⟩ := h (net K H) a hc
  refine stage_of_lift hf b (fun A => ?_)
  let L : images K H := ⟨A.val.map q, A.val, A.2, rfl⟩
  have hA : B L = A := Subtype.ext (hi (B L).2 A.2 (hB L))
  have hh := hb L
  rw [he L, hA] at hh
  exact hh

end MathlibExt.GroupTheory.Shortening.Internal.Presentation
