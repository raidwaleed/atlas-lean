/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.PieceClasses

/-!
# Assembly in the three kinds of pieces
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

universe u v

open Set MulAction Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

variable {G V : Type v} [Group G] [Group V] {T : Type u} [MetricSpace T]
  [MulAction G T] [MulAction V T] {A : Subgroup G}

-- Assembly on all finitely generated subgroups of an ambient group.
def FgSteps (H : Set (Subgroup G)) : Prop :=
  ∀ B : Subgroup G, B.FG → ∃ M, Step B M ∧ M ⊆ H

-- A complete step for `A` over `H`, together with the implication from `FgSteps H` in the
-- ambient group to the existence of a step over `H` for every relatively finitely generated
-- subgroup of `A`.
def FirstProfile (A : Subgroup G) (H : Set (Subgroup G)) : Prop :=
  CompleteStep A H ∧ (FgSteps H → Hereditary A H)

-- A first profile and relative finite generation for elliptic subgroups.
def GoodPiece (A : Subgroup G) (T : Type u) [MulAction G T] : Prop :=
  FirstProfile A (Elliptic G T) ∧ ∀ E ∈ Elliptic G T, E ≤ A → RelativeFG E

omit [MetricSpace T] in
private theorem peripheral_profile (hd : Detects G) (e : V ≃* A)
    (he : ∀ g : V, ∀ x : T, e g • x = g • x) (h : Peripheral V T) : GoodPiece A T := by
  let f := A.subtype.comp e.toMonoidHom
  have hi : Function.Injective f := A.subtype_injective.comp e.injective
  have hr : f.range = A := by
    ext g
    exact ⟨fun ⟨x, hx⟩ => hx ▸ (e x).2,
      fun hg => ⟨e.symm ⟨g,hg⟩, congrArg A.subtype (e.apply_symm_apply ⟨g,hg⟩)⟩⟩
  have hf (E : Subgroup G) (hE : E ≤ A) : (E.comap f).map f = E :=
    Subgroup.map_comap_eq_self (hE.trans hr.ge)
  have hel (E : Subgroup G) (hE : E ∈ Elliptic G T) : E.comap f ∈ Elliptic V T := by
    obtain ⟨t, ht⟩ := hE
    refine ⟨t, fun g hg => ?_⟩
    exact (he g t).symm.trans (show f g • t = t from ht hg)
  have hfg (E : Subgroup G) (hE : E ∈ Elliptic G T) (hle : E ≤ A) : E.FG := by
    have := h.elliptic _ (hel E hE)
    exact (hf E hle) ▸ (inferInstance : ((E.comap f).map f).FG)
  obtain ⟨M, hm, hh, hc⟩ := h.cover
  have := h.presented
  have : Group.IsFinitelyPresented A := Group.IsFinitelyPresented.equiv e
  have hab (E : Subgroup G) (hE : E ≤ A) (hcomm : Approx.IsAbelian E) : E.FG := by
    have ha : Approx.IsAbelian (E.comap f) := by
      intro a ha b hb
      exact hi (by rw [map_mul, map_mul]; exact hcomm _ ha _ hb)
    have := h.abelian _ ha
    exact (hf E hE) ▸ (inferInstance : ((E.comap f).map f).FG)
  refine ⟨⟨⟨_, step_presented hd hab (hm.image (fun B => B.map f)) ?_, ?_, ?_⟩,
    fun hs B hB hb => hs B (hb.fg_below (fun E he => hab E (he.trans hB)))⟩,
    fun E hE hle => RelativeFG.of_fg (hfg E hE hle)⟩
  · rintro _ ⟨B, hb, rfl⟩
    have := h.elliptic B (hh hb)
    exact ⟨(Subgroup.map_mono (show B ≤ ⊤ from le_top)).trans
      ((MonoidHom.range_eq_map f).ge.trans hr.le), inferInstance⟩
  · rintro _ ⟨B, hb, rfl⟩
    obtain ⟨x, hx⟩ := hh hb
    refine ⟨x, ?_⟩
    rintro _ ⟨b, hB, rfl⟩; exact (he b x).trans (hx hB)
  · intro E hE hle
    obtain ⟨C, hC, v, hv⟩ := hc _ (hel E hE)
    refine ⟨_, mem_image_of_mem _ hC, f v, (hf E hle).ge.trans ?_⟩
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, hcm, rfl⟩ := hv hb
    refine ⟨f c, Subgroup.mem_map_of_mem _ hcm, ?_⟩
    change f v * f c * (f v)⁻¹ = f (v * c * v⁻¹)
    rw [map_mul, map_mul, map_inv]

private theorem axial_change (e : V ≃* A) (he : ∀ g : V, ∀ x : T, e g • x = g • x)
    (h : Axial V T (Elliptic V T)) : Axial A T (Elliptic A T) := by
  obtain ⟨L, hL, D, l, hm, hl, hd, hf⟩ := h
  let E : LineCoordinates A L := {
    flip := fun a => D.flip (e.symm a)
    offset := fun a => D.offset (e.symm a)
    flip_mul := by intro a b; rw [map_mul, D.flip_mul]
    offset_mul := by intro a b; rw [map_mul, D.offset_mul] }
  have he' (g : A) (x : T) : g • x = e.symm g • x := by
    simpa only [e.apply_symm_apply] using he (e.symm g) x
  refine ⟨L, hL, E, l, (fun a t => (he' a (l t)).trans (hm (e.symm a) t)), hl, ?_, ?_⟩
  · intro a b hab
    obtain ⟨v, hv⟩ := hd a b hab
    exact ⟨e v, by simpa only [E, e.symm_apply_apply] using hv⟩
  · rintro B ⟨t, ht⟩
    have hh : B.map e.symm.toMonoidHom ∈ Elliptic V T := by
      refine ⟨t, ?_⟩; rintro _ ⟨b, hb, rfl⟩; exact (he' b t).symm.trans (ht hb)
    obtain ⟨s, hs⟩ := hf _ hh
    exact ⟨s, fun g hg => (he' g _).trans (hs _ (Subgroup.mem_map_of_mem _ hg))⟩

-- Geometric piece hypotheses yield the profile and generation properties in the ambient group.
theorem PieceKind.good [IsIsometricSMul G T] (ht : Tame G T) (hd : Detects G)
    (hc : SmallCommutators G) (e : V ≃* A) (he : ∀ g : V, ∀ x : T, e g • x = g • x)
    (h : PieceKind V T) : GoodPiece A T := by
  rcases h with hp | ha | ⟨_, hr⟩
  · obtain ⟨x, y, hxy, hf⟩ := hp
    have h' : PreservesPair A T := by
      refine ⟨x, y, hxy, fun g => ?_⟩
      obtain ⟨v, rfl⟩ := e.surjective g
      rw [he, he]; exact hf v
    have hv := h'.virt ht hc
    have : IsIsometricSMul A T :=
      ⟨fun g => Isometry.of_dist_eq fun a b => dist_smul (g : G) a b⟩
    obtain ⟨t, ht'⟩ := h'.fixed ht.2.1
    have hel : A ∈ Elliptic G T := ⟨t, fun g hg => ht' ⟨g,hg⟩⟩
    exact ⟨⟨complete_fixed hel hv.relative, fun _ => hereditary_fixed hel⟩,
      fun E _ => hv.relative_below E⟩
  · have hh := axial_change e he ha
    have hv := ht.virt_axial hc hh
    have hp := profile_axial hd hv hh
    exact ⟨⟨hp.1, fun _ => hp.2⟩, fun E _ => hv.relative_below E⟩
  · exact peripheral_profile hd e he hr

end MathlibExt.GroupTheory.Shortening.Internal
