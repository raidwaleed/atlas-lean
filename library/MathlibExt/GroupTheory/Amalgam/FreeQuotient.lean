/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PushoutI
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Lifting a free product through a quotient

To glue two homomorphisms on the preimages of the factors, take the graph of their
common restriction to the kernel. Both graphs normalize this smaller graph. Modulo it,
the two maps descend to the factors and so extend to the free product.
-/

open Monoid Subgroup

universe u

namespace MathlibExt

variable {G A B F D : Type u} [Group G] [Group A] [Group B] [Group F] [Group D]

private theorem descend (p : G →* F) (hp : Function.Surjective p) (v : G →* D)
    (h : p.ker ≤ v.ker) : ∃ w : F →* D, ∀ x, w (p x) = v x := by
  let e := p.liftOfSurjective (G₃ := D) hp
  refine ⟨e ⟨v, h⟩, fun x ↦ ?_⟩
  exact DFunLike.congr_fun (congrArg Subtype.val (e.symm_apply_apply ⟨v, h⟩)) x

-- The graph over a factor descends modulo the common graph over the kernel.
private theorem descend_graph (q : G →* F) (hq : Function.Surjective q) (t : q.ker →* D)
    (S : Subgroup F) (v : S.comap q →* D)
    (hv : ∀ n : q.ker, v ⟨n, q.ker_le_comap S n.property⟩ = t n) :
    let C := (q.ker.subtype.prod t).range
    let P := normalizer (C : Set (G × D))
    let π := QuotientGroup.mk' (C.subgroupOf P)
    ∃ a : S →* P ⧸ C.subgroupOf P, ∀ x : S.comap q,
      ∃ y : P, y.val = (x.val, v x) ∧ π y = a (q.subgroupComap S x) := by
  intro C P π
  let graph := (S.comap q).subtype.prod v
  have hn : graph.range ≤ P := by
    apply le_normalizer_iff.mpr
    rintro _ ⟨x, rfl⟩ _ ⟨n, rfl⟩
    let k := inclusion (q.ker_le_comap S) n
    have hk : q.ker.subtype.prod t n = graph k := Prod.ext rfl (hv n).symm
    rw [hk, ← map_inv, ← map_mul, ← map_mul]
    let m : q.ker := ⟨x.val * n.val * x.val⁻¹, Subgroup.Normal.conj_mem _ n.property _⟩
    exact ⟨m, Prod.ext rfl (hv m).symm⟩
  let w := graph.codRestrict P fun x ↦ hn ⟨x, rfl⟩
  have hker : (q.subgroupComap S).ker ≤ (π.comp w).ker := by
    intro x hx
    let n : q.ker := ⟨x.val, congrArg Subtype.val (MonoidHom.mem_ker.mp hx)⟩
    apply (QuotientGroup.eq_one_iff (w x)).mpr
    exact ⟨n, Prod.ext rfl (hv n).symm⟩
  obtain ⟨a, ha⟩ := descend _ (q.subgroupComap_surjective S hq) _ hker
  exact ⟨a, fun x ↦ ⟨w x, rfl, (ha x).symm⟩⟩

-- A subgroup containing both graphs projects onto G. If it has no extra pairs
-- above 1, its second projection descends to a homomorphism on G.
private theorem glue_graphs {H K : Subgroup G} (hgen : H ⊔ K = ⊤)
    (l : H →* D) (r : K →* D) (J : Subgroup (G × D))
    (hl : ∀ x : H, (x.val, l x) ∈ J) (hr : ∀ y : K, (y.val, r y) ∈ J)
    (hJ : ∀ z ∈ J, z.1 = 1 → z.2 = 1) :
    ∃! f : G →* D, f.comp H.subtype = l ∧ f.comp K.subtype = r := by
  let p := (MonoidHom.fst G D).domRestrict J
  have hp : Function.Surjective p := by
    apply MonoidHom.range_eq_top.mp
    apply top_unique
    rw [← hgen]
    exact sup_le (fun x hx ↦ ⟨⟨_, hl ⟨x, hx⟩⟩, rfl⟩) (fun y hy ↦ ⟨⟨_, hr ⟨y, hy⟩⟩, rfl⟩)
  obtain ⟨f, hf⟩ := descend p hp ((MonoidHom.snd G D).domRestrict J)
    (fun z hz ↦ hJ z z.property hz)
  have hfl : f.comp H.subtype = l := MonoidHom.ext fun x ↦ hf ⟨_, hl x⟩
  have hfr : f.comp K.subtype = r := MonoidHom.ext fun y ↦ hf ⟨_, hr y⟩
  refine ⟨f, ⟨hfl, hfr⟩, ?_⟩
  rintro g ⟨hgl, hgr⟩
  have h : H ⊔ K ≤ g.eqLocus f := sup_le
    (fun x hx ↦ congrArg (fun a : H →* D ↦ a ⟨x, hx⟩) (hgl.trans hfl.symm))
    (fun y hy ↦ congrArg (fun a : K →* D ↦ a ⟨y, hy⟩) (hgr.trans hfr.symm))
  rw [hgen] at h
  exact MonoidHom.ext fun x ↦ h (mem_top x)

/-- Suppose `q : G →* F` is surjective and `i : A →* F`, `j : B →* F` exhibit `F` as
the free product of `A` and `B` by the coproduct universal property. The inverse images
of the factors intersect in the kernel of `q`. Homomorphisms on these inverse images
agreeing on their intersection extend uniquely to `G`. -/
public theorem free_quotient_amalgam_pushout (i : A →* F) (j : B →* F) (q : G →* F)
    (hq : Function.Surjective q)
    (hfree : ∀ {D : Type u} [Group D] (l : A →* D) (r : B →* D),
      ∃! f : F →* D, f.comp i = l ∧ f.comp j = r) :
    let H := i.range.comap q
    let K := j.range.comap q
    H ⊓ K = q.ker ∧ ∀ {D : Type u} [Group D] (l : H →* D) (r : K →* D),
      (∀ x (h : x ∈ H) (k : x ∈ K), l ⟨x, h⟩ = r ⟨x, k⟩) →
      ∃! f : G →* D, f.comp H.subtype = l ∧ f.comp K.subtype = r := by
  intro H K
  have hinter : i.range ⊓ j.range = ⊥ := by
    obtain ⟨p, ⟨hi, hj⟩, _⟩ := hfree (MonoidHom.id A) 1
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩
    have ha : a = 1 := (DFunLike.congr_fun hi a).symm.trans
      ((congrArg p hb.symm).trans (DFunLike.congr_fun hj b))
    rw [ha, map_one]
    exact one_mem _
  have hint : H ⊓ K = q.ker := by rw [← comap_inf, hinter, q.comap_bot]
  refine ⟨hint, ?_⟩
  have hgen : H ⊔ K = ⊤ := by
    let S := i.range ⊔ j.range
    let a := i.codRestrict S fun x ↦ (le_sup_left : i.range ≤ S) ⟨x, rfl⟩
    let b := j.codRestrict S fun y ↦ (le_sup_right : j.range ≤ S) ⟨y, rfl⟩
    obtain ⟨f, ⟨ha, hb⟩, _⟩ := hfree a b
    have hf : S.subtype.comp f = MonoidHom.id F := (hfree i j).unique
      ⟨by rw [MonoidHom.comp_assoc, ha]; rfl, by rw [MonoidHom.comp_assoc, hb]; rfl⟩
      ⟨rfl, rfl⟩
    have hs : i.range ⊔ j.range = ⊤ := top_unique fun x _ ↦ by
      change x ∈ S
      exact (show (f x).val = x from DFunLike.congr_fun hf x) ▸ (f x).property
    rw [comap_sup_eq q _ _ hq, hs, comap_top]
  intro D _ l r agree
  let t := l.comp (inclusion (q.ker_le_comap i.range))
  let C := (q.ker.subtype.prod t).range
  let P := normalizer (C : Set (G × D))
  let π := QuotientGroup.mk' (C.subgroupOf P)
  obtain ⟨a, ha⟩ := descend_graph q hq t i.range l (fun _ ↦ rfl)
  obtain ⟨b, hb⟩ := descend_graph q hq t j.range r (fun n ↦
    (agree n (q.ker_le_comap _ n.property) (q.ker_le_comap _ n.property)).symm)
  obtain ⟨φ, ⟨hi, hj⟩, _⟩ := hfree (a.comp i.rangeRestrict) (b.comp j.rangeRestrict)
  have ea : a = φ.comp i.range.subtype := (MonoidHom.cancel_right i.rangeRestrict_surjective).mp
    hi.symm
  have eb : b = φ.comp j.range.subtype := (MonoidHom.cancel_right j.rangeRestrict_surjective).mp
    hj.symm
  let p := (MonoidHom.fst G D).domRestrict P
  let J := (π.eqLocus (φ.comp (q.comp p))).map P.subtype
  apply glue_graphs hgen l r J
  · intro x
    obtain ⟨y, hy, he⟩ := ha x
    refine ⟨y, ?_, hy⟩
    change π y = φ (q y.val.1)
    rw [hy]
    rw [ea] at he
    exact he
  · intro x
    obtain ⟨y, hy, he⟩ := hb x
    refine ⟨y, ?_, hy⟩
    change π y = φ (q y.val.1)
    rw [hy]
    rw [eb] at he
    exact he
  · rintro _ ⟨z, hz, rfl⟩ h
    change π z = φ (q z.val.1) at hz
    change z.val.1 = 1 at h
    rw [h, map_one, map_one] at hz
    have hc : z.val ∈ C := (QuotientGroup.eq_one_iff z).mp hz
    obtain ⟨n, hn⟩ := hc
    have hn1 : n = 1 := Subtype.ext ((congrArg Prod.fst hn).trans h)
    change z.val.2 = 1
    rw [← hn, hn1, map_one]
    rfl

-- The comparison of two pushouts is an isomorphism because it gives a bijection
-- on maps to every group by precomposition.
open CategoryTheory in
private theorem bijective_of_universal (f : A →* G)
    (univ : ∀ {D : Type u} [Group D] (v : A →* D), ∃! w : G →* D, w.comp f = v) :
    Function.Bijective f := by
  have : IsIso (GrpCat.ofHom f) := by
    apply isIso_of_coyoneda_map_bijective
    intro D
    apply (Function.bijective_iff_existsUnique _).mpr
    intro v
    obtain ⟨w, hw, hu⟩ := univ v.hom
    exact ⟨GrpCat.ofHom w, GrpCat.hom_ext hw, fun a ha ↦
      GrpCat.hom_ext (hu a.hom (congrArg GrpCat.Hom.hom ha))⟩
  exact (asIso (GrpCat.ofHom f)).groupIsoToMulEquiv.bijective

/-- For a surjection `q` onto the free product of groups `A` and `B`, the preimages `H`
and `K` of the canonical factors intersect in `q.ker`. The homomorphism from their
amalgamated product over `q.ker` to `G` induced by the subgroup inclusions is bijective.
The indices `false` and `true` denote `H` and `K`, respectively. -/
public theorem free_quotient_amalgam_bijective (q : G →* Coprod A B)
    (hq : Function.Surjective q) :
    let H := (Coprod.inl : A →* Coprod A B).range.comap q
    let K := (Coprod.inr : B →* Coprod A B).range.comap q
    let L : Bool → Subgroup G := fun b ↦ if b then K else H
    let ι : ∀ b, q.ker →* L b := fun b ↦ inclusion (by cases b <;> exact q.ker_le_comap _)
    H ⊓ K = q.ker ∧ Function.Bijective (PushoutI.lift (φ := ι)
      (fun b ↦ (L b).subtype) q.ker.subtype (fun _ ↦ rfl)) := by
  intro H K L ι
  obtain ⟨hint, glue⟩ := free_quotient_amalgam_pushout Coprod.inl Coprod.inr q hq
    (fun l r ↦ ⟨Coprod.lift l r, ⟨rfl, rfl⟩, fun _ h ↦ Coprod.lift_unique h.1 h.2⟩)
  refine ⟨hint, bijective_of_universal _ ?_⟩
  intro D _ v
  let incl := PushoutI.of (φ := ι)
  have hagree (x : G) (hx : x ∈ H) (kx : x ∈ K) :
      v (incl false ⟨x, hx⟩) = v (incl true ⟨x, kx⟩) := by
    let n : q.ker := ⟨x, hint ▸ (show x ∈ H ⊓ K from ⟨hx, kx⟩)⟩
    exact congrArg v ((PushoutI.of_apply_eq_base ι false n).trans
      (PushoutI.of_apply_eq_base ι true n).symm)
  obtain ⟨f, ⟨hl, hr⟩, hu⟩ := glue (v.comp (incl false)) (v.comp (incl true)) hagree
  let m := PushoutI.lift (φ := ι) (fun b ↦ (L b).subtype) q.ker.subtype (fun _ ↦ rfl)
  have hm (b) : m.comp (incl b) = (L b).subtype := MonoidHom.ext fun x ↦
    PushoutI.lift_of (φ := ι) (i := b) (fun b ↦ (L b).subtype) q.ker.subtype (fun _ ↦ rfl) x
  refine ⟨f, ?_, fun g hg ↦ hu g ?_⟩
  · apply PushoutI.hom_ext_nonempty
    intro b
    change (f.comp m).comp (incl b) = v.comp (incl b)
    rw [MonoidHom.comp_assoc, hm]
    cases b
    · exact hl
    · exact hr
  · have he (b) : g.comp (L b).subtype = v.comp (incl b) := by
      change g.comp m = v at hg
      rw [← hm, ← MonoidHom.comp_assoc, hg]
    exact ⟨he false, he true⟩

end MathlibExt
