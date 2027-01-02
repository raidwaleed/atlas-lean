/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SupersolubleTriple.Flags
public import MathlibExt.GroupTheory.SupersolubleTriple.Intersection
public import MathlibExt.GroupTheory.SupersolubleTriple.FrattiniAction
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod

/-!
# The action on the normal Sylow subgroup

If every proper quotient is supersoluble but there is no nontrivial cyclic normal
subgroup, two nontrivial normal subgroups cannot be disjoint. Coprime splitting then
makes the action on a normal elementary abelian Sylow subgroup irreducible. A normal
prime-order subgroup inside a factor supplies a common eigenvector for that factor.
-/

namespace SupersolubleTriple

open Subgroup MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted
open scoped Pointwise IsMulCommutative

variable {G : Type} [Group G] {A B X Y P : Subgroup G} {p : ℕ} [Fact p.Prime]

private theorem meet_normal [Finite G] (hq : ProperQuotients G)
    (hmin : ∀ T : Subgroup G, T.Normal → IsCyclic T → T = ⊥)
    {R S : Subgroup G} [R.Normal] [S.Normal] (hr : R ≠ ⊥) (hs : S ≠ ⊥) :
    ¬Disjoint R S := by
  intro hd
  let f := QuotientGroup.mk' S
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective S
  have hk : f.ker = S := QuotientGroup.ker_mk' S
  have hn := ‹R.Normal›.map f hf
  have hne : R.map f ≠ ⊥ := by
    intro he
    have hle := ((R.map_eq_bot_iff).mp he).trans hk.le
    exact hr (eq_bot_iff.mpr (hd le_rfl hle))
  obtain ⟨D, hD, hdN, hp⟩ := normal_prime_inside (hq S hs) hne
  have : Fact (Nat.card D).Prime := ⟨hp⟩
  have : IsCyclic D := isCyclic_of_prime_card (p := Nat.card D) rfl
  let T := R ⊓ D.comap f
  have ht : T.map f = D := by
    refine le_antisymm (map_le_iff_le_comap.mpr inf_le_right) ?_
    intro d h
    obtain ⟨r, hr, rfl⟩ := hD h
    exact ⟨r, ⟨hr, h⟩, rfl⟩
  have : IsCyclic (T.map f) := ht.symm ▸ ‹IsCyclic D›
  have hinj : Function.Injective (f.subgroupMap T) := by
    rw [← MonoidHom.ker_eq_bot_iff, ker_subgroupMap, subgroupOf_eq_bot]
    exact (show Disjoint f.ker R by rwa [hk, disjoint_comm]).mono_right inf_le_left
  have he := hmin T inferInstance (isCyclic_of_injective _ hinj)
  rw [he, Subgroup.map_bot] at ht
  exact hp.ne_one (card_eq_one.mpr ht.symm)

section Action

variable [P.Normal] [IsMulCommutative P] [Module (ZMod p) (Additive P)]

private noncomputable def action (P : Subgroup G) [P.Normal] [IsMulCommutative P]
    (p : ℕ) [Fact p.Prime] [Module (ZMod p) (Additive P)] :
    G ⧸ P →* Additive P ≃ₗ[ZMod p] Additive P := by
  let f (g : G) := (MulAut.conjNormal (H := P) g).toMonoidHom.toAdditive.toZModLinearMap p
  let act : G →* Additive P ≃ₗ[ZMod p] Additive P := {
    toFun := fun g => LinearEquiv.ofBijective (f g) (MulAut.conjNormal (H := P) g).bijective
    map_one' := by
      apply LinearEquiv.ext
      intro x
      change Additive.ofMul (MulAut.conjNormal (H := P) 1 x.toMul) = x
      rw [map_one]; rfl
    map_mul' := by
      intro a b
      apply LinearEquiv.ext
      intro x
      change Additive.ofMul (MulAut.conjNormal (H := P) (a * b) x.toMul) = _
      rw [map_mul]; rfl }
  refine QuotientGroup.lift P act ?_
  intro g hg
  apply MonoidHom.mem_ker.mpr
  apply LinearEquiv.ext
  intro x
  apply Additive.toMul.injective
  apply Subtype.ext
  change g * (x.toMul : G) * g⁻¹ = (x.toMul : G)
  rw [← mem_centralizer_iff.mp (le_centralizer P hg) _ x.toMul.property, mul_inv_cancel_right]

local notation "π" => QuotientGroup.mk' P
local notation "ρ" => action P p
local notation "V" => Additive P
local notation "𝕜" => ZMod p

private theorem action_val (g : G) (v : V) :
    ((ρ (π g) v).toMul : G) = g * (v.toMul : G) * g⁻¹ := rfl

private def groupOf (U : Submodule 𝕜 V) : Subgroup G := U.toAddSubgroup.toSubgroup'.map P.subtype

omit [P.Normal] in
private theorem groupOf_ne_bot {U : Submodule 𝕜 V} (hu : U ≠ ⊥) : groupOf U ≠ ⊥ := by
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hu
  intro he
  have hm : (x.toMul : G) ∈ groupOf U := ⟨x.toMul, hx, rfl⟩
  rw [he, mem_bot] at hm
  exact h0 (Additive.toMul.injective (Subtype.ext hm))

private theorem groupOf_normal {U : Submodule 𝕜 V} (hu : Stable ρ ⊤ U) :
    (groupOf U).Normal := by
  constructor
  rintro _ ⟨x, hx, rfl⟩ g
  let v := Additive.ofMul x
  exact ⟨(ρ (π g) v).toMul, hu (π g) (mem_top _) v hx, action_val (p := p) g v⟩

omit [IsMulCommutative P] [Module (ZMod p) (Additive P)] in
private theorem order_ne_zero (hindex : ¬p ∣ P.index) (H : Subgroup (G ⧸ P)) :
    (Nat.card H : 𝕜) ≠ 0 := by
  intro he
  exact hindex (((ZMod.natCast_eq_zero_iff _ _).mp he).trans H.card_subgroup_dvd_card)

private theorem orbit_span [Finite G] (hindex : ¬p ∣ P.index) (hq : ProperQuotients G)
    (hmin : ∀ T : Subgroup G, T.Normal → IsCyclic T → T = ⊥) (v : V) (hv : v ≠ 0) :
    Submodule.span 𝕜 (Set.range fun g => ρ g v) = ⊤ := by
  let U := Submodule.span 𝕜 (Set.range fun g => ρ g v)
  have hu : Stable ρ ⊤ U := by
    apply stable_span
    rintro g _ _ ⟨a, rfl⟩
    exact Submodule.subset_span ⟨g * a, by simp only [map_mul, mul_apply_eq_comp]⟩
  have hu0 : U ≠ ⊥ := by
    apply (Submodule.ne_bot_iff U).mpr
    exact ⟨v, Submodule.subset_span ⟨1, by change ρ 1 v = v; rw [map_one]; rfl⟩, hv⟩
  obtain ⟨F, hp, he⟩ := hu.projection (order_ne_zero hindex _)
  have hk : Stable ρ ⊤ (LinearMap.ker F) := by
    intro g hg x hx
    rw [LinearMap.mem_ker, he g hg, LinearMap.mem_ker.mp hx, map_zero]
  have hn := groupOf_normal hu
  have hn' := groupOf_normal hk
  by_contra hne
  have hk0 : LinearMap.ker F ≠ ⊥ := fun hb => hne (by
    have h := hp.isCompl.sup_eq_top
    rwa [hb, sup_bot_eq] at h)
  apply meet_normal hq hmin (groupOf_ne_bot hu0) (groupOf_ne_bot hk0)
  apply Subgroup.disjoint_def.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, heq⟩
  have hyx := P.subtype_injective heq
  subst y
  have hz : Additive.ofMul x = 0 :=
    (hp.map_id _ hx).symm.trans (LinearMap.mem_ker.mp hy)
  exact congrArg P.subtype (show x = 1 from hz) |>.trans (map_one _)

private theorem factor_eigenvector [Finite G] (ha : IsSupersoluble A)
    {W : Submodule 𝕜 V} (hle : groupOf W ≤ A) (hs : Stable ρ (A.map π) W) (hne : W ≠ ⊥) :
    ∃ w ∈ W, w ≠ 0 ∧ w ∈ eigenvectors ρ (A.map π) := by
  have hn : ((groupOf W).subgroupOf A).Normal := by
    apply (normal_subgroupOf_iff hle).mpr
    rintro _ g ⟨x, hx, rfl⟩ hg
    let v := Additive.ofMul x
    exact ⟨(ρ (π g) v).toMul, hs (π g) ⟨g, hg, rfl⟩ v hx, action_val (p := p) g v⟩
  have hn0 : (groupOf W).subgroupOf A ≠ ⊥ := fun h =>
    groupOf_ne_bot hne (eq_bot_iff.mpr ((subgroupOf_eq_bot.mp h) le_rfl hle))
  obtain ⟨T, ht, hT, hprime⟩ := normal_prime_inside ha hn0
  have : Fact (Nat.card T).Prime := ⟨hprime⟩
  obtain ⟨x, hx⟩ := ne_bot_iff_exists_ne_one.mp (mt card_eq_one.mpr hprime.ne_one : T ≠ ⊥)
  obtain ⟨w, hw, hwx⟩ := (show (x.val : G) ∈ groupOf W from ht x.property)
  change (w : G) = (x.val : G) at hwx
  refine ⟨Additive.ofMul w, hw, ?_, ?_⟩
  · intro hz
    exact hx (Subtype.ext (Subtype.ext (hwx.symm.trans (congrArg P.subtype (show w = 1 from hz)))))
  rintro _ ⟨g, hg, rfl⟩
  let a : A := ⟨g, hg⟩
  let y : T := ⟨a * x.val * a⁻¹, hT.conj_mem _ x.property a⟩
  obtain ⟨i, hi⟩ := mem_zpowers_iff.mp (mem_zpowers_of_prime_card
    (p := Nat.card T) rfl (g' := y) hx)
  refine ⟨(i : 𝕜), ?_⟩
  rw [Int.cast_smul_eq_zsmul, ← ofMul_zpow]
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [action_val]
  change g * (w : G) * g⁻¹ = ((w ^ i : P) : G)
  rw [Subgroup.coe_zpow, hwx]
  exact congrArg (fun t : T => (t.val : G)) hi.symm

private theorem factor_span [Finite G] (hindex : ¬p ∣ P.index) (ha : IsSupersoluble A)
    (hX : Part p A X) (hne : X ≠ ⊥) (hxp : X ≤ P) :
    HasSplitLine ρ (A.map π) ∧ ∀ v : V, (v.toMul : G) ∈ X →
      v ∈ Submodule.span 𝕜 (eigenvectors ρ (A.map π)) := by
  let U : Submodule 𝕜 V := AddSubgroup.toZModSubmodule p (X.subgroupOf P).toAddSubgroup
  have hu : Stable ρ (A.map π) U := by
    rintro _ ⟨a, ha, rfl⟩ v hv
    change ((ρ (π a) v).toMul : G) ∈ X
    rw [action_val]
    exact (mem_normalizer_iff.mp (hX.normalizes ha) _).mp hv
  have hex (W : Submodule 𝕜 V) (hle : W ≤ U) (hs : Stable ρ (A.map π) W) (hne : W ≠ ⊥) :
      ∃ w ∈ W, w ≠ 0 ∧ w ∈ eigenvectors ρ (A.map π) := by
    refine factor_eigenvector ha ?_ hs hne
    rintro _ ⟨v, hv, rfl⟩
    exact hX.le (hle (show Additive.ofMul v ∈ W from hv))
  have hU : U ≠ ⊥ := by
    obtain ⟨x, hx⟩ := ne_bot_iff_exists_ne_one.mp hne
    refine (Submodule.ne_bot_iff U).mpr ⟨Additive.ofMul ⟨x.val, hxp x.property⟩, x.property, ?_⟩
    intro h
    exact hx (Subtype.ext (congrArg P.subtype (show (⟨x.val, hxp x.property⟩ : P) = 1 from h)))
  obtain ⟨w, _, hw, he⟩ := hex U le_rfl hu hU
  have hc := order_ne_zero hindex (A.map π)
  exact ⟨split_of_eigenvector hc he hw, fun _ hv => hu.le_span_eigenvectors hc hex hv⟩

private theorem cyclic_of_scalar (horb : ∀ v : V, v ≠ 0 →
    Submodule.span 𝕜 (Set.range fun g => ρ g v) = ⊤) (hne : P ≠ ⊥)
    (h : scalarSubgroup ρ = ⊤) : IsCyclic P := by
  obtain ⟨x, hx⟩ := ne_bot_iff_exists_ne_one.mp hne
  let v := Additive.ofMul x
  have hv : v ≠ 0 := hx
  have hle : (⊤ : Submodule 𝕜 V) ≤ 𝕜 ∙ v := by
    rw [← horb v hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    obtain ⟨c, hc⟩ := (show g ∈ scalarSubgroup ρ by rw [h]; exact mem_top _)
    exact Submodule.mem_span_singleton.mpr ⟨c.val, (hc v).symm⟩
  apply P.isCyclic_iff_exists_zpowers_eq.mpr
  refine ⟨x.val, le_antisymm (zpowers_le.mpr x.property) ?_⟩
  intro y hy
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hle (Submodule.mem_top (x := Additive.ofMul (⟨y, hy⟩ : P))))
  rw [← ZMod.intCast_zmod_cast c, Int.cast_smul_eq_zsmul] at hc
  refine mem_zpowers_iff.mpr ⟨c.cast, ?_⟩
  have he := congrArg Additive.toMul hc
  rw [toMul_zsmul] at he
  change (x : G) ^ (c.cast : ℤ) = y
  rw [← Subgroup.coe_zpow]
  exact congrArg P.subtype he

private theorem two_factors [Finite G] (hindex : ¬p ∣ P.index) (hne : P ≠ ⊥)
    (hq : ProperQuotients G) (hmin : ∀ T : Subgroup G, T.Normal → IsCyclic T → T = ⊥)
    (ha : IsSupersoluble A) (hb : IsSupersoluble B) (hA : IsAbnormal A) (hB : IsAbnormal B)
    (hAB : (A : Set G) * (B : Set G) = Set.univ)
    (hX : Part p A X) (hY : Part p B Y) (hx : X ≠ ⊥) (hy : Y ≠ ⊥)
    (hXY : (X : Set G) * (Y : Set G) = (P : Set G)) : IsCyclic P := by
  have hxp : X ≤ P := (Set.subset_mul_left _ Y.one_mem).trans hXY.le
  have hyp : Y ≤ P := (Set.subset_mul_right _ X.one_mem).trans hXY.le
  obtain ⟨ha', hspanA⟩ := factor_span hindex ha hX hx hxp
  obtain ⟨hb', hspanB⟩ := factor_span hindex hb hY hy hyp
  have hf := QuotientGroup.mk'_surjective P
  have horb := orbit_span hindex hq hmin
  apply cyclic_of_scalar (p := p) horb hne
  apply generate_of_abnormal (hq P hne) (abnormal_map hA π hf) (abnormal_map hB π hf)
    (product_map hAB π hf)
  apply inf_le_scalarSubgroup horb (product_map hAB π hf) ha' hb'
  apply Submodule.eq_top_iff'.mpr
  intro v
  obtain ⟨a, hva, b, hvb, hab⟩ := Set.mem_mul.mp (hXY.ge v.toMul.property)
  refine Submodule.mem_sup.mpr ⟨Additive.ofMul (⟨a, hxp hva⟩ : P), hspanA _ hva,
    Additive.ofMul (⟨b, hyp hvb⟩ : P), hspanB _ hvb, ?_⟩
  exact Additive.toMul.injective (Subtype.ext hab)

end Action

/-- Let `P` be a nontrivial normal Sylow `p`-subgroup of a finite group with supersoluble
proper quotients. Suppose two abnormal supersoluble subgroups multiply to the whole
group, and their nontrivial normal Sylow `p`-subgroups multiply to `P`. Then the group
has a nontrivial cyclic normal subgroup. -/
public theorem exists_cyclic_of_pair [Finite G] (P : Sylow p G) [P.Normal] (hne : P.1 ≠ ⊥)
    (hq : ProperQuotients G) (ha : IsSupersoluble A) (hb : IsSupersoluble B)
    (hA : IsAbnormal A) (hB : IsAbnormal B) (hAB : (A : Set G) * (B : Set G) = Set.univ)
    (hX : Part p A X) (hY : Part p B Y) (hx : X ≠ ⊥) (hy : Y ≠ ⊥)
    (hXY : (X : Set G) * (Y : Set G) = (P : Set G)) :
    ∃ N : Subgroup G, N.Normal ∧ IsCyclic N ∧ N ≠ ⊥ := by
  by_contra! hmin
  obtain ⟨hc, he⟩ := elementary_of_quotients P.isPGroup hne hq hmin
  let _ : Module (ZMod p) (Additive P.1) := AddCommGroup.zmodModule he
  exact hne (hmin P.1 inferInstance
    (two_factors P.not_dvd_index hne hq hmin ha hb hA hB hAB hX hY hx hy hXY))

end SupersolubleTriple
