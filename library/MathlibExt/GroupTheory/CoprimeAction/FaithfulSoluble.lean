/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.Basic
public import MathlibExt.GroupTheory.MinimalNormal
import Mathlib.GroupTheory.GroupAction.SubMulAction.OfFixingSubgroup
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Stable soluble subgroups fixed pointwise only by trivial operators

For a finite group `A` acting on a finite group `G` through `f : A →* MulAut G`, consider stable
soluble subgroups `H` of `G` such that an operator fixing every point of `H` acts trivially on `G`.
When the orders of `A` and `G` are coprime, the existence of such a subgroup reduces to the case of
nonsoluble simple groups: it suffices that every coprime action, by a finite group embedding in `A`,
on a nonsoluble finite simple group of order dividing that of `G` has a proper stable subgroup,
soluble or not, fixed pointwise only by operators acting trivially. The induction passes through a
stable proper subgroup, the quotient by a nontrivial centre, and the orbit of a minimal normal
subgroup under the operators.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction

open Subgroup
open scoped Pointwise
open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted
  (IsMinimalNormal)

variable {A G : Type} [Group A] [Group G]

/-- Only the operators acting trivially on the whole group fix every point of `H`. -/
def FaithfulOn (f : A →* MulAut G) (H : Subgroup G) : Prop :=
  ∀ a, (∀ x ∈ H, f a x = x) → f a = 1

/-- Some stable soluble subgroup is fixed pointwise only by the operators acting trivially on the
whole group. -/
def HasFaithfulSolubleSubgroup (f : A →* MulAut G) : Prop :=
  ∃ H : Subgroup G, Group.IsSolvable H ∧ Stable f H ∧ FaithfulOn f H

private def Smaller (G A : Type) [Group A] : Prop :=
  ∀ {K B : Type} [Group K] [Group B] [Finite K] [Finite B], Nat.card K < Nat.card G →
    Nat.card K ∣ Nat.card G → ∀ e : B →* A, Function.Injective e →
    ∀ g : B →* MulAut K, Nat.Coprime (Nat.card B) (Nat.card K) → HasFaithfulSolubleSubgroup g

private theorem Smaller.subgroup {G A : Type} [Group A] (ih : Smaller G A) (B : Subgroup A) :
    Smaller G B := by
  intro K D _ _ _ _ h d e he
  exact ih h d (B.subtype.comp e) (B.subtype_injective.comp he)

/-- Every coprime action of a finite group embedding in `A`, on a nonsoluble finite simple group
whose order divides that of `G`, has a proper stable subgroup fixed pointwise only by the operators
acting trivially. -/
def SimpleSectionsFaithful (G A : Type) [Group A] : Prop :=
  ∀ {K B : Type} [Group K] [Group B] [Finite K] [Finite B] [IsSimpleGroup K],
    Nat.card K ∣ Nat.card G → ∀ e : B →* A, Function.Injective e →
    ¬ Group.IsSolvable K → ∀ g : B →* MulAut K, Nat.Coprime (Nat.card B) (Nat.card K) →
      ∃ H : Subgroup K, H ≠ ⊤ ∧ Stable g H ∧ FaithfulOn g H

variable [Finite A] [Finite G]

omit [Finite A] [Finite G] in
/-- If `α` is an automorphism of order coprime to the order of the group and fixes `x⁻¹ * α x`,
then it fixes `x`. -/
theorem apply_eq_self_of_fixed_diff (α : MulAut G)
    (co : Nat.Coprime (orderOf α) (Nat.card G)) {x : G} (h : α (x⁻¹ * α x) = x⁻¹ * α x) :
    α x = x := by
  have hp : ∀ i : ℕ, (α ^ i) x = x * (x⁻¹ * α x) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, h, pow_succ', ← mul_assoc,
        mul_inv_cancel_left]
  have h1 : (x⁻¹ * α x) ^ orderOf α = 1 := by
    have := hp (orderOf α)
    rw [pow_orderOf_eq_one, MulAut.one_apply] at this
    exact mul_left_cancel (this.symm.trans (mul_one x).symm)
  have h2 : x⁻¹ * α x = 1 := by
    rw [← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes co (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_natCard _)
  exact (inv_mul_eq_one.mp h2).symm

omit [Finite A] [Finite G] in
/-- For coprime orders, an operator fixing all its own displacements acts trivially. -/
theorem eq_one_of_fixes_displacements (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (a : A)
    (h : ∀ x : G, f a (x⁻¹ * f a x) = x⁻¹ * f a x) : f a = 1 :=
  MulEquiv.ext fun x => apply_eq_self_of_fixed_diff (f a)
    (co.coprime_dvd_left ((orderOf_map_dvd f a).trans (orderOf_dvd_natCard a))) (h x)

omit [Finite G] in
/-- The displacements of an automorphism fixing every point of a normal subgroup `U` centralize
`U`. -/
theorem inv_mul_mem_centralizer_of_fixes (U : Subgroup G) [U.Normal] (g : MulAut G)
    (hu : ∀ x ∈ U, g x = x) (x : G) : x⁻¹ * g x ∈ centralizer (U : Set G) := by
  rw [mem_centralizer_iff]
  intro y hy
  have ht := hu _ (Normal.conj_mem (H := U) y hy x)
  rw [map_mul, map_mul, map_inv, hu y hy] at ht
  have ht' := congrArg (fun z => x⁻¹ * z * g x) ht
  simpa [mul_assoc] using ht'.symm

omit [Finite G] in
/-- An automorphism fixing every point of each member of a family of subgroups fixes every point of
the subgroup they generate. -/
theorem fixes_iSup {ι : Type} {g : MulAut G} {S : ι → Subgroup G}
    (h : ∀ i, ∀ x ∈ S i, g x = x) : ∀ x ∈ ⨆ i, S i, g x = x := by
  intro x hx
  exact Subgroup.iSup_induction (C := fun y => g y = y) S hx h (map_one g)
    (fun y z hy hz => by rw [map_mul, hy, hz])

omit [Finite G] in
private theorem normal_smul (g : MulAut G) (N : Subgroup G) [h : N.Normal] :
    (g • N).Normal := h.map g.toMonoidHom g.surjective

omit [Finite A] [Finite G] in
/-- A subgroup `U` of a stable subgroup `N`, stable under the action on `N`, is stable. -/
theorem Stable.map_subtype {f : A →* MulAut G} {N : Subgroup G} {hs : Stable f N}
    {U : Subgroup N} (hU : Stable (subAct f N hs) U) : Stable f (U.map N.subtype) := by
  refine Stable.of_mem ?_
  rintro a _ ⟨x, hx, rfl⟩
  exact ⟨subAct f N hs a x, hU.mem a hx, rfl⟩

omit [Finite A] [Finite G] in
/-- If the action on a stable subgroup `N` has a stable soluble subgroup fixed pointwise only by the
operators acting trivially on `N`, then `N` contains a stable soluble subgroup `H` such that every
operator fixing the points of `H` fixes those of `N`. -/
theorem HasFaithfulSolubleSubgroup.exists_le {f : A →* MulAut G} {N : Subgroup G} {hs : Stable f N}
    (h : HasFaithfulSolubleSubgroup (subAct f N hs)) :
    ∃ H ≤ N, Group.IsSolvable H ∧ Stable f H ∧
      ∀ a, (∀ x ∈ H, f a x = x) → ∀ x ∈ N, f a x = x := by
  obtain ⟨U, hu, tu, du⟩ := h
  refine ⟨U.map N.subtype, map_subtype_le U,
    Group.isSolvable_of_surjective (N.subtype.subgroupMap_surjective U), Stable.map_subtype tu,
    fun a ha x hx => ?_⟩
  have e := du a fun x hx => Subtype.ext (ha x ⟨x, hx, rfl⟩)
  exact congrArg (fun z : MulAut N => (z ⟨x, hx⟩ : G)) e

omit [Finite A] [Finite G] in
/-- Let `N` be a stable soluble normal subgroup. If the action on the quotient by `N` has a stable
soluble subgroup fixed pointwise only by the operators acting trivially, and the orders of the
operators and of the group are coprime, then the action on the group has one too. -/
theorem HasFaithfulSolubleSubgroup.of_quotAct {f : A →* MulAut G}
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) {N : Subgroup G} [N.Normal] [Group.IsSolvable N]
    {hs : Stable f N} (h : HasFaithfulSolubleSubgroup (quotAct f N hs)) :
    HasFaithfulSolubleSubgroup f := by
  obtain ⟨U, hu, tu, du⟩ := h
  let q := QuotientGroup.mk' N
  have hN : N ≤ U.comap q := (QuotientGroup.ker_mk' N).symm.le.trans (q.ker_le_comap U)
  have hsol : Group.IsSolvable (U.comap q) := by
    let r : U.comap q →* U := (q.comp (U.comap q).subtype).codRestrict U fun x => x.property
    refine Group.isSolvable_of_ker_le_range (inclusion hN) r ?_
    intro x hx
    have e : q x = 1 := congrArg (fun y : U => (y : G ⧸ N)) (show r x = 1 from hx)
    exact ⟨⟨x, (QuotientGroup.eq_one_iff _).mp e⟩, rfl⟩
  refine ⟨U.comap q, hsol, Stable.of_mem fun a x hx => tu.mem a (x := q x) hx, fun a ha => ?_⟩
  have he : quotAct f N hs a = 1 := by
    apply du
    intro y hy
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    exact congrArg q (ha x hy)
  refine eq_one_of_fixes_displacements f co a fun x => ha _ (hN (QuotientGroup.eq.mp ?_))
  exact (congrArg (fun b : MulAut (G ⧸ N) => b (q x)) he).symm

private theorem card_quotient_lt_card {N : Subgroup G} (hN : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  rw [← index_eq_card]
  simpa only [index_bot] using index_strictAnti (bot_lt_iff_ne_bot.mpr hN)

private theorem exists_soluble_le_of_smaller (ih : Smaller G A) (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (N : Subgroup G)
    (hn : N ≠ ⊤) (hs : Stable f N) :
    ∃ H : Subgroup G, H ≤ N ∧ Group.IsSolvable H ∧ Stable f H ∧
      (∀ a, (∀ x ∈ H, f a x = x) → ∀ x ∈ N, f a x = x) ∧ (N ≠ ⊥ → H ≠ ⊥) := by
  have hcard : Nat.card N < Nat.card G := by
    simpa only [card_top] using card_lt_of_lt (lt_top_iff_ne_top.mpr hn)
  obtain ⟨H, hle, hu, hst, hfix⟩ := (ih hcard N.card_subgroup_dvd_card (MonoidHom.id A)
    Function.injective_id (subAct f N hs) (co.coprime_dvd_right N.card_subgroup_dvd_card)).exists_le
  by_cases he : H = ⊥ ∧ N ≠ ⊥
  · obtain ⟨x, hx⟩ := ne_bot_iff_exists_ne_one.mp he.2
    have ha (a : A) : ∀ x ∈ N, f a x = x := by
      apply hfix
      rw [he.1]
      intro y hy
      rw [mem_bot.mp hy, map_one]
    have hle := zpowers_le.mpr x.property
    refine ⟨zpowers (x : G), hle, inferInstance, stable_of_le_fixedGroup ?_, fun a _ => ha a,
      fun _ => zpowers_ne_bot.mpr (fun he => hx (Subtype.ext he))⟩
    exact fun y hy a _ => ha a y (hle hy)
  · exact ⟨H, hle, hu, hst, hfix, fun h h' => he ⟨h', h⟩⟩

private theorem of_center_ne_bot (ih : Smaller G A) (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (hz : center G ≠ ⊥) :
    HasFaithfulSolubleSubgroup f :=
  (ih (card_quotient_lt_card hz) (center G).card_quotient_dvd_card (MonoidHom.id A)
    Function.injective_id
    (quotAct f (center G) fun a => characteristic_iff_map_eq.mp inferInstance (f a))
    (co.coprime_dvd_right (center G).card_quotient_dvd_card)).of_quotAct co

omit [Finite G] in
/-- Two soluble subgroups, one centralizing the other, generate a soluble subgroup. -/
theorem isSolvable_sup_of_le_centralizer (U V : Subgroup G) [Group.IsSolvable U]
    [Group.IsSolvable V] (hv : V ≤ centralizer (U : Set G)) : Group.IsSolvable ↥(U ⊔ V) := by
  have hc (u : U) (v : V) : Commute (U.subtype u) (V.subtype v) :=
    mem_centralizer_iff.mp (hv v.2) u u.2
  have he := MonoidHom.noncommCoprod_range U.subtype V.subtype hc
  rw [range_subtype, range_subtype] at he
  rw [← he]
  exact Group.isSolvable_of_surjective
    (MonoidHom.noncommCoprod U.subtype V.subtype hc).rangeRestrict_surjective

omit [Finite G] [Group A] in
private theorem isSolvable_iSup_of_commute (S : A → Subgroup G) (hs : ∀ a, Group.IsSolvable (S a))
    (hc : ∀ a b, S a ≠ S b → S b ≤ centralizer (S a : Set G)) :
    Group.IsSolvable ↥(⨆ a, S a) := by
  classical
  let _ := Fintype.ofFinite A
  suffices ∀ t : Finset A, Group.IsSolvable ↥(⨆ a ∈ t, S a) by
    have e : (⨆ a ∈ (Finset.univ : Finset A), S a) = ⨆ a, S a := by simp
    rw [← e]; exact this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    have e : (⨆ a ∈ (∅ : Finset A), S a) = ⊥ := by simp
    rw [e]; infer_instance
  | @insert a t _ ih =>
    rw [Finset.iSup_insert]
    by_cases h : ∃ b ∈ t, S a = S b
    · obtain ⟨b, hb, e⟩ := h
      rw [sup_eq_right.mpr (show S a ≤ ⨆ i ∈ t, S i from e.le.trans
        (le_iSup₂ (f := fun i (_ : i ∈ t) => S i) b hb))]
      exact ih
    · have := hs a
      exact isSolvable_sup_of_le_centralizer _ _
        (iSup₂_le fun b hb => hc a b (fun e => h ⟨b, hb, e⟩))

omit [Finite A] [Finite G] in
/-- The subgroup generated by the images of a subgroup under all operators is stable. -/
theorem stable_iSup_smul (f : A →* MulAut G) (U : Subgroup G) : Stable f (⨆ a, f a • U) := by
  intro a
  change (⨆ b, f b • U).map (f a).toMonoidHom = _
  rw [Subgroup.map_iSup]
  change (⨆ b, f a • (f b • U)) = _
  simp_rw [← mul_smul, ← map_mul]
  exact (Equiv.mulLeft a).surjective.iSup_comp (fun b => f b • U)

private theorem disjoint_smul {N : Subgroup G} (hN : IsMinimalNormal N) (g : MulAut G)
    (h : g • N ≠ N) : Disjoint N (g • N) := by
  have := hN.1
  have hnor' : (g • N).Normal := hN.1.map g.toMonoidHom g.surjective
  rw [disjoint_iff]
  by_contra hn
  have hle : N ≤ g • N := inf_eq_left.mp ((hN.2.2 _ inferInstance inf_le_left).resolve_left hn)
  have hlt := card_lt_of_lt (lt_of_le_of_ne hle (Ne.symm h))
  have he : Nat.card ↥(g • N) = Nat.card N :=
    card_map_of_injective (K := N) (f := g.toMonoidHom) g.injective
  exact hlt.ne he.symm

private theorem of_minimal_normal (ih : Smaller G A) (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) (hz : center G = ⊥) {N : Subgroup G}
    (hN : IsMinimalNormal N) (hp : N ≠ ⊤) : HasFaithfulSolubleSubgroup f := by
  have := hN.1
  let B := (MulAction.stabilizer (MulAut G) N).comap f
  have hb : Stable (f.comp B.subtype) N := fun b => b.property
  obtain ⟨W, hw, sw, tw, dw, nw⟩ := exists_soluble_le_of_smaller (ih.subgroup B) (f.comp B.subtype)
    (co.coprime_dvd_left B.card_subgroup_dvd_card) N hp hb
  let L := ⨆ a, f a • N
  let U := ⨆ a, f a • W
  have hL : N ≤ L := by simpa using le_iSup (fun a => f a • N) 1
  have hU : U ≤ L := iSup_mono fun _ => pointwise_smul_le_pointwise_smul_iff.mpr hw
  have ln : ∀ a, (f a • N).Normal := fun a => normal_smul _ _
  have nl : L.Normal := iSup_normal (fun a => f a • N)
  have us : Group.IsSolvable U := by
    refine isSolvable_iSup_of_commute (fun a => f a • W)
      (fun a => Group.isSolvable_of_surjective ((f a).toMonoidHom.subgroupMap_surjective W)) ?_
    intro a b hab
    have hne : f (a⁻¹ * b) • N ≠ N := by
      intro he
      have he' : f (a⁻¹ * b) • W = W := tw ⟨_, he⟩
      rw [map_mul, map_inv, mul_smul, inv_smul_eq_iff] at he'
      exact hab he'.symm
    have hd := disjoint_smul hN _ hne
    have hcomm := commute_of_normal_of_disjoint _ _ (inferInstance : N.Normal)
      (normal_smul _ _) hd
    intro y hy
    rw [mem_centralizer_iff]
    intro x hx
    have hx' : (f a)⁻¹ • x ∈ N := hw (mem_pointwise_smul_iff_inv_smul_mem.mp hx)
    have hy' : (f a)⁻¹ • y ∈ f (a⁻¹ * b) • N := by
      rw [map_mul, map_inv, mul_smul, smul_mem_pointwise_smul_iff]
      exact pointwise_smul_le_pointwise_smul_iff.mpr hw hy
    apply (f a)⁻¹.injective
    rw [map_mul, map_mul]
    exact (hcomm _ _ hx' hy').eq
  have cne : centralizer (L : Set G) ≠ ⊤ := by
    intro e
    have hLZ : L ≤ center G := centralizer_eq_top_iff_subset.mp e
    exact hN.2.1 (le_bot_iff.mp (hL.trans (hLZ.trans hz.le)))
  obtain ⟨V, hv, sv, tv, dv, _⟩ := exists_soluble_le_of_smaller ih f co _ cne
    (Stable.centralizer (stable_iSup_smul f N))
  refine ⟨U ⊔ V, isSolvable_sup_of_le_centralizer _ _ (hv.trans (centralizer_le hU)), ?_, ?_⟩
  · intro a
    rw [Subgroup.smul_sup, tv a, show f a • U = U from stable_iSup_smul f W a]
  intro b hf
  have hc := dv b (fun x hx => hf x (mem_sup_right hx))
  have hl : ∀ x ∈ L, f b x = x := by
    apply fixes_iSup (S := fun a => f a • N)
    intro a
    have hw' : ∀ x ∈ W, f (a⁻¹ * b * a) x = x := by
      have hb : f b ∈ fixingSubgroup (MulAut G) (f a • (W : Set G)) := by
        rintro ⟨_, x, hx, rfl⟩
        exact hf _ (mem_sup_left
          (le_iSup (fun i => f i • W) a (smul_mem_pointwise_smul _ _ W hx)))
      have h := Set.conj_mem_fixingSubgroup (inv_smul_smul (f a) (W : Set G)) hb
      rw [MulAut.conj_apply, inv_inv, ← map_inv, ← map_mul, ← map_mul] at h
      exact fun x hx => h ⟨x, hx⟩
    have he : f (a⁻¹ * b * a) • N = N := by
      by_contra hne
      apply nw hN.2.1
      apply le_bot_iff.mp
      have hd := disjoint_smul hN _ hne
      refine (le_inf hw ?_).trans hd.le_bot
      intro x hx
      exact (mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, hw hx, hw' x hx⟩
    have hf' : f (a⁻¹ * b * a) ∈ fixingSubgroup (MulAut G) (N : Set G) :=
      fun x => dw ⟨_, he⟩ hw' x x.2
    have h := Set.conj_mem_fixingSubgroup (coe_pointwise_smul (f a) N).symm hf'
    rw [MulAut.conj_apply, ← map_inv, ← map_mul, ← map_mul,
      show a * (a⁻¹ * b * a) * a⁻¹ = b by group] at h
    exact fun x hx => h ⟨x, hx⟩
  exact eq_one_of_fixes_displacements f co b
    (fun x => hc _ (inv_mul_mem_centralizer_of_fixes L (f b) hl x))

private theorem of_smaller (s : SimpleSectionsFaithful G A) (ih : Smaller G A) (f : A →* MulAut G)
    (co : Nat.Coprime (Nat.card A) (Nat.card G)) : HasFaithfulSolubleSubgroup f := by
  by_cases hg : Group.IsSolvable G
  · refine ⟨⊤, inferInstance, Stable.of_mem (fun _ _ _ => mem_top _), ?_⟩
    exact fun a h => MulEquiv.ext fun x => h x (mem_top x)
  have : Nontrivial G := by
    rcases subsingleton_or_nontrivial G with h | h
    · exact (hg inferInstance).elim
    · exact h
  by_cases hz : center G = ⊥
  · obtain ⟨N, -, hN⟩ := exists_isMinimalNormal (⊤ : Subgroup G) top_ne_bot
    by_cases hp : N = ⊤
    · subst N
      have hs : IsSimpleGroup G :=
        { eq_bot_or_eq_top_of_normal := fun M hM => hN.2.2 M hM le_top }
      obtain ⟨H, hh, th, dh⟩ := s dvd_rfl (MonoidHom.id A) Function.injective_id hg f co
      obtain ⟨W, _, sw, tw, dw, _⟩ := exists_soluble_le_of_smaller ih f co H hh th
      exact ⟨W, sw, tw, fun a ha => dh a (dw a ha)⟩
    · exact of_minimal_normal ih f co hz hN hp
  · exact of_center_ne_bot ih f co hz

/-- For finite groups `G` and `A`, if `SimpleSectionsFaithful G A` holds, every coprime action of
`A` on `G` has a stable soluble subgroup fixed pointwise only by operators acting trivially. -/
theorem hasFaithfulSolubleSubgroup_of_simpleSections (s : SimpleSectionsFaithful G A)
    (f : A →* MulAut G) (co : Nat.Coprime (Nat.card A) (Nat.card G)) :
    HasFaithfulSolubleSubgroup f := by
  induction he : Nat.card G using Nat.strong_induction_on generalizing G A with
  | ind n ih =>
    refine of_smaller s ?_ f co
    intro K B _ _ _ _ h hd e hi g c
    have step : SimpleSectionsFaithful K B := by
      intro L D _ _ _ _ _ d i hdi
      exact s (d.trans hd) (e.comp i) (hi.comp hdi)
    exact ih _ (h.trans_eq he) step g c rfl

omit [Finite A] [Finite G] in
/-- Let `A` act on `G` through `f`. If the action of the image `f.range` on `G` has a proper stable
subgroup fixed pointwise only by the identity, then the action of `A` has one fixed pointwise only
by the operators acting trivially. -/
theorem exists_faithfulOn_of_range (f : A →* MulAut G)
    (h : ∃ H : Subgroup G, H ≠ ⊤ ∧ Stable f.range.subtype H ∧ FaithfulOn f.range.subtype H) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ Stable f H ∧ FaithfulOn f H := by
  obtain ⟨H, hh, t, d⟩ := h
  exact ⟨H, hh, fun a => t (f.rangeRestrict a), fun a hf => d (f.rangeRestrict a) hf⟩

omit [Finite A] [Finite G] in
/-- For a trivial group of operators on a nontrivial group, some proper stable subgroup is fixed
pointwise only by the operators acting trivially. -/
theorem exists_faithfulOn_of_subsingleton [Subsingleton A] [Nontrivial G] (f : A →* MulAut G) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ Stable f H ∧ FaithfulOn f H := by
  refine ⟨⊥, bot_ne_top, fun _ => Subgroup.smul_bot _, fun a _ => ?_⟩
  rw [Subsingleton.elim a 1, map_one]

/-- No proper stable subgroup is fixed pointwise only by the operators acting trivially. -/
def NoProperFaithfulStable (f : A →* MulAut G) : Prop :=
  ¬ ∃ H : Subgroup G, H ≠ ⊤ ∧ Stable f H ∧ FaithfulOn f H

omit [Finite G] in
/-- For a finite group of operators, if no proper stable subgroup is fixed pointwise only by
operators acting trivially, every proper stable subgroup is fixed pointwise by a minimal normal
subgroup of operators. -/
theorem NoProperFaithfulStable.le_fixedGroup {f : A →* MulAut G}
    (hn : NoProperFaithfulStable f) {K : Subgroup G} (hK : K ≠ ⊤) (ht : Stable f K) :
    ∃ N : Subgroup A, IsMinimalNormal N ∧ K ≤ fixedGroup f N := by
  have hker : kernelOn f K ≠ ⊥ := by
    intro h
    refine hn ⟨K, hK, ht, fun a ha => ?_⟩
    have ha' : a ∈ kernelOn f K := ha
    rw [h, mem_bot] at ha'
    rw [ha', map_one]
  have := kernelOn_normal f ht
  obtain ⟨N, hle, hN⟩ := exists_isMinimalNormal (kernelOn f K) hker
  exact ⟨N, hN, fun x hx b hb => hle hb x hx⟩

omit [Finite G] in
/-- Let a finite group of operators act on a simple group. If no proper stable subgroup is fixed
pointwise only by operators acting trivially, then the normalizer of every nontrivial proper
stable subgroup is fixed pointwise by a minimal normal subgroup of operators. -/
theorem NoProperFaithfulStable.normalizer_le_fixedGroup [IsSimpleGroup G]
    {f : A →* MulAut G} (hn : NoProperFaithfulStable f) {K : Subgroup G} (hb : K ≠ ⊥) (hK : K ≠ ⊤)
    (ht : Stable f K) : ∃ N : Subgroup A, IsMinimalNormal N ∧
      normalizer (K : Set G) ≤ fixedGroup f N := by
  refine hn.le_fixedGroup (fun h => ?_) ht.normalizer
  rcases (normalizer_eq_top_iff.mp h).eq_bot_or_eq_top with h | h
  · exact hb h
  · exact hK h

omit [Finite A] [Finite G] in
/-- For a faithful action, the points fixed by a nontrivial subgroup of operators form a proper
subgroup. -/
theorem fixedGroup_ne_top (f : A →* MulAut G) (hi : Function.Injective f) (B : Subgroup A)
    (hb : B ≠ ⊥) : fixedGroup f B ≠ ⊤ := by
  intro he
  apply hb
  apply le_bot_iff.mp
  intro a ha
  rw [mem_bot]
  apply hi
  rw [map_one]
  apply MulEquiv.ext
  intro x
  have h : x ∈ fixedGroup f B := he.symm ▸ mem_top x
  exact h a ha

/-- Every Sylow subgroup of a finite nonsoluble group is proper. -/
theorem sylow_ne_top_of_not_isSolvable (hn : ¬ Group.IsSolvable G) {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) : P.toSubgroup ≠ ⊤ := by
  have := P.isPGroup.isNilpotent
  have ht : Group.IsSolvable P.toSubgroup := inferInstance
  intro h
  rw [h] at ht
  exact hn (Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype)
    (fun x => ⟨⟨x, mem_top x⟩, rfl⟩))

end MathlibExt.GroupTheory.CoprimeAction
