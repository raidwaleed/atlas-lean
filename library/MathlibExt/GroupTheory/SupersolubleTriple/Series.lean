/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SupersolubleCyclicSeries
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Sylow

/-!
# Normal cyclic series

A cyclic normal series passes to images. Intersecting it with a nontrivial normal
subgroup and taking the first nontrivial intersection gives a normal cyclic subgroup.
-/

@[expose] public section

namespace SupersolubleTriple

open Subgroup MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted

variable {G L : Type} [Group G] [Group L]

/-- A surjective image of a group with a cyclic normal series has such a series. -/
theorem series_image (h : IsSupersoluble G) (f : G →* L) (hf : Function.Surjective f) :
    IsSupersoluble L := by
  obtain ⟨n, S, h0, hn, step⟩ := h
  refine ⟨n, fun i => (S i).map f, ?_, ?_, ?_⟩
  · simp only [h0, Subgroup.map_bot]
  · simp only [hn, map_top_of_surjective f hf]
  intro i hi
  obtain ⟨hle, hN, x, hx, he⟩ := step i hi
  refine ⟨map_mono hle, hN.map f hf, f x, ⟨x, hx, rfl⟩, ?_⟩
  simp only [he, Subgroup.map_sup, MonoidHom.map_closure, Set.image_singleton]

/-- The trivial group has a normal series of length zero. -/
theorem series_trivial (G : Type) [Group G] [Subsingleton G] : IsSupersoluble G := by
  exact ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun i hi => (Nat.not_lt_zero i hi).elim⟩

/-- A quotient by a nontrivial subgroup of a finite group has smaller cardinality,
by `Subgroup.index_strictAnti` applied to the trivial subgroup. -/
theorem quotient_card_lt [Finite G] {N : Subgroup G} (h : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  simpa only [Subgroup.index_bot, N.index_eq_card] using
    Subgroup.index_strictAnti (bot_lt_iff_ne_bot.mpr h)

private theorem cyclic_intersection {H K N : Subgroup G} [H.Normal] {x : G}
    (he : K = closure {x} ⊔ H) (hd : N ⊓ H = ⊥) : IsCyclic (N ⊓ K : Subgroup G) := by
  let f := QuotientGroup.mk' H
  have hf : f.ker = H := QuotientGroup.ker_mk' _
  have hmap : K.map f = zpowers (f x) := by
    rw [he, Subgroup.map_sup, ← zpowers_eq_closure, MonoidHom.map_zpowers,
      (map_eq_bot_iff H).mpr hf.ge, sup_bot_eq]
  have hcyc : IsCyclic ((N ⊓ K).map f) :=
    isCyclic_of_le ((map_mono inf_le_right).trans hmap.le)
  apply isCyclic_of_injective (f.subgroupMap (N ⊓ K))
  intro a b hab
  apply Subtype.ext
  have heq : f a.val = f b.val := congrArg Subtype.val hab
  have hm : a.val * b.val⁻¹ ∈ N ⊓ H := by
    refine ⟨N.mul_mem a.property.1 (N.inv_mem b.property.1), ?_⟩
    change a.val * b.val⁻¹ ∈ H
    rw [← hf, MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
  rwa [hd, mem_bot, mul_inv_eq_one] at hm

private theorem normal_cyclic_inside (h : IsSupersoluble G) {N : Subgroup G} [N.Normal]
    (hne : N ≠ ⊥) : ∃ K : Subgroup G, K ≤ N ∧ K.Normal ∧ K ≠ ⊥ ∧ IsCyclic K := by
  classical
  obtain ⟨n, S, h0, hn, step⟩ := h
  have hex : ∃ i, N ⊓ S i ≠ ⊥ := ⟨n, by rwa [hn, inf_top_eq]⟩
  have hle := Nat.find_min' hex (m := n) (by rwa [hn, inf_top_eq])
  have hpos := Nat.find_spec hex
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find hex ≠ 0 from by
    intro he
    exact hpos (by rw [he, h0, inf_bot_eq]))
  rw [hi] at hle hpos
  have hprev : N ⊓ S i = ⊥ := not_not.mp (Nat.find_min hex (by rw [hi]; exact Nat.lt_succ_self i))
  obtain ⟨_, hnorm, x, _, he⟩ := step i hle
  have hnext : (S (i + 1)).Normal := by
    rcases hle.eq_or_lt with heq | hlt
    · change i + 1 = n at heq
      rw [heq, hn]
      exact normal_top
    · exact (step _ hlt).2.1
  exact ⟨N ⊓ S (i + 1), inf_le_left, inferInstance, hpos, cyclic_intersection he hprev⟩

/-- Every nontrivial normal subgroup of a finite supersoluble group contains a subgroup
of prime order normal in the whole group. -/
theorem normal_prime_inside [Finite G] (h : IsSupersoluble G) {N : Subgroup G} [N.Normal]
    (hne : N ≠ ⊥) : ∃ S : Subgroup G, S ≤ N ∧ S.Normal ∧ (Nat.card S).Prime := by
  obtain ⟨K, hKN, hK, hneK, hcyc⟩ := normal_cyclic_inside h hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt card_eq_one.mp hneK)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let T := zpowers x
  have ht : T.Characteristic := by
    apply characteristic_iff_map_eq.mpr
    intro e
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr (card_map_of_injective e.injective)
  refine ⟨T.map K.subtype, (map_subtype_le T).trans hKN, inferInstance, ?_⟩
  rwa [card_map_of_injective K.subtype_injective, Nat.card_zpowers, hx]

end SupersolubleTriple
