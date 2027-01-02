/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SupersolubleTriple.Series
public import Mathlib.GroupTheory.Commutator.Basic

/-!
# Reducing a normal prime-power subgroup to an elementary abelian group

In a group with supersoluble proper quotients, take a cyclic layer above the center of
a normal $p$-subgroup. A second layer, above the centralizer of the first, produces a
cyclic normal subgroup by taking commutators. In the abelian case use powers instead.
-/

@[expose] public section

namespace SupersolubleTriple

open Subgroup MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted
open scoped commutatorElement IsMulCommutative

variable {G : Type} [Group G]

/-- Every quotient by a nontrivial normal subgroup has a cyclic normal series. -/
def ProperQuotients (G : Type) [Group G] : Prop :=
  ∀ N : Subgroup G, ∀ [N.Normal], N ≠ ⊥ → IsSupersoluble (G ⧸ N)

variable [Finite G] {P N X Y : Subgroup G} {p : ℕ} [Fact p.Prime]

private theorem center_nontrivial (hp : IsPGroup p P) (hne : P ≠ ⊥) :
    P ⊓ centralizer (P : Set G) ≠ ⊥ := by
  have : Nontrivial P := (nontrivial_iff_ne_bot P).mpr hne
  have hc := hp.bot_lt_center.ne'
  intro he
  apply hc
  apply eq_bot_iff.mpr
  intro x hx
  have hmem : (x : G) ∈ P ⊓ centralizer (P : Set G) := by
    refine ⟨x.property, mem_centralizer_iff.mpr fun y hy => ?_⟩
    exact congrArg Subtype.val (mem_center_iff.mp hx ⟨y, hy⟩)
  rw [he, mem_bot] at hmem
  exact mem_bot.mpr (Subtype.ext hmem)

private theorem central_layer [P.Normal] [N.Normal] (hp : IsPGroup p P)
    (hq : ProperQuotients G) (hn : N ≠ ⊥) (hlt : N < P) :
    ∃ X : Subgroup G, X.Normal ∧ N < X ∧ X ≤ P ∧ ⁅P, X⁆ ≤ N ∧
      ∃ x ∈ X, ∀ a ∈ X, ∃ i : ℕ, ∃ z ∈ N, a = x ^ i * z := by
  let f := QuotientGroup.mk' N
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
  have hk : f.ker = N := QuotientGroup.ker_mk' N
  have hP := ‹P.Normal›.map f hf
  have hne : P.map f ≠ ⊥ := fun he => hlt.not_ge (((P.map_eq_bot_iff).mp he).trans hk.le)
  obtain ⟨S, hs, hS, hprime⟩ := normal_prime_inside (hq N hn)
    (center_nontrivial (hp.map f) hne)
  have : Fact (Nat.card S).Prime := ⟨hprime⟩
  have : IsCyclic S := isCyclic_of_prime_card (p := Nat.card S) rfl
  have hns : N < S.comap f := by
    refine lt_of_le_of_ne (hk.ge.trans (f.ker_le_comap S)) ?_
    intro eq
    apply hprime.ne_one
    rw [card_eq_one, ← map_comap_eq_self_of_surjective hf S, ← eq, Subgroup.map_eq_bot_iff]
    exact hk.ge
  have hle : S.comap f ≤ P := by
    have he : (P.map f).comap f = P := by rw [comap_map_eq, hk, sup_eq_left.mpr hlt.le]
    exact (comap_mono (hs.trans inf_le_left)).trans he.le
  refine ⟨S.comap f, hS.comap f, hns, hle, ?_, ?_⟩
  · refine le_trans ?_ hk.le
    rw [← Subgroup.map_eq_bot_iff, map_commutator, map_comap_eq_self_of_surjective hf,
      commutator_eq_bot_iff_le_centralizer, le_centralizer_iff]
    exact hs.trans inf_le_right
  · obtain ⟨s, hgen⟩ := IsCyclic.exists_monoid_generator (α := S)
    obtain ⟨x, hx⟩ := hf s.val
    refine ⟨x, show f x ∈ S by rw [hx]; exact s.property, ?_⟩
    intro a ha
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).mp (hgen ⟨f a, ha⟩)
    have he : f (x ^ i) = f a := by rw [map_pow, hx]; exact congrArg Subtype.val hi
    refine ⟨i, (x ^ i)⁻¹ * a, ?_, (mul_inv_cancel_left _ _).symm⟩
    rw [← hk, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

omit [Finite G] in
private theorem cyclic_commutator (hx : X ≤ P) (hy : Y ≤ P)
    (hc : ⁅P, X⁆ ≤ centralizer (P : Set G)) {x y : G} (hx' : x ∈ X) (hy' : y ∈ Y)
    (gx : ∀ a ∈ X, ∃ i : ℕ, ∃ z ∈ P ⊓ centralizer (P : Set G), a = x ^ i * z)
    (gy : ∀ b ∈ Y, ∃ i : ℕ, ∃ z ∈ P ⊓ centralizer (X : Set G), b = y ^ i * z) :
    IsCyclic (⁅Y, X⁆ : Subgroup G) := by
  apply isCyclic_of_le (H' := zpowers ⁅y, x⁆)
  apply commutator_le.mpr
  intro b hb a ha
  obtain ⟨i, z, hz, rfl⟩ := gx a ha
  obtain ⟨j, t, ht, rfl⟩ := gy b hb
  have hz' : ⁅y ^ j, z⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_centralizer_iff.mp hz.2 _ (P.pow_mem (hy hy') j))
  have ht' : ⁅t, x ^ i * z⁆ = 1 := commutatorElement_eq_one_iff_mul_comm.mpr
    (mem_centralizer_iff.mp ht.2 _ ha).symm
  have hcy : Commute y ⁅y, x ^ i⁆ := mem_centralizer_iff.mp
    (hc (commutator_mem_commutator (hy hy') (X.pow_mem hx' i))) _ (hy hy')
  have hcx : Commute x ⁅y, x⁆ := mem_centralizer_iff.mp
    (hc (commutator_mem_commutator (hy hy') hx')) _ (hx hx')
  rw [commutatorElement_mul_left_eq_conj_mul, ht', mul_one, mul_inv_cancel, one_mul,
    commutatorElement_mul_right_eq_mul_conj, hz', mul_one, mul_inv_cancel_right,
    ← hcy.commutatorElement_pow_left, ← hcx.commutatorElement_pow_right]
  exact pow_mem (pow_mem (mem_zpowers _) _) _

private theorem abelian_of_quotients [P.Normal] (hp : IsPGroup p P) (hne : P ≠ ⊥)
    (hq : ProperQuotients G) (hmin : ∀ T : Subgroup G, T.Normal → IsCyclic T → T = ⊥) :
    IsMulCommutative P := by
  let Z := P ⊓ centralizer (P : Set G)
  have hz : Z ≠ ⊥ := center_nontrivial hp hne
  by_contra hn
  have hlt : Z < P := lt_of_le_of_ne inf_le_left fun he =>
    hn (le_centralizer_iff_isMulCommutative.mp (inf_eq_left.mp he))
  obtain ⟨X, hX, hZX, hx, hc, x, hx', gx⟩ := central_layer hp hq hz hlt
  let T := P ⊓ centralizer (X : Set G)
  have hzt : Z ≤ T := inf_le_inf_left _ (centralizer_le hx)
  have htp : T < P := lt_of_le_of_ne inf_le_left fun he =>
    hZX.not_ge (le_inf hx (le_centralizer_iff.mp (inf_eq_left.mp he)))
  obtain ⟨Y, hY, hTY, hy, _, y, hy', gy⟩ := central_layer hp hq (ne_bot_of_le_ne_bot hz hzt) htp
  have hcyc := cyclic_commutator hx hy (hc.trans inf_le_right) hx' hy' gx gy
  have hbot := hmin ⁅Y, X⁆ inferInstance hcyc
  exact hTY.not_ge (le_inf hy (commutator_eq_bot_iff_le_centralizer.mp hbot))

private theorem exponent_of_quotients [P.Normal] [IsMulCommutative P] (hp : IsPGroup p P)
    (hne : P ≠ ⊥) (hq : ProperQuotients G)
    (hmin : ∀ T : Subgroup G, T.Normal → IsCyclic T → T = ⊥) : ∀ x : P, x ^ p = 1 := by
  let E := (powMonoidHom (α := P) p).ker
  have hchar : E.Characteristic := by
    apply characteristic_iff_le_comap.mpr
    intro e x hx
    change x ^ p = 1 at hx
    change e x ^ p = 1
    rw [← map_pow, hx, map_one]
  let N := E.map P.subtype
  have hn : N ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p
      (hp.card_eq_or_dvd.resolve_left (mt card_eq_one.mp hne))
    intro he
    have hxE : x ∈ E := by change x ^ p = 1; rw [← hx, pow_orderOf_eq_one]
    have hbot := (Subgroup.map_eq_bot_iff_of_injective E P.subtype_injective).mp he
    have hx1 : x = 1 := mem_bot.mp (hbot ▸ hxE)
    exact (Fact.out : p.Prime).ne_one (hx.symm.trans (by rw [hx1, orderOf_one]))
  have killed {z : G} (hz : z ∈ N) : z ^ p = 1 := by
    obtain ⟨u, hu, rfl⟩ := hz
    change u ^ p = 1 at hu
    rw [← map_pow, hu, map_one]
  suffices P ≤ N from fun x => Subtype.ext (killed (this x.property))
  by_contra h
  obtain ⟨X, hX, hNX, hx, _, x, hx', gx⟩ := central_layer hp hq hn
    (lt_of_le_not_ge (map_subtype_le E) h)
  have hpowers (a : G) (ha : a ∈ X) : a ^ p ∈ zpowers (x ^ p) := by
    obtain ⟨i, z, hz, rfl⟩ := gx a ha
    have hcomm : Commute (x ^ i) z := mem_centralizer_iff.mp
      (le_centralizer P (map_subtype_le E hz)) _ (P.pow_mem (hx hx') i)
    rw [hcomm.mul_pow, killed hz, mul_one, pow_right_comm]
    exact pow_mem (mem_zpowers _) _
  have hnorm : (zpowers (x ^ p)).Normal := by
    constructor
    intro a ha g
    change MulAut.conj g a ∈ zpowers (x ^ p)
    apply (show zpowers (x ^ p) ≤ (zpowers (x ^ p)).comap (MulAut.conj g).toMonoidHom from ?_) ha
    rw [zpowers_le, mem_comap, map_pow]
    exact hpowers _ (hX.conj_mem _ hx' g)
  have he := hmin (zpowers (x ^ p)) hnorm inferInstance
  apply hNX.not_ge
  intro a ha
  have ha1 : a ^ p = 1 := mem_bot.mp (he ▸ hpowers a ha)
  refine ⟨⟨a, hx ha⟩, ?_, rfl⟩
  exact Subtype.ext ha1

/-- In a finite group with supersoluble proper quotients and no nontrivial cyclic
normal subgroup, every nontrivial normal `p`-subgroup for a prime `p` is abelian
and every element of it has `p`th power one. -/
theorem elementary_of_quotients [P.Normal] (hp : IsPGroup p P) (hne : P ≠ ⊥)
    (hq : ProperQuotients G) (hmin : ∀ T : Subgroup G, T.Normal → IsCyclic T → T = ⊥) :
    IsMulCommutative P ∧ ∀ x : P, x ^ p = 1 := by
  have hc := abelian_of_quotients hp hne hq hmin
  exact ⟨hc, exponent_of_quotients hp hne hq hmin⟩

end SupersolubleTriple
