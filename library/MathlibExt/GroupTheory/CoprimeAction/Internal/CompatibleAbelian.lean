/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import MathlibExt.GroupTheory.CoprimeActionDecomposition

/-!
# An abelian group of operators inverted by an involution

Let a finite abelian group `U` of odd order act faithfully and coprimely on a finite abelian
group `V`. Suppose an automorphism `z` of `V` with square one inverts `U` by conjugation. Let
`b` be an automorphism of odd order normalizing `U` and fixing all the fixed points of `z`.
If the displacements under `b` generate `U`, then `U` is trivial. The norm over `U` shows that
`U` fixes the fixed points of `z`, and then `z` acts by inversion on each displacement image.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction.Internal

open Subgroup

private lemma fixed_of_fixed_square {G : Type} [Group G] {α : MulAut G} {n : ℕ} (ho : Odd n)
    (hn : α ^ n = 1) {x : G} (hx : α (α x) = x) : α x = x := by
  have ho' := ho.of_dvd_nat (orderOf_dvd_of_pow_eq_one hn)
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (x := α) (Nat.coprime_two_left.mpr ho')
  have hm : α ^ 2 ∈ MulAction.stabilizer (MulAut G) x := by
    rw [pow_two]
    exact MulAction.mem_stabilizer_iff.mpr hx
  exact MulAction.mem_stabilizer_iff.mp (hk ▸ (MulAction.stabilizer (MulAut G) x).pow_mem hm k)

variable {V : Type} [CommGroup V] [Finite V] {U : Subgroup (MulAut V)} {b z : MulAut V}

private lemma norm_permutations (hb : Odd (orderOf b))
    (hab : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x)
    (hn : ∀ x ∈ U, MulAut.conj b x ∈ U)
    (hd : U ≤ closure {d | ∃ x ∈ U, d = x⁻¹ * MulAut.conj b x}) :
    ∃ P D : U ≃ U, (∀ x : U, (P x).val = x.val * MulAut.conj b x.val) ∧
      ∀ x : U, (D x).val = x.val * (MulAut.conj b x.val)⁻¹ := by
  let _ : CommGroup U := { (inferInstance : Group U) with
    mul_comm := fun x y => Subtype.ext (hab _ x.2 _ y.2) }
  let β : U →* U := {
    toFun x := ⟨MulAut.conj b x, hn x x.2⟩
    map_one' := Subtype.ext (map_one (MulAut.conj b))
    map_mul' := fun x y => Subtype.ext (map_mul (MulAut.conj b) (x : MulAut V) y) }
  let d : U →* U := MonoidHom.id U * β⁻¹
  let p : U →* U := MonoidHom.id U * β
  have hd' : U ≤ d.range.map U.subtype := by
    apply hd.trans
    rw [closure_le]
    rintro _ ⟨x, hx, rfl⟩
    let y : U := ⟨x, hx⟩
    refine ⟨y⁻¹ * β y, ⟨y⁻¹, ?_⟩, rfl⟩
    change y⁻¹ * (β y⁻¹)⁻¹ = _
    rw [map_inv, inv_inv]
  have hds : Function.Surjective d := by
    intro x
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hd' x.2
    exact ⟨y, Subtype.ext hy⟩
  have hdb : Function.Bijective d := ⟨Finite.injective_iff_surjective.mpr hds, hds⟩
  have hpi : Function.Injective p := by
    refine (injective_iff_map_eq_one p).mpr fun x hx => ?_
    have hβ : β x = x⁻¹ := eq_inv_of_mul_eq_one_right (show x * β x = 1 from hx)
    have hβ2 : β (β x) = x := by rw [hβ, map_inv, hβ, inv_inv]
    have hfix : β x = x := by
      apply Subtype.ext
      refine fixed_of_fixed_square (α := MulAut.conj b) hb ?_ (congrArg Subtype.val hβ2)
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    apply hdb.1
    rw [map_one]
    change x * (β x)⁻¹ = 1
    rw [hfix, mul_inv_cancel]
  exact ⟨Equiv.ofBijective p ⟨hpi, Finite.surjective_of_injective hpi⟩, Equiv.ofBijective d hdb,
    fun _ => rfl, fun _ => rfl⟩

omit [Finite V] in
private lemma intertwine (a x : MulAut V) (v : V) :
    a (x v) = (MulAut.conj a x) (a v) := by
  rw [MulAut.conj_apply, MulAut.mul_apply, MulAut.mul_apply]
  simp

private lemma fixes_positive (ho : Odd (Nat.card U)) (co : Nat.Coprime (Nat.card U) (Nat.card V))
    (hfixed : ∀ v : V, z v = v → b v = v) (hinv : ∀ x ∈ U, MulAut.conj z x = x⁻¹)
    (P D : U ≃ U) (hP : ∀ x : U, (P x).val = x.val * MulAut.conj b x.val)
    (hD : ∀ x : U, (D x).val = x.val * (MulAut.conj b x.val)⁻¹)
    {w : V} (hw : z w = w) : ∀ y ∈ U, y w = w := by
  let _ := Fintype.ofFinite U
  let F : U → V := fun x => x.val w
  have hterm (x : U) : F (P x) * F (D x) = F (x ^ 2) * w := by
    have hpair : z (x.val w * x.val⁻¹ w) = x.val w * x.val⁻¹ w := by
      rw [map_mul, intertwine z x.val, intertwine z x.val⁻¹, map_inv, hinv _ x.2, hw,
        inv_inv, mul_comm]
    have h := hfixed _ hpair
    rw [map_mul, intertwine b x.val, intertwine b x.val⁻¹, map_inv, hfixed w hw] at h
    have h1 := congrArg x.val h
    rw [map_mul, map_mul] at h1
    simp only [F, hP, hD, MulAut.mul_apply, pow_two, Subgroup.coe_mul]
    simpa using h1
  have hprod : ∏ x : U, F x = w ^ Nat.card U := by
    have h := Finset.prod_congr (s₁ := Finset.univ) rfl (fun x _ => hterm x)
    have hsq : (∏ x : U, F (x ^ 2)) = ∏ x : U, F x :=
      Equiv.prod_comp (powCoprime (Nat.coprime_two_right.mpr ho)) F
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Equiv.prod_comp P F,
      Equiv.prod_comp D F, hsq, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at h
    exact mul_left_cancel h
  intro y hy
  apply (powCoprime co.symm).injective
  change (y w) ^ Nat.card U = w ^ Nat.card U
  rw [← map_pow, ← hprod, map_prod]
  exact Equiv.prod_comp (Equiv.mulLeft (⟨y, hy⟩ : U)) F

private lemma trivial_displacement {x : MulAut V} {n : ℕ} (hx : x ^ n = 1)
    (co : Nat.Coprime n (Nat.card V)) (v : V) (hf : x (v⁻¹ * x v) = v⁻¹ * x v) :
    v⁻¹ * x v = 1 := by
  have hfix (a : zpowers x) : a • (v⁻¹ * x v) = v⁻¹ * x v :=
    MulAction.mem_stabilizer_iff.mp (show (a : MulAut V) ∈ MulAction.stabilizer (MulAut V) _ from
      zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr hf) a.2)
  obtain ⟨e, he⟩ := fixedPoints_mulEquiv (zpowers x) V
    (co.coprime_dvd_left (Nat.card_zpowers x ▸ orderOf_dvd_of_pow_eq_one hx))
  have h := (he ⟨_, hfix⟩ 1).trans
    ((mul_comm _ _).trans (he 1 ⟨_, subset_closure ⟨v, ⟨x, mem_zpowers x⟩, rfl⟩⟩).symm)
  exact congrArg Subtype.val (congrArg Prod.fst (e.injective h))

/- Let an abelian group `U` of odd order act faithfully and coprimely on a finite abelian group.
Suppose `z` of square one inverts `U` by conjugation and `b` of odd order normalizes `U`, fixes
all the fixed points of `z`, and generates `U` by displacements. Then `U` is trivial. -/
theorem compatible_abelian {V : Type} [CommGroup V] [Finite V] (U : Subgroup (MulAut V))
    (b z : MulAut V) (ho : Odd (Nat.card U)) (co : Nat.Coprime (Nat.card U) (Nat.card V))
    (hb : Odd (orderOf b)) (hz : z ^ 2 = 1) (hfixed : ∀ v : V, z v = v → b v = v)
    (hab : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x) (hn : ∀ x ∈ U, MulAut.conj b x ∈ U)
    (hinv : ∀ x ∈ U, MulAut.conj z x = x⁻¹)
    (hd : U ≤ Subgroup.closure {d | ∃ x ∈ U, d = x⁻¹ * MulAut.conj b x}) : U = ⊥ := by
  obtain ⟨P, D, hP, hD⟩ := norm_permutations hb hab hn hd
  rw [eq_bot_iff]
  intro x hx
  rw [mem_bot]
  apply MulEquiv.ext
  intro v
  have hxpow := orderOf_dvd_iff_pow_eq_one.mp (Subgroup.orderOf_dvd_natCard U hx)
  have hpos := fun (u : V) (hu : z u = u) => fixes_positive ho co hfixed hinv P D hP hD hu x hx
  have hzx (w : V) : z (x w) = x⁻¹ (z w) := by rw [intertwine, hinv x hx]
  let δ := fun u : V => u⁻¹ * x u
  have hneg (u : V) : z (δ u) = (δ u)⁻¹ := by
    have hs : z (z (δ u) * δ u) = z (δ u) * δ u := by
      rw [map_mul, ← MulAut.mul_apply, ← pow_two, hz, MulAut.one_apply, mul_comm]
    have hδ : z (δ u) * δ u = δ (u * (z (x u))⁻¹) := by
      unfold δ
      rw [map_mul z, map_inv, map_mul x, map_inv x, hzx, MulAut.apply_inv_self,
        mul_inv_rev, inv_inv]
      have rot (a b c d : V) : a * b * (c * d) = b * c * (d * a) := by
        rw [mul_assoc, mul_comm a, ← mul_assoc b c d, mul_assoc (b * c)]
      exact rot _ _ _ _
    have h := hpos _ hs
    rw [hδ] at h
    exact eq_inv_of_mul_eq_one_left (hδ.trans (trivial_displacement hxpow co _ h))
  have hsq : x (x (δ v)) = δ v := by
    have he : x (δ v) = δ (x v) := by simp [δ]
    have h1 := hzx (δ v)
    rw [he, hneg, hneg, ← he, map_inv] at h1
    have h2 : x (δ v) = x⁻¹ (δ v) := inv_injective h1
    rw [h2]
    simp
  exact (inv_mul_eq_one.mp (trivial_displacement hxpow co v
    (fixed_of_fixed_square ho hxpow hsq))).symm

end MathlibExt.GroupTheory.CoprimeAction.Internal
