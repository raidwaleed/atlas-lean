/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Abelianization.Defs
import MathlibExt.GroupTheory.CyclicAmalgamCenter
import MathlibExt.GroupTheory.FreeProductTorsion

/-!
# The two orders in a free product of finite cyclic groups

Let `m` and `n` be natural numbers greater than one. An element of finite order in `ℤ/m * ℤ/n` is
conjugate into a factor, so the largest order of such an element is the larger one of `m` and `n`.
The abelianization has order `m * n`. The maximum and the product determine `m` and `n` up to order.
The quotient of `⟨a, b | a ^ m = b ^ n⟩` by its center is `ℤ/m * ℤ/n`, so this group determines `m`
and `n` up to order as well.
-/

open Monoid.Coprod Multiplicative

/- The abelianization of a free product of two commutative groups has the order of their product. -/
private theorem card_abelianization_coprod (G H : Type*) [CommGroup G] [CommGroup H] :
    Nat.card (Group.Abelianization (Monoid.Coprod G H)) = Nat.card G * Nat.card H := by
  let f : Group.Abelianization (Monoid.Coprod G H) →* G × H := Group.Abelianization.lift toProd
  let k : G × H →* Group.Abelianization (Monoid.Coprod G H) :=
    (Group.Abelianization.of.comp inl).coprod (Group.Abelianization.of.comp inr)
  have h1 : k.comp f = .id _ := by ext <;> simp [f, k]
  have h2 : f.comp k = .id _ := by ext <;> simp [f, k]
  rw [Nat.card_congr (f.toMulEquiv k h1 h2).toEquiv, Nat.card_prod]

/- An element of finite order in `ℤ/k * ℤ/l` has order at most the larger one of `k` and `l`. -/
private theorem orderOf_le {k l : ℕ} (hk : 1 < k) (hl : 1 < l)
    {z : Monoid.Coprod (Multiplicative (ZMod k)) (Multiplicative (ZMod l))} (hz : IsOfFinOrder z) :
    orderOf z ≤ max k l := by
  have := NeZero.mk (show k ≠ 0 by omega)
  have := NeZero.mk (show l ≠ 0 by omega)
  rcases isOfFinOrder_iff.mp hz with ⟨g, -, h⟩ | ⟨g, -, h⟩ <;> obtain ⟨c, rfl⟩ := isConj_iff.mp h
  · rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, orderOf_injective _ inl_injective]
    exact (Nat.le_of_dvd (by omega) ((orderOf_dvd_natCard g).trans (Nat.card_zmod k).dvd)).trans
      (le_max_left _ _)
  · rw [← MulAut.conj_apply, MulEquiv.orderOf_eq, orderOf_injective _ inr_injective]
    exact (Nat.le_of_dvd (by omega) ((orderOf_dvd_natCard g).trans (Nat.card_zmod l).dvd)).trans
      (le_max_right _ _)

/- An injective homomorphism keeps the order of the generator of `ℤ/n`. -/
private theorem orderOf_map_ofAdd_one {G : Type*} [Group G] {n : ℕ}
    {f : Multiplicative (ZMod n) →* G} (hf : Function.Injective f) : orderOf (f (ofAdd 1)) = n := by
  rw [orderOf_injective _ hf, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/- An isomorphism does not lower the larger one of the two orders. -/
private theorem max_le_of_mulEquiv {m n k l : ℕ} (hm : 1 < m) (hn : 1 < n) (hk : 1 < k)
    (hl : 1 < l) (e : Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n)) ≃*
      Monoid.Coprod (Multiplicative (ZMod k)) (Multiplicative (ZMod l))) :
    max m n ≤ max k l := by
  have h1 := (e.orderOf_eq _).trans (orderOf_map_ofAdd_one (n := m) inl_injective)
  have h2 := (e.orderOf_eq _).trans (orderOf_map_ofAdd_one (n := n) inr_injective)
  exact max_le (h1 ▸ orderOf_le hk hl (orderOf_pos_iff.mp (by omega)))
    (h2 ▸ orderOf_le hk hl (orderOf_pos_iff.mp (by omega)))

/- The larger one of the two orders and their product determine the pair. -/
private theorem sym2_eq {m n k l : ℕ} (hm : 1 < m) (hn : 1 < n) (hk : 1 < k) (hl : 1 < l)
    (e : Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n)) ≃*
      Monoid.Coprod (Multiplicative (ZMod k)) (Multiplicative (ZMod l))) : s(m, n) = s(k, l) := by
  have h1 := (max_le_of_mulEquiv hm hn hk hl e).antisymm (max_le_of_mulEquiv hk hl hm hn e.symm)
  have h2 := Nat.card_congr e.abelianizationCongr.toEquiv
  simp only [card_abelianization_coprod, Nat.card_congr toAdd, Nat.card_zmod] at h2
  have h3 : min m n = min k l := by
    rw [← min_mul_max m n, ← min_mul_max k l, h1] at h2
    exact Nat.eq_of_mul_eq_mul_right (by omega) h2
  rw [Sym2.eq_iff]
  omega

/-- **The orders of the two cyclic factors.** Let $m, n, k, l > 1$ be natural numbers. If the free
products $(ℤ/m) * (ℤ/n)$ and $(ℤ/k) * (ℤ/l)$ are isomorphic, then the unordered pairs $\{m, n\}$ and
$\{k, l\}$ are equal, with repetition allowed. The same holds if the groups
$⟨a, b ∣ a^m = b^n⟩$ and $⟨a, b ∣ a^k = b^l⟩$ are isomorphic.

See also Allen Hatcher, Algebraic Topology, Chapter 1, Cambridge University Press (2002) (not read;
unverified). This formalization makes no claim of independence or priority. -/
public theorem Monoid.Coprod.sym2_eq_of_mulEquiv_zmod {m n k l : ℕ} (hm : 1 < m) (hn : 1 < n)
    (hk : 1 < k) (hl : 1 < l) :
    (Nonempty (Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n)) ≃*
      Monoid.Coprod (Multiplicative (ZMod k)) (Multiplicative (ZMod l))) → s(m, n) = s(k, l)) ∧
    (Nonempty (PresentedGroup ({.of false ^ m * (.of true ^ n)⁻¹} : Set (FreeGroup Bool)) ≃*
      PresentedGroup ({.of false ^ k * (.of true ^ l)⁻¹} : Set (FreeGroup Bool))) →
        s(m, n) = s(k, l)) := by
  refine ⟨fun ⟨e⟩ => sym2_eq hm hn hk hl e, fun ⟨e⟩ => ?_⟩
  -- The quotients by the centers are isomorphic.
  obtain ⟨-, -, h1⟩ := PresentedGroup.center_eq_zpowers_of_pow_eq_pow hm hn
  obtain ⟨-, -, h2⟩ := PresentedGroup.center_eq_zpowers_of_pow_eq_pow hk hl
  obtain ⟨-, hN1, e1, -⟩ := PresentedGroup.exists_quotient_mulEquiv_coprod_zmod m n
  obtain ⟨-, hN2, e2, -⟩ := PresentedGroup.exists_quotient_mulEquiv_coprod_zmod k l
  refine sym2_eq hm hn hk hl ((e1.symm.trans (QuotientGroup.congr _ _ e ?_)).trans e2)
  rw [← h1, ← h2]
  exact Subgroup.map_center_eq e
