/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
public import MathlibExt.GroupTheory.BurnsidePaqb.ClassSum

/-!
Solvable-induction stage of the complete Burnside proof.

Authors: Muse Spark 1.3
Source archive: burnside_proof.zip
SHA-256: d9da7df82e467d9fa587892eeef9f51e2b83df0588175653bd1d16264b09dd00

The statements of this module are mechanically ported from the audited source
`extracted/Burnside/SolvableInduction.lean`; their proofs have since been shortened.
-/

namespace BurnsidePaqb

@[expose] public section

universe u

variable {G : Type u} [Group G] [Fintype G]

/-- **Divisors of $p^a q^b$.** Let $p$ and $q$ be primes and let $a$ and $b$ be natural numbers.
Every natural number $d$ dividing $p^a q^b$ has the form $d = p^{a'} q^{b'}$ for some natural
numbers $a'$ and $b'$. -/
theorem eq_prime_pow_mul_of_dvd {p q a b d : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hdvd : d ∣ p ^ a * q ^ b) :
    ∃ a' b', d = p ^ a' * q ^ b' := by
  obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hdvd
  obtain ⟨a', -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
  obtain ⟨b', -, rfl⟩ := (Nat.dvd_prime_pow hq).mp hy
  exact ⟨a', b', rfl⟩

/-- **Groups of prime order are solvable.** Every finite group whose order is a prime number is
solvable. -/
theorem isSolvable_of_prime_card (r : ℕ) (hr : r.Prime)
    (hcard : Fintype.card G = r) : Group.IsSolvable G := by
  have : Fact r.Prime := ⟨hr⟩
  have := isCyclic_of_prime_card (Nat.card_eq_fintype_card.trans hcard)
  let := IsCyclic.commGroup (α := G)
  infer_instance

/-- **Burnside's $p^a q^b$ theorem from the prime-power class corollary.** Suppose that every
finite simple group $H$ having an element $h \ne 1$ whose conjugacy class has size $r^k$ for some
prime $r$ and some $k \ge 1$ has prime order. Then for all primes $p$ and $q$ and all natural
numbers $a$ and $b$, every finite group $G$ of order $p^a q^b$ is solvable.

Source: Bielefeld Theorem 7. -/
theorem burnside_paqb_of_simple_prime
    (C6 : ∀ {H : Type u} [Group H] [Fintype H], IsSimpleGroup H →
      (∃ g : H, g ≠ 1 ∧ IsPrimePow (conjClass g).card) →
      ∃ r : ℕ, r.Prime ∧ Fintype.card H = r)
    (p q : ℕ) (a b : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hcard : Fintype.card G = p ^ a * q ^ b) : Group.IsSolvable G := by
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G a b with
  | _ n ih =>
    subst hn
    have small (H : Type u) [Group H] [Finite H] (hlt : Nat.card H < Nat.card G)
        (hd : Nat.card H ∣ Nat.card G) : Group.IsSolvable H := by
      let := Fintype.ofFinite H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard] at hd
      obtain ⟨a', b', h⟩ := eq_prime_pow_mul_of_dvd hp hq hd
      exact ih _ hlt a' b' h rfl
    rcases subsingleton_or_nontrivial G with _ | _
    · infer_instance
    by_cases hs : IsSimpleGroup G
    · obtain ⟨g, hg1, r, hr, k, hk⟩ : ∃ g : G, g ≠ 1 ∧ ∃ r : ℕ, r.Prime ∧ ∃ k,
          (conjClass g).card = r ^ k := by
        rcases Nat.eq_zero_or_pos b with rfl | hb
        · have ha : a ≠ 0 := by
            rintro rfl
            exact Fintype.one_lt_card.ne' hcard
          obtain ⟨g, hg, k, -, h⟩ := exists_ne_one_class_prime_pow hq hp
            (hcard.trans (mul_comm _ _)) (Nat.pos_of_ne_zero ha)
          exact ⟨g, hg, q, hq, k, h⟩
        · obtain ⟨g, hg, k, -, h⟩ := exists_ne_one_class_prime_pow hp hq hcard hb
          exact ⟨g, hg, p, hp, k, h⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · -- the class of `g` is a single point, so `g` is central
        have hg : g ∈ conjClass g := mem_conjClass_iff.mpr (IsConj.refl g)
        have hc : g ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun h =>
          mul_inv_eq_iff_eq_mul.mp
            (Finset.card_le_one.mp hk.le _ (conj_mem_conjClass g h g hg) _ hg)
        let := Group.commGroupOfCenterEqTop
          ((IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center G)).resolve_left
            fun h => hg1 (Subgroup.mem_bot.mp (h ▸ hc)))
        infer_instance
      · obtain ⟨r, hr, h⟩ := C6 hs ⟨g, hg1, hk ▸ hr.isPrimePow.pow hk0⟩
        exact isSolvable_of_prime_card r hr h
    · obtain ⟨N, hN, hb, ht⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
        by_contra! h
        exact hs ⟨fun N hN => or_iff_not_imp_left.mpr (h N hN)⟩
      refine (Group.isSolvable_iff_subgroup_quotient N).mpr
        ⟨small N (lt_of_le_of_ne N.card_le_card_group (mt N.eq_top_of_card_eq ht))
          N.card_subgroup_dvd_card, small (G ⧸ N) ?_ N.card_quotient_dvd_card⟩
      rw [N.card_eq_card_quotient_mul_card_subgroup]
      exact lt_mul_of_one_lt_right Nat.card_pos (N.one_lt_card_iff_ne_bot.mpr hb)

end

end BurnsidePaqb
