/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SupersolubleTriple.Series

/-!
# The largest prime in a supersoluble group

The Frattini argument bounds the number of Sylow subgroups by the order of a normal
subgroup when their images modulo that subgroup are normal.
-/

@[expose] public section

namespace SupersolubleTriple

open Subgroup MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted

variable {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

private theorem count_le_kernel (P : Sylow p G) (N : Subgroup G) [N.Normal]
    (hn : (P.1 ⊔ N).Normal) : Nat.card (Sylow p G) ≤ Nat.card N := by
  have htop : N ⊔ normalizer (P : Set G) = ⊤ := by
    have h := P.normalizer_sup_eq_top' (N := P.1 ⊔ N) le_sup_left
    have hle : P.1 ≤ normalizer (P : Set G) := le_normalizer
    rw [← sup_assoc, sup_eq_left.mpr hle, sup_comm] at h
    exact h
  apply Nat.card_le_card_of_surjective (fun n : N => (n : G) • P)
  intro Q
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P Q
  obtain ⟨n, hn, x, hx, rfl⟩ := mem_sup_of_normal_left.mp (htop.ge (mem_top g))
  exact ⟨⟨n, hn⟩, by rw [mul_smul, Sylow.smul_eq_iff_mem_normalizer.mpr hx]⟩

/-- In a finite supersoluble group a Sylow subgroup for a prime at least as large as
every prime divisor of the group order is normal, even if that prime does not divide
the order. -/
theorem normal_sylow (h : IsSupersoluble G)
    (hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q ≤ p) (P : Sylow p G) : P.Normal := by
  classical
  generalize he : Nat.card G = n
  induction n using Nat.strong_induction_on generalizing G with
  | ind n ih =>
    subst n
    cases subsingleton_or_nontrivial G with
    | inl hG =>
      rw [show P.1 = ⊤ from Subsingleton.elim _ _]
      exact normal_top
    | inr hG =>
      obtain ⟨N, _, hN, hpN⟩ := normal_prime_inside h (N := ⊤) top_ne_bot
      have hne : N ≠ ⊥ := mt card_eq_one.mpr hpN.ne_one
      let f := QuotientGroup.mk' N
      have hf : Function.Surjective f := QuotientGroup.mk'_surjective N
      have hn : (P.1 ⊔ N).Normal := by
        have hq := ih _ (quotient_card_lt hne) (series_image h f hf)
          (fun r hr hd => hmax r hr (hd.trans (card_quotient_dvd_card N)))
          (P.mapSurjective hf) rfl
        rw [Sylow.coe_mapSurjective] at hq
        have hc := hq.comap f
        rwa [comap_map_eq, show f.ker = N from QuotientGroup.ker_mk' N] at hc
      have hle := (count_le_kernel P N hn).trans (hmax _ hpN N.card_subgroup_dvd_card)
      have hp : p.Prime := Fact.out
      have hmod := card_sylow_modEq_one p G
      have hlt := lt_of_le_of_ne hle (fun he => P.not_dvd_index
        (dvd_trans (dvd_of_eq he.symm) P.card_dvd_index))
      have : Subsingleton (Sylow p G) :=
        (Nat.card_eq_one_iff_unique.mp (hmod.eq_of_lt_of_lt hlt hp.one_lt)).1
      exact P.normal_of_subsingleton

end SupersolubleTriple
