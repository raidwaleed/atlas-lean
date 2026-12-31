/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatibleAbelian
public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatibleFixedIndex
public import MathlibExt.GroupTheory.CoprimeAction.Internal.CompatiblePlane

/-!
# The centralizer of a group of automorphisms under compatible operators

Let `V` be a finite abelian group and `R` a subgroup of its automorphism group. Suppose `|R|`
is an odd prime power coprime to `|V|`. Let `b` and `z` be commuting automorphisms of `V`
normalizing `R`, with `b ^ r = 1` for an odd prime `r` coprime to `|R|` and `z ^ 2 = 1`.
If `b` fixes every `z`-fixed point of `V` and centralizes every element of `R` centralized by `z`,
then `b` centralizes all of `R`.

Otherwise take a minimal subgroup of `R` stable under conjugation by `b` and `z` but not
centralized by `b`. A norm argument rules out the abelian case. In the nonabelian case the
commutator of an inverted element with its image gives a nontrivial central shift. At primes
at least five orbit products separate the shifted terms; at three two commutator coordinates
bound the index of the fixed subgroup by nine.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction.Internal

open Subgroup
open scoped commutatorElement

/- Let `R` be an odd `q`-group acting faithfully and coprimely on the finite abelian group `V`.
Suppose `b` of period dividing an odd prime `r` coprime to the order of `R`, and `z` of square
one, commute and normalize `R`. If `b` fixes the `z`-fixed points of both `V` and `R` pointwise,
then `b` centralizes `R`. -/
theorem centralizes_of_fixed_points {V : Type} [CommGroup V] [Finite V]
    {q r : ℕ} [Fact q.Prime] [Fact r.Prime] (R : Subgroup (MulAut V)) (b z : MulAut V)
    (hR : IsPGroup q R) (ho : Odd (Nat.card R)) (hr : Odd r)
    (co : Nat.Coprime (Nat.card R) (Nat.card V)) (hco : Nat.Coprime r (Nat.card R))
    (hb : b ^ r = 1) (hz : z ^ 2 = 1) (hbz : Commute b z)
    (hnb : ∀ x ∈ R, MulAut.conj b x ∈ R) (hnz : ∀ x ∈ R, MulAut.conj z x ∈ R)
    (hfixR : ∀ x ∈ R, MulAut.conj z x = x → MulAut.conj b x = x)
    (hf : ∀ v : V, z v = v → b v = v) : ∀ x ∈ R, MulAut.conj b x = x := by
  by_contra! hm
  have hbr : (MulAut.conj b) ^ r = 1 := by rw [← map_pow, hb, map_one]
  obtain ⟨U, hle, h⟩ := exists_minimalMoved hnb hnz hm (hbz.map MulAut.conj)
    (by rw [← map_pow, hz, map_one]) hfixR
    (hco.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hbr))
  have hU := hR.to_le hle
  have hoU := ho.of_dvd_nat (card_dvd_of_le hle)
  have coU := co.coprime_dvd_left (card_dvd_of_le hle)
  have hrU := hco.coprime_dvd_right (card_dvd_of_le hle)
  obtain ⟨t, ht, htne⟩ := h.moved
  have hUne := h.ne_bot
  by_cases hab : ∀ x ∈ U, ∀ y ∈ U, x * y = y * x
  · exact hUne (compatible_abelian U b z hoU coU (hr.of_dvd_nat (orderOf_dvd_of_pow_eq_one hb))
      hz hf hab h.left (h.inverts_of_abelian hab) h.diff_generate)
  have hqU : q ∣ Nat.card U := by
    obtain ⟨k, hk, hcard⟩ := hU.nontrivial_iff_card.mp ((nontrivial_iff_ne_bot U).mpr hUne)
    exact hcard.symm ▸ dvd_pow_self q hk.ne'
  have hq := hoU.of_dvd_nat hqU
  have hqV := coU.coprime_dvd_left hqU
  obtain ⟨x, hx, hi, hne⟩ := h.exists_noncommuting_image hU hoU
    (hr.of_dvd_nat (orderOf_dvd_of_pow_eq_one hbr)) hab
  by_cases h3 : q = 3
  · subst q
    obtain ⟨F, hF⟩ := h.nine_values hU hqV hz hf hx hi hne
    exact htne (fixed_of_nine_values U (MulAut.conj b) hU h.left hr hrU hbr F hF t ht)
  have hq5 : 5 ≤ q := by
    have h2 := (Fact.out : q.Prime).two_le
    obtain ⟨m, hm⟩ := hq
    omega
  let y := MulAut.conj b x
  let c := ⁅y, x⁆
  have hy : y ∈ U := h.left _ hx
  have hcx : Commute c x := (h.comm_central hU hy hx hx).symm
  have hcb : Commute c b := (mul_inv_eq_iff_eq_mul.mp (show b * c * b⁻¹ = c from
    h.commutator_fixed hU c (commutator_mem_commutator hy hx))).symm
  have hcz : Commute c z := (mul_inv_eq_iff_eq_mul.mp (show z * c * z⁻¹ = c from
    h.comm_fixed_of_inverted hU hy hx (h.inverted_image hi) hi)).symm
  exact compatible_shift hq5 hqV b z x c hz hf (h.pow_eq_one hU hq x hx) hi
    (h.pow_eq_one hU hq c (MinimalMoved.comm_mem hy hx)) hne hcx hcb hcz
    (conj_eq_commutatorElement_mul.trans hcx.eq)

end MathlibExt.GroupTheory.CoprimeAction.Internal
