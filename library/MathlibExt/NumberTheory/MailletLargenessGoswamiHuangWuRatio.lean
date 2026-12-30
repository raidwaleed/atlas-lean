/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Set.Finite.Lattice
import MathlibExt.NumberTheory.AdmissibleFinsetSmallPrimes
import MathlibExt.NumberTheory.PrimeClusters.AdmissibleClusters

/-!
# Positive rationals as ratios of Kronecker numbers

A Kronecker number (`MathlibExt.NumberTheory.MailletLargenessWanted.IsKroneckerNumber`) is an even
natural number that is a difference of two primes in infinitely many ways. This module proves that
every positive rational number is a ratio of two Kronecker numbers with positive denominator.

## Main definitions

* `MathlibExt.NumberTheory.MailletLargenessWanted.IsKroneckerNumber`: Kronecker numbers.

## Main results

* `MathlibExt.NumberTheory.MailletLargenessWanted.goswami_huang_wu_ratio`: every rational `q > 0`
  equals `k₁ / k₂` for some Kronecker numbers `k₁` and `k₂` with `0 < k₂`.

## Proof

The proof rests on the Maynard–Tao theorem `MetaMathlibExt.maynard_tao_admissible_tuples`.

1. If a finite set of integers has at most `L` elements, all divisible by `L !`, then it is
   admissible: it misses the class of `1` modulo every prime `p ≤ L`, and larger primes need no
   check.
2. For `m ≥ 2` let `k` be given by the Maynard–Tao theorem, let `c > 0` and `L ≥ 2`, and let `S` be
   a set of at least `k` and at most `L` naturals, all divisible by `L !`. By step 1 the set `c • S`
   is admissible, so infinitely many integers `n` have `n + c * s` prime for at least `m` elements
   `s ∈ S`. As `S` has finitely many `m`-element subsets, one of them, `T`, has `n + c * s` prime
   for all `s ∈ T` at once, for infinitely many `n`. Hence `c * (t - s)` is a Kronecker number for
   all `s < t` in `T`.
3. Let `q = a / b` in lowest terms. Step 2 with `c = a`, applied to `L` multiples of `L !` for a
   large `L`, gives a set `T` that is large enough for step 2 with `c = b` and `m = 2`. The latter
   gives `s < t` in `T` for which `b * (t - s)` is a Kronecker number, and `a * (t - s)` is one by
   the choice of `T`. Their ratio is `q`.

## References

* Sayan Goswami, Wen Huang, and XiaoSheng Wu, On the set of Kronecker numbers, Bull. Aust. Math.
  Soc. 110 (2024), 262–270, Theorem 1.5 (arXiv:2303.05767).
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MailletLargenessWanted

/-- A Kronecker number: an even number that is a difference of two primes
in infinitely many ways.
Local copy of
`OpenConjectures.NumberTheory.KroneckerPrimeDifferenceConjecture.IsKroneckerNumber`,
which `WantedExt` may not import. -/
def IsKroneckerNumber (n : ℕ) : Prop :=
  Even n ∧ Set.Infinite
    {x : ℕ × ℕ | Nat.Prime x.1 ∧ Nat.Prime x.2 ∧ n + x.2 = x.1}

open scoped Nat in
/-- A finite set of at most `L` integers, all of them divisible by `L !`, is admissible. -/
private theorem isAdmissibleFinset_of_factorial_dvd {L : ℕ} {H : Finset ℤ} (hcard : H.card ≤ L)
    (hdvd : ∀ h ∈ H, ((L ! : ℕ) : ℤ) ∣ h) : MetaMathlibExt.IsAdmissibleFinset H := by
  rw [MetaMathlibExt.isAdmissibleFinset_iff_forall_prime_le_card]
  intro p hp hle
  have := Fact.mk hp
  refine ⟨1, fun h hh => ?_⟩
  have hph : (p : ℤ) ∣ h :=
    (Int.natCast_dvd_natCast.mpr (hp.dvd_factorial.mpr (hle.trans hcard))).trans (hdvd h hh)
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd h p).mpr hph]
  exact zero_ne_one

open scoped Nat in
/-- For every `m ≥ 2` there is a `k` with the following property. Let `c > 0` and `L ≥ 2`, and let
`S` be a set of at least `k` and at most `L` naturals, all of them divisible by `L !`. Then `S` has
an `m`-element subset `T` such that `c * (t - s)` is a Kronecker number for all `s < t` in `T`. -/
private theorem exists_subset_isKroneckerNumber_mul_sub {m : ℕ} (hm : 2 ≤ m) :
    ∃ k : ℕ, ∀ c : ℕ, 0 < c → ∀ L : ℕ, 2 ≤ L → ∀ S : Finset ℕ, k ≤ S.card → S.card ≤ L →
      (∀ s ∈ S, L ! ∣ s) → ∃ T ⊆ S, T.card = m ∧
        ∀ s ∈ T, ∀ t ∈ T, s < t → IsKroneckerNumber (c * (t - s)) := by
  obtain ⟨k, hk⟩ := MetaMathlibExt.maynard_tao_admissible_tuples m hm
  refine ⟨k, fun c hc L hL S hkS hSL hdvd => ?_⟩
  let f : ℕ → ℤ := fun s => ((c * s : ℕ) : ℤ)
  have hf : Function.Injective f := fun s t h =>
    Nat.eq_of_mul_eq_mul_left hc (Int.natCast_inj.mp h)
  have hcard : (S.image f).card = S.card := Finset.card_image_of_injective S hf
  have hadm : MetaMathlibExt.IsAdmissibleFinset (S.image f) := by
    refine isAdmissibleFinset_of_factorial_dvd (hcard.trans_le hSL) ?_
    rw [Finset.forall_mem_image]
    exact fun s hs => Int.natCast_dvd_natCast.mpr ((hdvd s hs).mul_left c)
  -- Some `m`-element subset `T` of `S` occurs for infinitely many translates.
  have hcover : {n : ℤ | m ≤ ((S.image f).filter fun h => (n + h).toNat.Prime).card} ⊆
      ⋃ T ∈ S.powersetCard m, {n : ℤ | ∀ s ∈ T, (n + f s).toNat.Prime} := by
    intro n hn
    rw [Set.mem_ofPred_eq, Finset.filter_image, Finset.card_image_of_injective _ hf] at hn
    obtain ⟨T, hT, hTm⟩ := Finset.exists_subset_card_eq hn
    exact Set.mem_iUnion₂.mpr ⟨T,
      Finset.mem_powersetCard.mpr ⟨hT.trans (Finset.filter_subset _ _), hTm⟩,
      fun s hs => (Finset.mem_filter.mp (hT hs)).2⟩
  obtain ⟨T, hT, hTinf⟩ : ∃ T ∈ S.powersetCard m,
      {n : ℤ | ∀ s ∈ T, (n + f s).toNat.Prime}.Infinite := by
    by_contra! h
    exact (hk _ hadm (hkS.trans_eq hcard.symm)).mono hcover
      ((S.powersetCard m).finite_toSet.biUnion h)
  obtain ⟨hTS, hTm⟩ := Finset.mem_powersetCard.mp hT
  refine ⟨T, hTS, hTm, fun s hs t ht hst => ⟨?_, ?_⟩⟩
  · have h2 : 2 ∣ L ! := Nat.dvd_factorial two_pos hL
    exact even_iff_two_dvd.mpr ((Nat.dvd_sub (h2.trans (hdvd t (hTS ht)))
      (h2.trans (hdvd s (hTS hs)))).mul_left c)
  · refine (hTinf.image (f := fun n : ℤ => ((n + f t).toNat, (n + f s).toNat)) ?_).mono ?_
    · intro x hx y hy hxy
      have h₁ : 0 < (x + f s).toNat := (hx s hs).pos
      have h₂ : (x + f s).toNat = (y + f s).toNat := congrArg Prod.snd hxy
      omega
    · rintro _ ⟨n, hn, rfl⟩
      refine ⟨hn t ht, hn s hs, ?_⟩
      have h₁ : 0 < (n + f s).toNat := (hn s hs).pos
      have h₂ : ((c * (t - s) : ℕ) : ℤ) + f s = f t := by
        change ((c * (t - s) : ℕ) : ℤ) + ((c * s : ℕ) : ℤ) = ((c * t : ℕ) : ℤ)
        rw [← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hst.le]
      change c * (t - s) + (n + f s).toNat = (n + f t).toNat
      omega

/--
Goswami–Huang–Wu ratio theorem: every positive rational number can be
written as a ratio of two Kronecker numbers.

Source: Sayan Goswami, Wen Huang, and XiaoSheng Wu, On the set of Kronecker
numbers, Bull. Aust. Math. Soc. 110 (2024), 262–270, Theorem 1.5
(arXiv:2303.05767).
-/
public theorem goswami_huang_wu_ratio :
    ∀ q : ℚ, 0 < q → ∃ k₁ k₂ : ℕ, IsKroneckerNumber k₁ ∧
      IsKroneckerNumber k₂ ∧ 0 < k₂ ∧ q = (k₁ : ℚ) / (k₂ : ℚ) := by
  intro q hq
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  obtain ⟨kb, hkb⟩ := exists_subset_isKroneckerNumber_mul_sub le_rfl
  obtain ⟨ka, hka⟩ := exists_subset_isKroneckerNumber_mul_sub (le_max_left 2 kb)
  -- `S` consists of the first `L` multiples of `L !`, where `L = max 2 ka`.
  let L := max 2 ka
  let S := (Finset.range L).image fun i => L.factorial * i
  have hS : S.card = L := by
    rw [Finset.card_image_of_injective _ fun i j h =>
      Nat.eq_of_mul_eq_mul_left L.factorial_pos h, Finset.card_range]
  have hdvd : ∀ s ∈ S, L.factorial ∣ s :=
    Finset.forall_mem_image.mpr fun i _ => dvd_mul_right _ i
  obtain ⟨T, hTS, hTm, hT⟩ := hka q.num.natAbs (Int.natAbs_pos.mpr hnum.ne') L (le_max_left 2 ka) S
    ((le_max_right 2 ka).trans_eq hS.symm) hS.le hdvd
  obtain ⟨U, hUT, hUm, hU⟩ := hkb q.den q.pos L (le_max_left 2 ka) T
    ((le_max_right 2 kb).trans_eq hTm.symm) ((Finset.card_le_card hTS).trans hS.le)
    fun s hs => hdvd s (hTS hs)
  obtain ⟨s, hs, t, ht, hst⟩ : ∃ s ∈ U, ∃ t ∈ U, s < t := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (hUm.symm ▸ one_lt_two)
    obtain h | h := hxy.lt_or_gt
    · exact ⟨x, hx, y, hy, h⟩
    · exact ⟨y, hy, x, hx, h⟩
  have hd : 0 < t - s := Nat.sub_pos_of_lt hst
  refine ⟨q.num.natAbs * (t - s), q.den * (t - s), hT s (hUT hs) t (hUT ht) hst,
    hU s hs t ht hst, Nat.mul_pos q.pos hd, ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hd.ne'),
    Nat.cast_natAbs, abs_of_pos hnum, Rat.num_div_den]

end MathlibExt.NumberTheory.MailletLargenessWanted
