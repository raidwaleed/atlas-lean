/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
open scoped NumberField Real nonZeroDivisors
open NumberField InfinitePlace Module Finset

namespace MetaMathlibExt.NagellLjunggrenStructure.Internal

variable {L : Type*} [Field L] [NumberField L]

private def weight (I : Ideal (𝓞 L)) : ℝ := ((I.absNorm : ℝ) ^ 2)⁻¹

private def factor (n : ℕ) : ℝ := 1 - ((n : ℝ) ^ 2)⁻¹

open Classical in
private def small (L : Type*) [Field L] [NumberField L] (M : ℕ) : Finset (Ideal (𝓞 L)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le M).toFinset.erase 0

private lemma mem_small {M : ℕ} {I : Ideal (𝓞 L)} :
    I ∈ small L M ↔ I ≠ 0 ∧ I.absNorm ≤ M := by
  simp [small]

private lemma weight_nonneg (I : Ideal (𝓞 L)) : 0 ≤ weight I := by
  unfold weight
  positivity

private lemma factor_nonneg (n : ℕ) : 0 ≤ factor n := by
  by_cases h : n = 0
  · simp [h, factor]
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ hn))

-- In a family closed under divisors the weight of the multiples of P is at most
-- the weight of P times the whole sum, since their quotients are still in the family.
open Classical in
private lemma sieve_step (s : Finset (Ideal (𝓞 L))) {P : Ideal (𝓞 L)} (hp : P ≠ 0)
    (hs : ∀ I ∈ s, ∀ J, J ∣ I → J ∈ s) :
    factor P.absNorm * (∑ I ∈ s, weight I) ≤ ∑ I ∈ s with ¬P ∣ I, weight I := by
  have hsub : s.filter (P ∣ ·) ⊆ s.image (P * ·) := by
    intro I hI
    obtain ⟨hI, ⟨J, rfl⟩⟩ := mem_filter.mp hI
    exact mem_image.mpr ⟨J, hs _ hI J (dvd_mul_left _ _), rfl⟩
  have hle := sum_le_sum_of_subset_of_nonneg (f := weight) hsub
    (fun I _ _ => weight_nonneg I)
  have hinj : Function.Injective fun I : Ideal (𝓞 L) => P * I := fun _ _ => mul_left_cancel₀ hp
  have hmul (I : Ideal (𝓞 L)) : weight (P * I) = weight P * weight I := by
    simp [weight, mul_pow, mul_comm]
  rw [sum_image hinj.injOn] at hle
  simp only [hmul, ← mul_sum] at hle
  change (1 - weight P) * _ ≤ _
  linarith only [hle, sum_filter_add_sum_filter_not s (P ∣ ·) weight]

private lemma sieve (s t : Finset (Ideal (𝓞 L))) (ht : ∀ P ∈ t, Prime P)
    (hs : ∀ I ∈ s, ∀ J, J ∣ I → J ∈ s)
    (hcover : ∀ I ∈ s, I ≠ ⊤ → ∃ P ∈ t, P ∣ I) :
    (∏ P ∈ t, factor P.absNorm) * (∑ I ∈ s, weight I) ≤ 1 := by
  classical
  induction t using Finset.induction_on generalizing s with
  | empty =>
    have hsub : s ⊆ {⊤} := by
      intro I hI
      exact mem_singleton.mpr (by_contra fun h => by simpa using hcover I hI h)
    rw [prod_empty, one_mul]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => weight_nonneg I)).trans ?_
    simp [weight]
  | @insert P t hP ih =>
    rw [prod_insert hP, mul_comm (factor _), mul_assoc]
    refine (mul_le_mul_of_nonneg_left (sieve_step s (ht P (mem_insert_self ..)).ne_zero hs)
      (prod_nonneg fun _ _ => factor_nonneg _)).trans ?_
    refine ih _ (fun Q hQ => ht Q (mem_insert_of_mem hQ)) ?_ ?_
    · intro I hI J hJ
      obtain ⟨hi, hn⟩ := mem_filter.mp hI
      exact mem_filter.mpr ⟨hs I hi J hJ, fun hd => hn (hd.trans hJ)⟩
    · intro I hI hn
      obtain ⟨hi, hp⟩ := mem_filter.mp hI
      obtain ⟨Q, hQ, hd⟩ := hcover I hi hn
      exact ⟨Q, (mem_insert.mp hQ).resolve_left (fun h => hp (h ▸ hd)), hd⟩

-- Every prime ideal of norm n divides (n). Their product therefore has norm
-- dividing n^[L:ℚ], so there are at most [L:ℚ] of them.
private lemma fiber_card_le {n : ℕ} (hn : 2 ≤ n) (s : Finset (Ideal (𝓞 L)))
    (hs : ∀ P ∈ s, Prime P ∧ P.absNorm = n) : s.card ≤ finrank ℚ L := by
  let A : Ideal (𝓞 L) := Ideal.span {(n : 𝓞 L)}
  have hn0 : n ≠ 0 := by omega
  have ha : A ≠ ⊥ := by simp [A, hn0]
  have hsub : s.val ≤ UniqueFactorizationMonoid.normalizedFactors A := by
    apply (Multiset.le_iff_subset s.nodup).mpr
    intro P hP
    obtain ⟨hp, he⟩ := hs P hP
    apply (Ideal.mem_normalizedFactors_iff ha).mpr
    refine ⟨Ideal.isPrime_of_prime hp, (Ideal.span_singleton_le_iff_mem _).mpr ?_⟩
    rw [← he]
    exact P.absNorm_mem
  have hd := map_dvd Ideal.absNorm (Multiset.prod_dvd_prod_of_le hsub)
  rw [Ideal.prod_normalizedFactors_eq_self ha, map_multiset_prod, ← prod_eq_multiset_prod,
    prod_congr rfl (g := fun _ => n) (fun P hP => (hs P hP).2), prod_const,
    show A = Ideal.span {(n : 𝓞 L)} from rfl, Ideal.absNorm_span_natCast,
    RingOfIntegers.rank] at hd
  exact (Nat.pow_le_pow_iff_right hn).mp (Nat.le_of_dvd (by positivity) hd)

private lemma telescoping_product (M : ℕ) :
    (2 : ℝ)⁻¹ ≤ ∏ n ∈ Icc 2 M, factor n := by
  by_cases h : M = 0
  · norm_num [h]
  have hm : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr h
  have aux (m : ℕ) (hm : 1 ≤ m) :
      (∏ n ∈ Icc 2 m, factor n) = ((m : ℝ) + 1) / (2 * m) := by
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [prod_Icc_succ_top (by omega), ih, factor, Nat.cast_add, Nat.cast_one]
      have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
      field_simp
      ring
  rw [aux M hm, le_div_iff₀ (by positivity)]
  linarith

private lemma product_bound {M : ℕ} (t : Finset (Ideal (𝓞 L))) (ht : ∀ P ∈ t, Prime P)
    (hm : ∀ P ∈ t, P.absNorm ≤ M) :
    (2 : ℝ)⁻¹ ^ finrank ℚ L ≤ ∏ P ∈ t, factor P.absNorm := by
  have hmap : ∀ P ∈ t, P.absNorm ∈ Icc 2 M := by
    intro P hP
    refine mem_Icc.mpr ⟨?_, hm P hP⟩
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr (ht P hP).ne_zero
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime (ht P hP)).ne_top
    omega
  refine (pow_le_pow_left₀ (by positivity) (telescoping_product M) (finrank ℚ L)).trans ?_
  rw [← Finset.prod_pow, ← prod_fiberwise_of_maps_to' (g := Ideal.absNorm) hmap factor]
  refine prod_le_prod₀ (fun n _ => pow_nonneg (factor_nonneg n) _) ?_
  intro n hn
  rw [prod_const]
  apply pow_le_pow_of_le_one (factor_nonneg n) (sub_le_self _ (by positivity))
  apply fiber_card_le (mem_Icc.mp hn).1
  intro P hP
  exact ⟨ht P (mem_filter.mp hP).1, (mem_filter.mp hP).2⟩

private lemma weight_sum_le (L : Type*) [Field L] [NumberField L] (M : ℕ) :
    ∑ I ∈ small L M, weight I ≤ (2 : ℝ) ^ finrank ℚ L := by
  classical
  let t := (small L M).filter Prime
  have ht : ∀ P ∈ t, Prime P := fun _ hP => (mem_filter.mp hP).2
  have hm : ∀ P ∈ t, P.absNorm ≤ M := fun _ hP => (mem_small.mp (mem_filter.mp hP).1).2
  have hs : ∀ I ∈ small L M, ∀ J, J ∣ I → J ∈ small L M := by
    intro I hI J hd
    obtain ⟨hne, hle⟩ := mem_small.mp hI
    have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)
    exact mem_small.mpr ⟨ne_zero_of_dvd_ne_zero hne hd,
      (Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hd)).trans hle⟩
  have hcover : ∀ I ∈ small L M, I ≠ ⊤ → ∃ P ∈ t, P ∣ I := by
    intro I hI hne
    obtain ⟨P, hP, hd⟩ := WfDvdMonoid.exists_irreducible_factor
      (Ideal.isUnit_iff.not.mpr hne) (mem_small.mp hI).1
    exact ⟨P, mem_filter.mpr ⟨hs I hI P hd,
      UniqueFactorizationMonoid.irreducible_iff_prime.mp hP⟩, hd⟩
  have h := (mul_le_mul_of_nonneg_right (product_bound t ht hm)
    (sum_nonneg (s := small L M) (fun I _ => weight_nonneg I))).trans (sieve _ _ ht hs hcover)
  rwa [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one] at h

-- In the factorial, each of the first r factors is at most d/2.
private lemma factorial_bound {d r : ℕ} (hr : 2 * r ≤ d) :
    2 ^ r * d.factorial ≤ d ^ d := by
  have hrd : r ≤ d := by omega
  have hsplit : r.factorial * d.descFactorial (d - r) = d.factorial := by
    simpa only [Nat.sub_sub_self hrd] using Nat.factorial_mul_descFactorial (Nat.sub_le d r)
  calc
    _ = 2 ^ r * r.factorial * d.descFactorial (d - r) := by rw [mul_assoc, hsplit]
    _ ≤ 2 ^ r * r ^ r * d ^ (d - r) := Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.factorial_le_pow r)) (Nat.descFactorial_le_pow _ _)
    _ ≤ d ^ r * d ^ (d - r) := by
      rw [← mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hrd]

private lemma minkowski_factor {d r : ℕ} (hd : 0 < d) (hr : 2 * r ≤ d) :
    (4 / π) ^ r * ((d.factorial : ℝ) / (d : ℝ) ^ d) ≤ 1 := by
  have hp : 4 / π ≤ 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.two_le_pi])
  rw [← mul_div_assoc, div_le_one (by positivity)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp r)
    (Nat.cast_nonneg _)).trans ?_
  exact_mod_cast factorial_bound hr

private lemma small_rep (C : ClassGroup (𝓞 L)) :
    ∃ I : (Ideal (𝓞 L))⁰, ClassGroup.mk0 I = C ∧
      Ideal.absNorm (I : Ideal (𝓞 L)) ^ 2 ≤ (discr L).natAbs := by
  obtain ⟨I, hC, hI⟩ := exists_ideal_in_class_of_norm_le C
  refine ⟨I, hC, ?_⟩
  have hr : 2 * nrComplexPlaces L ≤ finrank ℚ L := by
    rw [← card_add_two_mul_card_eq_rank]
    exact Nat.le_add_left _ _
  have hm := minkowski_factor Module.finrank_pos hr
  have hbound : (Ideal.absNorm (I : Ideal (𝓞 L)) : ℝ) ≤
      (4 / π) ^ nrComplexPlaces L *
        ((finrank ℚ L).factorial / (finrank ℚ L : ℝ) ^ finrank ℚ L) * √|(discr L : ℝ)| := by
    first
    | simpa only [mul_assoc] using hI
    | simpa only [minkowskiNormBound, mul_assoc, mul_comm, mul_left_comm] using hI
  have hle := hbound.trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hm)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, ← Real.sq_sqrt (abs_nonneg (discr L : ℝ))]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hle 2

private lemma class_discr_bound (L : Type*) [Field L] [NumberField L] :
    classNumber L ≤ (discr L).natAbs * 2 ^ finrank ℚ L := by
  classical
  let D := (discr L).natAbs
  choose J hJ hbound using fun C : ClassGroup (𝓞 L) => small_rep C
  let f := fun C => (J C : Ideal (𝓞 L))
  have hinj : Function.Injective f := by
    intro C C' h
    exact (hJ C).symm.trans ((congrArg ClassGroup.mk0 (Subtype.ext h)).trans (hJ C'))
  have hsub : univ.image f ⊆ small L D := by
    intro I hI
    obtain ⟨C, _, rfl⟩ := mem_image.mp hI
    exact mem_small.mpr ⟨nonZeroDivisors.coe_ne_zero (J C),
      (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hbound C)⟩
  have hsum := sum_le_sum_of_subset_of_nonneg (f := weight) hsub (fun I _ _ => weight_nonneg I)
  rw [sum_image hinj.injOn] at hsum
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc
    _ = ∑ _C : ClassGroup (𝓞 L), (1 : ℝ) := by simp [classNumber]
    _ ≤ ∑ C, (D : ℝ) * weight (f C) := by
      refine sum_le_sum fun C _ => ?_
      have hn : 0 < ((f C).absNorm : ℝ) := Nat.cast_pos.mpr
        (Ideal.absNorm_pos_of_nonZeroDivisors (J C))
      rw [weight, le_mul_inv_iff₀ (by positivity), one_mul]
      exact_mod_cast hbound C
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hsum.trans (weight_sum_le L D)) (Nat.cast_nonneg _)

-- Class number estimate for a prime cyclotomic field.
public theorem class_number_bound {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (L : Type*)
    [Field L] [NumberField L] [IsCyclotomicExtension {p} ℚ L] :
    NumberField.classNumber L ≤ (2 * p) ^ p := by
  have : Fact p.Prime := ⟨hp⟩
  have hd : (discr L).natAbs = p ^ (p - 2) := by
    rw [IsCyclotomicExtension.Rat.discr_prime p L, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_pow]
    simp
  refine (class_discr_bound L).trans ?_
  rw [hd, IsCyclotomicExtension.Rat.finrank p L, Nat.totient_prime hp, mul_pow, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (Nat.sub_le p 1))
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le p 2))

end MetaMathlibExt.NagellLjunggrenStructure.Internal
