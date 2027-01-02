/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.FunctionField.Multiplicity
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import MathlibExt.NumberTheory.FunctionFieldMultiplicityIteratedDerivSubIsBigOOfUniformApprox

import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import MathlibExt.Combinatorics.Coding.IrreducibleAlphabetCount
import MathlibExt.NumberTheory.FunctionField.HFreeMean
import MathlibExt.Analysis.SpecialFunctions.Trigonometric.ExpIMulTaylor
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# The Erdős–Kac law for simple factors of power-free polynomials

`MetaMathlibExt.erdosKac_omegaOne_hFree` gives the Gaussian interval limit for the number of
irreducible factors of multiplicity one in a uniformly chosen monic `h`-free polynomial over a
finite field, for `2 ≤ h`. As the degree `n` grows, the count is centered at `log n` and scaled
by `√(log n)`. Removing one factor gives a recurrence for the generating polynomial of the counts.
Comparing its successive averages with a complex exponential gives the characteristic function
of the limiting standard normal distribution.
-/

open Filter Polynomial UniqueFactorizationMonoid

namespace MetaMathlibExt

attribute [local instance] Classical.propDecidable

section

variable {F : Type*} [Field F] {P f : F[X]}

private theorem freshFactor {h : ℕ} (hh : 2 ≤ h) (hP : P.Monic) (hi : Irreducible P)
    (hf : f.Monic) (hnew : ¬ P ∣ f) :
    (P * f ∈ hFree F h ↔ f ∈ hFree F h) ∧
      omegaMult F 1 (P * f) = omegaMult F 1 f + 1 := by
  classical
  have hfac : normalizedFactors (P * f) = P ::ₘ normalizedFactors f := by
    rw [normalizedFactors_mul hP.ne_zero hf.ne_zero, normalizedFactors_irreducible hi,
      hP.normalize_eq_self, Multiset.singleton_add]
  have hmem : P ∉ normalizedFactors f := fun hm => hnew (dvd_of_mem_normalizedFactors hm)
  constructor
  · constructor
    · intro hm
      exact ⟨hf, fun Q hQ hdiv => hm.2 Q hQ (hdiv.trans (dvd_mul_left _ _))⟩
    · intro hm
      refine ⟨hP.mul hf, fun Q hQ hd => ?_⟩
      by_cases heq : Q = P
      · subst Q
        have hd₂ := (pow_dvd_pow P hh).trans hd
        rw [pow_two, mul_dvd_mul_iff_left hP.ne_zero] at hd₂
        exact hnew hd₂
      · have hc : IsCoprime Q P := hQ.2.coprime_iff_not_dvd.mpr fun hdvd =>
          heq (eq_of_monic_of_associated hQ.1 hP (hQ.2.associated_of_dvd hi hdvd))
        exact hm.2 Q hQ (hc.pow_left.dvd_of_dvd_mul_left hd)
  · have hs : ((P ::ₘ normalizedFactors f).toFinset.filter
          fun Q => (P ::ₘ normalizedFactors f).count Q = 1) =
        insert P ((normalizedFactors f).toFinset.filter
          fun Q => (normalizedFactors f).count Q = 1) := by
      ext Q
      by_cases e : Q = P
      · subst Q
        simp [Multiset.count_eq_zero.mpr hmem]
      · simp [Multiset.count_cons, e]
    simp only [omegaMult, ite_eq_right (mul_ne_zero hP.ne_zero hf.ne_zero),
      ite_eq_right hf.ne_zero, hfac, hs]
    exact Finset.card_insert_of_notMem (fun hin => hmem (Multiset.mem_toFinset.mp
      (Finset.mem_filter.mp hin).1))

private noncomputable def weight (h : ℕ) (z : ℂ) (f : F[X]) : ℂ :=
  if f ∈ hFree F h then z ^ omegaMult F 1 f else 0

private lemma weight_bound (h : ℕ) {z : ℂ} (hz : ‖z‖ = 1) (f : F[X]) :
    ‖weight h z f‖ ≤ 1 := by
  unfold weight
  split <;> simp [norm_pow, hz]

private lemma removal_bound {h : ℕ} (hh : 2 ≤ h) {z : ℂ} (hz : ‖z‖ = 1) (hP : P.Monic)
    (hi : Irreducible P) (hf : f.Monic) :
    ‖((normalizedFactors (P * f)).count P : ℂ) * weight h z (P * f) - z * weight h z f‖ ≤
      if P ∣ f then (h : ℝ) + 1 else 0 := by
  classical
  by_cases hp : P ∣ f
  · rw [ite_eq_left hp]
    apply (norm_sub_le ..).trans
    rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_natCast]
    refine add_le_add ?_ (weight_bound h hz f)
    by_cases hm : P * f ∈ hFree F h
    · have hm' := hm.2 P ⟨hP, hi⟩
      rw [pow_dvd_iff_le_emultiplicity, emultiplicity_eq_count_normalizedFactors hi
        (hP.mul hf).ne_zero, hP.normalize_eq_self] at hm'
      have ht : (normalizedFactors (P * f)).count P < h := by exact_mod_cast lt_of_not_ge hm'
      exact (mul_le_of_le_one_right (by positivity) (weight_bound h hz _)).trans
        (by exact_mod_cast ht.le)
    · simp [weight, hm]
  · rw [ite_eq_right hp]
    obtain ⟨ha, hb⟩ := freshFactor hh hP hi hf hp
    have hnf : P ∉ normalizedFactors f := fun hin => hp (dvd_of_mem_normalizedFactors hin)
    simp [weight, normalizedFactors_mul hP.ne_zero hf.ne_zero, normalizedFactors_irreducible hi,
      hP.normalize_eq_self, Multiset.count_eq_zero.mpr hnf, ha, hb, pow_succ, mul_comm, mul_ite]

end

section

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private noncomputable abbrev primesOfDegree (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) := (fixedDegreeMonic F d).filter Irreducible

-- Group the factorization by the degree left after removing one irreducible factor.
private lemma degree_partition {n : ℕ} {f : F[X]} (hf : f ∈ fixedDegreeMonic F n) :
    ∑ j ∈ range n, ∑ P ∈ primesOfDegree F (n - j),
      (n - j) * (normalizedFactors f).count P = n := by
  classical
  obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp hf
  let S := (normalizedFactors f).toFinset
  have hprop {P : F[X]} (hp : P ∈ S) :=
    (Polynomial.mem_normalizedFactors_iff hm.ne_zero).mp (Multiset.mem_toFinset.mp hp)
  have H (j : ℕ) (P : F[X]) (hP : P ∈ S) (hj : j < n) :
      n - P.natDegree = j ↔ P.natDegree = n - j := by
    have := natDegree_le_of_dvd (hprop hP).2.2 hm.ne_zero
    omega
  calc
    _ = ∑ j ∈ range n, ∑ P ∈ S with n - P.natDegree = j,
        (normalizedFactors f).count P • P.natDegree := by
      refine sum_congr rfl fun j hj => ?_
      symm
      apply sum_subset_zero_on_sdiff
      · intro P hp
        obtain ⟨hP, hdeg⟩ := mem_filter.mp hp
        obtain ⟨hi, hm', -⟩ := hprop hP
        exact mem_filter.mpr ⟨mem_fixedDegreeMonic.mpr ⟨hm', (H _ _ hP (mem_range.mp hj)).mp hdeg⟩,
          hi⟩
      · intro P hp
        obtain ⟨hin, hout⟩ := mem_sdiff.mp hp
        have hdeg := (mem_fixedDegreeMonic.mp (mem_filter.mp hin).1).2
        have hnot : P ∉ S := fun hP => hout (mem_filter.mpr
          ⟨hP, (H _ _ hP (mem_range.mp hj)).mpr hdeg⟩)
        simp [Multiset.count_eq_zero.mpr (fun he => hnot (Multiset.mem_toFinset.mpr he))]
      · intro P hp
        obtain ⟨hP, he⟩ := mem_filter.mp hp
        simp [(H _ _ hP (mem_range.mp hj)).mp he, mul_comm]
    _ = ∑ P ∈ S, (normalizedFactors f).count P • P.natDegree := by
      apply sum_fiberwise_of_maps_to
      intro P hP
      have := (hprop hP).1.natDegree_pos
      have := natDegree_le_of_dvd (hprop hP).2.2 hm.ne_zero
      rw [mem_range]
      omega
    _ = n := by
      rw [← sum_multiset_map_count, sum_natDegree_normalizedFactors, hd]

private lemma sum_monic_multiples {M : Type*} [AddCommMonoid M] (P : F[X]) (hp : P.Monic)
    (j : ℕ) (G : F[X] → M) :
    ∑ f ∈ (fixedDegreeMonic F (P.natDegree + j)).filter (P ∣ ·), G f =
      ∑ g ∈ fixedDegreeMonic F j, G (P * g) := by
  classical
  have eq : (fixedDegreeMonic F j).image (P * ·) =
      (fixedDegreeMonic F (P.natDegree + j)).filter (P ∣ ·) := by
    ext f
    simp only [mem_image, mem_filter, mem_fixedDegreeMonic]
    constructor
    · rintro ⟨g, ⟨hg, rfl⟩, rfl⟩
      exact ⟨⟨hp.mul hg, hp.natDegree_mul hg⟩, dvd_mul_right ..⟩
    · rintro ⟨⟨hm, hd⟩, g, rfl⟩
      have hg := hp.of_mul_monic_left hm
      rw [hp.natDegree_mul hg] at hd
      exact ⟨g, ⟨hg, by omega⟩, rfl⟩
  rw [← eq, sum_image (fun _ _ _ _ he => mul_left_cancel₀ hp.ne_zero he)]

private abbrev qR (F : Type*) [Fintype F] : ℝ := Fintype.card F

omit [DecidableEq F] in
private lemma qpos : 0 < qR F := by exact_mod_cast Fintype.card_pos

omit [DecidableEq F] in
private lemma qtwo : 2 ≤ qR F := by exact_mod_cast Fintype.one_lt_card (α := F)

private noncomputable def mean (n : ℕ) (W : F[X] → ℂ) : ℂ :=
  (∑ f ∈ fixedDegreeMonic F n, W f) / (qR F : ℂ) ^ n

private lemma mean_bound {n : ℕ} {W : F[X] → ℂ} (hW : ∀ f, ‖W f‖ ≤ 1) :
    ‖mean n W‖ ≤ 1 := by
  rw [mean, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg qpos.le,
    div_le_one (pow_pos qpos n)]
  exact (norm_sum_le ..).trans ((sum_le_sum fun f _ => hW f).trans_eq (by
    simp [card_fixedDegreeMonic, qR]))

private lemma proportion_multiples {P : F[X]} (hm : P.Monic) (j : ℕ) :
    (((fixedDegreeMonic F j).filter (P ∣ ·)).card : ℝ) / qR F ^ j ≤ (qR F ^ P.natDegree)⁻¹ := by
  by_cases hd : P.natDegree ≤ j
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
    have he := sum_monic_multiples P hm k (fun _ => (1 : ℝ))
    simp only [sum_const, nsmul_one, card_fixedDegreeMonic, Nat.cast_pow] at he
    rw [he, pow_add, qR]
    exact le_of_eq (by field_simp)
  · have he : (fixedDegreeMonic F j).filter (P ∣ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro f hf
      obtain ⟨hin, hdiv⟩ := mem_filter.mp hf
      obtain ⟨hm', rfl⟩ := mem_fixedDegreeMonic.mp hin
      exact hd (natDegree_le_of_dvd hdiv hm'.ne_zero)
    simp [he, qR]

private lemma degree_mean (n : ℕ) (W : F[X] → ℂ) :
    (n : ℂ) * mean n W = ∑ j ∈ range n, ∑ P ∈ primesOfDegree F (n - j),
      ((n - j : ℕ) : ℂ) / (qR F : ℂ) ^ (n - j) *
        mean j (fun g => ((normalizedFactors (P * g)).count P : ℂ) * W (P * g)) := by
  classical
  let V (P f : F[X]) := ((normalizedFactors f).count P : ℂ) * W f
  have hfac (j : ℕ) (hj : j ∈ range n) (P : F[X]) (hp : P ∈ primesOfDegree F (n - j)) :
      ∑ f ∈ fixedDegreeMonic F n, V P f = ∑ g ∈ fixedDegreeMonic F j, V P (P * g) := by
    obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp (mem_filter.mp hp).1
    have he : P.natDegree + j = n := by have := mem_range.mp hj; omega
    rw [← sum_monic_multiples P hm j, he, sum_filter]
    refine sum_congr rfl fun f _ => ?_
    split_ifs with h
    · rfl
    · simp [V, Multiset.count_eq_zero.mpr (fun hin => h (dvd_of_mem_normalizedFactors hin))]
  have hex (f : F[X]) (hf : f ∈ fixedDegreeMonic F n) :
      (n : ℂ) * W f = ∑ j ∈ range n, ∑ P ∈ primesOfDegree F (n - j),
        ((n - j : ℕ) : ℂ) * V P f := by
    have hc := congrArg (Nat.cast : ℕ → ℂ) (degree_partition hf)
    push_cast only [Nat.cast_sum, Nat.cast_mul] at hc
    conv_lhs => rw [← hc]
    simp only [sum_mul, V, mul_assoc]
  rw [mean, ← mul_div_assoc, mul_sum, sum_congr rfl hex, sum_comm, sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun P hp => ?_
  rw [← mul_sum, hfac j hj P hp]
  have hdeg : n = n - j + j := (Nat.sub_add_cancel (mem_range.mp hj).le).symm
  conv_lhs => arg 2; rw [hdeg, pow_add]
  unfold mean
  dsimp only [V]
  ring

set_option maxHeartbeats 2000000 in
-- Matching the divisibility indicators requires reducing polynomial decidability instances.
private lemma mean_remove_error {h : ℕ} (hh : 2 ≤ h) {z : ℂ} (hz : ‖z‖ = 1) (j : ℕ)
    {P : F[X]} (hP : P.Monic) (hi : Irreducible P) :
    ‖mean j (fun g => ((normalizedFactors (P * g)).count P : ℂ) * weight h z (P * g)) -
      z * mean (F := F) j (weight h z)‖ ≤ ((h : ℝ) + 1) / qR F ^ P.natDegree := by
  obtain rfl : ‹DecidableEq F› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  rw [mean, mean, ← mul_div_assoc, mul_sum, ← sub_div, ← sum_sub_distrib, norm_div,
    norm_pow, Complex.norm_real, Real.norm_of_nonneg qpos.le]
  apply le_trans (div_le_div_of_nonneg_right (norm_sum_le ..) (pow_nonneg qpos.le j))
  let err (g : F[X]) : ℝ := if P ∣ g then (h : ℝ) + 1 else 0
  apply le_trans (b := (∑ g ∈ fixedDegreeMonic F j, err g) / qR F ^ j)
  · apply div_le_div_of_nonneg_right _ (pow_nonneg qpos.le j)
    exact sum_le_sum fun g hg => removal_bound hh hz hP hi (mem_fixedDegreeMonic.mp hg).1
  dsimp [err]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left (proportion_multiples hP j) (by positivity : 0 ≤ (h : ℝ) + 1)
  convert this using 1 <;> ring

private noncomputable abbrev gen (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : ℕ) (z : ℂ) (n : ℕ) := mean (F := F) n (weight h z)

private lemma prime_error_summable (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Summable fun d : ℕ => |(d : ℝ) * (primesOfDegree F d).card / qR F ^ d - 1| := by
  let r := (Real.sqrt (qR F))⁻¹
  have hq : 1 < qR F := by linarith [qtwo (F := F)]
  have hroot : 1 < Real.sqrt (qR F) := by
    nlinarith [Real.sq_sqrt (qpos (F := F)).le, Real.sqrt_nonneg (qR F)]
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt (qR F))⁻¹)]
    exact inv_lt_one_of_one_lt₀ hroot
  apply (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hr).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hc : Set.ncard {f : F[X] | f.Monic ∧ Irreducible f ∧ f.natDegree = d} =
      (primesOfDegree F d).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext f
    simp [mem_fixedDegreeMonic, and_comm, and_left_comm]
  obtain ⟨ha, hb⟩ := FiniteField.monic_irreducible_count_remainder F d hd
  rw [hc, Nat.card_eq_fintype_card] at ha hb
  have h₁ : (d : ℝ) * (primesOfDegree F d).card ≤ qR F ^ d := by
    exact_mod_cast (Nat.le_add_right ..).trans ha
  have h₂ : qR F ^ d ≤ (d : ℝ) * (primesOfDegree F d).card +
      ∑ j ∈ range (d / 2), qR F ^ (j+1) := by exact_mod_cast hb
  have h₃ : ∑ j ∈ range (d / 2), qR F ^ (j+1) ≤ (d : ℝ) * Real.sqrt (qR F) ^ d := by
    calc
      _ ≤ ∑ _ ∈ range (d / 2), Real.sqrt (qR F) ^ d := by
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        conv_lhs => rw [← Real.sq_sqrt qpos.le, ← pow_mul]
        exact pow_le_pow_right₀ hroot.le (by omega)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul, card_range]
        gcongr
        exact Nat.div_le_self ..
  rw [Real.norm_eq_abs, abs_abs,
    abs_of_nonpos (sub_nonpos.mpr ((div_le_one (by positivity)).mpr h₁)), neg_sub, pow_one]
  dsimp only [r]
  rw [inv_pow]
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (Real.sqrt_pos.mpr qpos) d),
    sub_mul, one_mul]
  have hsq : qR F ^ d = (Real.sqrt (qR F) ^ d) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt qpos.le]
  have hn : 0 < Real.sqrt (qR F) ^ d := pow_pos (Real.sqrt_pos.mpr qpos) d
  rw [hsq] at h₂ ⊢
  field_simp
  nlinarith

private noncomputable def primeRatio (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) : ℝ := (d : ℝ) * (primesOfDegree F d).card / qR F ^ d

-- Both errors are summable in the factor degree. One comes from repeated factors and the
-- other from replacing the number of irreducibles of degree d by q ^ d / d.
private lemma gen_recurrence (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 2 ≤ h) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ = 1 → ∀ n : ℕ,
      ‖(n : ℂ) * gen F h z n - z * ∑ j ∈ range n, gen F h z j‖ ≤ C := by
  classical
  let E (d : ℕ) := (h + 1 : ℝ) * ((d : ℝ) * (qR F)⁻¹ ^ d) + |primeRatio F d - 1|
  have hq : 1 < qR F := by linarith [qtwo (F := F)]
  have hg := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1
    (r := (qR F)⁻¹) (by
      rw [Real.norm_of_nonneg (inv_nonneg.mpr qpos.le)]
      exact inv_lt_one_of_one_lt₀ hq)
  simp only [pow_one] at hg
  have hs : Summable E := (hg.mul_left _).add (prime_error_summable F)
  have hpos (d : ℕ) : 0 ≤ E d := by dsimp [E]; positivity
  refine ⟨∑' d, E d, tsum_nonneg hpos, fun z hz n => ?_⟩
  rw [degree_mean, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le ..).trans ((sum_le_sum (g := fun j => E (n-j)) fun j hj => ?_).trans ?_)
  · let d := n - j
    let A := (d : ℂ) / (qR F : ℂ) ^ d
    let T (P : F[X]) := mean j (fun g => ((normalizedFactors (P * g)).count P : ℂ) *
      weight h z (P * g))
    let v := z * gen F h z j
    have hv : ‖v‖ ≤ 1 := by
      rw [show v = _ from rfl, norm_mul, hz, one_mul]
      exact mean_bound (weight_bound h hz)
    have ha : ‖A‖ = (d : ℝ) / qR F ^ d := by simp [A, norm_pow, qR]
    have eq : (∑ P ∈ primesOfDegree F d, A * T P) - v =
        (∑ P ∈ primesOfDegree F d, A * (T P - v)) + ((primeRatio F d : ℂ) - 1) * v := by
      simp [mul_sub, sum_sub_distrib, primeRatio, A, nsmul_eq_mul]
      ring
    change ‖(∑ P ∈ primesOfDegree F d, A * T P) - v‖ ≤ E d
    rw [eq]
    apply (norm_add_le ..).trans
    apply add_le_add
    · calc
        _ ≤ ∑ P ∈ primesOfDegree F d, (d : ℝ) / qR F ^ d * ((h + 1 : ℝ) / qR F ^ d) := by
          apply (norm_sum_le ..).trans
          refine sum_le_sum fun P hp => ?_
          obtain ⟨hin, hi⟩ := mem_filter.mp hp
          obtain ⟨hm, hd⟩ := mem_fixedDegreeMonic.mp hin
          rw [norm_mul, ha]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa only [hd] using mean_remove_error hh hz j hm hi
        _ ≤ _ := by
          have hc := card_filter_le (fixedDegreeMonic F d) Irreducible
          rw [card_fixedDegreeMonic] at hc
          have hc' : ((primesOfDegree F d).card : ℝ) / qR F ^ d ≤ 1 := by
            apply (div_le_one (pow_pos qpos d)).mpr
            exact_mod_cast hc
          simp only [sum_const, nsmul_eq_mul, inv_pow]
          calc
            _ = ((primesOfDegree F d).card / qR F ^ d) *
                ((h + 1 : ℝ) * (d * (qR F ^ d)⁻¹)) := by ring
            _ ≤ _ := mul_le_of_le_one_left (by positivity) hc'
    · rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) hv
  · let S := (range n).image (n - ·)
    have e : (∑ j ∈ range n, E (n-j)) = ∑ d ∈ S, E d := by
      symm
      apply sum_image
      intro a ha b hb he
      change n - a = n - b at he
      have ha' := mem_range.mp ha
      have hb' := mem_range.mp hb
      omega
    rw [e]
    exact hs.sum_le_tsum _ fun i _ => hpos i

end

section

open Finset Complex

private noncomputable def avg (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∑ j ∈ range n, a j) / n

private lemma avg_bound {a : ℕ → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1) (n : ℕ) :
    ‖avg a n‖ ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [avg]
  rw [avg, norm_div, Complex.norm_natCast, div_le_one (by positivity)]
  exact (norm_sum_le ..).trans ((sum_le_sum fun j _ => ha j).trans_eq (by simp))

private noncomputable def phase (z : ℂ) (n : ℕ) :=
  exp ((z - 1) * (harmonic n : ℂ))

private lemma exp_contract {z : ℂ} (hz : ‖z‖ = 1) {u : ℝ} (hu : 0 ≤ u) :
    ‖exp ((z - 1) * u)‖ ≤ 1 := by
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [mul_re, sub_re, one_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (z.re_le_norm.trans_eq hz)) hu

private lemma phase_bound {z : ℂ} (hz : ‖z‖ = 1) (n : ℕ) : ‖phase z n‖ ≤ 1 := by
  have hh : 0 ≤ harmonic n := by unfold harmonic; positivity
  simpa only [phase, ofReal_ratCast] using
    exp_contract hz (show (0 : ℝ) ≤ harmonic n by exact_mod_cast hh)

private lemma avg_error {a : ℕ → ℂ} {z : ℂ} {C : ℝ} {k : ℕ} (hk : 0 < k)
    (h : ‖(k : ℂ) * a k - z * ∑ j ∈ range k, a j‖ ≤ C) :
    ‖a k - z * avg a k‖ ≤ C / k := by
  have e : a k - z * avg a k =
      ((k : ℂ) * a k - z * ∑ j ∈ range k, a j) / k := by
    unfold avg
    field_simp [Nat.cast_ne_zero.mpr hk.ne']
  rw [e, norm_div, Complex.norm_natCast]
  gcongr

-- Passing to degree averages divides the recurrence error by k * (k + 1).
private lemma avg_step {a : ℕ → ℂ} {z : ℂ} (hz : ‖z‖ = 1) {C : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (ha : ∀ j, ‖a j‖ ≤ 1)
    (h : ‖(k : ℂ) * a k - z * ∑ j ∈ range k, a j‖ ≤ C) :
    ‖avg a (k + 1) - exp ((z - 1) / (k + 1)) * avg a k‖ ≤
      (C + 4) / ((k : ℝ) * (k + 1)) := by
  let w : ℂ := (z - 1) / (k + 1)
  have kp : (0 : ℝ) < k := by exact_mod_cast hk
  have kp' : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hd : ‖((k : ℂ) + 1)‖ = (k : ℝ) + 1 := by
    simpa only [Nat.cast_succ] using Complex.norm_natCast (k+1)
  have hw : ‖w‖ ≤ 2 / ((k : ℝ) + 1) := by
    rw [show w = _ from rfl, norm_div, hd]
    gcongr
    simpa [hz, one_add_one_eq_two] using norm_sub_le z 1
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw' : ‖w‖ ≤ 1 := hw.trans ((div_le_one kp').mpr (by linarith))
  have e : avg a (k + 1) - exp w * avg a k =
      (a k - z * avg a k) / (k + 1) - (exp w - 1 - w) * avg a k := by
    simp only [avg, sum_range_succ, Nat.cast_succ, w]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)]
    ring
  rw [e]
  apply (norm_sub_le ..).trans
  rw [norm_div, hd, norm_mul]
  calc
    _ ≤ (C / k) / (k + 1) + (2 / ((k : ℝ) + 1)) ^ 2 * 1 := by
      gcongr
      · exact avg_error hk h
      · exact (Complex.norm_exp_sub_one_sub_id_le hw').trans (by gcongr)
      · exact avg_bound ha k
    _ ≤ _ := by
      field_simp
      nlinarith

private lemma phase_succ (z : ℂ) (k : ℕ) :
    phase z (k+1) = exp ((z-1) / (k+1)) * phase z k := by
  simp only [phase, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_succ,
    mul_add, ← exp_add, div_eq_mul_inv]
  congr 1
  ring

private lemma avg_compare {a : ℂ → ℕ → ℂ} {C : ℝ}
    (ha : ∀ z, ‖z‖ = 1 → ∀ j, ‖a z j‖ ≤ 1)
    (hr : ∀ z, ‖z‖ = 1 → ∀ k : ℕ, ‖(k : ℂ) * a z k - z * ∑ j ∈ range k, a z j‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ = 1) {m n : ℕ} (hm : 1 ≤ m) (hn : m ≤ n) :
    ‖avg (a z) n - phase z n * avg (a 1) n‖ ≤ ‖avg (a z) m - phase z m * avg (a 1) m‖ +
      2 * (C + 4) * (1 / (m : ℝ) - 1 / (n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk' := hm.trans hk
    let E := exp ((z-1) / (k+1))
    have eE : ‖E‖ ≤ 1 := by
      simpa [E, div_eq_mul_inv] using
        exp_contract hz (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ k + 1))
    have e₁ := avg_step hz hk' (ha z hz) (hr z hz k)
    have e₂ := avg_step (z := 1) norm_one hk' (ha 1 norm_one) (hr 1 norm_one k)
    simp only [sub_self, zero_div, exp_zero, one_mul] at e₂
    have eq : avg (a z) (k+1) - phase z (k+1) * avg (a 1) (k+1) =
        ((avg (a z) (k+1) - E * avg (a z) k) +
          E * (avg (a z) k - phase z k * avg (a 1) k)) -
          phase z (k+1) * (avg (a 1) (k+1) - avg (a 1) k) := by
      rw [phase_succ]
      dsimp [E]
      ring
    rw [eq]
    apply (norm_sub_le ..).trans
    apply (add_le_add_left (norm_add_le ..) _).trans
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (C+4) / ((k : ℝ) * (k+1)) + _ + (C+4) / ((k : ℝ) * (k+1)) :=
        add_le_add (add_le_add e₁ ((mul_le_of_le_one_left (norm_nonneg _) eE).trans ih))
          ((mul_le_of_le_one_left (norm_nonneg _) (phase_bound hz _)).trans e₂)
      _ = _ := by
        push_cast
        have hk0 : (0 : ℝ) < k := by exact_mod_cast hk'
        field_simp
        ring

private lemma gen_cont (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h n : ℕ) :
    Continuous (fun z => gen F h z n) := by
  unfold gen mean
  apply Continuous.div_const
  apply continuous_finsetSum
  intro f _
  unfold weight
  split <;> fun_prop

-- At a fixed starting degree the generating polynomial is continuous at one. The sum of
-- all subsequent comparison errors tends to zero as the starting degree tends to infinity.
private lemma gen_approx (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 2 ≤ h) {u : ℕ → ℂ} (hu : Tendsto u atTop (nhds 1)) (hU : ∀ n, ‖u n‖ = 1) :
    Tendsto (fun n => gen F h (u n) n - phase (u n) n * gen F h 1 n) atTop (nhds 0) := by
  let a := gen F h
  obtain ⟨C, hC, hr⟩ := gen_recurrence F hh
  have ha (z : ℂ) (hz : ‖z‖ = 1) (j : ℕ) : ‖a z j‖ ≤ 1 := mean_bound (weight_bound h hz)
  have hsmall : Tendsto (fun k : ℕ => 2 * (C + 4) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto (fun n => avg (a (u n)) n - phase (u n) n * avg (a 1) n) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop 1).and
      (hsmall.eventually (gt_mem_nhds (half_pos hε)))).exists
    have hc : Continuous (fun z => avg (a z) m - phase z m * avg (a 1) m) := by
      have hc' (j : ℕ) : Continuous (fun z => a z j) := gen_cont F h j
      unfold avg phase
      fun_prop
    have hm0 := hc.continuousAt.tendsto.comp hu
    have hmε : ∀ᶠ n in atTop, ‖avg (a (u n)) m - phase (u n) m * avg (a 1) m‖ < ε / 2 := by
      have hlim : Tendsto (fun n => avg (a (u n)) m - phase (u n) m * avg (a 1) m)
          atTop (nhds 0) := by simpa [Function.comp_def, phase] using hm0
      exact (tendsto_zero_iff_norm_tendsto_zero.mp hlim).eventually (gt_mem_nhds (half_pos hε))
    filter_upwards [eventually_ge_atTop m, hmε] with n hn he
    rw [dist_zero_right]
    have hb := avg_compare ha hr (hU n) hm hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ)⁻¹ := by positivity
    have hm'' : 2 * (C + 4) / (m : ℝ) < ε / 2 := hm'
    rw [div_eq_mul_inv] at hm''
    simp only [one_div, mul_sub] at hb
    linarith [mul_nonneg (show 0 ≤ 2 * (C + 4) by positivity) hn0]
  have small (v : ℕ → ℂ) (hv : ∀ n, ‖v n‖ = 1) :
      Tendsto (fun n => ‖a (v n) n - v n * avg (a (v n)) n‖) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := C))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact avg_error hn (hr _ (hv n) n)
  have s₁ := small u hU
  have s₂ := small (fun _ => 1) (fun _ => norm_one)
  simp only [one_mul] at s₂
  have s₃ : Tendsto (fun n => ‖u n - 1‖) atTop (nhds 0) := by
    simpa using (hu.sub_const 1).norm
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
    (by simpa only [add_zero] using ((s₁.add s₃).add
      (tendsto_zero_iff_norm_tendsto_zero.mp hb)).add s₂)
  filter_upwards with n
  let z := u n
  have eq : a z n - phase z n * a 1 n =
      ((a z n - z * avg (a z) n + (z - 1) * avg (a z) n) +
        (avg (a z) n - phase z n * avg (a 1) n)) - phase z n * (a 1 n - avg (a 1) n) := by ring
  change ‖a z n - phase z n * a 1 n‖ ≤ _
  rw [eq]
  grw [norm_sub_le, norm_add_le, norm_add_le, norm_mul, norm_mul]
  gcongr
  · exact mul_le_of_le_one_right (norm_nonneg _) (avg_bound (ha z (hU n)) n)
  · exact mul_le_of_le_one_left (norm_nonneg _) (phase_bound (hU n) n)

private noncomputable def angle (t : ℝ) (n : ℕ) : ℝ := t / Real.sqrt (Real.log n)

private noncomputable def twist (t : ℝ) (n : ℕ) : ℂ := exp (angle t n * I)

private noncomputable def center (t : ℝ) (n : ℕ) : ℂ :=
  exp ((-(Real.log n * angle t n) : ℝ) * I)

private lemma angle_lim (t : ℝ) : Tendsto (angle t) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma twist_lim (t : ℝ) : Tendsto (twist t) atTop (nhds 1) := by
  change Tendsto (fun n => exp (angle t n * I)) atTop (nhds 1)
  have hu := (Complex.continuous_ofReal.tendsto _).comp (angle_lim t)
  simpa [Function.comp_def] using (hu.mul_const I).cexp

-- Centering cancels the linear Taylor term. The quadratic term contributes -t²/2.
private lemma phase_lim (t : ℝ) :
    Tendsto (fun n => center t n * phase (twist t n) n) atTop
      (nhds (exp (-(t : ℂ)^2 / 2))) := by
  let L (n : ℕ) := Real.log n
  let x (n : ℕ) : ℂ := angle t n * I
  let R (n : ℕ) := twist t n - 1 - x n - x n ^ 2 / 2
  have hS : Tendsto (fun n => Real.sqrt (L n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hR : Tendsto (fun n => (L n : ℂ) * R n) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (tendsto_const_nhds.div_atTop hS (a := |t| ^ 3))
    have hx := (angle_lim t).abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))
    filter_upwards [eventually_ge_atTop 2, hx] with n hn hn'
    have hp : 0 < L n := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
    have hs := Real.sqrt_pos.mpr hp
    have hsq := Real.sq_sqrt hp.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le]
    calc
      _ ≤ L n * |angle t n| ^ 3 := by
        gcongr
        exact Complex.norm_exp_ofReal_mul_I_sub_taylor_two_le_pow_three hn'.le
      _ = _ := by
        rw [angle, abs_div, abs_of_pos hs]
        change L n * (|t| / √(L n)) ^ 3 = _
        field_simp
        rw [hsq]
        ring
  have hE := ((twist_lim t).sub_const 1).mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp Real.tendsto_harmonic_sub_log)
  have hlim : Tendsto (fun n => ((-(L n * angle t n) : ℝ) : ℂ) * I +
        (twist t n - 1) * (harmonic n : ℂ)) atTop (nhds (-(t : ℂ)^2 / 2)) := by
    have hsum : Tendsto (fun n => (L n : ℂ) * R n +
        (twist t n - 1) * (((harmonic n : ℝ) - L n : ℝ) : ℂ) + (-(t : ℂ)^2 / 2))
        atTop (nhds (-(t : ℂ)^2 / 2)) := by
      simpa only [L, Function.comp_apply, sub_self, zero_mul, zero_add] using
        (hR.add hE).add_const (-(t : ℂ)^2 / 2)
    apply hsum.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : 0 < L n := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
    have hs : (Real.sqrt (L n) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    have hsq : (Real.sqrt (L n) : ℂ)^2 = (L n : ℂ) := by exact_mod_cast Real.sq_sqrt hp.le
    have quad : (L n : ℂ) * x n ^ 2 = -(t : ℂ)^2 := by
      change (L n : ℂ) * (((t / √(L n) : ℝ) : ℂ) * I)^2 = _
      rw [ofReal_div, mul_pow, I_sq, div_pow, ← hsq]
      field_simp
    have lin : ((-(L n * angle t n) : ℝ) : ℂ) * I = -(L n : ℂ) * x n := by
      simp only [ofReal_neg, ofReal_mul, x]
      ring
    simp only [lin, R, ofReal_sub, ofReal_ratCast]
    linear_combination -quad / 2
  simpa only [center, phase, ← exp_add, L] using hlim.cexp

private noncomputable abbrev freeSet (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h n : ℕ) := (fixedDegreeMonic F n).filter (· ∈ hFree F h)

private lemma gen_sum (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h n : ℕ) (z : ℂ) :
    gen F h z n = (∑ f ∈ freeSet F h n, z ^ omegaMult F 1 f) / (qR F : ℂ)^n := by
  simp only [gen, mean, freeSet, sum_filter, weight]

private lemma gen_one (F : Type*) [Field F] [Fintype F] [DecidableEq F] (h n : ℕ) :
    gen F h 1 n = ((freeSet F h n).card : ℂ) / (qR F : ℂ)^n := by simp [gen_sum]

private lemma density_lower (F : Type*) [Field F] [Fintype F] [DecidableEq F] {h : ℕ}
    (hh : 2 ≤ h) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, δ ≤ ‖gen F h 1 n‖ := by
  obtain ⟨C, _, hC⟩ := card_hFree_coprime_irreducible_asymptotic F h hh 1
  have hq : 1 < qR F := by linarith [qtwo (F := F)]
  let c := (1 - qR F ^ (1 - (h : ℤ))) * (1 - (qR F)⁻¹) / (1 - (qR F ^ h)⁻¹)
  have hneg : 1 - (h : ℤ) < 0 := by omega
  have hc : 0 < c := div_pos (mul_pos (sub_pos.mpr (zpow_lt_one_of_neg₀ hq hneg))
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hq))) (sub_pos.mpr
      (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by omega))))
  refine ⟨c / 2, half_pos hc, ?_⟩
  have small : Tendsto (fun n : ℕ => C / qR F ^ n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hq)
  filter_upwards [small.eventually (gt_mem_nhds (half_pos hc))] with n hn
  have hb := hC (X : F[X]) ⟨monic_X, irreducible_X⟩ natDegree_X n
  simp only [natDegree_X, pow_one] at hb
  let A := (fixedDegreeMonic F n).filter (fun f => f ∈ hFree F h ∧ IsCoprime f X)
  have hA : A ⊆ freeSet F h n := by
    intro f hf
    obtain ⟨hmem, hfree, _⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨hmem, hfree⟩
  have he : |(A.card : ℝ) - qR F ^ n * c| ≤ C := by
    convert hb using 2
    dsimp [c, qR]
    ring
  have hp := pow_pos (qpos (F := F)) n
  rw [gen_one, norm_div, Complex.norm_natCast, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg qpos.le]
  apply (le_div_iff₀ hp).mpr
  have hcard : (A.card : ℝ) ≤ (freeSet F h n).card := by exact_mod_cast card_le_card hA
  have he' := (abs_le.mp he).1
  have hn' := (div_lt_iff₀ hp).mp hn
  linarith

private noncomputable def score (F : Type*) [Field F] (n : ℕ) (f : F[X]) : ℝ :=
  ((omegaMult F 1 f : ℝ) - Real.log n) / Real.sqrt (Real.log n)

private lemma fourier (F : Type*) [Field F] [Fintype F] [DecidableEq F] {h : ℕ}
    (hh : 2 ≤ h) (t : ℝ) :
    Tendsto (fun n => (∑ f ∈ freeSet F h n, exp ((score F n f * t : ℝ) * I)) /
      (freeSet F h n).card) atTop (nhds (exp (-(t : ℂ)^2 / 2))) := by
  let z := twist t
  have hz n : ‖z n‖ = 1 := norm_exp_ofReal_mul_I _
  let D := gen F h 1
  obtain ⟨δ, hδ, hD⟩ := density_lower F hh
  have happrox := gen_approx F hh (twist_lim t) hz
  have err : Tendsto (fun n => center t n * (gen F h (z n) n - phase (z n) n * D n) / D n)
      atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _
      (by simpa only [norm_zero, zero_div] using happrox.norm.div_const δ)
    filter_upwards [hD] with n hn
    rw [norm_div, norm_mul, show ‖center t n‖ = 1 from norm_exp_ofReal_mul_I _, one_mul]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hδ hn
  have lim := err.add (phase_lim t)
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [hD] with n hn
  have hd : D n ≠ 0 := norm_pos_iff.mp (hδ.trans_le hn)
  calc
    _ = center t n * gen F h (z n) n / D n := by dsimp only [z, D] at *; field_simp; ring
    _ = (∑ f ∈ freeSet F h n, center t n * z n ^ omegaMult F 1 f) / (freeSet F h n).card := by
      dsimp only [D]
      rw [gen_one, gen_sum, ← mul_sum]
      have hq : (qR F : ℂ) ^ n ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.mpr qpos.ne')
      rw [← mul_div_assoc, div_div_div_cancel_right₀ hq]
    _ = _ := by
      congr 1
      refine sum_congr rfl fun f _ => ?_
      rw [center, show z n = exp (angle t n * I) from rfl, ← exp_nat_mul, ← exp_add]
      congr 1
      simp only [angle, score, ofReal_neg, ofReal_mul, ofReal_div, ofReal_sub, ofReal_natCast]
      ring

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

private noncomputable def sample {ι : Type*} (s : Finset ι) (f : ι → ℝ) : ProbabilityMeasure ℝ :=
  ⟨if s.Nonempty then (s.card : ℝ≥0∞)⁻¹ • ∑ i ∈ s, Measure.dirac (f i) else Measure.dirac 0,
    by
      split
      next hs =>
        constructor
        simp only [smul_apply, sum_apply, measure_univ, sum_const, nsmul_eq_mul, mul_one,
          smul_eq_mul]
        exact ENNReal.inv_mul_cancel (by exact_mod_cast hs.card_pos.ne') (ENNReal.natCast_ne_top _)
      next => infer_instance⟩

private lemma sample_fourier {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) (t : ℝ) :
    charFun (sample s f : Measure ℝ) t = (∑ i ∈ s, exp ((f i * t : ℝ) * I)) / s.card := by
  rw [charFun_apply_real]
  simp only [sample, ProbabilityMeasure.coe_mk, ite_eq_left hs, integral_smul_measure,
    integral_finsetSum_measure (fun _ _ => integrable_dirac eNorm_lt_top), integral_dirac,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, real_smul, ofReal_inv, ofReal_natCast]
  push_cast
  simp only [div_eq_inv_mul, mul_comm]

private lemma sample_interval {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → ℝ) (a b : ℝ) :
    (sample s f : Measure ℝ).real (Set.Icc a b) =
      ((s.filter (fun i => a ≤ f i ∧ f i ≤ b)).card : ℝ) / s.card := by
  simp only [measureReal_def, sample, ProbabilityMeasure.coe_mk, ite_eq_left hs,
    smul_apply, sum_apply,
    Measure.dirac_apply' _ measurableSet_Icc, Set.indicator_apply, Pi.one_apply, Set.mem_Icc,
    smul_eq_mul, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_inv_mul]

private lemma normal_interval {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) =
      (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ in a..b, Real.exp (-(x^2) / 2) := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 (by norm_num : (1 : ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ =>
      gaussianPDFReal_nonneg _ _ _), intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp [gaussianPDFReal, one_div]

open scoped Interval

/--
**Erdős–Kac theorem for $\omega_1$ on $h$-free polynomials.** Let $F$ be a finite field, let
$h \ge 2$ and let $\alpha \le \beta$ be real numbers. A monic polynomial $f$ over $F$ is $h$-free
if $P^h \nmid f$ for every monic irreducible $P$, and $\omega_1(f)$ is the number of distinct
monic irreducible $P$ that divide $f$ with multiplicity exactly $1$. For each $n$, let $p_n$ be
the number of $h$-free monic polynomials $f$ of degree $n$ over $F$ with
$$\alpha \le \frac{\omega_1(f) - \log n}{\sqrt{\log n}} \le \beta,$$
divided by the number of all $h$-free monic polynomials of degree $n$ over $F$. Then
$p_n \to \frac{1}{\sqrt{2\pi}} \int_\alpha^\beta e^{-t^2/2}\,dt$ as $n \to \infty$.
Source: Juan Arévalo Gómez and Matilde Lalín, *Prime Factors with Given Multiplicity in
h-Free and h-Full Polynomials over Function Fields*, INTEGERS 25 (2025), Article A9,
Theorem 2.
-/
public theorem erdosKac_omegaOne_hFree
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (h : ℕ) (hh : 2 ≤ h) (α β : ℝ) (hαβ : α ≤ β) :
    Tendsto
      (fun n : ℕ =>
        (((fixedDegreeMonic F n).filter fun f =>
          f ∈ hFree F h ∧
            α ≤ ((omegaMult F 1 f : ℝ) - Real.log (n : ℝ)) /
              Real.sqrt (Real.log (n : ℝ)) ∧
            ((omegaMult F 1 f : ℝ) - Real.log (n : ℝ)) /
              Real.sqrt (Real.log (n : ℝ)) ≤ β).card : ℝ) /
          (((fixedDegreeMonic F n).filter fun f => f ∈ hFree F h).card : ℝ))
      atTop
      (nhds ((1 / Real.sqrt (2 * Real.pi)) *
        ∫ t : ℝ in α..β, Real.exp (-(t ^ 2) / 2)))
    := by
  let S := freeSet F h
  let μ (n : ℕ) := sample (S n) (score F n)
  let γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  obtain ⟨δ, hδ, hD⟩ := density_lower F hh
  have hS : ∀ᶠ n in atTop, (S n).Nonempty := by
    filter_upwards [hD] with n hn
    by_contra hs
    rw [gen_one, show freeSet F h n = ∅ from not_nonempty_iff_eq_empty.mp hs] at hn
    simp at hn
    linarith
  have hw : Tendsto μ atTop (nhds γ) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro t
    change Tendsto (fun n => charFun (μ n : Measure ℝ) t) _ (nhds (charFun (gaussianReal 0 1) t))
    have hg : charFun (gaussianReal 0 1) t = exp (-(t : ℂ)^2 / 2) := by
      rw [charFun_gaussianReal]
      norm_num
      congr 1
      ring
    rw [hg]
    refine (fourier F hh t).congr' ?_
    filter_upwards [hS] with n hn
    exact (sample_fourier hn (score F n) t).symm
  have nullPts : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal one_ne_zero
  have hf : (γ : Measure ℝ) (frontier (Set.Icc α β)) = 0 := by
    rw [frontier_Icc hαβ]
    exact ((Set.finite_singleton β).insert α).countable.measure_zero (gaussianReal 0 1)
  have hw' : Tendsto (fun n => (μ n : Measure ℝ).real (Set.Icc α β))
      atTop (nhds ((gaussianReal 0 1).real (Set.Icc α β))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw hf)
  rw [normal_interval hαβ] at hw'
  refine hw'.congr' ?_
  filter_upwards [hS] with n hn
  rw [show μ n = sample (S n) (score F n) from rfl, sample_interval hn]
  congr 2
  apply congrArg Finset.card
  ext f
  constructor
  · intro hf
    obtain ⟨hS, hwindow⟩ := mem_filter.mp hf
    obtain ⟨hmonic, hfree⟩ := mem_filter.mp hS
    exact mem_filter.mpr ⟨hmonic, hfree, hwindow⟩
  · intro hf
    obtain ⟨hmonic, hfree, hwindow⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hmonic, hfree⟩, hwindow⟩

end

end MetaMathlibExt
