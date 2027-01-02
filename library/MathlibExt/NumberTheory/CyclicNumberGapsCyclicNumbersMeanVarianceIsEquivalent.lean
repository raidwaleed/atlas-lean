/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.PrimeCounting
public import MathlibExt.NumberTheory.CyclicNumberGaps
public import MathlibExt.NumberTheory.OppermannCyclicNumbers

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshUniform
import MathlibExt.NumberTheory.PrimeCounting.WeakPNTArithmeticProgression

/-!
# Mean and variance of cyclic numbers

`MetaMathlibExt.cyclicNumbers_mean_variance_isEquivalent` gives the asymptotic mean and
sample variance of the first `n` cyclic numbers in terms of the last one.

We weight each cyclic number by its logarithm and sum over its prime divisors. Estimates
for primes in arithmetic progressions then give a uniform approximation of the counting
function on `[0, X]` by a linear function. At `X = cₙ` this makes `cᵢ / cₙ` uniformly close
to `i / n` for `1 ≤ i ≤ n`, so the first two normalized moments tend to `1/2` and `1/3`.

Source: John M. Campbell and Joel E. Cohen, *Cyclic Numbers and Gaps*, INTEGERS 25 (2025),
Article A23, Theorem 1.
-/

open Asymptotics Filter Topology Finset Real

namespace MetaMathlibExt

noncomputable section

private instance instDecidableCyclic : DecidablePred IsCyclicNumber :=
  fun n ↦ by unfold IsCyclicNumber; infer_instance

private def cyc (x : ℝ) := (Ioc 0 ⌊x⌋₊).filter IsCyclicNumber

private lemma mem_cyc {m : ℕ} {x : ℝ} :
    m ∈ cyc x ↔ IsCyclicNumber m ∧ (m : ℝ) ≤ x := by
  simp only [cyc, mem_filter, mem_Ioc]
  constructor
  · rintro ⟨⟨hm, h⟩, hc⟩
    exact ⟨hc, (Nat.le_floor_iff' hm.ne').mp h⟩
  · exact fun h ↦ ⟨⟨h.1.1, Nat.le_floor h.2⟩, h.1⟩

private lemma cyc_mono {x y : ℝ} (h : x ≤ y) : cyc x ⊆ cyc y :=
  fun _ hm ↦ mem_cyc.mpr ⟨(mem_cyc.mp hm).1, (mem_cyc.mp hm).2.trans h⟩

private lemma cyc_dvd {m n : ℕ} (hn : IsCyclicNumber n) (h : m ∣ n) :
    IsCyclicNumber m :=
  ⟨Nat.pos_of_dvd_of_pos h hn.1,
    hn.2.of_dvd_left h |>.of_dvd_right (Nat.totient_dvd_of_dvd h)⟩

private lemma cyc_sqfree {n : ℕ} (hn : IsCyclicNumber n) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp h ↦ ?_
  have h' := (cyc_dvd hn h).2
  rw [Nat.totient_mul_of_dvd (dvd_refl p)] at h'
  exact hp.not_dvd_one (h'.gcd_eq_one ▸ Nat.dvd_gcd (dvd_mul_right p p)
    (dvd_mul_right p p.totient) : p ∣ 1)

private lemma cyc_mul {m q : ℕ} (hm : IsCyclicNumber m) (hq : q.Prime)
    (h : ¬ q ∣ m * m.totient) (h' : ∀ p ∈ m.primeFactors, ¬ p ∣ q - 1) :
    IsCyclicNumber (m * q) := by
  have hc := hq.coprime_iff_not_dvd.mpr h
  rw [Nat.coprime_mul_iff_right] at hc
  refine ⟨Nat.mul_pos hm.1 hq.pos, ?_⟩
  rw [Nat.totient_mul hc.1.symm, Nat.totient_prime hq, Nat.coprime_mul_iff_left,
    Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  refine ⟨⟨hm.2, Nat.coprime_of_dvd fun p hp hpm ↦
    h' p (Nat.mem_primeFactors.mpr ⟨hp, hpm, hm.1.ne'⟩)⟩, hc.2, ?_⟩
  have := hq.two_le
  exact hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))

private lemma log_factors (n : ℕ) :
    (∑ p ∈ n.primeFactors, log p) = log (∏ p ∈ n.primeFactors, (p : ℝ)) :=
  (Real.log_prod fun _ hp ↦ Nat.cast_ne_zero.mpr
    (Nat.prime_of_mem_primeFactors hp).ne_zero).symm

private def primes (y : ℝ) := (⌊y⌋₊).primesLE

private lemma mem_primes {q : ℕ} {y : ℝ} :
    q ∈ primes y ↔ q.Prime ∧ (q : ℝ) ≤ y := by
  rw [primes, Nat.mem_primesLE, and_comm]
  exact and_congr_right fun h ↦ Nat.le_floor_iff' h.ne_zero

private def extensionWeight (m : ℕ) (y : ℝ) :=
  ∑ q ∈ primes y with IsCyclicNumber (m * q), log q

private def mass (x : ℝ) := ∑ n ∈ cyc x, log n
private def harm (x : ℝ) := ∑ n ∈ cyc x, (n : ℝ)⁻¹

-- Each cyclic n is squarefree. A term log q in log n corresponds to exactly one
-- pair (m, q) with n = m * q and q prime, and the cofactor m is itself cyclic.
private lemma expand_mass {x X : ℝ} (hx : x ≤ X) :
    mass x = ∑ m ∈ cyc X, extensionWeight m (x / m) := by
  have he : mass x = ∑ n ∈ cyc x, ∑ q ∈ n.primeFactors, log q := by
    apply sum_congr rfl
    intro n hn
    have h := (mem_cyc.mp hn).1
    rw [log_factors n, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree (cyc_sqfree h)]
  rw [he]
  unfold extensionWeight
  rw [sum_sigma', sum_sigma']
  symm
  refine sum_bij (fun i _ ↦ ⟨i.1 * i.2, i.2⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨m, q⟩ hi
    obtain ⟨hm, hq⟩ := mem_sigma.mp hi
    obtain ⟨hp, hc⟩ := mem_filter.mp hq
    obtain ⟨hp, hl⟩ := mem_primes.mp hp
    have hm' := (mem_cyc.mp hm).1.1
    refine mem_sigma.mpr ⟨mem_cyc.mpr ⟨hc, ?_⟩, Nat.mem_primeFactors.mpr
      ⟨hp, dvd_mul_left _ _, hc.1.ne'⟩⟩
    rw [Nat.cast_mul, mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hm')).mp hl
  · rintro ⟨m, q⟩ hi ⟨n, r⟩ _ h
    have hp := (mem_primes.mp (mem_filter.mp (mem_sigma.mp hi).2).1).1
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨he, rfl⟩ := h
    rw [Nat.eq_of_mul_eq_mul_right hp.pos he]
  · rintro ⟨n, q⟩ hi
    obtain ⟨hn, hq⟩ := mem_sigma.mp hi
    change n ∈ cyc x at hn
    change q ∈ n.primeFactors at hq
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    obtain ⟨m, rfl⟩ := hd
    rw [mul_comm q m] at hn ⊢
    obtain ⟨hc, hl⟩ := mem_cyc.mp hn
    have hm := cyc_dvd hc (dvd_mul_right m q)
    refine ⟨⟨m, q⟩, mem_sigma.mpr ⟨mem_cyc.mpr ⟨hm, ?_⟩,
      mem_filter.mpr ⟨mem_primes.mpr ⟨hp, ?_⟩, hc⟩⟩, rfl⟩
    · exact (Nat.cast_le.mpr (Nat.le_of_dvd hc.1 (dvd_mul_right m q))).trans (hl.trans hx)
    · rw [le_div_iff₀ (Nat.cast_pos.mpr hm.1), mul_comm, ← Nat.cast_mul]
      exact hl

private lemma theta_bound {y : ℝ} (hy : 0 ≤ y) :
    (∑ q ∈ primes y, log q) ≤ 4 * y := by
  rw [primes, ← Chebyshev.theta_eq_sum_primesLE_log]
  exact (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)).trans
    (mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)])
      (Nat.floor_le hy) (Nat.cast_nonneg _) (by norm_num))

private lemma mass_le {x : ℝ} (hx : 0 ≤ x) : mass x ≤ 4 * x * harm x := by
  rw [expand_mass le_rfl, harm, mul_sum]
  refine sum_le_sum fun m hm ↦ ?_
  have h := theta_bound (y := x / m) (by positivity)
  rw [div_eq_mul_inv, ← mul_assoc] at h
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun q _ _ ↦ Real.log_natCast_nonneg q)).trans h

-- Count primes q congruent to 1 modulo d, excluding the class 1 modulo each p in s.
-- Allowing arbitrary d lets us use inclusion-exclusion one prime at a time.
private def sift (s : Finset ℕ) (d : ℕ) (y : ℝ) :=
  ∑ q ∈ primes y with d ∣ q - 1 ∧ ∀ p ∈ s, ¬ p ∣ q - 1, log q

open Chebyshev ArithmeticFunction in
private lemma sift_empty {d : ℕ} (hd : 0 < d) :
    Tendsto (fun y ↦ sift ∅ d y / y) atTop (𝓝 (d.totient : ℝ)⁻¹) := by
  let instNeZeroD : NeZero d := ⟨hd.ne'⟩
  have h := tendsto_psiResidueClass_div_self (1 : ZMod d) isUnit_one
  obtain ⟨C, hC⟩ := psi_sub_theta_le_mul_sqrt
  have he : Tendsto (fun y ↦ C * (√y)⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_sqrt_atTop.inv_tendsto_atTop.const_mul C
  have ht := h.sub he
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ht h
  all_goals
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have eq : psiResidueClass (1 : ZMod d) y = sift ∅ d y +
        ∑ n ∈ Ioc 0 ⌊y⌋₊ with ¬ n.Prime, vonMangoldt.residueClass (1 : ZMod d) n := by
      unfold psiResidueClass
      rw [← sum_filter_add_sum_filter_not _ Nat.Prime, ← Nat.primesLE_eq_filter_Ioc_zero]
      congr 1
      unfold sift primes
      rw [sum_filter]
      refine sum_congr rfl fun q hq ↦ ?_
      have hp := Nat.prime_of_mem_primesLE hq
      have hm : (q : ZMod d) = 1 ↔ d ∣ q - 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff q 1 d).trans
          (Nat.ModEq.comm.trans (Nat.modEq_iff_dvd' hp.one_le))
      simp [vonMangoldt.residueClass, Set.indicator, hm, vonMangoldt_apply_prime hp]
    rw [eq]
  · rw [← Real.sqrt_div_self, ← mul_div_assoc, ← sub_div, div_le_div_iff_of_pos_right hy]
    have hb := hC y
    rw [psi_sub_theta_eq_sum_not_prime] at hb
    exact sub_le_iff_le_add.mpr (add_le_add le_rfl
      ((sum_le_sum fun n _ ↦ vonMangoldt.residueClass_le (1 : ZMod d) n).trans hb))
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right
      (sum_nonneg fun n _ ↦ vonMangoldt.residueClass_nonneg _ n)) hy.le

private lemma sift_limit (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (d : ℕ) (hd : 0 < d) :
    ∃ a : ℝ, Tendsto (fun y ↦ sift s d y / y) atTop (𝓝 a) := by
  induction s using Finset.induction_on generalizing d with
  | empty => exact ⟨_, sift_empty hd⟩
  | @insert p s hp ih =>
    have hs' : ∀ q ∈ s, q.Prime := fun q h ↦ hs q (mem_insert_of_mem h)
    obtain ⟨a, ha⟩ := ih hs' d hd
    obtain ⟨b, hb⟩ := ih hs' (d.lcm p) (Nat.lcm_pos hd (hs p (mem_insert_self ..)).pos)
    refine ⟨a - b, (ha.sub hb).congr fun y ↦ ?_⟩
    rw [← sub_div]
    congr 1
    rw [sub_eq_iff_eq_add]
    simp only [sift, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    simp only [forall_mem_insert, Nat.lcm_dvd_iff]
    split_ifs <;> grind

private lemma simple_count {p N : ℕ} (hp : p.Prime) :
    (Nat.primeCountingMod N p 1 : ℝ) ≤ N / (p : ℝ) := by
  let S := N.primesLE.filter fun q ↦ q ≡ 1 [MOD p]
  have aux (q : ℕ) (hq : q ∈ S) : 1 < q ∧ q ≤ N ∧ p * ((q - 1) / p) = q - 1 := by
    obtain ⟨h, he⟩ := mem_filter.mp hq
    obtain ⟨hle, hq⟩ := Nat.mem_primesLE.mp h
    exact ⟨hq.one_lt, hle, Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hq.one_le).mp he.symm)⟩
  have hb : #S ≤ #(Ioc 0 (N / p)) := by
    apply card_le_card_of_injOn (fun q ↦ (q - 1) / p)
    · intro q hq
      obtain ⟨h, _, e⟩ := aux q hq
      apply mem_Ioc.mpr
      exact ⟨Nat.pos_of_ne_zero (fun hz ↦ by dsimp at hz; rw [hz, mul_zero] at e; omega),
        Nat.div_le_div_right (by have := (aux q hq).2.1; omega)⟩
    · intro q hq r hr he
      obtain ⟨a, _, b⟩ := aux q hq
      obtain ⟨c, _, d⟩ := aux r hr
      change (q - 1) / p = (r - 1) / p at he
      rw [he, d] at b
      omega
  rw [Nat.card_Ioc, tsub_zero] at hb
  rw [le_div_iff₀ (Nat.cast_pos.mpr hp.pos)]
  exact_mod_cast (Nat.le_div_iff_mul_le hp.pos).mp hb

-- For small moduli use Brun–Titchmarsh. For large moduli the elementary count
-- suffices. The factor 1 / √p will be summable after weighting multiples of p by 1 / p.
open MathlibExt.NumberTheory.PrimeCounting.BrunTitchmarshUniformWanted in
private lemma progression_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ y : ℝ, 0 ≤ y →
      sift ∅ p y ≤ C / √p * y := by
  obtain ⟨B, hb, hB⟩ := brun_titchmarsh_uniform (1 / 2) (by norm_num) (by norm_num)
  refine ⟨4 * B + 4, by positivity, fun p hp y hy ↦ ?_⟩
  let N := ⌊y⌋₊
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hsp : 0 < √(p : ℝ) := by positivity
  have hsp' : √(p : ℝ) ≤ p := by
    nlinarith [Real.sq_sqrt hp0.le]
  have hle : sift ∅ p y ≤ (Nat.primeCountingMod N p 1 : ℝ) * log N := by
    have eq : ((primes y).filter fun q ↦ p ∣ q - 1 ∧ ∀ r ∈ (∅ : Finset ℕ), ¬ r ∣ q - 1) =
        (N.primesLE.filter fun q ↦ q ≡ 1 [MOD p]) := by
      apply filter_congr
      intro q hq
      simp [Nat.ModEq.comm (a := q) (b := 1),
        Nat.modEq_iff_dvd' (Nat.prime_of_mem_primesLE hq).one_le]
    unfold sift
    rw [eq, Nat.primeCountingMod, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun q hq ↦
      log_le_log (Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE (mem_filter.mp hq).1).pos)
        (Nat.cast_le.mpr (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1)
  refine hle.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (Nat.floor_le hy)
    (by positivity)))
  change _ ≤ _ * (N : ℝ)
  by_cases h : (p : ℝ) ≤ √(N : ℝ)
  · have hs := (Real.le_sqrt hp0.le (Nat.cast_nonneg N)).mp h
    have hpn : (p : ℝ) < N := by nlinarith
    have hN : 2 ≤ N := by exact_mod_cast hp2.trans hpn.le
    have hL : 0 < log ((N : ℝ) / p) := log_pos ((one_lt_div hp0).mpr hpn)
    have ht : log N ≤ 2 * log ((N : ℝ) / p) := by
      rw [log_div (by positivity) hp0.ne']
      have hlog := log_le_log (by positivity) hs
      rw [log_pow] at hlog
      norm_num at hlog
      linarith
    have hphi : √(p : ℝ) ≤ 2 * p.totient := by
      rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
      linarith
    have hf : 0 < (p.totient : ℝ) := by linarith
    rw [Real.sqrt_eq_rpow] at h
    refine (mul_le_mul (hB N p 1 hN hp.one_le h).le ht (log_natCast_nonneg _)
      (by positivity)).trans ?_
    field_simp
    nlinarith
  · have hlog : log N ≤ 4 * √(p : ℝ) := by
      rcases N.eq_zero_or_pos with hN | hN
      · simp [hN]
      have hn : (N : ℝ) ≤ (p : ℝ) ^ 2 := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) N), Real.sqrt_nonneg (N : ℝ)]
      have h1 := log_le_log (Nat.cast_pos.mpr hN) hn
      rw [log_pow] at h1
      rw [Real.sqrt_eq_rpow]
      norm_num at h1
      linarith [Real.log_le_rpow_div hp0.le (by norm_num : (0 : ℝ) < 1 / 2)]
    refine (mul_le_mul (simple_count hp) hlog (log_natCast_nonneg _) (by positivity)).trans ?_
    calc
      _ = 4 / √p * N := by field_simp; rw [Real.sq_sqrt hp0.le]
      _ ≤ _ := by gcongr; linarith

private lemma sift_bound (s : Finset ℕ) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ sift s 1 y ∧ sift s 1 y ≤ 4 * y :=
  ⟨sum_nonneg fun q _ ↦ log_natCast_nonneg q,
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ ↦ log_natCast_nonneg q)).trans (theta_bound hy)⟩

private lemma sift_sub (s : Finset ℕ) (y : ℝ) :
    sift ∅ 1 y ≤ sift s 1 y + ∑ p ∈ s, sift ∅ p y := by
  simp only [sift, sum_filter]
  rw [sum_comm (s := s), ← sum_add_distrib]
  refine sum_le_sum fun q _ ↦ ?_
  simp only [one_dvd, true_and, notMem_empty, false_implies, implies_true, ite_true, and_true]
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun p _ ↦ by
      split <;> simp [log_natCast_nonneg])
  · rename_i h
    push Not at h
    obtain ⟨p, hp, he⟩ := h
    rw [zero_add]
    exact (le_of_eq (ite_eq_left he).symm).trans (single_le_sum
      (f := fun r ↦ if r ∣ q - 1 then log q else 0)
      (fun r _ ↦ by split <;> simp [log_natCast_nonneg]) hp)

private def rate (s : Finset ℕ) := limUnder atTop (fun y ↦ sift s 1 y / y)

private lemma rate_limit {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Tendsto (fun y ↦ sift s 1 y / y) atTop (𝓝 (rate s)) := by
  obtain ⟨a, ha⟩ := sift_limit s hs 1 one_pos
  rwa [rate, ha.limUnder_eq]

private lemma rate_lower {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    1 ≤ rate s + ∑ p ∈ s, (p.totient : ℝ)⁻¹ := by
  have h := (rate_limit hs).add (tendsto_finsetSum s fun p hp ↦ sift_empty (hs p hp).pos)
  have h1 := sift_empty (d := 1) one_pos
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at h1
  refine le_of_tendsto_of_tendsto h1 h ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  simpa only [add_div, sum_div] using div_le_div_of_nonneg_right (sift_sub s y) hy.le

private lemma uniform_rate (K : Finset ℕ) (hK : ∀ p ∈ K, p.Prime) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ⊆ K, ∀ y : ℝ, 0 ≤ y →
      |sift s 1 y - rate s * y| ≤ δ * y + B := by
  have he : ∀ᶠ y in atTop, ∀ s ∈ K.powerset, |sift s 1 y / y - rate s| < δ := by
    rw [Finset.eventually_all]
    intro s hs
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp
      (rate_limit (s := s) (fun p hp ↦ hK p (mem_powerset.mp hs hp))) δ hδ)
  obtain ⟨M, hM⟩ := eventually_atTop.1 (he.and (eventually_gt_atTop 0))
  have hpos := (hM M le_rfl).2
  refine ⟨8 * M, by positivity, fun s hs y hy ↦ ?_⟩
  rcases le_or_gt M y with h | h
  · have ht := (hM y h).1 s (mem_powerset.mpr hs)
    rw [div_sub' (hM y h).2.ne', abs_div, abs_of_pos (hM y h).2,
      div_lt_iff₀ (hM y h).2] at ht
    rw [mul_comm y] at ht
    linarith
  · have hr : rate s ∈ Set.Icc (0 : ℝ) 4 := by
      refine isClosed_Icc.mem_of_tendsto (rate_limit fun p hp ↦ hK p (hs hp)) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      exact ⟨div_nonneg (sift_bound s hz.le).1 hz.le,
        (div_le_iff₀ hz).mpr (sift_bound s hz.le).2⟩
    obtain ⟨hu, hv⟩ := sift_bound s hy
    have hr0 := mul_nonneg hr.1 hy
    have hr1 := mul_le_mul_of_nonneg_right hr.2 hy
    rw [abs_le]
    constructor <;> nlinarith

private lemma harm_nonneg (x : ℝ) : 0 ≤ harm x :=
  sum_nonneg fun _ _ ↦ by positivity

private lemma harm_mono {x y : ℝ} (h : x ≤ y) : harm x ≤ harm y :=
  sum_le_sum_of_subset_of_nonneg (cyc_mono h) fun _ _ _ ↦ by positivity

private lemma harm_multiples (x : ℝ) (p : ℕ) :
    (∑ m ∈ cyc x with p ∣ m, (m : ℝ)⁻¹) ≤ (p : ℝ)⁻¹ * harm x := by
  rw [harm, mul_sum]
  apply sum_le_sum_of_injOn (fun m ↦ m / p)
  · intro m hm n hn he
    change m / p = n / p at he
    exact (Nat.mul_div_cancel' (mem_filter.mp hm).2).symm.trans
      ((congrArg (p * ·) he).trans (Nat.mul_div_cancel' (mem_filter.mp hn).2))
  · intro k hk
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    obtain ⟨hc, hl⟩ := mem_cyc.mp (mem_filter.mp hm).1
    exact mem_cyc.mpr ⟨cyc_dvd hc (Nat.div_dvd_of_dvd (mem_filter.mp hm).2),
      (Nat.cast_le.mpr (Nat.div_le_self m p)).trans hl⟩
  · intro m hm
    simp only [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (mem_filter.mp hm).2, le_refl]
  · intros; positivity

private lemma harm_sum (x : ℝ) (K : Finset ℕ) (hK : ∀ p ∈ K, p.Prime)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) :
    (∑ m ∈ cyc x, (∑ p ∈ m.primeFactors ∩ K, w p) * (m : ℝ)⁻¹) ≤
      (∑ p ∈ K, w p * (p : ℝ)⁻¹) * harm x := by
  have eq (m : ℕ) (hm : m ∈ cyc x) :
      m.primeFactors ∩ K = K.filter (· ∣ m) := by
    ext p
    simp only [mem_inter, Nat.mem_primeFactors, mem_filter]
    have h := (mem_cyc.mp hm).1.1.ne'
    grind
  refine le_trans (le_of_eq (sum_congr rfl fun m hm ↦
    congrArg (fun s : Finset ℕ ↦ (∑ p ∈ s, w p) * (m : ℝ)⁻¹) (eq m hm))) ?_
  simp only [sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_le_sum fun p hp ↦ ?_
  rw [mul_assoc]
  simpa only [sum_filter, mul_sum, mul_ite, mul_zero] using
    mul_le_mul_of_nonneg_left (harm_multiples x p) (hw p)

private def mainTerm (K : Finset ℕ) (X : ℝ) :=
  ∑ m ∈ cyc X, rate (m.primeFactors ∩ K) * (m : ℝ)⁻¹

-- The sum over all integers n ≥ 2 of 1 / (n * (n - 1)) telescopes to 1.
-- Restricting to primes drops at least the contribution 1 / 12 of n = 4.
private lemma prime_cost_le (K : Finset ℕ) (hK : ∀ p ∈ K, p.Prime) :
    (∑ p ∈ K, (p.totient : ℝ)⁻¹ * (p : ℝ)⁻¹) ≤ 11 / 12 := by
  let f := fun n : ℕ ↦ ((n : ℝ) - 1)⁻¹ * (n : ℝ)⁻¹
  have ht (N : ℕ) : (∑ n ∈ Ioc 1 (N + 1), f n) = 1 - ((N : ℝ) + 1)⁻¹ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_Ioc_succ_top (by omega : 1 ≤ N + 1), ih]
      simp only [f, Nat.cast_succ, add_sub_cancel_right]
      field_simp
      ring
  have he : (∑ p ∈ K, (p.totient : ℝ)⁻¹ * (p : ℝ)⁻¹) = ∑ p ∈ K, f p := by
    refine sum_congr rfl fun p hp ↦ ?_
    rw [Nat.totient_prime (hK p hp), Nat.cast_sub (hK p hp).one_le, Nat.cast_one]
  rw [he]
  let N := K.sup id + 4
  have hs : insert 4 K ⊆ Ioc 1 (N + 1) := by
    intro p hp
    apply mem_Ioc.mpr
    rcases mem_insert.mp hp with rfl | hp
    · dsimp [N]; omega
    have h : p ≤ K.sup id := le_sup (f := id) hp
    exact ⟨(hK p hp).one_lt, by dsimp [N]; omega⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := f) hs fun n hn _ ↦ by
    have hn' : (1 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
    dsimp [f]; positivity
  rw [sum_insert (show 4 ∉ K from fun h ↦ (by decide : ¬Nat.Prime 4) (hK 4 h)), ht] at h
  have h4 : f 4 = 1 / 12 := by norm_num [f]
  linarith [show 0 ≤ ((N : ℝ) + 1)⁻¹ by positivity]

private lemma main_lower (K : Finset ℕ) (hK : ∀ p ∈ K, p.Prime) (X : ℝ) :
    harm X / 12 ≤ mainTerm K X := by
  have hb : harm X ≤ mainTerm K X +
      ∑ m ∈ cyc X, (∑ p ∈ m.primeFactors ∩ K, (p.totient : ℝ)⁻¹) * (m : ℝ)⁻¹ := by
    rw [mainTerm, ← sum_add_distrib]
    refine sum_le_sum fun m _ ↦ ?_
    rw [← add_mul]
    exact le_mul_of_one_le_left (by positivity)
      (rate_lower fun p hp ↦ hK p (mem_inter.mp hp).2)
  have hc := (harm_sum X K hK (fun p ↦ (p.totient : ℝ)⁻¹) (fun p ↦ by positivity)).trans
    (mul_le_mul_of_nonneg_right (prime_cost_le K hK) (harm_nonneg X))
  linarith

private lemma tail_cut (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Finset ℕ, (∀ p ∈ K, p.Prime) ∧ ∀ X : ℝ,
      (∑ p ∈ primes X \ K, C / √p * (p : ℝ)⁻¹) ≤ δ := by
  have hs : Summable fun p : ℕ ↦ C / √p * (p : ℝ)⁻¹ := by
    refine ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 1 / 2 + 1)).mul_left C).congr
      fun p ↦ ?_
    rcases eq_or_ne p 0 with rfl | hp
    · simp [Real.zero_rpow (by norm_num : (2 : ℝ)⁻¹ + 1 ≠ 0)]
    rw [Real.rpow_add (by positivity), Real.rpow_one, ← Real.sqrt_eq_rpow]
    simp [div_eq_mul_inv, mul_comm, mul_left_comm]
  obtain ⟨u, hu⟩ := summable_iff_vanishing_norm.mp hs δ hδ
  refine ⟨u.filter Nat.Prime, fun _ hp ↦ (mem_filter.mp hp).2, fun X ↦ ?_⟩
  have hd : Disjoint (primes X \ u.filter Nat.Prime) u := by
    refine disjoint_left.mpr fun p hp hu ↦ ?_
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hu, (mem_primes.mp (mem_sdiff.mp hp).1).1⟩)
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (hu _ hd).le)

private lemma extensionWeight_le {m : ℕ} (K : Finset ℕ) (y : ℝ) :
    extensionWeight m y ≤ sift (m.primeFactors ∩ K) 1 y := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ ↦ log_natCast_nonneg q
  intro q hq
  obtain ⟨hq, hc⟩ := mem_filter.mp hq
  refine mem_filter.mpr ⟨hq, one_dvd _, fun p hp h ↦ ?_⟩
  have hpm := (mem_inter.mp hp).1
  have hd := Nat.totient_dvd_of_dvd (dvd_mul_left q m)
  rw [Nat.totient_prime (mem_primes.mp hq).1] at hd
  exact Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hpm).one_lt
    (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hpm) q) (h.trans hd) hc.2

private lemma log_bad {m : ℕ} (hm : 0 < m) (y : ℝ) :
    (∑ q ∈ primes y with q ∣ m * m.totient, log q) ≤ 2 * log m := by
  have ht := Nat.totient_pos.mpr hm
  have hn := Nat.mul_pos hm ht
  have hs : (primes y).filter (· ∣ m * m.totient) ⊆ (m * m.totient).primeFactors := by
    intro q hq
    obtain ⟨h, hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(mem_primes.mp h).1, hd, hn.ne'⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun q _ _ ↦ log_natCast_nonneg q)).trans ?_
  rw [log_factors, ← Nat.cast_prod]
  have hd := Nat.prod_primeFactors_dvd (m * m.totient)
  have hl := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hd hn))
    (Nat.cast_le.mpr (Nat.le_of_dvd hn hd))
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at hl
  linarith [log_le_log (Nat.cast_pos.mpr ht) (Nat.cast_le.mpr (Nat.totient_le m))]

-- After sieving by the prime factors of m in K, a prime q can still fail for two
-- reasons. It divides m * φ(m), or some prime factor of m outside K divides q - 1.
private lemma extensionWeight_loss {m : ℕ} {X : ℝ} (hm : m ∈ cyc X) (K : Finset ℕ) (y : ℝ) :
    sift (m.primeFactors ∩ K) 1 y ≤ extensionWeight m y + 2 * log m +
      ∑ p ∈ m.primeFactors ∩ (primes X \ K), sift ∅ p y := by
  have hc := (mem_cyc.mp hm).1
  refine le_trans ?_ (add_le_add (add_le_add le_rfl (log_bad hc.1 y)) le_rfl)
  simp only [sift, extensionWeight, sum_filter]
  rw [sum_comm (s := m.primeFactors ∩ _), ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun q hq ↦ ?_
  have hn : 0 ≤ log q := log_natCast_nonneg q
  have ht : ∀ p : ℕ, 0 ≤ (if p ∣ q - 1 then log q else 0) := fun p ↦ by split <;> simp [hn]
  simp only [one_dvd, true_and, notMem_empty, false_implies, implies_true, and_true]
  have hsum := sum_nonneg (s := m.primeFactors ∩ (primes X \ K)) fun p _ ↦ ht p
  split
  · rename_i hs
    by_cases h : q ∣ m * m.totient
    · rw [ite_eq_left h]; split <;> linarith
    by_cases h' : ∀ p ∈ m.primeFactors, ¬p ∣ q - 1
    · rw [ite_eq_left (cyc_mul hc (mem_primes.mp hq).1 h h'), ite_eq_right h]
      linarith
    push Not at h'
    obtain ⟨p, hp, hd⟩ := h'
    have hpX : p ∈ primes X := mem_primes.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.cast_le.mpr (Nat.le_of_dvd hc.1 (Nat.dvd_of_mem_primeFactors hp))).trans
        (mem_cyc.mp hm).2⟩
    have hpm : p ∈ m.primeFactors ∩ (primes X \ K) :=
      mem_inter.mpr ⟨hp, mem_sdiff.mpr ⟨hpX, fun hk ↦ hs p (mem_inter.mpr ⟨hp, hk⟩) hd⟩⟩
    have he := single_le_sum (f := fun r ↦ if r ∣ q - 1 then log q else 0)
      (fun r _ ↦ ht r) hpm
    rw [ite_eq_left hd] at he
    split_ifs <;> linarith
  · split_ifs <;> linarith

-- Fix K to control the tail uniformly. When m ≤ X / R we sum the logarithmic
-- error from primes dividing m * φ(m). For larger m the whole prime sum is bounded
-- by 4 * R since x / m ≤ R.
private lemma compare_mass {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : Finset ℕ, (∀ p ∈ K, p.Prime) ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ X x : ℝ, 0 ≤ x → x ≤ X →
        |mass x - x * mainTerm K X| ≤ 3 * δ * X * harm X + #(cyc X) * B := by
  obtain ⟨C, hc, hC⟩ := progression_bound
  obtain ⟨K, hK, ht⟩ := tail_cut C hδ
  obtain ⟨B, hb, hB⟩ := uniform_rate K hK hδ
  let R := 1 + 8 / δ
  have hr : 1 ≤ R := by dsimp [R]; simp only [le_add_iff_nonneg_right]; positivity
  have hr0 : 0 < R := by linarith
  refine ⟨K, hK, B + 4 * R, by positivity, fun X x hx hxX ↦ ?_⟩
  have hX := hx.trans hxX
  have hrX : X / R ≤ X := div_le_self hX hr
  let L := primes X \ K
  let w := fun p : ℕ ↦ C / √p
  let E := fun m : ℕ ↦ (∑ p ∈ m.primeFactors ∩ L, w p) * (m : ℝ)⁻¹
  have he : ∑ m ∈ cyc X, E m ≤ δ * harm X := by
    have hl : ∀ p ∈ L, p.Prime := fun p hp ↦ (mem_primes.mp (mem_sdiff.mp hp).1).1
    exact (harm_sum X L hl w (fun p ↦ by dsimp [w]; positivity)).trans
      (mul_le_mul_of_nonneg_right (ht X) (harm_nonneg X))
  have hh : 2 * mass (X / R) ≤ δ * X * harm X := by
    have h1 := (mass_le (show 0 ≤ X / R by positivity)).trans
      (mul_le_mul_of_nonneg_left (harm_mono hrX) (by positivity))
    have h2 : 8 / R ≤ δ := by
      rw [div_le_iff₀ hr0]
      dsimp [R]
      field_simp
      linarith
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hX) (harm_nonneg X)
    rw [div_eq_mul_inv] at h1 h3 ⊢
    linarith
  have hpoint (m : ℕ) (hm : m ∈ cyc X) :
      |extensionWeight m (x / m) - x * (rate (m.primeFactors ∩ K) * (m : ℝ)⁻¹)| ≤
        δ * X * (m : ℝ)⁻¹ + X * E m +
        (if m ∈ cyc (X / R) then 2 * log m else 0) + (B + 4 * R) := by
    let s := m.primeFactors ∩ K
    have hmp := (mem_cyc.mp hm).1.1
    have hy : 0 ≤ x / m := by positivity
    have hxy : x / (m : ℝ) ≤ X / m := by gcongr
    have hE : 0 ≤ X * E m := by dsimp [E, w]; positivity
    have h1 := hB s inter_subset_right _ hy
    have h2 := mul_le_mul_of_nonneg_left hxy hδ.le
    have h3 : sift s 1 (x / m) ≤ extensionWeight m (x / m) + X * E m +
        (if m ∈ cyc (X / R) then 2 * log m else 0) + 4 * R := by
      split
      · have h4 : ∑ p ∈ m.primeFactors ∩ L, sift ∅ p (x / m) ≤ X * E m := by
          simp only [E, sum_mul, mul_sum]
          refine sum_le_sum fun p hp ↦ (hC p (Nat.prime_of_mem_primeFactors
            (mem_inter.mp hp).1) _ hy).trans ?_
          dsimp [w]
          convert mul_le_mul_of_nonneg_left hxy (show 0 ≤ C / √p by positivity) using 1
          ring
        have h5 := extensionWeight_loss hm K (x / m)
        change sift s 1 _ ≤ _ + ∑ p ∈ m.primeFactors ∩ L, _ at h5
        linarith
      · rename_i h
        have h4 : X / R < (m : ℝ) :=
          lt_of_not_ge fun hle ↦ h (mem_cyc.mpr ⟨(mem_cyc.mp hm).1, hle⟩)
        have h5 : x / (m : ℝ) ≤ R := by
          rw [div_le_iff₀ (by positivity), mul_comm]
          exact hxX.trans ((div_lt_iff₀ hr0).mp h4).le
        have h6 : 0 ≤ extensionWeight m (x / m) := sum_nonneg fun q _ ↦ log_natCast_nonneg q
        linarith [(sift_bound s hy).2]
    have h4 : extensionWeight m (x / m) ≤ sift s 1 (x / m) := extensionWeight_le K _
    have h5 : 0 ≤ (if m ∈ cyc (X / R) then 2 * log m else 0) := by
      split <;> simp [log_natCast_nonneg]
    rw [abs_le] at h1 ⊢
    change -_ ≤ extensionWeight m _ - x * (rate s * _) ∧
      extensionWeight m _ - x * (rate s * _) ≤ _
    simp only [div_eq_mul_inv] at h1 h2 h3 h4
    simp only [div_eq_mul_inv]
    constructor <;> linarith
  rw [expand_mass hxX, mainTerm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hpoint).trans ?_)
  have hf : (cyc X).filter (· ∈ cyc (X / R)) = cyc (X / R) := by
    ext m
    exact mem_filter.trans (and_iff_right_of_imp fun h ↦ cyc_mono hrX h)
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, hf, sum_const, nsmul_eq_mul]
  unfold harm mass at *
  linarith [mul_le_mul_of_nonneg_left he hX]

private lemma remove_log {δ X x : ℝ} (hδ : 0 < δ) (hX : 0 < X) (hx : x ≤ X) :
    |(#(cyc x) : ℝ) * log X - mass x| ≤ δ * X * harm X + #(cyc X) * |log δ| := by
  rw [← nsmul_eq_mul, ← sum_const, mass, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have h (m : ℕ) (hm : m ∈ cyc x) :
      |log X - log m| ≤ δ * X * (m : ℝ)⁻¹ + |log δ| := by
    obtain ⟨hc, hl⟩ := mem_cyc.mp hm
    have hm0 := Nat.cast_pos (α := ℝ) |>.mpr hc.1
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hm0 (hl.trans hx)))]
    have he := log_le_sub_one_of_pos (show 0 < δ * X / m by positivity)
    rw [log_div (by positivity) hm0.ne', log_mul hδ.ne' hX.ne', div_eq_mul_inv] at he
    linarith [neg_le_abs (log δ)]
  refine (sum_le_sum h).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (harm_mono hx) (by positivity))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (cyc_mono hx))) (abs_nonneg _))

-- The logarithmic count is uniformly close to a linear function on [0, X].
-- The lower bound for its slope lets us measure the error relative to the count at X.
private lemma count_approx {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ x : ℝ, 0 ≤ x → x ≤ X → 0 < #(cyc X) →
      |(#(cyc x) : ℝ) / #(cyc X) - x / X| ≤ ε := by
  let δ := min (ε / 400) (1 / 96)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨K, hK, B, _, hB⟩ := compare_mass hδ
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop ((B + |log δ|) / δ))] with X hX hL
  have hX0 : 0 < X := by linarith
  have hlog := log_pos hX
  let N : ℝ := #(cyc X)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hbound (x : ℝ) (hx : 0 ≤ x) (hxX : x ≤ X) :
      |(#(cyc x) : ℝ) * log X - x * mainTerm K X| ≤
        4 * δ * X * harm X + δ * (N * log X) := by
    refine (abs_sub_le _ (mass x) _).trans
      ((add_le_add (remove_log hδ hX0 hxX) (hB X x hx hxX)).trans ?_)
    dsimp [N] at *
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hL) hN]
  have hh : X * harm X ≤ 48 * (N * log X) := by
    have h1 := (abs_le.mp (hbound X hX0.le le_rfl)).1
    have h2 := mul_le_mul_of_nonneg_left (main_lower K hK X) hX0.le
    have h3 : δ ≤ 1 / 96 := min_le_right _ _
    have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hX0.le (harm_nonneg X))
    have h5 := mul_le_mul_of_nonneg_right h3 (mul_nonneg hN hlog.le)
    dsimp [N] at *
    linarith only [h1, h2, h4, h5, mul_nonneg hN hlog.le]
  have hu (x : ℝ) (hx : 0 ≤ x) (hxX : x ≤ X) :
      |(#(cyc x) : ℝ) * log X - x * mainTerm K X| ≤ ε / 2 * (N * log X) := by
    refine (hbound x hx hxX).trans ?_
    have hδε : δ ≤ ε / 400 := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left hh hδ.le,
      mul_le_mul_of_nonneg_right hδε (mul_nonneg hN hlog.le),
      mul_nonneg hε.le (mul_nonneg hN hlog.le)]
  intro x hx hxX hn
  have hn' : 0 < N := Nat.cast_pos.mpr hn
  have hr := div_nonneg hx hX0.le
  have hr' := (div_le_one hX0).mpr hxX
  have he : |x * mainTerm K X - x / X * (N * log X)| ≤ ε / 2 * (N * log X) := by
    rw [abs_sub_comm, show x * mainTerm K X = x / X * (X * mainTerm K X) by field_simp,
      ← mul_sub, abs_mul, abs_of_nonneg hr]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr').trans (hu X hX0.le le_rfl)
  calc
    _ = |(#(cyc x) : ℝ) * log X - x / X * (N * log X)| / (N * log X) := by
      have heq : (#(cyc x) : ℝ) / N - x / X =
          (#(cyc x) * log X - x / X * (N * log X)) / (N * log X) := by
        field_simp
      exact (congrArg abs heq).trans (by rw [abs_div, abs_of_pos (mul_pos hn' hlog)])
    _ ≤ ε := by
      rw [div_le_iff₀ (mul_pos hn' hlog)]
      exact (abs_sub_le _ (x * mainTerm K X) _).trans
        ((add_le_add (hu x hx hxX) he).trans (by linarith))

private lemma cyclic_infinite : (Set.ofPred IsCyclicNumber).Infinite := by
  refine Nat.infinite_setOfPred_prime.mono fun p hp ↦ ?_
  change p.Prime at hp
  refine ⟨hp.pos, ?_⟩
  rw [Nat.totient_prime hp, hp.coprime_iff_not_dvd]
  exact Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt) (Nat.sub_lt hp.pos one_pos)

private def term (i : ℕ) : ℝ := Nat.nth IsCyclicNumber (i - 1)

private lemma term_pos (i : ℕ) : 0 < term i :=
  Nat.cast_pos.mpr (Nat.nth_mem_of_infinite cyclic_infinite (i - 1)).1

private lemma term_mono : Monotone term :=
  fun _ _ h ↦ Nat.cast_le.mpr ((Nat.nth_strictMono cyclic_infinite).monotone
    (Nat.sub_le_sub_right h 1))

private lemma count_term {i : ℕ} (hi : 1 ≤ i) : #(cyc (term i)) = i := by
  have h := Nat.count_nth_succ_of_infinite cyclic_infinite (i - 1)
  rw [Nat.count_eq_card_filter_range, Nat.sub_add_cancel hi] at h
  refine Eq.trans (congrArg Finset.card ?_) h
  ext m
  rw [mem_cyc, term, Nat.cast_le, mem_filter, mem_range, Nat.lt_succ_iff, and_comm]

private lemma term_uniform {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ Icc 1 n, |term i / term n - (i : ℝ) / n| ≤ ε := by
  have ht : Tendsto term atTop atTop := tendsto_natCast_atTop_atTop.comp
    ((Nat.nth_strictMono cyclic_infinite).tendsto_atTop.comp (tendsto_sub_atTop_nat 1))
  filter_upwards [ht.eventually (count_approx hε), eventually_ge_atTop 1] with n h hn
  intro i hi
  obtain ⟨hi, hin⟩ := mem_Icc.mp hi
  have he := h (term i) (term_pos i).le (term_mono hin) (by rw [count_term hn]; exact hn)
  rwa [count_term hi, count_term hn, abs_sub_comm] at he

private def average (n : ℕ) (f : ℕ → ℝ) : ℝ := (∑ i ∈ Icc 1 n, f i) / n

private lemma average_limit {f g : ℕ → ℕ → ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ Icc 1 n, |f n i - g n i| ≤ ε)
    (hg : Tendsto (fun n ↦ average n (g n)) atTop (𝓝 a)) :
    Tendsto (fun n ↦ average n (f n)) atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [h (ε / 2) (by positivity), Metric.tendsto_nhds.mp hg (ε / 2) (by positivity),
    eventually_gt_atTop (0 : ℕ)] with n hn hgn hn0
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hdiff : dist (average n (f n)) (average n (g n)) ≤ ε / 2 := by
    rw [Real.dist_eq, average, average, ← sub_div, ← sum_sub_distrib, abs_div, abs_of_pos hn',
      div_le_iff₀ hn']
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hn).trans ?_)
    rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  exact (dist_triangle _ (average n (g n)) _).trans_lt
    ((add_lt_add_of_le_of_lt hdiff hgn).trans_eq (add_halves ε))

private lemma grid_sums (n : ℕ) :
    (∑ i ∈ Icc 1 n, (i : ℝ)) = n * ((n : ℝ) + 1) / 2 ∧
    (∑ i ∈ Icc 1 n, (i : ℝ) ^ 2) = n * ((n : ℝ) + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), ih.1, ih.2, Nat.cast_succ]
    constructor <;> ring

private lemma first_limit :
    Tendsto (fun n ↦ average n (fun i ↦ term i / term n)) atTop (𝓝 (1 / 2)) := by
  refine average_limit (g := fun n i ↦ (i : ℝ) / n) (fun _ ↦ term_uniform) ?_
  have h := ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).div_const 2
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  dsimp only [average]
  rw [← sum_div, (grid_sums n).1]
  field_simp

private lemma second_limit :
    Tendsto (fun n ↦ average n (fun i ↦ (term i / term n) ^ 2)) atTop (𝓝 (1 / 3)) := by
  refine average_limit (g := fun n i ↦ ((i : ℝ) / n) ^ 2) ?_ ?_
  · intro ε hε
    filter_upwards [term_uniform (show 0 < ε / 2 by positivity),
      eventually_gt_atTop (0 : ℕ)] with n hn hn0
    intro i hi
    have hil := (mem_Icc.mp hi).2
    have h1 := (div_le_one (term_pos n)).mpr (term_mono hil)
    have h2 := (div_le_one (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)).mpr (Nat.cast_le.mpr hil)
    have h3 := div_nonneg (term_pos i).le (term_pos n).le
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ term i / term n + (i : ℝ) / n)]
    exact (mul_le_mul (by linarith : term i / term n + (i : ℝ) / n ≤ 2)
      (hn i hi) (abs_nonneg _) (by norm_num)).trans (by linarith)
  · have h0 := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h := ((h0.const_add 1).mul (h0.const_add 2)).div_const 6
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp only [average]
    simp only [div_pow, ← sum_div, (grid_sums n).2]
    field_simp

private lemma variance_ratio {n : ℕ} (hn : 1 < n) :
    (average n (fun i ↦ (term i / term n) ^ 2) -
        average n (fun i ↦ term i / term n) ^ 2) / (1 - (n : ℝ)⁻¹) * 12 =
      (∑ i ∈ Icc 1 n, (term i - average n term) ^ 2) / ((n : ℝ) - 1) / (term n ^ 2 / 12) := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hsub := sub_pos.mpr hn'
  have ht := term_pos n
  have he : 1 - (n : ℝ)⁻¹ = ((n : ℝ) - 1) / n := by field_simp
  rw [he]
  simp only [average, div_pow, ← sum_div, sub_sq, sum_add_distrib, sum_sub_distrib,
    ← sum_mul, ← mul_sum, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  field_simp
  ring

end

@[expose] public section

/-- **Mean and variance of the cyclic numbers.** Let $c_1 < c_2 < \cdots$ be the cyclic numbers
in increasing order, so $c_1 = 1$. For $n \ge 1$ let $m(c,n) = \frac{1}{n} \sum_{i=1}^{n} c_i$ be
the mean of $c_1, \dots, c_n$, and for $n \ge 2$ let
$v(c,n) = \frac{1}{n-1} \sum_{i=1}^{n} (c_i - m(c,n))^2$ be their variance. Then, as
$n \to \infty$, $m(c,n) \sim c_n / 2$ and $v(c,n) \sim c_n^2 / 12$.

Source: John M. Campbell and Joel E. Cohen, *Cyclic Numbers and Gaps*, INTEGERS 25 (2025),
Article A23, Theorem 1 (`integers-2025-A23-thm-1`). -/
public theorem cyclicNumbers_mean_variance_isEquivalent :
    let c : ℕ → ℝ := fun n => (Nat.nth IsCyclicNumber (n - 1) : ℝ)
    let mean : ℕ → ℝ := fun n => (∑ i ∈ Finset.Icc 1 n, c i) / n
    let var : ℕ → ℝ := fun n => (∑ i ∈ Finset.Icc 1 n, (c i - mean n) ^ 2) / (n - 1)
    IsEquivalent atTop mean (fun n => c n / 2) ∧
      IsEquivalent atTop var (fun n => c n ^ 2 / 12)
    := by
  intro c mean var
  constructor
  · apply isEquivalent_of_tendsto_one
    have h := first_limit.mul_const 2
    norm_num at h
    refine h.congr fun n ↦ ?_
    change average n (fun i ↦ term i / term n) * 2 = average n term / (term n / 2)
    rw [average, average, ← sum_div]
    ring
  · apply isEquivalent_of_tendsto_one
    have h0 := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h := ((second_limit.sub (first_limit.pow 2)).div
      (h0.const_sub 1) (by norm_num)).mul_const 12
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    exact variance_ratio hn

end

end MetaMathlibExt
