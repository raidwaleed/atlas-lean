/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal.IndexFibres
public import Mathlib.NumberTheory.Harmonic.Bounds
import MathlibExt.NumberTheory.DivisorCountRpow

/-!
# Van der Waerden's conjecture: trace-zero polynomials of large index

In degrees four and five, the number of trace-zero polynomials in Hunter's box for discriminant
`Y` whose index at each prime `ℓ > n` of a set is at least an exponent `v ℓ ≥ 2`, where the prime
powers `ℓ ^ v ℓ` multiply to about `Y`, is `O(Y ^ ((n + 2) / 4 - 1 / 2 + 1 / 1000))`.

M. Bhargava, "Galois groups of random integer polynomials and van der Waerden's Conjecture",
Annals of Mathematics 201 (2025), no. 2.

This proof uses ideas from the works above and makes no claim of independence or priority.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal

open Function Polynomial Filter

noncomputable section

attribute [local instance] algClosureK algClosedK normalK galoisK splitK

open scoped Pointwise ComplexConjugate
open MulAction

variable {a b n H : ℕ} {g : Fin a → K[X]} {p : ℤ[X]}
variable {t : ℕ}
variable {p' : ℤ[X]} {g' : Fin a → K[X]}

open NumberField
open scoped NumberField

attribute [local instance] nf galL

attribute [local instance] field_nf

section FourFive

open scoped NNReal IntermediateField
/-- Monic trace-zero integer polynomials of degree `n` with Hunter's coefficient bounds, with
constant `c`, for a discriminant of size `Y`. -/
def hunterBox (n : ℕ) (c Y : ℝ) : Set ℤ[X] :=
  {q | q.Monic ∧ q.natDegree = n ∧ q.coeff (n - 1) = 0 ∧
    ∀ i < n, |(q.coeff i : ℝ)| ≤ c * Y ^ (((n : ℝ) - i) / (2 * n - 2))}

/-- The `q ∈ hunterBox n c Y` for which some finite set of primes `ℓ > n` admits exponents
`2 ≤ v ℓ ≤ idx q ℓ` with product `P = ∏ ℓ, ℓ ^ v ℓ` over that set satisfying `Y ≤ C₀ * P` and
`P ≤ Y`. -/
def indexed (n : ℕ) (c C₀ Y : ℝ) : Set ℤ[X] :=
  {q ∈ hunterBox n c Y | ∃ s : Finset ℕ, ∃ v : ℕ → ℕ,
    (∀ ℓ ∈ s, ℓ.Prime ∧ n < ℓ ∧ 2 ≤ v ℓ ∧ v ℓ ≤ idx q ℓ) ∧
    Y ≤ C₀ * ∏ ℓ ∈ s, (ℓ : ℝ) ^ v ℓ ∧ ∏ ℓ ∈ s, (ℓ : ℝ) ^ v ℓ ≤ Y}

/-- For fixed `A ≥ 1` and every `ε > 0`, `A ^ ω(k) = O(k ^ ε)` for positive integers `k`. -/
private lemma pow_card_primeFactors_le (A : ℕ) (hA : 1 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, k ≠ 0 → (A : ℝ) ^ k.primeFactors.card ≤ C * (k : ℝ) ^ ε := by
  obtain ⟨C, hC0, hC⟩ :=
    MetaMathlibExt.exists_card_divisors_le_mul_rpow (div_pos hε (Nat.cast_pos.mpr hA))
  refine ⟨C ^ A, by positivity, fun k hk ↦ ?_⟩
  have h2 : 2 ^ k.primeFactors.card ≤ k.divisors.card := by
    rw [Nat.card_divisors hk, ← Finset.prod_const]
    refine Finset.prod_le_prod fun p hp ↦ Nat.succ_le_succ ?_
    exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hk
      (Nat.dvd_of_mem_primeFactors hp)
  calc (A : ℝ) ^ k.primeFactors.card ≤ ((2 : ℝ) ^ A) ^ k.primeFactors.card := by
        gcongr; exact_mod_cast Nat.lt_two_pow_self.le
    _ = ((2 : ℝ) ^ k.primeFactors.card) ^ A := pow_right_comm ..
    _ ≤ (C * (k : ℝ) ^ (ε / A)) ^ A := by
        gcongr; exact le_trans (by exact_mod_cast h2) (hC k)
    _ = C ^ A * (k : ℝ) ^ ε := by
        rw [mul_pow, ← Real.rpow_mul_natCast k.cast_nonneg, div_mul_cancel₀ _ (by positivity)]

/-- A squarefull number is a square times a cube. -/
private lemma squarefull_eq {k : ℕ} (hk : k ≠ 0)
    (hsq : ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p) :
    ∃ a b : ℕ, k = a ^ 2 * b ^ 3 := by
  obtain ⟨c, b, rfl, hb⟩ := exists_sq_mul_squarefree k
  obtain ⟨hc, hb0⟩ := mul_ne_zero_iff.mp hk
  have hc0 : c ≠ 0 := ne_zero_pow two_ne_zero hc
  obtain ⟨d, rfl⟩ : b ∣ c := by
    rw [← Nat.prod_primeFactors_of_squarefree hb, Nat.prod_primeFactors_dvd_iff hc0]
    intro p hp
    have h2 := hsq p (Nat.primeFactors_mono (dvd_mul_left b _) hk hp)
    have h1 := hb.natFactorization_le_one p
    rw [Nat.factorization_mul hc hb0, Nat.factorization_pow, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul] at h2
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  exact ⟨d, b, by ring⟩

/-- For `Y ≥ 1`, there are at most `C Y ^ (1 / 2 + 1 / 3000)` squarefull numbers up to `Y`. -/
private lemma squarefull_card : ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y →
    (((Finset.Icc 1 ⌊Y⌋₊).filter fun k ↦ ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p).card : ℝ) ≤
      C * Y ^ ((1 : ℝ) / 2 + 1 / 3000) := by
  refine ⟨3001, fun Y hY ↦ ?_⟩
  have hsub : ((Finset.Icc 1 ⌊Y⌋₊).filter fun k ↦ ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p) ⊆
      (Finset.Icc 1 ⌊Y⌋₊).biUnion fun b ↦
        (Finset.Icc 1 ⌊√Y / b⌋₊).image fun a ↦ a ^ 2 * b ^ 3 := by
    intro k hk
    obtain ⟨hkI, hsq⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1, hkY⟩ := Finset.mem_Icc.mp hkI
    obtain ⟨a, b, rfl⟩ := squarefull_eq (by omega) hsq
    have ha : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; simp at hk1)
    have hb : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; simp at hk1)
    have hab : ((a : ℝ) * b) ^ 2 ≤ Y := by
      have h := (Nat.le_of_dvd hk1 ⟨b, by ring⟩ : (a * b) ^ 2 ≤ a ^ 2 * b ^ 3).trans hkY
      exact_mod_cast (Nat.le_floor_iff (by linarith)).mp h
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Icc]
    refine ⟨b, ⟨hb, (Nat.le_of_dvd hk1 ⟨a ^ 2 * b ^ 2, by ring⟩).trans hkY⟩, a, ⟨ha, ?_⟩, rfl⟩
    exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr (Real.le_sqrt_of_sq_le hab))
  have hharm : ∑ b ∈ Finset.Icc 1 ⌊Y⌋₊, √Y / (b : ℝ) ≤ √Y * (1 + Real.log Y) := by
    have h := harmonic_floor_le_one_add_log Y hY
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simp_rw [div_eq_mul_inv, ← Finset.mul_sum]
    gcongr
  have hlog := Real.log_le_rpow_div (by linarith) (by norm_num : (0 : ℝ) < 1 / 3000) (x := Y)
  have hY1 : 1 ≤ Y ^ ((1 : ℝ) / 3000) := Real.one_le_rpow hY (by norm_num)
  calc _ ≤ ∑ b ∈ Finset.Icc 1 ⌊Y⌋₊, √Y / (b : ℝ) := by
        refine (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun b _ ↦ (Nat.cast_le.mpr Finset.card_image_le).trans ?_
        rw [Nat.card_Icc, Nat.add_sub_cancel]
        exact Nat.floor_le (by positivity)
    _ ≤ √Y * (3001 * Y ^ ((1 : ℝ) / 3000)) := hharm.trans (by gcongr; linarith)
    _ = 3001 * Y ^ ((1 : ℝ) / 2 + 1 / 3000) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_add (by linarith)]; ring

/-- If `ℓ` is prime and `0 < m < ℓ`, then `m` is nonzero in `ZMod ℓ`. -/
private lemma zmod_natCast_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ} (hm : 0 < m) (hml : m < ℓ) :
    (m : ZMod ℓ) ≠ 0 :=
  fun h ↦ Nat.not_dvd_of_pos_of_lt hm hml ((CharP.cast_eq_zero_iff (ZMod ℓ) ℓ m).mp h)

/-- For `n ≥ 1` and prime `ℓ > n`, over `ZMod ℓ` the index of a monic polynomial of degree `n` is
at most `n - 1`. -/
private lemma gi_le_pred {n ℓ : ℕ} [Fact ℓ.Prime] (hℓ : n < ℓ) (hn : 1 ≤ n) {f : (ZMod ℓ)[X]}
    (hf : f.Monic) (hfd : f.natDegree = n) : gi f ≤ n - 1 := by
  have h₁ : f.coeff n = 1 := hfd ▸ hf.coeff_natDegree
  have hc' : (derivative f).coeff (n - 1) = n := by
    rw [coeff_derivative, ← Nat.cast_succ, Nat.sub_add_cancel hn,
      show (n - 1).succ = n by omega, h₁, one_mul]
  have hnp : (n : ZMod ℓ) ≠ 0 := zmod_natCast_ne_zero (by omega) hℓ
  have hne : derivative f ≠ 0 := by intro he; rw [he, coeff_zero] at hc'; exact hnp hc'.symm
  have hle := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right f (derivative f)) hne
  have hder := natDegree_derivative_le f
  change (EuclideanDomain.gcd f (derivative f)).natDegree ≤ n - 1
  omega

/-- For `n = 4` or `5` and prime `ℓ > n`, each `idxFibre ℓ n w t` with `w ≥ 2` has at most six
elements. -/
private lemma fibre_bound {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5) {ℓ : ℕ} [hl : Fact ℓ.Prime]
    (hℓ : n < ℓ)
    {w : ℕ} (hw : 2 ≤ w) (t : ℕ → ZMod ℓ) :
    (idxFibre ℓ n w t).Finite ∧ (idxFibre ℓ n w t).ncard ≤ 6 := by
  classical
  rcases lt_or_ge (n - 1) w with hbig | hsmall
  · have he : idxFibre ℓ n w t = ∅ := by
      ext f
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨hf, hd, -, -⟩, hi⟩
      have := gi_le_pred hℓ (by omega) hf hd
      simp only [Set.mem_ofPred_eq] at hi
      omega
    rw [he]
    exact ⟨Set.finite_empty, by simp⟩
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    exact_mod_cast zmod_natCast_ne_zero (m := 2) (by norm_num) (by omega)
  rcases (show w = 2 ∨ w = n - 1 ∨ (w = 3 ∧ n = 5) by omega) with hw2 | hwn | ⟨hw3, hn⟩
  · subst hw2
    have hsub : idxFibre ℓ n 2 t ⊆ singular n (ZMod ℓ) ∩ topFibre (ZMod ℓ) n 2 t := by
      rintro f ⟨hft, hi⟩
      exact ⟨singular_of_gcd h2 hft.1 hft.2.1 hi, hft⟩
    rcases (show n = 4 ∨ n = 5 by omega) with hn' | hn'
    · subst hn'
      have h3 : (3 : ZMod ℓ) ≠ 0 := by
        exact_mod_cast zmod_natCast_ne_zero (m := 3) (by norm_num) (by omega)
      obtain ⟨hf, hc⟩ := singular_fibre_four h2 h3 t
      exact ⟨hf.subset hsub, (Set.ncard_le_ncard hsub hf).trans (hc.trans (by norm_num))⟩
    · subst hn'
      have h5 : (5 : ZMod ℓ) ≠ 0 := by
        exact_mod_cast zmod_natCast_ne_zero (m := 5) (by norm_num) (by omega)
      obtain ⟨hf, hc⟩ := singular_fibre_five h2 h5 t
      exact ⟨hf.subset hsub, (Set.ncard_le_ncard hsub hf).trans hc⟩
  · subst hwn
    obtain ⟨hf, hc⟩ := fibre_extreme (by omega : 3 ≤ n) hℓ t
    exact ⟨hf, hc.trans (by norm_num)⟩
  · subst hw3; subst hn
    obtain ⟨hf, hc⟩ := fibre_three_five hℓ t
    exact ⟨hf, hc.trans (by norm_num)⟩

/-- The factorization of a product of prime powers. -/
lemma factorization_prod_pow {s : Finset ℕ} (hs : ∀ ℓ ∈ s, ℓ.Prime) (v : ℕ → ℕ) (p : ℕ) :
    (∏ ℓ ∈ s, ℓ ^ v ℓ).factorization p = if p ∈ s then v p else 0 := by
  classical
  have h := Nat.factorization_prod_pow_eq_self (f := Finsupp.indicator s (fun x _ ↦ v x))
    (fun q hq ↦ hs _ (Finsupp.support_indicator_subset _ _ hq))
  rw [Finsupp.prod_indicator_index v (by simp)] at h
  simp [h, Finsupp.indicator_apply]

/-- If `w p ≤ m` for all `p ∈ s`, the product of the first `m` coefficient moduli equals
`∏ p ∈ s, p ^ w p`. -/
private lemma prod_moduli {s : Finset ℕ} (w : ℕ → ℕ) {m : ℕ} (hw : ∀ p ∈ s, w p ≤ m) :
    ∏ i ∈ Finset.range m, ∏ p ∈ s.filter (fun p ↦ i < w p), (p : ℝ) =
      ∏ p ∈ s, (p : ℝ) ^ w p := by
  classical
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  rw [← Finset.prod_filter]
  have : (Finset.range m).filter (fun i ↦ i < w p) = Finset.range (w p) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]; have := hw p hp; omega
  rw [this, Finset.prod_const, Finset.card_range]

/-- For `n = 4` or `5`, squarefull `1 ≤ k ≤ Y`, `c ≥ 1` and `i < n - 1`, the coefficient modulus
at `i` is at most its Hunter box bound. -/
private lemma modulus_le_box {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5) {k : ℕ} (hk : k ≠ 0)
    (hsq : ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p) {Y c : ℝ} (hY : (k : ℝ) ≤ Y)
    (hc : 1 ≤ c) {i : ℕ} (hi : i < n - 1) :
    ∏ p ∈ k.primeFactors.filter (fun p ↦ i < k.factorization p), (p : ℝ) ≤
      c * Y ^ (((n : ℝ) - i) / (2 * n - 2)) := by
  classical
  set sf := k.primeFactors.filter (fun p ↦ i < k.factorization p)
  set e : ℕ := max 2 (i + 1) with he
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hY1 : 1 ≤ Y := hk1.trans hY
  have hnat : (∏ p ∈ sf, p) ^ e ≤ k := by
    rw [← Finset.prod_pow]
    calc ∏ p ∈ sf, p ^ e ≤ ∏ p ∈ sf, p ^ k.factorization p := by
          apply Finset.prod_le_prod
          intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
          apply Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp1).pos
          have := hsq p hp1
          omega
      _ ≤ k := by
          apply Nat.le_of_dvd (Nat.pos_of_ne_zero hk)
          refine (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans ?_
          rw [← Nat.prod_primeFactors_pow_factorization hk]
  set D := ∏ p ∈ sf, (p : ℝ)
  have hD0 : 0 ≤ D := Finset.prod_nonneg fun p _ ↦ by positivity
  have hDe : D ^ e ≤ (k : ℝ) := by
    have : ((∏ p ∈ sf, p : ℕ) : ℝ) ^ e ≤ (k : ℝ) := by exact_mod_cast hnat
    simpa [D] using this
  have he0 : e ≠ 0 := by omega
  have h1 : D ≤ (k : ℝ) ^ ((e : ℝ)⁻¹) := by
    calc D = (D ^ e) ^ ((e : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hD0 he0).symm
      _ ≤ (k : ℝ) ^ ((e : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hDe (by positivity)
  have h2 : (k : ℝ) ^ ((e : ℝ)⁻¹) ≤ Y ^ ((e : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hY (by positivity)
  have hexp : ((e : ℝ)⁻¹) ≤ ((n : ℝ) - i) / (2 * n - 2) := by
    rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl
    · interval_cases i <;> norm_num [he]
    · interval_cases i <;> norm_num [he]
  have h3 : Y ^ ((e : ℝ)⁻¹) ≤ Y ^ (((n : ℝ) - i) / (2 * n - 2)) :=
    Real.rpow_le_rpow_of_exponent_le hY1 hexp
  have h4 : Y ^ (((n : ℝ) - i) / (2 * n - 2)) ≤ c * Y ^ (((n : ℝ) - i) / (2 * n - 2)) :=
    le_mul_of_one_le_left (by positivity) hc
  linarith

/-- The product of the box sizes. -/
private lemma prod_box {n : ℕ} (hn4 : 4 ≤ n) (hn5 : n ≤ 5) (c : ℝ) {Y : ℝ} (hY : 0 < Y) :
    ∏ i ∈ Finset.range (n - 1), c * Y ^ (((n : ℝ) - i) / (2 * n - 2)) =
      c ^ (n - 1) * Y ^ (((n : ℝ) + 2) / 4) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  congr 1
  rcases (show n = 4 ∨ n = 5 by omega) with rfl | rfl <;>
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, ← Real.rpow_add hY] <;>
    norm_num

/-- The count of polynomials with a large index, for degrees four and five. -/
theorem indexed_count (n : ℕ) (hn4 : 4 ≤ n) (hn5 : n ≤ 5) (c C₀ : ℝ) :
    ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → (indexed n c C₀ Y).Finite ∧
      ((indexed n c C₀ Y).ncard : ℝ) ≤ C * Y ^ (((n : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000) := by
  set c' := max c 1 with hc'
  set C₀' := max C₀ 1 with hC₀'
  have hc'1 : 1 ≤ c' := le_max_right _ _
  have hC₀'1 : 1 ≤ C₀' := le_max_right _ _
  obtain ⟨C₄, hC₄⟩ := squarefull_card
  obtain ⟨C₅, hC₅pos, hC₅⟩ :=
    pow_card_primeFactors_le 1296 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 3000)
  refine ⟨max C₄ 0 * C₅ * 81 * C₀' * c' ^ (n - 1), fun Y hY ↦ ?_⟩
  have hY0 : 0 < Y := by linarith
  let B : ℕ → ℝ := fun i ↦ c' * Y ^ (((n : ℝ) - i) / (2 * n - 2))
  have hB0 : ∀ i, 0 ≤ B i := fun i ↦ by positivity
  let Kset :=
    ((Finset.Icc 1 ⌊Y⌋₊).filter fun k ↦ ∀ p ∈ k.primeFactors, 2 ≤ k.factorization p).filter
    (fun k : ℕ ↦ Y ≤ C₀' * (k : ℝ) ∧ ∀ p ∈ k.primeFactors, n < p)
  let Q : ℕ → Set ℤ[X] := fun k ↦ {q | q.Monic ∧ q.natDegree = n ∧ q.coeff (n - 1) = 0 ∧
      (∀ i < n - 1, |(q.coeff i : ℝ)| ≤ B i) ∧ ∀ ℓ ∈ k.primeFactors, k.factorization ℓ ≤ idx q ℓ}
  -- every polynomial of `indexed` lies in some `Q k`
  have hcover : indexed n c C₀ Y ⊆ ⋃ k ∈ Kset, Q k := by
    rintro q ⟨⟨hm, hd, h0, hbox⟩, s, v, hsv, hlow, hup⟩
    set k := ∏ ℓ ∈ s, ℓ ^ v ℓ with hkdef
    have hsp : ∀ ℓ ∈ s, ℓ.Prime := fun ℓ hℓ ↦ (hsv ℓ hℓ).1
    have hkf : ∀ p, k.factorization p = if p ∈ s then v p else 0 := factorization_prod_pow hsp v
    have hk0 : k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ hℓ ↦ pow_ne_zero _ (hsp ℓ hℓ).ne_zero
    have hkR : (k : ℝ) = ∏ ℓ ∈ s, (ℓ : ℝ) ^ v ℓ := by rw [hkdef]; push_cast; rfl
    have hpf : ∀ p, p ∈ k.primeFactors ↔ p ∈ s := by
      intro p
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hkf]
      split_ifs with h
      · simp only [h, iff_true]; have := (hsv p h).2.2.1; omega
      · simp [h]
    refine Set.mem_iUnion₂.mpr ⟨k, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr hk0, Nat.le_floor (by rw [hkR]; exact hup)⟩, ?_⟩, ?_, ?_⟩
      · intro p hp
        have hps := (hpf p).mp hp
        rw [hkf, ite_eq_left hps]; exact (hsv p hps).2.2.1
      · rw [hkR]
        exact hlow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Finset.prod_nonneg fun _ _ ↦ by positivity))
      · intro p hp; exact (hsv p ((hpf p).mp hp)).2.1
    · refine ⟨hm, hd, h0, fun i hi ↦ ?_, fun ℓ hℓ ↦ ?_⟩
      · exact (hbox i (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · have hℓs := (hpf ℓ).mp hℓ
        rw [hkf, ite_eq_left hℓs]; exact (hsv ℓ hℓs).2.2.2
  -- the count for one `k`
  have hQ : ∀ k ∈ Kset, (Q k).Finite ∧ ((Q k).ncard : ℝ) ≤
      C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' * (∏ i ∈ Finset.range (n - 1), B i) / Y := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    obtain ⟨hkI, hsq⟩ := Finset.mem_filter.mp hk'.1
    obtain ⟨hYk, hbig⟩ := hk'.2
    obtain ⟨hk1, hkY'⟩ := Finset.mem_Icc.mp hkI
    have hk0 : k ≠ 0 := by omega
    have hkY : (k : ℝ) ≤ Y := (Nat.cast_le.mpr hkY').trans (Nat.floor_le hY0.le)
    have hsp : ∀ ℓ ∈ k.primeFactors, ℓ.Prime := fun ℓ hℓ ↦ Nat.prime_of_mem_primeFactors hℓ
    obtain ⟨hfin, hcount⟩ := box_index_count B hB0 k.primeFactors hsp k.factorization 6
      (fun ℓ hℓ t ↦ @fibre_bound n hn4 hn5 ℓ ⟨hsp ℓ hℓ⟩ (hbig ℓ hℓ) _ (hsq ℓ hℓ) t)
    refine ⟨hfin, ?_⟩
    have hRHS : 0 ≤ C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' * (∏ i ∈ Finset.range (n - 1),
      B i) / Y := by
      have := Finset.prod_nonneg (s := Finset.range (n - 1)) fun i _ ↦ hB0 i
      positivity
    by_cases hlarge : ∃ p ∈ k.primeFactors, n - 1 < k.factorization p
    · obtain ⟨p, hp, hpn⟩ := hlarge
      have he : Q k = ∅ := by
        ext q
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨hm, hd, -, -, hidx⟩
        have h1 := hidx p hp
        have : Fact p.Prime := ⟨hsp p hp⟩
        rw [idx_eq] at h1
        have h2 : gi (reduce q p) ≤ n - 1 := gi_le_pred (hbig p hp) (by omega) (hm.map _)
          ((hm.natDegree_map _).trans hd)
        have h3 : localIndex q p = gi (reduce q p) := rfl
        omega
      rw [he, Set.ncard_empty, Nat.cast_zero]
      exact hRHS
    push Not at hlarge
    set sf : ℕ → Finset ℕ := fun i ↦ k.primeFactors.filter (fun p ↦ i < k.factorization p)
      with hsf
    have hDB : ∀ i < n - 1, ∏ p ∈ sf i, (p : ℝ) ≤ B i := fun i hi ↦
      modulus_le_box hn4 hn5 hk0 hsq hkY hc'1 hi
    have hD0 : ∀ i, 0 < ∏ p ∈ sf i, (p : ℝ) := fun i ↦ Finset.prod_pos fun p hp ↦ by
      exact_mod_cast (hsp p (Finset.mem_filter.mp hp).1).pos
    have hprodD : ∏ i ∈ Finset.range (n - 1), ∏ p ∈ sf i, (p : ℝ) = (k : ℝ) := by
      rw [prod_moduli k.factorization hlarge]
      conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hk0]
      push_cast
      rfl
    have hfac : ∀ i ∈ Finset.range (n - 1),
        ((6 : ℕ) : ℝ) ^ (sf i).card * (2 * B i / (∏ p ∈ sf i, (p : ℝ)) + 1) ≤
        (6 : ℝ) ^ k.primeFactors.card * (3 * B i / ∏ p ∈ sf i, (p : ℝ)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hDi := hD0 i
      have hBD := hDB i hi'
      generalize ∏ p ∈ sf i, (p : ℝ) = D at hDi hBD ⊢
      have h6' : ((6 : ℕ) : ℝ) ^ (sf i).card ≤ (6 : ℝ) ^ k.primeFactors.card := by
        rw [Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (Finset.card_filter_le _ _)
      have h1 : 1 ≤ B i / D := by rw [le_div_iff₀ hDi]; linarith
      have key : 2 * B i / D + 1 ≤ 3 * B i / D := by
        rw [div_add_one hDi.ne', div_le_div_iff_of_pos_right hDi]; linarith
      exact mul_le_mul h6' key (by positivity) (by positivity)
    have hP0 : 0 ≤ ∏ i ∈ Finset.range (n - 1), B i := Finset.prod_nonneg fun i _ ↦ hB0 i
    have h6 : (6 : ℝ) ^ (k.primeFactors.card * (n - 1)) ≤ C₅ * Y ^ ((1 : ℝ) / 3000) := by
      calc (6 : ℝ) ^ (k.primeFactors.card * (n - 1)) ≤ (6 : ℝ) ^ (k.primeFactors.card * 4) :=
            pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
        _ = ((1296 : ℕ) : ℝ) ^ k.primeFactors.card := by rw [pow_mul']; norm_num
        _ ≤ C₅ * (k : ℝ) ^ ((1 : ℝ) / 3000) := hC₅ k hk0
        _ ≤ C₅ * Y ^ ((1 : ℝ) / 3000) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (by positivity) hkY (by norm_num)) hC₅pos.le
    have h3 : (3 : ℝ) ^ (n - 1) ≤ 81 := by
      calc (3 : ℝ) ^ (n - 1) ≤ 3 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 81 := by norm_num
    have hk' : 1 / (k : ℝ) ≤ C₀' / Y := by
      rw [div_le_div_iff₀ (by positivity) hY0]; linarith
    calc ((Q k).ncard : ℝ) ≤ ∏ i ∈ Finset.range (n - 1),
          ((6 : ℕ) : ℝ) ^ (sf i).card * (2 * B i / ∏ p ∈ sf i, (p : ℝ) + 1) := hcount
      _ ≤ ∏ i ∈ Finset.range (n - 1),
          (6 : ℝ) ^ k.primeFactors.card * (3 * B i / ∏ p ∈ sf i, (p : ℝ)) :=
          Finset.prod_le_prod₀ (fun i _ ↦ by positivity) hfac
      _ = (6 : ℝ) ^ (k.primeFactors.card * (n - 1)) * 3 ^ (n - 1) *
          (∏ i ∈ Finset.range (n - 1), B i) * (1 / k) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]
          simp_rw [mul_div_assoc]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
            Finset.prod_div_distrib,
            hprodD]
          ring
      _ ≤ (C₅ * Y ^ ((1 : ℝ) / 3000)) * 81 * (∏ i ∈ Finset.range (n - 1), B i) * (C₀' / Y) := by
          apply mul_le_mul _ hk' (by positivity) (by positivity)
          apply mul_le_mul_of_nonneg_right _ hP0
          exact mul_le_mul h6 h3 (by positivity) (by positivity)
      _ = C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' * (∏ i ∈ Finset.range (n - 1), B i) / Y := by
          ring
  -- the sum over `k`
  have hUfin : (⋃ k ∈ Kset, Q k).Finite :=
    Set.Finite.biUnion Kset.finite_toSet fun k hk ↦ (hQ k hk).1
  refine ⟨hUfin.subset hcover, ?_⟩
  have hcard := (Set.ncard_le_ncard hcover hUfin).trans (Kset.set_ncard_biUnion_le Q)
  have hKcard : (Kset.card : ℝ) ≤ max C₄ 0 * Y ^ ((1 : ℝ) / 2 + 1 / 3000) :=
    (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ((hC₄ Y hY).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  have hP0 : 0 ≤ ∏ i ∈ Finset.range (n - 1), B i := Finset.prod_nonneg fun i _ ↦ hB0 i
  have hbox : ∏ i ∈ Finset.range (n - 1), B i = c' ^ (n - 1) * Y ^ (((n : ℝ) + 2) / 4) :=
    prod_box hn4 hn5 c' hY0
  calc ((indexed n c C₀ Y).ncard : ℝ) ≤ ∑ k ∈ Kset, ((Q k).ncard : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _k ∈ Kset, C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' * (∏ i ∈ Finset.range (n - 1), B i) / Y :=
        Finset.sum_le_sum fun k hk ↦ (hQ k hk).2
    _ = Kset.card * (C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' *
          (∏ i ∈ Finset.range (n - 1), B i) / Y) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (max C₄ 0 * Y ^ ((1 : ℝ) / 2 + 1 / 3000)) * (C₅ * Y ^ ((1 : ℝ) / 3000) * 81 * C₀' *
          (∏ i ∈ Finset.range (n - 1), B i) / Y) :=
        mul_le_mul_of_nonneg_right hKcard (by positivity)
    _ = max C₄ 0 * C₅ * 81 * C₀' * c' ^ (n - 1) * (Y ^ ((1 : ℝ) / 2 + 1 / 3000) *
          Y ^ ((1 : ℝ) / 3000) * Y ^ (((n : ℝ) + 2) / 4) * Y ^ (-1 : ℝ)) := by
        rw [hbox, Real.rpow_neg_one]; field_simp
    _ ≤ max C₄ 0 * C₅ * 81 * C₀' * c' ^ (n - 1) * Y ^ (((n : ℝ) + 2) / 4 - 1 / 2 + 1 / 1000) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.rpow_add hY0, ← Real.rpow_add hY0, ← Real.rpow_add hY0]
        exact Real.rpow_le_rpow_of_exponent_le hY (by linarith)

end FourFive

end

end MathlibExt.NumberTheory.VanDerWaerdenConjecture.Internal
