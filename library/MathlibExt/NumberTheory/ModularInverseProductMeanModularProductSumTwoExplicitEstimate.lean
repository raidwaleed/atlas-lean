/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Fourier.ZMod
import MathlibExt.NumberTheory.Kloosterman.CompleteEstimate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import MathlibExt.NumberTheory.ModularInverseProductMean
public import MathlibExt.NumberTheory.ModularInverseProductMeanCoprimeSumMulAdditiveCharacter
public import MathlibExt.NumberTheory.ReciprocalRootDistanceSum
public import MathlibExt.NumberTheory.ModularInverseProductMeanWeightedRootDistance
public import MathlibExt.NumberTheory.DivisorGCDSum
public import MathlibExt.NumberTheory.ModularProductEstimate
public import MathlibExt.NumberTheory.ModularInverseProductMeanModularProductSumOddEstimate

/-!
# The two-factor modular product sum

`MetaMathlibExt.modularProductSum_two_explicit_estimate` bounds the error in the two-factor
modular product sum for a modulus at least two and a residue coprime to the modulus.
Fourier inversion reduces the estimate to complete Kloosterman sums, which
`MetaMathlibExt.Kloosterman.norm_complete` bounds for every positive modulus, injective
additive character and pair of natural coefficients.

## Reference

O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Theorem 3.
-/

namespace MetaMathlibExt

open Complex Finset

variable {n : ℕ} [NeZero n]

private lemma pairSum (hn : 2 ≤ n) {m : ℕ} (hm : m.Coprime n) :
    (modularProductSum 2 n m : ℂ) =
      ∑ u : (ZMod n)ˣ, ((u : ZMod n).val : ℂ) *
        ((↑(u⁻¹ * ZMod.unitOfCoprime m hm) : ZMod n).val : ℂ) := by
  let instLocalAuto1 : Fact (1 < n) := ⟨hn⟩
  let r := ZMod.unitOfCoprime m hm
  let F (u : (ZMod n)ˣ) : Fin 2 → ℕ :=
    ![(u : ZMod n).val, (↑(u⁻¹ * r) : ZMod n).val]
  unfold modularProductSum
  rw [Nat.cast_sum]
  symm
  refine sum_bij (fun u _ ↦ F u) ?_ ?_ ?_ ?_
  · intro u _
    have h (v : (ZMod n)ˣ) : (v : ZMod n).val ∈ Icc 1 n :=
      mem_Icc.mpr ⟨ZMod.val_pos.mpr v.ne_zero, (ZMod.val_lt _).le⟩
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact h u
      · exact h (u⁻¹ * r)
    · intro j
      fin_cases j
      · exact ZMod.val_coe_unit_coprime u
      · exact ZMod.val_coe_unit_coprime (u⁻¹ * r)
    · rw [← ZMod.natCast_eq_natCast_iff, Fin.prod_univ_two]
      simp [F, ← Units.val_mul, r]
  · intro u _ v _ huv
    apply Units.ext
    simpa [F] using congrArg (fun a : Fin 2 → ℕ => (a 0 : ZMod n)) huv
  · intro a ha
    obtain ⟨ha, hc, hp⟩ := mem_filter.mp ha
    have hv (i : Fin 2) : (a i : ZMod n).val = a i := by
      have hle := (mem_Icc.mp (Fintype.mem_piFinset.mp ha i)).2
      have hne : a i ≠ n := by
        intro h
        have hi := hc i
        rw [h, Nat.coprime_self] at hi
        omega
      exact ZMod.val_cast_of_lt (lt_of_le_of_ne hle hne)
    let u := ZMod.unitOfCoprime (a 0) (hc 0)
    have he : u⁻¹ * r = ZMod.unitOfCoprime (a 1) (hc 1) := by
      rw [inv_mul_eq_iff_eq_mul]
      apply Units.ext
      rw [Fin.prod_univ_two, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul] at hp
      exact hp.symm
    refine ⟨u, mem_univ _, ?_⟩
    funext i
    fin_cases i
    · exact hv 0
    · change (↑(u⁻¹ * r) : ZMod n).val = a 1
      rw [he]
      exact hv 1
  · intro u _
    simp [Fin.prod_univ_two, F, r]

-- Center at the mean over all residues so the zero Fourier coefficient vanishes.
-- The mean over units is then 1/2, which accounts for the correction in sawPair.
private noncomputable def saw (x : ZMod n) : ℂ := x.val - ((n : ℂ) - 1) / 2

private lemma sawSum (hn : 2 ≤ n) :
    (∑ u : (ZMod n)ˣ, saw (u : ZMod n)) = (n.totient : ℂ) / 2 := by
  let instLocalAuto2 : Fact (1 < n) := ⟨hn⟩
  have h (u : (ZMod n)ˣ) : saw (u : ZMod n) + saw ((-u : (ZMod n)ˣ) : ZMod n) = 1 := by
    let instLocalAuto3 : NeZero (u : ZMod n) := ⟨u.ne_zero⟩
    rw [saw, saw, Units.val_neg, ZMod.val_neg_of_ne_zero, Nat.cast_sub (ZMod.val_lt _).le]
    ring
  have hs := sum_congr (s₁ := univ) rfl (fun u _ ↦ h u)
  have he : (∑ u : (ZMod n)ˣ, saw (↑(-u) : ZMod n)) = ∑ u : (ZMod n)ˣ, saw (u : ZMod n) :=
    Equiv.sum_comp (Equiv.neg (ZMod n)ˣ) (fun u ↦ saw (u : ZMod n))
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul,
    mul_one, he] at hs
  linear_combination hs / 2

private lemma sawPair (hn : 2 ≤ n) {m : ℕ} (hm : m.Coprime n) :
    (modularProductSum 2 n m : ℂ) - (n : ℂ) ^ 2 * n.totient / 4 =
      (∑ u : (ZMod n)ˣ, saw (u : ZMod n) *
        saw (↑(u⁻¹ * ZMod.unitOfCoprime m hm) : ZMod n)) - n.totient / 4 := by
  let e := (Equiv.inv (ZMod n)ˣ).trans (Equiv.mulRight (ZMod.unitOfCoprime m hm))
  let f (u : (ZMod n)ˣ) := saw (u : ZMod n)
  let c := ((n : ℂ) - 1) / 2
  have hf : ∑ u, f u = (n.totient : ℂ) / 2 := sawSum hn
  have hid (u : (ZMod n)ˣ) : ((u : ZMod n).val : ℂ) = f u + c := (sub_add_cancel _ _).symm
  rw [pairSum hn hm]
  change (∑ u : (ZMod n)ˣ, ((u : ZMod n).val : ℂ) * ((e u : ZMod n).val : ℂ)) - _ =
    (∑ u, f u * f (e u)) - _
  simp_rw [hid, add_mul, mul_add]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← sum_mul, ← mul_sum,
    e.sum_comp f, hf, sum_const, card_univ, ZMod.card_units_eq_totient, nsmul_eq_mul]
  unfold c
  ring

private noncomputable def cf (n k : ℕ) : ℂ :=
  -1 / (1 - exp (2 * Real.pi * I * (-(k : ℂ)) / n))

private lemma fourierSaw (hn : 2 ≤ n) (x : ZMod n) :
    saw x = ∑ k ∈ range n with ¬ n ∣ k, cf n k * ZMod.stdAddChar ((k : ZMod n) * x) := by
  let f (x : ZMod n) : ℂ := x.val
  have toRange (g : ZMod n → ℂ) : (∑ a, g a) = ∑ a ∈ range n, g a := by
    refine sum_nbij' ZMod.val (fun a ↦ ↑a) (fun a _ ↦ mem_range.mpr a.val_lt)
      (fun _ _ ↦ mem_univ _) (fun a _ ↦ ZMod.natCast_zmod_val a)
      (fun _ ha ↦ ZMod.val_cast_of_lt (mem_range.mp ha)) ?_
    simp
  have hinv := congrFun (ZMod.dft.symm_apply_apply f) x
  rw [ZMod.invDFT_apply, smul_eq_mul, toRange, mul_sum] at hinv
  simp only [smul_eq_mul] at hinv
  have h0 : ZMod.dft f 0 = (n : ℂ) * ((n : ℂ) - 1) / 2 := by
    rw [ZMod.dft_apply, toRange]
    simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]
    have ht : ∀ k ∈ range n, f k = (k : ℂ) :=
      fun k hk ↦ congrArg Nat.cast (ZMod.val_cast_of_lt (mem_range.mp hk))
    rw [sum_congr rfl ht, ← Nat.cast_sum, Finset.sum_range_id]
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  rw [← sum_filter_add_sum_filter_not (range n) (fun k ↦ n ∣ k),
    sum_eq_single_of_mem 0 (mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_zero _⟩)
      (fun k hk hne ↦ (hne (Nat.eq_zero_of_dvd_of_lt (mem_filter.mp hk).2
        (mem_range.mp (mem_filter.mp hk).1))).elim),
    Nat.cast_zero, zero_mul, AddChar.map_zero_eq_one, one_mul, h0] at hinv
  unfold saw
  change f x - ((n : ℂ) - 1) / 2 = _
  rw [← hinv, show (n : ℂ)⁻¹ * (n * (n - 1) / 2) = ((n : ℂ) - 1) / 2 by field_simp,
    add_sub_cancel_left]
  refine sum_congr rfl fun k hk ↦ ?_
  have h := sum_mul_additive_character hn (mem_filter.mp hk).2
  rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega : 1 ≤ n),
    sum_Ico_eq_sub _ (by omega : 1 ≤ n)] at h
  have hk' : ZMod.dft f k = (n : ℂ) * cf n k := by
    rw [ZMod.dft_apply, toRange]
    calc
      _ = ∑ b ∈ range n, (b : ℂ) * exp (2 * Real.pi * I * (-(k * b : ℂ)) / n) := by
        refine sum_congr rfl fun b hb ↦ ?_
        have he := ZMod.stdAddChar_coe (N := n) (-((k : ℤ) * b))
        push_cast at he
        rw [smul_eq_mul, mul_comm (b : ZMod n), he, mul_comm]
        simp only [f, ZMod.val_cast_of_lt (mem_range.mp hb)]
      _ = _ := by simpa [cf, ← mul_div_assoc] using h
  rw [hk']
  field_simp

omit [NeZero n] in
private lemma cfBounds (hn : 2 ≤ n) :
    (∑ k ∈ range n with ¬ n ∣ k, ‖cf n k‖) ≤ n / 2 * Real.log (Real.exp 1 * n) ∧
    (∑ k ∈ range n with ¬ n ∣ k, Real.sqrt (n.gcd k) * ‖cf n k‖) ≤
      1 / 2 * Real.sqrt n * (∑ d ∈ n.divisors, Real.sqrt d) * Real.log (Real.exp 1 * n) := by
  have h := sum_inv_norm_one_sub_additive_character hn (ℓ := 1) le_rfl (s := -1) (Or.inr rfl)
  have h' := sum_sqrt_gcd_div_norm_one_sub_additive_character hn (one_dvd n)
  have he : (range n).filter (fun k ↦ ¬ n ∣ k) =
      (Icc 1 (n - 1)).filter (fun k ↦ ¬ n ∣ k) := by
    ext k
    simp only [mem_filter, mem_Icc, mem_range]
    have : ¬ n ∣ k → k ≠ 0 := fun hk he ↦ hk (he ▸ dvd_zero n)
    omega
  constructor
  · simpa [cf, norm_div] using h.1.trans h.2.le
  · rw [he]
    simpa only [cf, norm_div, norm_neg, norm_one, mul_one_div, Nat.div_one] using h'

private lemma estimateKS (hn : 2 ≤ n) (r : (ZMod n)ˣ) :
    ‖∑ u : (ZMod n)ˣ, saw (u : ZMod n) * saw (↑(u⁻¹ * r) : ZMod n)‖ ≤
      (n : ℝ) ^ 2 * (∑ d ∈ n.divisors, Real.sqrt d) *
        ((n.divisors.card : ℝ) * Real.log (Real.exp 1 * n)) ^ 2 := by
  let S := (range n).filter fun k ↦ ¬ n ∣ k
  let C := (n.divisors.card : ℝ) * Real.sqrt n
  have hK (k : ℕ) (b : ZMod n) :
      ‖Kloosterman.complete ZMod.stdAddChar (k : ZMod n) b‖ ≤ C * Real.sqrt (n.gcd k) := by
    rw [Kloosterman.complete_swap, ← ZMod.natCast_zmod_val b]
    exact Kloosterman.norm_complete _ ZMod.injective_stdAddChar _ _
  have expn :
      (∑ u : (ZMod n)ˣ, saw (u : ZMod n) * saw (↑(u⁻¹ * r) : ZMod n)) =
        ∑ k ∈ S, ∑ l ∈ S, cf n k * cf n l *
          Kloosterman.complete ZMod.stdAddChar (k : ZMod n) ((l : ZMod n) * (r : ZMod n)) := by
    simp_rw [fourierSaw hn, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [Kloosterman.complete, mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    rw [AddChar.map_add_eq_mul, Units.val_mul, mul_assoc (l : ZMod n),
      mul_comm (r : ZMod n)]
    ring
  rw [expn]
  calc
    _ ≤ ∑ k ∈ S, ∑ l ∈ S, C * (Real.sqrt (n.gcd k) * ‖cf n k‖) * ‖cf n l‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦
        (norm_sum_le _ _).trans (sum_le_sum fun l _ ↦ ?_))
      rw [norm_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (hK _ _) (by positivity)).trans_eq (by ring)
    _ = C * (∑ k ∈ S, Real.sqrt (n.gcd k) * ‖cf n k‖) * (∑ l ∈ S, ‖cf n l‖) := by
      simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
    _ ≤ C * (1 / 2 * Real.sqrt n * (∑ d ∈ n.divisors, Real.sqrt d) *
        Real.log (Real.exp 1 * n)) * (n / 2 * Real.log (Real.exp 1 * n)) := by
      have hb := cfBounds hn
      have hc : 0 ≤ C := by unfold C; positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hb.2 hc) hb.1 (by positivity)
        (mul_nonneg hc ((show 0 ≤ ∑ k ∈ S, Real.sqrt (n.gcd k) * ‖cf n k‖ by
          positivity).trans hb.2))
    _ = (n : ℝ) ^ 2 * (∑ d ∈ n.divisors, Real.sqrt d) *
        ((n.divisors.card : ℝ) / 4 * Real.log (Real.exp 1 * n) ^ 2) := by
      unfold C
      linear_combination
        (n * (n.divisors.card : ℝ) / 4 * (∑ d ∈ n.divisors, Real.sqrt d) *
          Real.log (Real.exp 1 * n) ^ 2) * Real.sq_sqrt (Nat.cast_nonneg n)
    _ ≤ _ := by
      have ht : (1 : ℝ) ≤ n.divisors.card := by
        exact_mod_cast card_pos.mpr (Nat.nonempty_divisors.mpr (NeZero.ne n))
      rw [mul_pow]
      gcongr
      nlinarith

@[expose] public section

/-- **Explicit estimate for the modular product sum $S_2(n, m)$.** Let $\varphi$ be Euler's
totient function, $\tau(n)$ the number of divisors of $n$,
$\sigma_{1/2}(n) = \sum_{d \mid n} \sqrt{d}$ and $S_2(n, m)$ the modular product sum. For all
natural numbers $n \ge 2$ and $m$ with $\gcd(m, n) = 1$,

$$\left| S_2(n, m) - \frac{n^2 \varphi(n)}{4} \right| \le
n^2 \sigma_{1/2}(n) \bigl(\tau(n) \log(en)\bigr)^2 + \frac{n \varphi(n)}{4}.$$

Source: O. Bordellès and L. Tóth, *Mean Values of the Product of an Integer and Its Modular
Inverse*, INTEGERS 24 (2024), Article A33, Theorem 3. -/
public theorem modularProductSum_two_explicit_estimate {n m : ℕ} (hn : 2 ≤ n)
    (hmn : Nat.Coprime m n) :
    |(modularProductSum 2 n m : ℝ) - (n : ℝ) ^ 2 * n.totient / 4| ≤
      (n : ℝ) ^ 2 * (∑ d ∈ n.divisors, Real.sqrt d) *
          ((n.divisors.card : ℝ) * Real.log (Real.exp 1 * n)) ^ 2 +
        n * n.totient / 4
    := by
  let instLocalAuto4 : NeZero n := ⟨by omega⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rw [sawPair hn hmn]
  refine (norm_sub_le _ _).trans (add_le_add (estimateKS hn _) ?_)
  rw [norm_div, Complex.norm_natCast]
  norm_num
  have h : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  gcongr
  exact le_mul_of_one_le_left (by positivity) h

end

end MetaMathlibExt
