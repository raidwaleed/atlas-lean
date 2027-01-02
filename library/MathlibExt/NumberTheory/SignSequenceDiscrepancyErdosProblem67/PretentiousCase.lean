/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Phase functions close to a twist of small height

`pretentious_zeta_large`: for all `κ`, `Q` and `B` there are `H > 0`, `K` and `δ > 0` such that, for
all large `X` and all `N ≥ X ^ K`, every phase function `g` with `CloseToTwist g Q B X t` for some
`|t| ≤ X ^ δ` satisfies `zetaStat H X N g ≥ κ log X`. The argument is that of Section 4 of Tao, The
Erdős discrepancy problem, after his Lemma 4.1, but the means of `g(n) n ^ (i t)` are found in all
residue classes at once, where Tao splits off a factor close to `1` and sets some classes aside.

Fix `k` large in terms of `κ`, `Q` and `B`, then `H` large in terms of `k` and `Q`, and suppose
that the statement fails for this `H` and for `K = 2 j`, `δ = 1 / j` with every `j ≥ 1`. This gives
counterexamples at scales `X → ∞`; pass to the limit along an ultrafilter. Let
`f(n) = g(n) n ^ (i t)`, with the weights `n ^ (-1 - 1 / log X) / log X`.

1. The mean of `f` against the primitive character `χ` modulo `q` that it is close to stays away
   from `0` (`main_large`). Its means against the characters of modulus dividing `q ^ k` that do not
   induce the same character modulo `q ^ k` as `χ` tend to `0` (`charSum_limit`). So the mean of `f`
   over each residue class modulo `q ^ k` tends to the value there of a fixed multiple of a
   combination of the pieces `χ(n / d)` with coefficients of modulus `1` (`profile_limit`).
2. The means over the classes of the block sums of `g`, multiplied by `n ^ (i t)`, tend to the sums
   of that combination over blocks (`shift_class`, `twisted_block`). By the Cauchy–Schwarz
   inequality `zetaStat` bounds their squares on average (`class_moment`, `energy_upper`).
3. So these block sums of the combination are bounded in mean square independently of `k`. For large
   `k` that contradicts `variance_lower`, which is `characterLike_variance` for `q ≥ 2` and direct
   for `q = 1`.

Helpers of `AIMAnalyticNumberTheoryProblem41Question1.lean` are private there, so this module
imports that file with `import all`.
-/

module

public import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Phases
import MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.ResidueProfiles
import all MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal

open Finset Filter
open MathlibExt.NumberTheory.AIMAnalyticNumberTheoryProblem41Question1Wanted
open scoped Topology ComplexConjugate

noncomputable section

/-
## Means of a function close to a twist
-/

section Means

open DirichletCharacter

variable {q r M : ℕ} [NeZero q] [NeZero r] [NeZero M]

-- `n ↦ g(n) n^{it}` is again a phase function.
private lemma archTwist_phase {g : ArithmeticFunction ℂ} (hg : IsPhase g) (t : ℝ) :
    IsPhase (archTwist g t) := by
  constructor
  · intro m n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    change g (m * n) * powerPhase t (m * n) = (g m * powerPhase t m) * (g n * powerPhase t n)
    rw [hg.1, phase_product t hm hn, mul_mul_mul_comm]
  · intro n hn
    change ‖g n * powerPhase t n‖ = 1
    rw [norm_mul, hg.2 n hn, phase_unit, one_mul]

-- `f` is close to `χ`: bounded cost over all primes, with the zeta weights of scale `X`.
private def LowLoss (X : ℕ) (B : ℝ) (f : ArithmeticFunction ℂ) (χ : DirichletCharacter ℂ q) :=
  ∀ s : Finset Nat.Primes,
    ∑ p ∈ s, zWeight (abscissa X) p * (1 - (f p * conj (χ (p : ZMod q))).re) ≤ B

-- Closeness to a twist at scale `X`, for the primitive character that induces the given one.
private lemma close_lowLoss (Q : ℕ) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ (g : ArithmeticFunction ℂ) (t : ℝ), IsPhase g →
      CloseToTwist g Q B X t → ∃ q ∈ Icc 1 Q, ∃ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive ∧ LowLoss X (2 * B + 2) (archTwist g t) χ := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 1, ht.eventually (eventually_ge_atTop 1)]
    with X hx hl g t hg hc
  change 1 ≤ Real.log X at hl
  obtain ⟨m, hm, χ, hχ⟩ := hc
  have hm₀ : 0 < m := (mem_Icc.mp hm).1
  let : NeZero m := ⟨hm₀.ne'⟩
  let q := χ.conductor
  let : NeZero q := ⟨χ.conductor_ne_zero⟩
  have hq : q ∈ Icc 1 Q := mem_Icc.mpr ⟨NeZero.pos q,
    (Nat.le_of_dvd hm₀ χ.conductor_dvd_level).trans (mem_Icc.mp hm).2⟩
  refine ⟨q, hq, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, ?_⟩
  let f := archTwist g t
  have hf := archTwist_phase hg t
  let U (p : Nat.Primes) := f p * conj (χ.primitiveCharacter (p : ZMod q))
  let V (p : Nat.Primes) := g p * conj (χ (p : ZMod m)) * ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I)
  have hu (p : Nat.Primes) : |(U p).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    unfold U f
    rw [norm_mul, hf.2 _ p.property.pos, one_mul, Complex.norm_conj]
    exact χ.primitiveCharacter.norm_le_one _
  have huv (p : Nat.Primes) : 1 - (U p).re ≤ 2 * (1 - (V p).re) := by
    by_cases hp : IsUnit (p : ZMod m)
    · have he : V p = U p := by
        have h := induced_at_unit χ.primitiveCharacter χ.conductor_dvd_level hp
        rw [changeLevel_primitiveCharacter] at h
        have h' : ((p : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) = powerPhase t p := by
          rw [powerPhase, Complex.ofReal_log (Nat.cast_nonneg _), Complex.ofReal_natCast,
            Complex.cpow_def_of_ne_zero (by exact_mod_cast p.property.ne_zero)]
        unfold V U
        rw [h, h', show f p = g p * powerPhase t p from rfl, mul_right_comm]
      rw [he]
      linarith [(abs_le.mp (hu p)).2]
    · simp only [V, MulChar.map_nonunit χ hp, map_zero, mul_zero, zero_mul, Complex.zero_re]
      linarith [(abs_le.mp (hu p)).1]
  intro s
  let lo := s.filter fun p : Nat.Primes => (p : ℕ) ≤ X
  let hi := s.filter fun p : Nat.Primes => ¬ (p : ℕ) ≤ X
  let W (p : Nat.Primes) := zWeight (abscissa X) p * (1 - (U p).re)
  have hlo : ∑ p ∈ lo, W p ≤ 2 * B := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hχ lo fun p hp => (mem_filter.mp hp).2)
      (by norm_num : (0 : ℝ) ≤ 2))
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    change zWeight (abscissa X) p * (1 - (U p).re) ≤ 2 * ((1 - (V p).re) / (p : ℝ))
    refine (mul_le_mul_of_nonneg_right (rpow_prime_le (abscissa_gt hx) p)
      (sub_nonneg.mpr (abs_le.mp (hu p)).2)).trans ?_
    rw [one_div_mul_eq_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (huv p) (by positivity)
  have hhi : ∑ p ∈ hi, W p ≤ 2 := by
    have hα : 0 < 1 / Real.log X := one_div_pos.mpr (by linarith)
    have he : Real.exp (1 / (1 / Real.log X)) = X := by
      rw [one_div_one_div, Real.exp_log (by positivity)]
    have hh := tail_bound hα (one_div_le_self_one hl) he hi
      (fun p hp => lt_of_not_ge (mem_filter.mp hp).2)
    calc
      _ ≤ ∑ p ∈ hi, zWeight (abscissa X) p * 2 := sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hu p)).1]) (zWeight_nonneg _ _)
      _ ≤ 2 := by rw [← sum_mul]; exact mul_le_of_le_one_left (by norm_num) hh
  have hsplit : (∑ p ∈ lo, W p) + ∑ p ∈ hi, W p = ∑ p ∈ s, W p :=
    sum_filter_add_sum_filter_not ..
  exact hsplit ▸ add_le_add hlo hhi

-- One Euler factor of `ζ` against the factor with coefficient `z`.
private lemma factor_lower {z : ℂ} (hz : ‖z‖ ≤ 1) {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1 / 2) :
    ‖(1 - (w : ℂ))⁻¹‖ ≤ Real.exp (8 * (w * (1 - z.re))) * ‖(1 - z * (w : ℂ))⁻¹‖ := by
  have hw1 : 0 < 1 - w := by linarith
  have h₀ : ‖1 - (w : ℂ)‖ = 1 - w := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hw1.le]
  have h₁ : 1 - w ≤ ‖1 - z * (w : ℂ)‖ := by
    refine le_trans ?_ (norm_sub_norm_le (1 : ℂ) (z * (w : ℂ)))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hw]
    exact sub_le_sub_left (mul_le_of_le_one_left hw hz) _
  have h₂ : ‖1 - z * (w : ℂ)‖ ^ 2 ≤ (1 - w) ^ 2 + 2 * (w * (1 - z.re)) := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, ← Complex.sq_norm z]
    simp only [Complex.normSq_one, Complex.normSq_ofReal,
      one_mul, Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linarith only [mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz (n := 2))
      (sq_nonneg w)]
  have he := mul_nonneg hw (sub_nonneg.mpr ((Complex.re_le_norm z).trans hz))
  rw [norm_inv, norm_inv, h₀, ← div_eq_mul_inv, le_div_iff₀ (hw1.trans_le h₁),
    inv_mul_eq_div, div_le_iff₀ hw1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hw1.le)
  apply le_of_mul_le_mul_right _ hw1
  have h₃ := mul_le_mul_of_nonneg_right (show 1 ≤ 4 * (1 - w) ^ 2 by nlinarith) he
  linarith only [h₂, h₃, he, sq_nonneg (‖1 - z * (w : ℂ)‖ - (1 - w))]

-- An Euler product with bounded cost is at least a fixed fraction of `ζ`.
private lemma euler_lower {σ : ℝ} (hσ : 1 < σ) (F : Nat.Primes → ℂ) (hb : ∀ p, ‖F p‖ ≤ 1)
    {L : ℂ} (hp : HasProd (fun p : Nat.Primes => (1 - F p * (zWeight σ p : ℂ))⁻¹) L)
    {B : ℝ} (hB : ∀ s : Finset Nat.Primes, ∑ p ∈ s, zWeight σ p * (1 - (F p).re) ≤ B) :
    ‖riemannZeta σ‖ ≤ Real.exp (8 * B) * ‖L‖ := by
  have hz : HasProd (fun p : Nat.Primes => (1 - (zWeight σ p : ℂ))⁻¹) (riemannZeta σ) := by
    simpa only [zWeight, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg,
      Complex.ofReal_natCast] using riemannZeta_eulerProduct_hasProd (s := (σ : ℂ)) hσ
  unfold HasProd at hp hz
  refine le_of_tendsto_of_tendsto hz.norm (hp.norm.const_mul _)
    (Eventually.of_forall fun s => ?_)
  simp only [norm_prod]
  have hw (p : Nat.Primes) : zWeight σ p ≤ 1 / 2 :=
    (rpow_prime_le hσ p).trans (one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast p.property.two_le))
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun p _ => factor_lower (hb p) (zWeight_nonneg _ _) (hw p))).trans ?_
  rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hB s]))
    (prod_nonneg fun _ _ => norm_nonneg _)

-- `f` with the normalised zeta weights of scale `X`.
private def weighed (X : ℕ) (f : ArithmeticFunction ℂ) (n : ℕ) :=
  f n * (zWeight (abscissa X) n : ℂ) / (Real.log X : ℂ)

-- The lower bound for the mean against `χ`.
private def massFloor (B : ℝ) := 1 / (2 * Real.exp (8 * B))

omit [NeZero q] in
private lemma twistFn_complete {f : ArithmeticFunction ℂ} (hf : IsPhase f)
    (χ : DirichletCharacter ℂ q) : (twistFn f χ).IsCompletelyMultiplicative := by
  intro m n
  change f (m * n) * conj (χ ((m * n : ℕ) : ZMod q)) =
    (f m * conj (χ (m : ZMod q))) * (f n * conj (χ (n : ZMod q)))
  rw [hf.1, Nat.cast_mul, map_mul, map_mul, mul_mul_mul_comm]

omit [NeZero q] in
private lemma charSum_eq (X : ℕ) (f : ArithmeticFunction ℂ) (χ : DirichletCharacter ℂ q) :
    charSum (weighed X f) χ = weightedDirichlet (twistFn f χ) (abscissa X) / (Real.log X : ℂ) := by
  rw [charSum, weightedDirichlet, ← tsum_div_const]
  refine tsum_congr fun n => ?_
  rw [weighed, show twistFn f χ n = f n * conj (χ (n : ZMod q)) from rfl]
  ring

-- The mean of `f` against a character that it is close to is bounded below.
omit [NeZero q] in
private lemma main_large (χ : DirichletCharacter ℂ q) (B : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∀ f : ArithmeticFunction ℂ, IsPhase f → LowLoss X B f χ →
      massFloor B ≤ ‖charSum (weighed X f) χ‖ := by
  filter_upwards [zeta_lower, eventually_gt_atTop 1] with X hζ hx f hf hb
  have hσ := abscissa_gt hx
  let G := twistFn f χ
  let W : ℕ →*₀ ℂ :=
    { toFun := fun n => G n * (zWeight (abscissa X) n : ℂ)
      map_one' := by simp [G, twistFn_apply, hf.map_one, zWeight]
      map_mul' := fun m n => by
        rw [show G (m * n) = _ from twistFn_complete hf χ m n, zWeight_mul, Complex.ofReal_mul]
        ring
      map_zero' := by simp }
  have hs : Summable (fun n => ‖W n‖) := by
    refine (zWeight_summable hσ).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    change ‖G n * (zWeight (abscissa X) n : ℂ)‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zWeight_nonneg _ _)]
    exact mul_le_of_le_one_left (zWeight_nonneg _ _) (twistFn_bound hf.norm_le χ n)
  have hp : HasProd (fun p : Nat.Primes => (1 - G p * (zWeight (abscissa X) p : ℂ))⁻¹)
      (weightedDirichlet G (abscissa X)) :=
    EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := W) hs
  have h := euler_lower hσ (fun p => G p) (fun p => twistFn_bound hf.norm_le χ p) hp hb
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  change Real.log X / 2 < ‖riemannZeta (abscissa X)‖ at hζ
  rw [charSum_eq, massFloor, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog.le,
    div_le_div_iff₀ (by positivity) hlog]
  unfold G at h
  linarith only [hζ, h]

-- Costs with respect to two characters bound the cost of their quotient.
omit [NeZero q] [NeZero M] in
private lemma cross_character (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ M)
    (hqr : q ∣ r) (hM : M ∣ r) {n : ℕ} (hz : ∀ x : ℕ, x.Coprime q → x.Coprime r)
    {w : ℂ} (hw : ‖w‖ = 1) :
    1 - ((changeLevel hM ψ * (changeLevel hqr χ)⁻¹) (n : ZMod r)).re ≤
      2 * ((1 - (w * conj (χ (n : ZMod q))).re) + (1 - (w * conj (ψ (n : ZMod M))).re)) := by
  by_cases hn : IsUnit (n : ZMod r)
  · have h₁ : ‖χ (n : ZMod q)‖ = 1 := by
      rw [← induced_at_unit χ hqr hn]
      exact (changeLevel hqr χ).unit_norm_eq_one hn.unit
    have h₂ : ‖ψ (n : ZMod M)‖ = 1 := by
      rw [← induced_at_unit ψ hM hn]
      exact (changeLevel hM ψ).unit_norm_eq_one hn.unit
    rw [MulChar.mul_apply, MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv, induced_at_unit ψ hM hn,
      induced_at_unit χ hqr hn, Complex.inv_eq_conj h₁]
    generalize χ (n : ZMod q) = y at *
    generalize ψ (n : ZMod M) = z at *
    have h₃ := sq_nonneg (2 * w.re - y.re - z.re)
    have h₄ := sq_nonneg (2 * w.im - y.im - z.im)
    have h5 := congrArg (fun x : ℝ => x ^ 2) h₁
    have h6 := congrArg (fun x : ℝ => x ^ 2) h₂
    have h7 := congrArg (fun x : ℝ => x ^ 2) hw
    simp only [Complex.sq_norm, Complex.normSq_apply, one_pow, Complex.mul_re, Complex.conj_re,
      Complex.conj_im] at h5 h6 h7 ⊢
    linarith only [h₃, h₄, h5, h6, h7]
  · have hq : ¬ IsUnit (n : ZMod q) := fun h => hn <|
      (ZMod.isUnit_iff_coprime ..).mpr (hz n ((ZMod.isUnit_iff_coprime ..).mp h))
    rw [MulChar.map_nonunit _ hn, MulChar.map_nonunit _ hq, map_zero, mul_zero, Complex.zero_re]
    have h : (w * conj (ψ (n : ZMod M))).re ≤ 1 := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, hw, one_mul, Complex.norm_conj]
      exact ψ.norm_le_one _
    linarith

-- A non-principal character is not close to `1`.
private lemma large_loss (θ : DirichletCharacter ℂ r) (hne : θ ≠ 1) (C : ℝ) :
    ∀ᶠ X : ℕ in atTop, ∃ s : Finset Nat.Primes,
      C < ∑ p ∈ s, zWeight (abscissa X) p * (1 - (θ (p : ZMod r)).re) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : Tendsto (fun X : ℕ => (abscissa X : ℂ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add ht.inv_tendsto_atTop
    simpa only [abscissa, one_div, Function.comp_def, Pi.inv_apply, add_zero, Complex.ofReal_one]
      using (Complex.continuous_ofReal.tendsto _).comp h
  have hl := (((differentiable_LFunction hne).continuous.tendsto _).comp he).norm
  filter_upwards [eventually_gt_atTop 1, zeta_lower, hl.eventually_lt_const
    (show ‖θ.LFunction 1‖ < ‖θ.LFunction 1‖ + 1 by linarith),
    ht.eventually (eventually_gt_atTop (2 * Real.exp (8 * C) * (‖θ.LFunction 1‖ + 1)))]
    with X hx hζ hL hu
  by_contra! h
  have hσ := abscissa_gt hx
  have hσ' : 1 < (abscissa X : ℂ).re := hσ
  have hp : HasProd (fun p : Nat.Primes =>
      (1 - θ (p : ZMod r) * (zWeight (abscissa X) p : ℂ))⁻¹) (θ.LFunction (abscissa X)) := by
    rw [LFunction_eq_LSeries _ hσ']
    simpa only [zWeight, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg,
      Complex.ofReal_natCast] using θ.LSeries_eulerProduct_hasProd hσ'
  have hh := euler_lower hσ _ (fun p => θ.norm_le_one _) hp h
  change Real.log X / 2 < ‖riemannZeta (abscissa X)‖ at hζ
  change ‖θ.LFunction (abscissa X)‖ < _ at hL
  change _ < Real.log X at hu
  linarith only [hu, hζ, hh, mul_lt_mul_of_pos_left hL (Real.exp_pos (8 * C))]

-- A function close to `χ` is not close to a character that `χ` does not induce.
omit [NeZero q] [NeZero M] in
private lemma secondary_loss {k : ℕ} (hk : 1 ≤ k) (hr : r = q ^ k)
    (χ : DirichletCharacter ℂ q) (hM : M ∣ r) (ψ : DirichletCharacter ℂ M)
    (hne : changeLevel hM ψ ≠ changeLevel (by rw [hr]; exact dvd_pow_self q (Nat.ne_of_gt hk)) χ)
    (B D : ℝ) : ∀ᶠ X : ℕ in atTop, ∀ f : ArithmeticFunction ℂ, IsPhase f → LowLoss X B f χ →
      ¬ LowLoss X D f ψ := by
  have hqr : q ∣ r := by rw [hr]; exact dvd_pow_self q (Nat.ne_of_gt hk)
  have hz (x : ℕ) (h : x.Coprime q) : x.Coprime r := by
    rw [hr]; exact h.pow_right k
  let θ := changeLevel hM ψ * (changeLevel hqr χ)⁻¹
  have hθ : θ ≠ 1 := fun h => hne (mul_inv_eq_one.mp h)
  filter_upwards [large_loss θ hθ (2 * (B + D))] with X hX f hf hb hd
  obtain ⟨s, hs⟩ := hX
  apply hs.not_ge
  calc
    _ ≤ ∑ p ∈ s, 2 * (zWeight (abscissa X) p * (1 - (f p * conj (χ (p : ZMod q))).re) +
          zWeight (abscissa X) p * (1 - (f p * conj (ψ (p : ZMod M))).re)) := by
      refine sum_le_sum fun p _ => ?_
      rw [← mul_add, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (cross_character χ ψ hqr hM hz (hf.2 _ p.property.pos))
        (zWeight_nonneg _ _)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (hb s) (hd s)) (by norm_num)

-- The limiting means against all characters whose modulus divides `q ^ k`.
omit [NeZero q] in
open Classical in
private lemma charSum_limit {ι : Type*} {l : Filter ι} {X : ι → ℕ} (hX : Tendsto X l atTop)
    {k : ℕ} (hk : 1 ≤ k) (hr : r = q ^ k) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) {B : ℝ} {f : ι → ArithmeticFunction ℂ}
    (hf : ∀ᶠ i in l, IsPhase (f i) ∧ LowLoss (X i) B (f i) χ)
    {A : ℂ} (hA : Tendsto (fun i => charSum (weighed (X i) (f i)) χ) l (𝓝 A))
    (hM : M ∣ r) (ψ : DirichletCharacter ℂ M) :
    Tendsto (fun i => charSum (weighed (X i) (f i)) ψ) l
      (𝓝 (if changeLevel hM ψ = changeLevel (by rw [hr]; exact dvd_pow_self q (Nat.ne_of_gt hk)) χ
        then A else 0)) := by
  have hqr : q ∣ r := by rw [hr]; exact dvd_pow_self q (Nat.ne_of_gt hk)
  split
  · rename_i heq
    have hqm : q ∣ M := by
      have hh := (changeLevel hqr χ).conductor_dvd_of_mem_conductorSet
        (d := M) ⟨hM, ψ, heq.symm⟩
      rw [conductor_changeLevel, hχ] at hh
      exact hh
    have hp : ψ = changeLevel hqm χ := (changeLevel_injective hM) (heq.trans
      (changeLevel_trans χ hqm hM))
    have hu (n : ℕ) : ψ (n : ZMod M) = χ (n : ZMod q) := by
      by_cases hn : IsUnit (n : ZMod M)
      · rw [hp, induced_at_unit _ _ hn]
      have hn' : ¬ IsUnit (n : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime] at hn ⊢
        intro hc
        apply hn
        exact (hc.pow_right k).of_dvd_right (hr ▸ hM)
      rw [MulChar.map_nonunit _ hn, MulChar.map_nonunit _ hn']
    simpa only [charSum, hu] using hA
  · rename_i hne
    rw [Metric.tendsto_nhds]
    intro ε hε
    let D := -4 * Real.log (ε / 2)
    filter_upwards [hf, hX.eventually (secondary_loss hk hr χ hM ψ hne B D),
      hX.eventually zeta_total_bound, hX.eventually (eventually_gt_atTop 1)]
      with i hi hnot hZ hx
    have hlog : 0 < Real.log (X i) := Real.log_pos (by exact_mod_cast hx)
    specialize hnot (f i) hi.1 hi.2
    unfold LowLoss at hnot
    push Not at hnot
    obtain ⟨s, hs⟩ := hnot
    let G := twistFn (f i) ψ
    let σ := abscissa (X i)
    have hcost : D / 4 < ∑ p ∈ s, primeLoss G σ p := by
      simp only [primeLoss, ← sum_div]
      exact div_lt_div_of_pos_right hs (by norm_num)
    have hsmall : Real.exp (-(∑ p ∈ s, primeLoss G σ p)) < ε / 2 := by
      rw [← Real.lt_log_iff_exp_lt (by positivity)]
      unfold D at hcost
      linarith
    have h := weightedDirichlet_bound
      (twistFn_mult hi.1.isMultiplicative ψ) (twistFn_bound hi.1.norm_le ψ)
      (abscissa_gt hx) s
    rw [dist_zero_right, charSum_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hlog.le,
      div_lt_iff₀ hlog]
    refine h.trans_lt ((mul_le_mul_of_nonneg_left hZ (Real.exp_pos _).le).trans_lt ?_)
    convert mul_lt_mul_of_pos_right hsmall (by positivity : 0 < 2 * Real.log (X i)) using 1
    ring

end Means

/-
## Moving a fixed shift past the weight, the height and the cutoff
-/

section Shifts

variable {X N j r : ℕ} [NeZero r]

-- Sums up to `N` with the zeta weights of scale `X`.
private def weightedPrefix (X N : ℕ) (z : ℕ → ℂ) :=
  ∑ n ∈ Icc 1 N, z n * (zWeight (abscissa X) n : ℂ)

-- A shift of the summand by `m` costs at most `2 m`.
private lemma shift_prefix (hx : 1 < X) (N : ℕ) (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1)
    (m : ℕ) : ‖weightedPrefix X N (fun n => z (n + m)) - weightedPrefix X N z‖ ≤ 2 * m := by
  let w := zWeight (abscissa X)
  have hs := abscissa_gt hx
  have hanti (n : ℕ) (hn : 1 ≤ n) : w (n + 1) ≤ w n := by
    exact Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn)
      (by exact_mod_cast Nat.le_succ n) (by linarith)
  have step (f : ℕ → ℂ) (hb : ∀ n, ‖f n‖ ≤ 1) :
      ‖weightedPrefix X N (fun n => f (n + 1)) - weightedPrefix X N f‖ ≤ 2 := by
    let U (n : ℕ) := f n * (w n : ℂ)
    let V (n : ℕ) := f (n + 1) * ((w n : ℂ) - w (n + 1))
    have htel {A : Type} [AddCommGroup A] (F : ℕ → A) :
        ∑ n ∈ Icc 1 N, (F (n + 1) - F n) = F (N + 1) - F 1 := by
      rw [show Icc 1 N = Ico 1 (N + 1) by ext; simp, sum_Ico_sub F (by omega)]
    have hU (n : ℕ) : ‖U n‖ ≤ w n := by
      unfold U
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (zWeight_nonneg _ _)]
      exact mul_le_of_le_one_left (zWeight_nonneg _ _) (hb _)
    have hV : ‖∑ n ∈ Icc 1 N, V n‖ ≤ w 1 - w (N + 1) := by
      rw [← neg_sub (w (N + 1)), ← htel, ← sum_neg_distrib]
      refine norm_sum_le_of_le _ fun n hn => ?_
      dsimp [V]
      have hnn := sub_nonneg.mpr (hanti n (mem_Icc.mp hn).1)
      rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg hnn, neg_sub]
      exact mul_le_of_le_one_left hnn (hb _)
    have he (n : ℕ) : f (n + 1) * (w n : ℂ) - f n * (w n : ℂ) = U (n + 1) - U n + V n := by
      unfold U V; ring
    change ‖(∑ n ∈ Icc 1 N, f (n + 1) * (w n : ℂ)) - ∑ n ∈ Icc 1 N, f n * (w n : ℂ)‖ ≤ _
    rw [← sum_sub_distrib]
    simp only [he, sum_add_distrib, htel]
    have hw : w 1 = 1 := by simp [w, zWeight]
    exact (norm_add_le _ _).trans <| (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (hU _) (hU _))) hV).trans (by linarith)
  induction m with
  | zero => simp
  | succ m ih =>
    have h := step (fun n => z (n + m)) (fun n => hz _)
    simp only [show ∀ n, n + 1 + m = n + m.succ by intro n; omega] at h
    exact (norm_sub_le_norm_sub_add_norm_sub _ (weightedPrefix X N (fun n => z (n + m))) _).trans
      ((add_le_add h ih).trans (by push_cast; linarith))

-- Cutting the series off at `N ≥ X ^ (2 j)` costs `4 log X / (j + 1)`.
private lemma truncate_prefix (hx : 1 < X) (hN : X ^ (2 * j) ≤ N)
    (hZ : ∑' n, zWeight (abscissa (X ^ 2)) n ≤ 2 * Real.log (↑(X ^ 2 : ℕ)))
    (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) :
    ‖weightedPrefix X N z - ∑' n, z n * (zWeight (abscissa X) n : ℂ)‖ ≤
      4 * Real.log X / (j + 1) := by
  let w := zWeight (abscissa X)
  let v := zWeight (abscissa (X ^ 2))
  let F (n : ℕ) := z n * (w n : ℂ)
  have hw : Summable w := zWeight_summable (abscissa_gt hx)
  have hv : Summable v := zWeight_summable (abscissa_gt (one_lt_pow₀ hx (by decide)))
  have hF (n : ℕ) : ‖F n‖ ≤ w n := by
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zWeight_nonneg _ _)]
    exact mul_le_of_le_one_left (zWeight_nonneg _ _) (hz n)
  have hsum : Summable F := Summable.of_norm_bounded hw hF
  have hlog : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have hcut (n : ℕ) (hn : N < n) : w n ≤ v n / (j + 1) := by
    have hn₀ : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hn
    have hl := Real.log_le_log (show (0 : ℝ) < ↑(X ^ (2 * j) : ℕ) by positivity)
      (Nat.cast_le.mpr (hN.trans hn.le))
    rw [Nat.cast_pow, Real.log_pow] at hl
    push_cast at hl
    have he : (j : ℝ) + 1 ≤ (n : ℝ) ^ (1 / (2 * Real.log X)) := by
      rw [Real.rpow_def_of_pos hn₀, ← mul_div_assoc, mul_one]
      exact (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr
        ((le_div_iff₀ (by positivity)).mpr (by linarith)))
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left he (zWeight_nonneg _ _)).trans ?_
    unfold v zWeight abscissa
    rw [← Real.rpow_add hn₀, Nat.cast_pow, Real.log_pow]
    norm_num
    exact le_of_eq (congrArg ((n : ℝ) ^ ·) (by ring))
  have htail : ∑' b : ℕ, v (b + (N + 1)) ≤ ∑' n, v n := by
    conv_rhs => rw [← hv.sum_add_tsum_nat_add (N + 1)]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => zWeight_nonneg _ _)
  have hzero : F 0 = 0 := by
    simp [F, w, zWeight, Real.zero_rpow (show -abscissa X ≠ 0 by linarith [abscissa_gt hx])]
  have hpref : weightedPrefix X N z = ∑ n ∈ range (N + 1), F n := by
    rw [show range (N + 1) = insert 0 (Icc 1 N) by
      ext n; rw [mem_range, mem_insert, mem_Icc]; omega, sum_insert (by simp), hzero, zero_add]
    rfl
  change ‖weightedPrefix X N z - ∑' n, F n‖ ≤ _
  rw [hpref, ← hsum.sum_add_tsum_nat_add (N + 1), sub_add_cancel_left, norm_neg]
  have hb (b : ℕ) : ‖F (b + (N + 1))‖ ≤ v (b + (N + 1)) / (j + 1) :=
    (hF _).trans (hcut _ (by omega))
  have hvt := ((summable_nat_add_iff (N + 1)).mpr hv).div_const ((j : ℝ) + 1)
  refine (norm_tsum_le_tsum_norm ((Summable.of_norm_bounded hvt hb).norm)).trans
    (((Summable.of_norm_bounded hvt hb).norm.tsum_le_tsum hb hvt).trans ?_)
  rw [tsum_div_const]
  rw [Nat.cast_pow, Real.log_pow] at hZ
  push_cast at hZ
  exact div_le_div_of_nonneg_right (htail.trans (by linarith only [hZ])) (by positivity)

-- Shifting `n^{it}` alone by `m`, for `|t| ≤ X ^ (1 / j)`, costs `(6 + 2 m) log X / j`.
private lemma remove_twist (hx : 1 < X) (hj : 1 ≤ j) (hlog : (j : ℝ) ^ 2 ≤ Real.log X)
    (hZ : ∑' n, zWeight (abscissa X) n ≤ 2 * Real.log X) (m N : ℕ)
    {t : ℝ} (ht : |t| ≤ (X : ℝ) ^ (1 / (j : ℝ))) (z : ℕ → ℂ) (hz : ∀ n, ‖z n‖ ≤ 1) :
    ‖weightedPrefix X N (fun n => z n * powerPhase t n) -
      weightedPrefix X N (fun n => z n * powerPhase t (n + m))‖ ≤
      (6 + 2 * m) * Real.log X / j := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) < j := by linarith
  have hx' : (1 : ℝ) ≤ X := by exact_mod_cast hx.le
  have hx₀ : (0 : ℝ) < X := by positivity
  have hL : (j : ℝ) ≤ Real.log X := by nlinarith
  let Y := (j : ℝ) * (X : ℝ) ^ (1 / (j : ℝ))
  have hy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le hj' (Real.one_le_rpow hx' (by positivity))
  let R := ⌊Y⌋₊
  have hR : 1 ≤ R := (Nat.le_floor (by simpa using hy : ((1 : ℕ) : ℝ) ≤ Y))
  have hlogR : 1 + Real.log R ≤ 3 * Real.log X / j := by
    have hR' := Real.log_le_log (show (0 : ℝ) < R by exact_mod_cast hR)
      (Nat.floor_le (by linarith : 0 ≤ Y))
    unfold Y at hR'
    rw [Real.log_mul hj₀.ne' (by positivity), Real.log_rpow hx₀] at hR'
    have h1 : 1 + Real.log (j : ℝ) ≤ j := by linarith [Real.log_le_sub_one_of_pos hj₀]
    have h2 : (j : ℝ) ≤ Real.log X / j := (le_div_iff₀ hj₀).mpr (by linarith)
    rw [one_div, inv_mul_eq_div] at hR'
    rw [mul_div_assoc]
    linarith
  let w := zWeight (abscissa X)
  have hw : ∑ n ∈ Icc 1 R, w n ≤ 3 * Real.log X / j := by
    have h := harmonic_le_one_add_log R
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    refine (sum_le_sum ?_).trans (h.trans hlogR)
    intro n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith [abscissa_gt hx])
  have hphase (n : ℕ) (hn : R < n) : ‖powerPhase t n - powerPhase t (n + m)‖ ≤ m / (j : ℝ) := by
    have hy' : Y < n := Nat.lt_of_floor_lt hn
    have hn₀ : (0 : ℝ) < n := by linarith
    have hstep (b : ℕ) : ‖powerPhase t (n + b) - powerPhase t (n + (b + 1))‖ ≤ 1 / (j : ℝ) := by
      rw [← add_assoc]
      have hnb : 0 < n + b := by omega
      refine (phase_increment t hnb).trans ?_
      rw [← Real.log_div (by positivity) (by positivity)]
      have hs := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < ↑(n + b + 1 : ℕ) / ↑(n + b : ℕ) by positivity)
      have hh : (↑(n + b + 1 : ℕ) : ℝ) / ↑(n + b : ℕ) - 1 = 1 / ↑(n + b : ℕ) := by
        have hnb' : (0 : ℝ) < ↑(n + b : ℕ) := by positivity
        rw [Nat.cast_add (n + b), Nat.cast_one, add_div, div_self hnb'.ne', add_sub_cancel_left]
      rw [hh] at hs
      refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hj₀, one_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left ht hj₀.le).trans
        (hy'.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _)))
    induction m with
    | zero => simp
    | succ m ih =>
      refine (norm_sub_le_norm_sub_add_norm_sub _ (powerPhase t (n + m)) _).trans
        ((add_le_add ih (hstep m)).trans ?_)
      rw [← add_div, Nat.cast_succ]
  let E (n : ℕ) := ‖powerPhase t n - powerPhase t (n + m)‖ * w n
  have hsmall : ∑ n ∈ (Icc 1 N).filter (· ≤ R), E n ≤ 2 * (3 * Real.log X / j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hw (by norm_num))
    rw [mul_sum]
    refine (sum_le_sum fun n _ => mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (by rw [phase_unit, phase_unit]; norm_num : _ ≤ (2 : ℝ)))
      (zWeight_nonneg (abscissa X) n)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (fun n hn => mem_Icc.mpr
      ⟨(mem_Icc.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩)
      (fun _ _ _ => mul_nonneg (by norm_num) (zWeight_nonneg _ _))
  have hbig : ∑ n ∈ (Icc 1 N).filter (¬ · ≤ R), E n ≤ (m / (j : ℝ)) * (2 * Real.log X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (by positivity))
    rw [← tsum_mul_left]
    refine (sum_le_sum fun n hn => mul_le_mul_of_nonneg_right
      (hphase n (lt_of_not_ge (mem_filter.mp hn).2)) (zWeight_nonneg (abscissa X) n)).trans ?_
    exact ((zWeight_summable (abscissa_gt hx)).mul_left _).sum_le_tsum _
      (fun n _ => mul_nonneg (by positivity) (zWeight_nonneg _ _))
  rw [weightedPrefix, weightedPrefix, ← sum_sub_distrib]
  refine le_trans (b := ∑ n ∈ Icc 1 N, E n) (norm_sum_le_of_le _ ?_) ?_
  · intro n _
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (zWeight_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (hz _))
      (zWeight_nonneg _ _)
  · rw [← sum_filter_add_sum_filter_not _ (fun n => n ≤ R)]
    exact (add_le_add hsmall hbig).trans (by apply le_of_eq; ring)

-- The normalised sum of `z(n) n^{it}` over a residue class up to `N`.
private def twistedClass (X N : ℕ) (t : ℝ) (a : ZMod r) (z : ℕ → ℂ) :=
  (∑ n ∈ Icc 1 N, if a = (n : ZMod r) then
    z n * powerPhase t n * (zWeight (abscissa X) n : ℂ) else 0) / (Real.log X : ℂ)

-- The class sums of `g(n + m) n^{it}` are those of `g(n) n^{it}` at the shifted class.
omit [NeZero r] in
private lemma shift_class (hx : 1 < X) (hj : 1 ≤ j) (hlog : (j : ℝ) ^ 2 ≤ Real.log X)
    (hN : X ^ (2 * j) ≤ N) (hZ : ∑' n, zWeight (abscissa X) n ≤ 2 * Real.log X)
    (hZ' : ∑' n, zWeight (abscissa (X ^ 2)) n ≤ 2 * Real.log (↑(X ^ 2 : ℕ)))
    (m : ℕ) {t : ℝ} (ht : |t| ≤ (X : ℝ) ^ (1 / (j : ℝ))) (g : ℕ → ℂ)
    (hg : ∀ n, ‖g n‖ ≤ 1) (a : ZMod r) :
    ‖twistedClass X N t a (fun n => g (n + m)) -
      classSum (fun n => g n * powerPhase t n * (zWeight (abscissa X) n : ℂ) /
        (Real.log X : ℂ)) (a + (m : ZMod r))‖ ≤ (10 + 4 * m) / j := by
  let b := a + (m : ZMod r)
  let U (n : ℕ) := if a = (n : ZMod r) then g (n + m) else 0
  let V (n : ℕ) := if b = (n : ZMod r) then g n * powerPhase t n else 0
  have hu (n : ℕ) : ‖U n‖ ≤ 1 := by
    unfold U
    split
    · exact hg _
    · simp
  have hv (n : ℕ) : ‖V n‖ ≤ 1 := by
    unfold V; split
    · rw [norm_mul, phase_unit, mul_one]; exact hg _
    · simp
  have hEq (n : ℕ) : U n * powerPhase t (n + m) = V (n + m) := by
    simp [U, V, b, ite_mul]
  have h₁ := remove_twist hx hj hlog hZ m N ht U hu
  simp_rw [hEq] at h₁
  have h₂ := shift_prefix hx N V hv m
  have h₃ := truncate_prefix hx hN hZ' V hv
  have h₄ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
  have h₅ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₄ h₃)
  have he : twistedClass X N t a (fun n => g (n + m)) =
      weightedPrefix X N (fun n => U n * powerPhase t n) / (Real.log X : ℂ) := by
    simp only [twistedClass, weightedPrefix, U, ite_mul, zero_mul]
  have he' : classSum (fun n => g n * powerPhase t n * (zWeight (abscissa X) n : ℂ) /
      (Real.log X : ℂ)) b = (∑' n, V n * (zWeight (abscissa X) n : ℂ)) / (Real.log X : ℂ) := by
    simp only [classSum, V, ← tsum_div_const, ite_mul, ite_div, zero_mul, zero_div]
  have hx' : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hj₀ : (0 : ℝ) < j := by linarith
  rw [he, he', ← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hx'.le,
    div_le_iff₀ hx']
  refine h₅.trans ?_
  have h₆ : 4 * Real.log X / (j + 1) ≤ 4 * Real.log X / j :=
    div_le_div_of_nonneg_left (by positivity) hj₀ (by linarith)
  have h₇ := mul_le_mul_of_nonneg_left
    (show 1 ≤ Real.log X / j from (one_le_div hj₀).mpr (by nlinarith)) (Nat.cast_nonneg (α := ℝ) m)
  simp only [div_eq_mul_inv] at h₆ h₇ ⊢
  linarith only [h₆, h₇]

-- Each residue class carries at most its share, up to a constant, of the weights.
private lemma class_mass (hx : 1 < X) (hr : 2 * (r : ℝ) ^ 2 ≤ Real.log X)
    (hZ : ∑' n, zWeight (abscissa X) n ≤ 2 * Real.log X) (a : ZMod r) (N : ℕ) :
    r * (∑ n ∈ Icc 1 N, if a = (n : ZMod r) then zWeight (abscissa X) n else 0) ≤
      3 * Real.log X := by
  let w := zWeight (abscissa X)
  let W (b : ZMod r) := ∑ n ∈ Icc 1 N, if b = (n : ZMod r) then w n else 0
  have hbound (b : ZMod r) : W a ≤ W b + 2 * r := by
    let z (n : ℕ) := if b = (n : ZMod r) then (1 : ℂ) else 0
    let m := (b - a).val
    have hz (n : ℕ) : ‖z n‖ ≤ 1 := by simp [z]; split <;> simp
    have h := shift_prefix hx N z hz m
    have heq (n : ℕ) : b = (↑(n + m : ℕ) : ZMod r) ↔ a = (n : ZMod r) := by
      rw [Nat.cast_add, show (m : ZMod r) = b - a from ZMod.natCast_zmod_val _]
      constructor <;> intro h <;> linear_combination h
    have ha : weightedPrefix X N (fun n => z (n + m)) = W a := by
      simp only [weightedPrefix, z, ite_mul, one_mul, zero_mul, heq, W, w,
        Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
    have hb : weightedPrefix X N z = W b := by
      simp only [weightedPrefix, z, ite_mul, one_mul, zero_mul, W, w,
        Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero]
    rw [ha, hb, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
    have hm : (m : ℝ) < r := by exact_mod_cast (ZMod.val_lt (b - a))
    linarith [(abs_le.mp h).2]
  have h := sum_le_sum (s := univ) (fun b _ => hbound b)
  rw [sum_const, nsmul_eq_mul, card_univ, ZMod.card, sum_add_distrib, sum_const,
    nsmul_eq_mul, card_univ, ZMod.card] at h
  have he : ∑ b, W b ≤ 2 * Real.log X := by
    unfold W
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ite_true]
    exact ((zWeight_summable (abscissa_gt hx)).sum_le_tsum _
      (fun _ _ => zWeight_nonneg _ _)).trans hZ
  change r * W a ≤ _
  linarith only [hr, h, he]

-- The Cauchy–Schwarz inequality in each class.
private lemma class_moment (hx : 1 < X) (hr : 2 * (r : ℝ) ^ 2 ≤ Real.log X)
    (hZ : ∑' n, zWeight (abscissa X) n ≤ 2 * Real.log X) (N : ℕ) (t : ℝ) (z : ℕ → ℂ) :
    r * (∑ a : ZMod r, ‖twistedClass X N t a z‖ ^ 2) ≤
      3 * (∑ n ∈ Icc 1 N, ‖z n‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X)) / Real.log X := by
  let w := zWeight (abscissa X)
  let W (a : ZMod r) (n : ℕ) := if a = n then w n else 0
  let F (a : ZMod r) (n : ℕ) := if a = n then z n * powerPhase t n * (w n : ℂ) else 0
  let V (a : ZMod r) (n : ℕ) := if a = n then ‖z n‖ ^ 2 * w n else 0
  let S := Icc 1 N
  have hv (a : ZMod r) (n : ℕ) : 0 ≤ V a n := by
    unfold V
    split
    · exact mul_nonneg (sq_nonneg _) (zWeight_nonneg _ _)
    · exact le_rfl
  have hL : 0 < Real.log X := Real.log_pos (by exact_mod_cast hx)
  have hu (a : ZMod r) :
      r * ‖twistedClass X N t a z‖ ^ 2 ≤ 3 * (∑ n ∈ S, V a n) / Real.log X := by
    have hw (n : ℕ) : 0 ≤ W a n := by
      unfold W
      split
      · exact zWeight_nonneg _ _
      · exact le_rfl
    have ht (n : ℕ) : ‖F a n‖ ^ 2 ≤ W a n * V a n := by
      unfold F W V
      split
      · rw [norm_mul, norm_mul, phase_unit, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (zWeight_nonneg _ _)]
        exact le_of_eq (by ring)
      · simp
    have hh := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (F a)) 2).trans
      (sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun n _ => hw n) (fun n _ => hv a n)
        (fun n _ => ht n))
    change (r : ℝ) * ‖(∑ n ∈ S, F a n) / (Real.log X : ℂ)‖ ^ 2 ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hL.le, div_pow,
      ← mul_div_assoc, sq (Real.log X), ← div_div,
      div_le_div_iff_of_pos_right hL, div_le_iff₀ hL]
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (class_mass hx hr hZ a N)
      (sum_nonneg (fun n _ => hv a n))).trans (le_of_eq (by ring))
  rw [mul_sum]
  refine (sum_le_sum (fun a _ => hu a)).trans ?_
  rw [← sum_div, ← mul_sum, sum_comm]
  have he (n : ℕ) : ∑ a, V a n = ‖z n‖ ^ 2 / (n : ℝ) ^ (1 + 1 / Real.log X) := by
    simp only [V, sum_ite_eq', mem_univ, ite_true, w, zWeight, abscissa,
      Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  simp only [he, S, le_refl]

end Shifts

/-
## The limiting profile and its variance
-/

section Assembly

variable {r q k H : ℕ} [NeZero q] [NeZero r]

-- The combination of pieces with coefficients `c`.
private def profile (k : ℕ) (χ : DirichletCharacter ℂ q) (c : ℕ → ℂ) (a : ZMod r) : ℂ :=
  ∑ d ∈ (q ^ (k - 1)).divisors, c d * pieceOn χ d a

-- The mean square of the sums of `F` over blocks with lengths in `(H, 2 H]`.
private def energy (H : ℕ) (F : ZMod r → ℂ) : ℝ :=
  ∑ h ∈ Ioc H (2 * H), ∑ a : ZMod r, ‖∑ m ∈ Icc 1 h, F (a + (m : ZMod r))‖ ^ 2

-- `characterLike_variance`, and the constant case `q = 1`.
private lemma variance_lower (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hk : 1 ≤ k) (hr : r = q ^ k) (hH : k ≤ H) (hH' : ∀ i < k, 2 * q ^ i ≤ H)
    (c : ℕ → ℂ) (hc : ∀ d, ‖c d‖ = 1) :
    (k : ℝ) * ((H / 2 : ℕ) : ℝ) * (r / q : ℝ) ≤
      4 * energy H (profile (r := r) k χ c) := by
  have hq := NeZero.pos q
  by_cases hq₂ : 2 ≤ q
  · have hb := characterLike_variance χ hχ hq₂ hk hr c hc H
    rw [filter_true_of_mem (fun i hi => hH' i (mem_range.mp hi)), card_range] at hb
    exact hb
  have hq₁ : q = 1 := by omega
  subst q
  simp only [one_pow] at hr
  subst r
  have hp (a : ZMod 1) : profile k χ c a = c 1 := by
    have hu (x : ZMod 1) : χ x = 1 := by rw [Subsingleton.elim x 1, map_one]
    simp [profile, pieceOn, charPiece, hu]
  have he : energy H (profile (r := 1) k χ c) = ∑ h ∈ Ioc H (2 * H), (h : ℝ) ^ 2 := by
    simp only [energy, hp, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      card_univ, ZMod.card, one_smul, nsmul_eq_mul, norm_mul, hc, mul_one,
      Complex.norm_natCast]
  rw [he, Nat.cast_one, div_one, mul_one]
  have hlow (h : ℕ) (hh : h ∈ Ioc H (2 * H)) : (k : ℝ) ≤ (h : ℝ) ^ 2 := by
    have hle : (k : ℝ) ≤ h := by exact_mod_cast hH.trans (mem_Ioc.mp hh).1.le
    have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hu := sum_le_sum (s := Ioc H (2 * H)) hlow
  rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, show 2 * H - H = H by omega] at hu
  have hd : ((H / 2 : ℕ) : ℝ) ≤ H := Nat.cast_le.mpr (Nat.div_le_self ..)
  linarith only [hu, mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) k),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) H) (Nat.cast_nonneg (α := ℝ) k)]

-- A bounded energy of a fixed multiple of the profile is impossible for large `k`.
private lemma incompatible_variance (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    {κ η : ℝ} (hη : 0 < η) (hk : 1 ≤ k) (hr : r = q ^ k) {D : ℕ} (hD : 0 < D)
    (hH : H = 2 * D) (hl : k ≤ H) (hl' : ∀ i < k, 2 * q ^ i ≤ H)
    (hb : 24 * q * κ < (k : ℝ) * η ^ 2)
    (c : ℕ → ℂ) (hc : ∀ d, ‖c d‖ = 1) (A : ℂ) (ha : η ≤ ‖A‖)
    (hu : (r : ℝ) * energy H (fun a : ZMod r => A / r.totient * profile k χ c a) ≤
      3 * H * κ) : False := by
  let F : ZMod r → ℂ := profile k χ c
  let G (a : ZMod r) := A / r.totient * F a
  have hφ : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos r)
  have hscale : ‖A‖ ^ 2 * energy H F = (r.totient : ℝ) ^ 2 * energy H G := by
    unfold energy
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun h _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [G, ← mul_sum, norm_mul, norm_div, Complex.norm_natCast]
    field_simp
  have hv := variance_lower χ hχ hk hr hl hl' c hc
  rw [show H / 2 = D by omega] at hv
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hr' : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have hG : 0 ≤ energy H G := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hφ' : (r.totient : ℝ) ≤ r := by exact_mod_cast Nat.totient_le r
  have hlow : (k : ℝ) * D * r ≤ 4 * energy H F * q := by
    rw [← mul_div_assoc, div_le_iff₀ hq] at hv
    exact hv
  have hbad := calc
    (k : ℝ) * η ^ 2 * (D * (r : ℝ)) ≤ (4 * energy H F * q) * ‖A‖ ^ 2 := by
      rw [show (k : ℝ) * η ^ 2 * (D * (r : ℝ)) = k * (D : ℝ) * r * η ^ 2 by ring]
      exact mul_le_mul hlow (pow_le_pow_left₀ hη.le ha 2) (sq_nonneg _)
        (le_trans (by positivity) hlow)
    _ = 4 * q * ((r.totient : ℝ) ^ 2 * energy H G) := by rw [← hscale]; ring
    _ ≤ 4 * q * ((r : ℝ) ^ 2 * energy H G) := by gcongr
    _ = 4 * q * r * (r * energy H G) := by ring
    _ ≤ 4 * q * r * (3 * H * κ) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = 24 * q * κ * (D * (r : ℝ)) := by rw [hH, Nat.cast_mul, Nat.cast_ofNat]; ring
  exact (mul_lt_mul_of_pos_right hb (by positivity : (0 : ℝ) < D * (r : ℝ))).not_ge hbad

-- Bounded sequences converge along ultrafilters.
private lemma bounded_limit (U : Ultrafilter ℕ) (z : ℕ → ℂ) (C : ℝ)
    (h : ∀ᶠ i in U, ‖z i‖ ≤ C) : ∃ a : ℂ, Tendsto z U (𝓝 a) := by
  have hm : (↑(U.map z) : Filter ℂ) ≤ 𝓟 (Metric.closedBall (0 : ℂ) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]
    exact h.mono fun i hi => by simpa only [Set.mem_preimage, Metric.mem_closedBall,
      dist_zero_right] using hi
  obtain ⟨a, -, ha⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds _ hm
  exact ⟨a, ha⟩

variable {U : Ultrafilter ℕ} {X N : ℕ → ℕ} {f g : ℕ → ArithmeticFunction ℂ}
  {t : ℕ → ℝ} {κ B : ℝ}

-- The limiting class sums of `f` are those of a multiple of a profile.
private lemma profile_limit (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hk : 1 ≤ k) (hr : r = q ^ k) (hX : Tendsto X U atTop)
    (hf : ∀ i, IsPhase (f i)) (hl : ∀ᶠ i in U, LowLoss (X i) B (f i) χ) :
    ∃ (c : ℕ → ℂ) (A : ℂ), (∀ n, ‖c n‖ = 1) ∧ massFloor B ≤ ‖A‖ ∧
      ∀ a : ZMod r, Tendsto (fun i => classSum (weighed (X i) (f i)) a) U
        (𝓝 (A / r.totient * profile k χ c a)) := by
  have hx := hX.eventually (eventually_gt_atTop 1)
  have hw (i : ℕ) (h : 1 < X i) (n : ℕ) :
      ‖weighed (X i) (f i) n‖ ≤ zWeight (abscissa (X i)) n / Real.log (X i) := by
    have hL := Real.log_pos (by exact_mod_cast h : (1 : ℝ) < X i)
    rw [weighed, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hL.le, Real.norm_of_nonneg (zWeight_nonneg _ _)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (zWeight_nonneg _ _)
      ((hf i).norm_le _)) hL.le
  have hs : ∀ᶠ i in U, Summable (fun n => ‖weighed (X i) (f i) n‖) := by
    filter_upwards [hx] with i hi
    exact ((zWeight_summable (abscissa_gt hi)).div_const (Real.log (X i))).of_nonneg_of_le
      (fun _ => norm_nonneg _) (hw i hi)
  have hb : ∀ᶠ i in U, ‖charSum (weighed (X i) (f i)) χ‖ ≤ 2 := by
    filter_upwards [hx, hX.eventually zeta_total_bound] with i hi hz
    let W (n : ℕ) := weighed (X i) (f i) n * starRingEnd ℂ (χ (n : ZMod q))
    have hh (n : ℕ) : ‖W n‖ ≤ zWeight (abscissa (X i)) n / Real.log (X i) := by
      unfold W
      rw [norm_mul, Complex.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (hw i hi n)
    have he := (zWeight_summable (abscissa_gt hi)).div_const (Real.log (X i))
    have hW := he.of_nonneg_of_le (fun _ => norm_nonneg _) hh
    refine (norm_tsum_le_tsum_norm hW).trans ((hW.tsum_le_tsum hh he).trans ?_)
    rw [tsum_div_const, div_le_iff₀ (Real.log_pos (by exact_mod_cast hi))]
    exact hz
  obtain ⟨A, hA⟩ := bounded_limit U _ 2 hb
  have ha : massFloor B ≤ ‖A‖ := by
    refine ge_of_tendsto hA.norm ?_
    filter_upwards [hX.eventually (main_large χ B), hl] with i hi hli
    exact hi _ (hf i) hli
  choose c₀ hc₀ using fun n : ℕ => bounded_limit U (fun i => f i n) 1
    (Eventually.of_forall fun i => (hf i).norm_le n)
  let c (n : ℕ) := if n = 0 then (1 : ℂ) else c₀ n
  have hc (n : ℕ) : ‖c n‖ = 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [c]
    · simp only [c, ite_eq_right hn.ne']
      exact tendsto_nhds_unique (hc₀ n).norm (by simp only [fun i => (hf i).2 _ hn]; exact
        tendsto_const_nhds)
  refine ⟨c, A, hc, ha, ?_⟩
  let v (i d : ℕ) := f i d * (zWeight (abscissa (X i)) d : ℂ)
  refine classSum_limit (v := v) hk hr χ hχ hs ?_ ?_ ?_
  · intro i d n
    unfold weighed v
    rw [(hf i).1, zWeight_mul, Complex.ofReal_mul]
    ring
  · intro d hd
    have he := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp hX
    have ht : Tendsto (fun i => -abscissa (X i)) U (𝓝 (-1)) := by
      simpa only [abscissa, Function.comp_def, one_div, Pi.inv_apply, add_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add he.inv_tendsto_atTop).neg
    have ht' := (tendsto_const_nhds (x := (d : ℝ))).rpow ht (Or.inl (by positivity))
    simpa only [v, c, ite_eq_right hd.ne', zWeight, Real.rpow_neg_one, Complex.ofReal_inv,
      Complex.ofReal_natCast, Function.comp_def, div_eq_mul_inv] using
      (hc₀ d).mul ((Complex.continuous_ofReal.tendsto _).comp ht')
  · intro M _ hM ψ
    exact charSum_limit hX hk hr χ hχ (hl.mono fun i hi => ⟨hf i, hi⟩) hA hM ψ

-- The class sum of a block sum is the sum of the shifted class sums.
omit [NeZero r] in
private lemma twisted_block (X N : ℕ) (t : ℝ) (g : ℕ → ℂ) (h : ℕ) (a : ZMod r) :
    twistedClass X N t a (fun n => psum g (n + h) - psum g n) =
      ∑ m ∈ Icc 1 h, twistedClass X N t a (fun n => g (n + m)) := by
  have he (n : ℕ) : psum g (n + h) - psum g n = ∑ m ∈ Icc 1 h, g (n + m) := by
    rw [psum_add_sub, show Icc 1 h = Ico 1 (h + 1) by ext; simp, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel, add_comm 1]
  unfold twistedClass
  rw [← sum_div, sum_comm (s := Icc 1 h)]
  congr 1
  refine sum_congr rfl fun n _ => ?_
  beta_reduce
  rw [he]
  by_cases hn : a = (n : ZMod r) <;> simp only [hn, ite_true, ite_false, sum_mul, sum_const_zero]

-- A small `zetaStat` along the sequence bounds the energy of the limiting class sums.
private lemma energy_upper (hU : (U : Filter ℕ) ≤ atTop) (hX : Tendsto X U atTop)
    (hlog : ∀ i : ℕ, ((i : ℝ) + 1) ^ 2 ≤ Real.log (X i))
    (hN : ∀ i, X i ^ (2 * (i + 1)) ≤ N i) (hg : ∀ i, IsPhase (g i))
    (ht : ∀ i, |t i| ≤ (X i : ℝ) ^ (1 / ((i + 1 : ℕ) : ℝ))) (hH : 0 < H)
    (hsmall : ∀ i, zetaStat H (X i) (N i) (g i) < κ * Real.log (X i))
    (F : ZMod r → ℂ) (hF : ∀ a : ZMod r,
      Tendsto (fun i => classSum (weighed (X i) (archTwist (g i) (t i))) a) U (𝓝 (F a))) :
    (r : ℝ) * energy H F ≤ 3 * H * κ := by
  let Z (h : ℕ) (a : ZMod r) (i : ℕ) := twistedClass (X i) (N i) (t i) a
    (fun n => psum (g i) (n + h) - psum (g i) n)
  have hx := hX.eventually (eventually_gt_atTop 1)
  have hw := hX.eventually zeta_total_bound
  have hw' := ((tendsto_pow_atTop (α := ℕ) (n := 2) (by decide)).comp hX).eventually
    zeta_total_bound
  have hshift (a : ZMod r) (m : ℕ) :
      Tendsto (fun i => twistedClass (X i) (N i) (t i) a (fun n => g i (n + m))) U
        (𝓝 (F (a + (m : ZMod r)))) := by
    refine (hF _).congr_dist ?_
    have hi := (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      ((tendsto_add_atTop_nat 1).mono_left hU)
    have h0 := (tendsto_const_nhds (x := (10 + 4 * (m : ℝ)))).div_atTop hi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall (fun _ => dist_nonneg)) ?_
    filter_upwards [hx, hw, hw'] with i hi hiw hiw'
    rw [dist_comm, dist_eq_norm]
    exact shift_class hi (Nat.succ_pos i) (by push_cast; exact hlog i) (hN i) hiw hiw' m
      (ht i) (g i) (hg i).norm_le a
  have hZ (h : ℕ) (a : ZMod r) : Tendsto (Z h a) U
      (𝓝 (∑ m ∈ Icc 1 h, F (a + (m : ZMod r)))) := by
    simp only [Z, twisted_block]
    exact tendsto_finsetSum _ fun m _ => hshift a m
  have he : Tendsto (fun i => (r : ℝ) * (∑ h ∈ Ioc H (2 * H), ∑ a, ‖Z h a i‖ ^ 2)) U
      (𝓝 (r * energy H F)) := by
    exact (tendsto_finsetSum _ (fun h _ => tendsto_finsetSum _
      (fun a _ => (hZ h a).norm.pow 2))).const_mul _
  have hL := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp hX
  refine le_of_tendsto he ?_
  filter_upwards [hx, hw, hL.eventually (eventually_ge_atTop (2 * (r : ℝ) ^ 2))]
    with i hi hiw hir
  have hlogi := Real.log_pos (show (1 : ℝ) < X i by exact_mod_cast hi)
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have h := hsmall i
  rw [zetaStat, one_div, inv_mul_lt_iff₀ hH'] at h
  rw [mul_sum]
  refine (sum_le_sum (s := Ioc H (2 * H)) fun h _ => class_moment hi hir hiw (N i) (t i)
    (fun n => psum (g i) (n + h) - psum (g i) n)).trans ?_
  rw [← sum_div, ← mul_sum, div_le_iff₀ hlogi]
  linarith only [h]

end Assembly

end

/- A phase function close to a twist of small height at scale `X` has a large zeta-weighted block
statistic. -/
theorem pretentious_zeta_large (κ : ℝ) (Q : ℕ) (B : ℝ) :
    ∃ (H K : ℕ) (δ : ℝ), 0 < H ∧ 0 < δ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ N ≥ X ^ K,
      ∀ g : ArithmeticFunction ℂ, IsPhase g → ∀ t : ℝ, |t| ≤ (X : ℝ) ^ δ →
        CloseToTwist g Q B X t → κ * Real.log X ≤ zetaStat H X N g := by
  classical
  let η := massFloor (2 * B + 2)
  have hη : 0 < η := by unfold η massFloor; positivity
  obtain ⟨k, hk₀⟩ := exists_nat_gt (24 * (Q : ℝ) * |κ| / η ^ 2)
  have hk' : (0 : ℝ) < k := (show (0 : ℝ) ≤ 24 * (Q : ℝ) * |κ| / η ^ 2 by positivity).trans_lt hk₀
  have hk : 1 ≤ k := by exact_mod_cast hk'
  let D := k + (Q + 1) ^ k
  let H := 2 * D
  have hD : 0 < D := by unfold D; positivity
  have hH : 0 < H := by unfold H; positivity
  have hl : k ≤ H := by unfold H D; omega
  by_contra hbad
  have hseq (i : ℕ) : ∃ X : ℕ, i ≤ X ∧ ((i : ℝ) + 1) ^ 2 ≤ Real.log X ∧
      ∃ N ≥ X ^ (2 * (i + 1)), ∃ g : ArithmeticFunction ℂ, IsPhase g ∧
        ∃ t : ℝ, |t| ≤ (X : ℝ) ^ (1 / ((i + 1 : ℕ) : ℝ)) ∧ CloseToTwist g Q B X t ∧
          zetaStat H X N g < κ * Real.log X := by
    by_contra! h
    have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (hlog.eventually
      (eventually_ge_atTop (((i : ℝ) + 1) ^ 2)))
    exact hbad ⟨H, 2 * (i + 1), 1 / ((i + 1 : ℕ) : ℝ), hH, by positivity, max i X₀,
      fun X hx => h X (le_of_max_le_left hx) (hX₀ X (le_of_max_le_right hx))⟩
  choose X hXi hlog N hN g hg t ht hc hsmall using hseq
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hX : Tendsto X U atTop := (tendsto_atTop_mono hXi tendsto_id).mono_left hU
  let f (i : ℕ) := archTwist (g i) (t i)
  have hf (i : ℕ) : IsPhase (f i) := archTwist_phase (hg i) (t i)
  have hc' : ∀ᶠ i in U, ∃ q ∈ (Icc 1 Q : Finset ℕ), ∃ χ : DirichletCharacter ℂ q,
      χ.IsPrimitive ∧ LowLoss (X i) (2 * B + 2) (f i) χ := by
    filter_upwards [hX.eventually (close_lowLoss Q B)] with i hi
    exact hi (g i) (t i) (hg i) (hc i)
  obtain ⟨q, hq, hχ⟩ := (Ultrafilter.eventually_exists_mem_iff (Icc 1 Q).finite_toSet).mp hc'
  obtain ⟨χ, hχ'⟩ := Ultrafilter.eventually_exists_iff.mp hχ
  have hχp := hχ'.exists.choose_spec.1
  obtain ⟨hq₀, hqQ⟩ := mem_Icc.mp hq
  let : NeZero q := ⟨Nat.ne_of_gt hq₀⟩
  have hbound (i : ℕ) (hi : i < k) : 2 * q ^ i ≤ H := by
    have h₁ : q ^ i ≤ (Q + 1) ^ k := (Nat.pow_le_pow_left (by omega : q ≤ Q + 1) i).trans
      (Nat.pow_le_pow_right (by omega) hi.le)
    unfold H D
    omega
  have hb : 24 * (q : ℝ) * κ < (k : ℝ) * η ^ 2 := by
    refine lt_of_le_of_lt ?_ ((div_lt_iff₀ (by positivity)).mp hk₀)
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity : (0 : ℝ) ≤ 24 * q)).trans
      (by gcongr)
  obtain ⟨c, A, hc₁, ha, hF⟩ := profile_limit χ hχp hk (r := q ^ k) rfl hX hf
    (hχ'.mono fun _ hi => hi.2)
  exact incompatible_variance χ hχp hη hk (r := q ^ k) rfl hD rfl hl hbound hb c hc₁ A ha
    (energy_upper hU hX hlog hN hg ht hH hsmall _ hF)

end MathlibExt.NumberTheory.SignSequenceDiscrepancyErdosProblem67.Internal
