/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Defs
public import MathlibExt.Analysis.Series.BaseAdicMultiples
public import MathlibExt.Analysis.Series.LambertSigmaTwoAdic
public import MathlibExt.Analysis.Series.LambertTwoAdicMultisection
public import MathlibExt.Analysis.Series.ParametricTwoAdicEulerDissection
public import MathlibExt.Analysis.Series.ThreeAdicMultiples
public import MathlibExt.Analysis.Series.ThreeAdicParametricMultisection
public import MathlibExt.Analysis.Series.TwoAdicDoubleMultisection
public import MathlibExt.Analysis.Series.TwoAdicEulerDissection
public import MathlibExt.Analysis.Series.TwoAdicMultiples
public import MathlibExt.Analysis.Series.TwoAdicNonmultiples
public import MathlibExt.Analysis.Series.TwoAdicTruncatedRegroup
public import MathlibExt.Analysis.SpecialFunctions.Gamma.TwoAdicRatioProduct
public import MathlibExt.Analysis.SpecialFunctions.LambertSeries
public import MathlibExt.Analysis.SpecialFunctions.QPochhammer
public import MathlibExt.Combinatorics.Enumerative.IndexFactorizationMultisectionTprodQPochhammerShiftedTwoAdic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Multisection identities by index factorization

Proofs of the remaining multisection identities from Vignat and Milgram, *Curious Multisection
Identities by Index Factorization* (Journal of Integer Sequences 27 (2024), Article 24.5.5):
- `tprod_qPochhammer_threeAdic_parametric` (Proposition 19, third display, real case),
- `eta_mul_LSeries_iff_lambert` (Proposition 18, Borwein's eta-Lambert correspondence),
- `gammaQuadraticRatio_eq_tprod_twoAdic` (Proposition 23, 2-adic dissection of the Gamma
  quadratic ratio).
-/

namespace MetaMathlibExt

@[expose] public section

/-! ### Part 1: Parametric 3-adic dissection of the Euler function -/

namespace parametricThreeAdicEulerProof

open Filter
open scoped Topology

private def term (a r : ℝ) (k : ℕ) : ℝ := 1 - a * r ^ k

private noncomputable def logProduct (a r : ℝ) : ℝ :=
  ∑' k : ℕ, Real.log (term a r k)

private theorem term_pos {a r : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (k : ℕ) : 0 < term a r k := by
  have h : a * r ^ k ≤ a := mul_le_of_le_one_right ha (pow_le_one₀ hr hr₁)
  dsimp [term]
  linarith

private theorem summable_log_term (a : ℝ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable fun k : ℕ => Real.log (term a r k) := by
  have h := (summable_geometric_of_lt_one hr hr₁).mul_left (-a)
  simpa only [term, neg_mul, sub_eq_add_neg] using Real.summable_log_one_add_of_summable h

private theorem tprod_term_eq_exp {a r : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (hr : 0 ≤ r)
    (hr₁ : r < 1) : (∏' k : ℕ, term a r k) = Real.exp (logProduct a r) :=
  (Real.rexp_tsum_eq_tprod (term_pos ha ha₁ hr hr₁.le) (summable_log_term a hr hr₁)).symm

private theorem log_one_sub_bound {q x : ℝ} (hq : q < 1) (hx : 0 ≤ x) (hxq : x ≤ q) :
    ‖Real.log (1 - x)‖ ≤ x / (1 - q) := by
  have hx' : 0 < 1 - x := by linarith
  rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hx'.le (by linarith)), ← Real.log_inv]
  calc
    Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hx')
    _ = x / (1 - x) := by field_simp [hx'.ne']; ring
    _ ≤ x / (1 - q) := div_le_div_of_nonneg_left hx (by linarith) (by linarith)

private theorem logProduct_bound {q r : ℝ} (hq : q < 1) (hr : 0 ≤ r) (hrq : r ≤ q) :
    ‖logProduct r r‖ ≤ (1 - q)⁻¹ ^ 2 * r := by
  have hr₁ : r < 1 := hrq.trans_lt hq
  have hg := (summable_geometric_of_lt_one hr hr₁).mul_left (r / (1 - q))
  have hpoint (k : ℕ) : ‖Real.log (term r r k)‖ ≤ (r / (1 - q)) * r ^ k := by
    rw [div_mul_eq_mul_div]
    exact log_one_sub_bound hq (mul_nonneg hr (pow_nonneg hr _))
      ((mul_le_of_le_one_right hr (pow_le_one₀ hr hr₁.le)).trans hrq)
  calc
    ‖logProduct r r‖ ≤ ∑' k : ℕ, (r / (1 - q)) * r ^ k :=
      tsum_of_norm_bounded hg.hasSum hpoint
    _ = (r / (1 - q)) * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr hr₁]
    _ ≤ (r / (1 - q)) * (1 - q)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hr (by linarith))
      exact inv_anti₀ (by linarith) (by linarith)
    _ = _ := by rw [div_eq_mul_inv]; ring

private theorem logProduct_split3 {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    logProduct r r = logProduct r (r ^ 3) + logProduct (r ^ 2) (r ^ 3) +
      logProduct (r ^ 3) (r ^ 3) := by
  let e := (Equiv.prodComm (Fin 3) ℕ).trans (Nat.divModEquiv 3).symm
  have h := e.hasSum_iff.mpr (summable_log_term r hr hr₁).hasSum
  let g (i : Fin 3) := logProduct (r * r ^ i.val) (r ^ 3)
  have hf := h.prod_fiberwise (g := g) (by
    intro i
    have hcube := pow_lt_one₀ hr hr₁ (by decide : (3 : ℕ) ≠ 0)
    apply (summable_log_term (r * r ^ i.val) (pow_nonneg hr _) hcube).hasSum.congr_fun
    intro n
    change Real.log (1 - r * r ^ (n * 3 + i.val)) =
      Real.log (1 - (r * r ^ i.val) * (r ^ 3) ^ n)
    rw [pow_add, Nat.mul_comm n 3, pow_mul]
    congr 1
    ring)
  have v := hf.unique (hasSum_fintype g)
  rw [Fin.sum_univ_three] at v
  rw [show g 0 = logProduct r (r ^ 3) by simp [g],
    show g 1 = logProduct (r ^ 2) (r ^ 3) by simp [g, pow_two],
    show g 2 = logProduct (r ^ 3) (r ^ 3) by dsimp only [g, Fin.val_two]; congr 1; ring] at v
  exact v

private def triadic (q : ℝ) (j : ℕ) : ℝ := q ^ (3 ^ j : ℕ)

private theorem triadic_succ (q : ℝ) (j : ℕ) : triadic q (j + 1) = triadic q j ^ 3 := by
  simp only [triadic, pow_succ, pow_mul]

private theorem triadic_pos {q : ℝ} (hq : 0 < q) (j : ℕ) : 0 < triadic q j :=
  pow_pos hq _

private theorem triadic_le {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (j : ℕ) : triadic q j ≤ q := by
  have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
  simpa only [triadic, pow_one] using pow_le_pow_of_le_one hq₀ hq₁ h1

private theorem lt_three_pow (j : ℕ) : j < 3 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide)
    rw [pow_succ]
    omega

private theorem summable_triadic_majorant {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (p : ℝ) :
    Summable fun j : ℕ => |p| ^ j * triadic q j := by
  refine summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num) ?_
  have htend : Tendsto (fun j : ℕ => |p| * q ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀ hq₁).const_mul |p|
  filter_upwards [htend.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
  have hnonneg (n : ℕ) : 0 ≤ |p| ^ n * triadic q n :=
    mul_nonneg (pow_nonneg (abs_nonneg p) _) (pow_nonneg hq₀ _)
  have hqj : triadic q j ≤ q ^ j :=
    pow_le_pow_of_le_one hq₀ hq₁.le (lt_three_pow j).le
  have hle1 : triadic q j ≤ 1 := pow_le_one₀ hq₀ hq₁.le
  have h0 : 0 ≤ triadic q j := pow_nonneg hq₀ _
  have hsq : triadic q j ^ 2 ≤ triadic q j := by nlinarith
  have hj' : |p| * triadic q j ^ 2 ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left (hsq.trans hqj) (abs_nonneg p)).trans hj.le
  simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
  calc
    |p| ^ (j + 1) * triadic q (j + 1) = (|p| * triadic q j ^ 2) * (|p| ^ j * triadic q j) := by
      rw [pow_succ, triadic_succ]; ring
    _ ≤ 1 / 2 * (|p| ^ j * triadic q j) := mul_le_mul_of_nonneg_right hj' (hnonneg j)

private noncomputable def weightedLog (q p : ℝ) (j : ℕ) : ℝ :=
  p ^ j * logProduct (triadic q j) (triadic q j)

private theorem summable_weightedLog {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (p : ℝ) :
    Summable (weightedLog q p) := by
  apply ((summable_triadic_majorant hq₀.le hq₁ p).mul_left ((1 - q)⁻¹ ^ 2)).of_norm_bounded
  intro j
  rw [weightedLog, norm_mul, norm_pow, Real.norm_eq_abs p]
  calc
    |p| ^ j * ‖logProduct (triadic q j) (triadic q j)‖
      ≤ |p| ^ j * ((1 - q)⁻¹ ^ 2 * triadic q j) :=
        mul_le_mul_of_nonneg_left
          (logProduct_bound hq₁ (triadic_pos hq₀ j).le (triadic_le hq₀.le hq₁.le j))
          (by positivity)
    _ = _ := by ring

private theorem factor_eq_exp {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (p : ℝ) (j : ℕ) :
    ((∏' k : ℕ, term (triadic q j) (triadic q (j + 1)) k)
        * (∏' k : ℕ, term (triadic q j ^ 2) (triadic q (j + 1)) k)
        / (∏' k : ℕ, term (triadic q (j + 1)) (triadic q (j + 1)) k) ^ (p - 1)) ^ (p ^ j) =
      Real.exp (weightedLog q p j - weightedLog q p (j + 1)) := by
  let r := triadic q j
  have hr₀ : 0 < r := triadic_pos hq₀ j
  have hr₁ : r < 1 := (triadic_le hq₀.le hq₁.le j).trans_lt hq₁
  have hr2₀ : 0 < r ^ (2 : ℕ) := pow_pos hr₀ _
  have hr2₁ : r ^ (2 : ℕ) < 1 := pow_lt_one₀ hr₀.le hr₁ (by decide)
  have hr3₀ : 0 < r ^ (3 : ℕ) := pow_pos hr₀ _
  have hr3₁ : r ^ (3 : ℕ) < 1 := pow_lt_one₀ hr₀.le hr₁ (by decide)
  rw [triadic_succ]
  change ((∏' k : ℕ, term r (r ^ 3) k) * (∏' k : ℕ, term (r ^ 2) (r ^ 3) k) /
      (∏' k : ℕ, term (r ^ 3) (r ^ 3) k) ^ (p - 1)) ^ (p ^ j) = _
  rw [tprod_term_eq_exp hr₀.le hr₁ hr3₀.le hr3₁, tprod_term_eq_exp hr2₀.le hr2₁ hr3₀.le hr3₁,
    tprod_term_eq_exp hr3₀.le hr3₁ hr3₀.le hr3₁]
  have h1 : 0 < Real.exp (logProduct r (r ^ 3)) := Real.exp_pos _
  have h2 : 0 < Real.exp (logProduct (r ^ 2) (r ^ 3)) := Real.exp_pos _
  have h3 : 0 < Real.exp (logProduct (r ^ 3) (r ^ 3)) ^ (p - 1) :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  rw [Real.rpow_def_of_pos (div_pos (mul_pos h1 h2) h3),
    Real.log_div (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne',
    Real.log_rpow (Real.exp_pos _) (p - 1)]
  simp only [Real.log_exp]
  rw [show weightedLog q p j = p ^ j * logProduct r r from rfl,
    show weightedLog q p (j + 1) = (p ^ j * p) * logProduct (r ^ 3) (r ^ 3) by
      rw [weightedLog, triadic_succ, pow_succ]]
  rw [logProduct_split3 hr₀.le hr₁]
  congr 1
  ring

end parametricThreeAdicEulerProof

open parametricThreeAdicEulerProof in
/-- **Parametric $3$-adic dissection of the Euler function.** For real numbers $x$ and $y$ with
$0 < y < 1$ write $(x; y)_\infty = \prod_{k \ge 0} (1 - x y^k)$. For all real numbers $q$ and $p$
with $0 < q < 1$,
$\prod_{j \ge 0} \bigl((q^{3^j}; q^{3^{j+1}})_\infty\, (q^{2 \cdot 3^j}; q^{3^{j+1}})_\infty /
(q^{3^{j+1}}; q^{3^{j+1}})_\infty^{\,p - 1}\bigr)^{p^j} = (q; q)_\infty$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5,
Proposition 19, third display, real case (`jis-2024-24.5.5-prop-19`). -/
public theorem tprod_qPochhammer_threeAdic_parametric (q p : ℝ) (hq₀ : 0 < q)
    (hq₁ : q < 1) :
    ∏' j : ℕ, ((∏' k : ℕ, (1 - q ^ 3 ^ j * (q ^ 3 ^ (j + 1)) ^ k))
        * (∏' k : ℕ, (1 - q ^ (2 * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k))
        / (∏' k : ℕ, (1 - q ^ 3 ^ (j + 1) * (q ^ 3 ^ (j + 1)) ^ k)) ^ (p - 1)) ^ (p ^ j)
      = ∏' k : ℕ, (1 - q * q ^ k) := by
  have hw := summable_weightedLog hq₀ hq₁ p
  have hs := (summable_nat_add_iff 1).2 hw
  have hd := hw.sub hs
  have htail := hw.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at htail
  have hsum : (∑' j : ℕ, (weightedLog q p j - weightedLog q p (j + 1))) =
      weightedLog q p 0 := by
    rw [hw.tsum_sub hs]
    linarith only [htail]
  have hp : HasProd (fun j : ℕ => Real.exp (weightedLog q p j - weightedLog q p (j + 1)))
      (Real.exp (∑' j : ℕ, (weightedLog q p j - weightedLog q p (j + 1)))) :=
    hd.hasSum.rexp.congr_fun fun _ => rfl
  have hcongr : ∀ j : ℕ,
      ((∏' k : ℕ, (1 - q ^ 3 ^ j * (q ^ 3 ^ (j + 1)) ^ k))
          * (∏' k : ℕ, (1 - q ^ (2 * 3 ^ j) * (q ^ 3 ^ (j + 1)) ^ k))
          / (∏' k : ℕ, (1 - q ^ 3 ^ (j + 1) * (q ^ 3 ^ (j + 1)) ^ k)) ^ (p - 1)) ^ (p ^ j) =
        Real.exp (weightedLog q p j - weightedLog q p (j + 1)) := by
    intro j
    have hpow2 : q ^ (2 * 3 ^ j) = triadic q j ^ 2 := by
      simp only [triadic, mul_comm 2 (3 ^ j), pow_mul]
    rw [hpow2]
    exact factor_eq_exp hq₀ hq₁ p j
  change _ = ∏' k : ℕ, term q q k
  rw [tprod_congr hcongr, hp.tprod_eq, hsum, tprod_term_eq_exp hq₀.le hq₁ hq₀.le hq₁]
  simp only [weightedLog, triadic, pow_zero, pow_one, one_mul]

/-! ### Part 2: Borwein's eta-Lambert correspondence -/

namespace borweinEtaLambertProof

open Filter
open scoped Topology LSeries.notation

private theorem lSeriesSummable_of_poly_bound {f : ℕ → ℂ} {C K s : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) (hs : K + 1 < s) :
    LSeriesSummable f (s : ℂ) := by
  have hC : 0 ≤ max C 0 := le_max_right C 0
  have hp : Summable fun n : ℕ => max C 0 * ((n : ℝ) ^ (s - K))⁻¹ :=
    (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left (max C 0)
  refine hp.of_norm_bounded fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero, norm_zero]
    positivity
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast_cpow_of_pos hn1,
      Complex.ofReal_re]
    calc
      ‖f n‖ / (n : ℝ) ^ s ≤ (C * (n : ℝ) ^ K) / (n : ℝ) ^ s :=
        div_le_div_of_nonneg_right (hf n hn1) (Real.rpow_pos_of_pos hnpos s).le
      _ ≤ (max C 0 * (n : ℝ) ^ K) / (n : ℝ) ^ s :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_pos_of_pos hnpos K).le)
          (Real.rpow_pos_of_pos hnpos s).le
      _ = max C 0 * ((n : ℝ) ^ (s - K))⁻¹ := by
        rw [Real.rpow_sub hnpos, inv_div]
        ring

private theorem lSeriesSummable_eta {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) (s : ℂ) := by
  apply lSeriesSummable_of_poly_bound (C := 1) (K := 0) _ (by linarith)
  intro n _
  simp

private theorem summable_nat_rpow_mul_pow {K x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ K * x ^ (n + 1) := by
  refine summable_of_ratio_test_tendsto_lt_one hx₁ ?_ ?_
  · exact Eventually.of_forall fun n => ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by positivity) K)
      (pow_pos hx₀ _))
  · have hratio : ∀ n : ℕ,
        ‖((n + 1 + 1 : ℕ) : ℝ) ^ K * x ^ (n + 1 + 1)‖ /
          ‖((n + 1 : ℕ) : ℝ) ^ K * x ^ (n + 1)‖ =
        ((1 + 1 / ((n : ℝ) + 1)) ^ K) * x := by
      intro n
      have hpos1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
      have h1 : 0 < ((n + 1 : ℕ) : ℝ) ^ K * x ^ (n + 1) :=
        mul_pos (Real.rpow_pos_of_pos hpos1 K) (pow_pos hx₀ _)
      have h2 : 0 < ((n + 1 + 1 : ℕ) : ℝ) ^ K * x ^ (n + 1 + 1) :=
        mul_pos (Real.rpow_pos_of_pos hpos2 K) (pow_pos hx₀ _)
      rw [Real.norm_of_nonneg h2.le, Real.norm_of_nonneg h1.le, pow_succ]
      have hdiv : ((n + 1 + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 + 1 / ((n : ℝ) + 1) := by
        push_cast; field_simp
      rw [← mul_assoc, mul_div_right_comm, mul_div_mul_right _ _ (pow_pos hx₀ _).ne',
        ← Real.div_rpow hpos2.le hpos1.le, hdiv]
    simp_rw [hratio]
    have h1 : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ K) atTop (𝓝 ((1 : ℝ) ^ K)) :=
      h1.rpow_const (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h2
    simpa only [one_mul] using h2.mul_const x

private theorem summable_poly_pow {f : ℕ → ℂ} {C K x : ℝ}
    (hf : ∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ C * (n : ℝ) ^ K) (hx₀ : 0 < x) (hx₁ : x < 1) :
    Summable fun n : ℕ => ‖f (n + 1) * (x : ℂ) ^ (n + 1)‖ := by
  have hC : 0 ≤ max C 0 := le_max_right C 0
  refine ((summable_nat_rpow_mul_pow (K := K) hx₀ hx₁).mul_left (max C 0)).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx₀.le]
  calc
    ‖f (n + 1)‖ * x ^ (n + 1) ≤ (C * ((n + 1 : ℕ) : ℝ) ^ K) * x ^ (n + 1) :=
      mul_le_mul_of_nonneg_right (hf (n + 1) (Nat.succ_pos n)) (pow_nonneg hx₀.le _)
    _ ≤ (max C 0 * ((n + 1 : ℕ) : ℝ) ^ K) * x ^ (n + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by positivity) K))
        (pow_nonneg hx₀.le _)
    _ = _ := by ring

private theorem summable_lambert_double {a : ℕ → ℂ} {C K x : ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K) (hx₀ : 0 < x) (hx₁ : x < 1) :
    Summable fun p : ℕ × ℕ =>
      a (p.1 + 1) * (-1 : ℂ) ^ p.2 * (x : ℂ) ^ ((p.1 + 1) * (p.2 + 1)) := by
  apply Summable.of_norm
  rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
  have hrow : ∀ d : ℕ, HasSum (fun k : ℕ =>
      ‖a (d + 1) * (-1 : ℂ) ^ k * (x : ℂ) ^ ((d + 1) * (k + 1))‖)
      (‖a (d + 1)‖ * x ^ (d + 1) * (1 - x ^ (d + 1))⁻¹) := by
    intro d
    have hxd : x ^ (d + 1) < 1 := pow_lt_one₀ hx₀.le hx₁ (Nat.succ_ne_zero d)
    have hgeom := (hasSum_geometric_of_lt_one (pow_nonneg hx₀.le (d + 1)) hxd).mul_left
      (‖a (d + 1)‖ * x ^ (d + 1))
    refine hgeom.congr_fun fun k => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hx₀.le, mul_add, mul_one, pow_add, pow_mul]
    ring
  refine ⟨fun d => (hrow d).summable, ?_⟩
  have hsum : ∀ d : ℕ,
      (∑' k : ℕ, ‖a (d + 1) * (-1 : ℂ) ^ k * (x : ℂ) ^ ((d + 1) * (k + 1))‖) =
        ‖a (d + 1)‖ * x ^ (d + 1) * (1 - x ^ (d + 1))⁻¹ := fun d => (hrow d).tsum_eq
  simp_rw [hsum]
  have hC : 0 ≤ max C 0 := le_max_right C 0
  have hdom : Summable fun d : ℕ =>
      (max C 0 * (1 - x)⁻¹) * (((d + 1 : ℕ) : ℝ) ^ K * x ^ (d + 1)) :=
    (summable_nat_rpow_mul_pow (K := K) hx₀ hx₁).mul_left _
  refine hdom.of_nonneg_of_le (fun d => by
    have hxd : x ^ (d + 1) < 1 := pow_lt_one₀ hx₀.le hx₁ (Nat.succ_ne_zero d)
    exact mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hx₀.le _))
      (inv_nonneg.mpr (by linarith))) fun d => ?_
  have hxd_le : x ^ (d + 1) ≤ x := pow_le_of_le_one hx₀.le hx₁.le (Nat.succ_ne_zero d)
  have hinv : (1 - x ^ (d + 1))⁻¹ ≤ (1 - x)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  calc
    ‖a (d + 1)‖ * x ^ (d + 1) * (1 - x ^ (d + 1))⁻¹
      ≤ (max C 0 * ((d + 1 : ℕ) : ℝ) ^ K) * x ^ (d + 1) * (1 - x)⁻¹ := by
        refine mul_le_mul ?_ hinv (inv_nonneg.mpr (by linarith))
          (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (by positivity) K)) (pow_nonneg hx₀.le _))
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx₀.le _)
        exact (ha (d + 1) (Nat.succ_pos d)).trans
          (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by positivity) K))
    _ = _ := by ring

private theorem lambert_eq_tsum_convolution {a : ℕ → ℂ} {C K x : ℝ}
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K) (hx₀ : 0 < x) (hx₁ : x < 1) :
    (∑' d : ℕ, a (d + 1) * (x : ℂ) ^ (d + 1) / (1 + (x : ℂ) ^ (d + 1))) =
      ∑' n : ℕ, ((fun m : ℕ => (-1 : ℂ) ^ (m + 1)) ⍟ a) (n + 1) * (x : ℂ) ^ (n + 1) := by
  let F : ℕ × ℕ → ℂ := fun p => a (p.1 + 1) * (-1 : ℂ) ^ p.2 * (x : ℂ) ^ ((p.1 + 1) * (p.2 + 1))
  have hF : Summable F := summable_lambert_double ha hx₀ hx₁
  have hLHS : (∑' p : ℕ × ℕ, F p) =
      ∑' d : ℕ, a (d + 1) * (x : ℂ) ^ (d + 1) / (1 + (x : ℂ) ^ (d + 1)) := by
    rw [hF.tsum_prod]
    refine tsum_congr fun d => ?_
    have hnorm : ‖-((x : ℂ) ^ (d + 1))‖ < 1 := by
      rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx₀.le]
      exact pow_lt_one₀ hx₀.le hx₁ (Nat.succ_ne_zero d)
    have hgeom := (hasSum_geometric_of_norm_lt_one hnorm).mul_left (a (d + 1) * (x : ℂ) ^ (d + 1))
    rw [sub_neg_eq_add, ← div_eq_mul_inv] at hgeom
    refine (hgeom.congr_fun fun k => ?_).tsum_eq
    dsimp only [F]
    rw [neg_pow, mul_add, mul_one, pow_add, pow_mul]
    ring
  let proj : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1) - 1
  have hRHS : (∑' p : ℕ × ℕ, F p) =
      ∑' n : ℕ, ((fun m : ℕ => (-1 : ℂ) ^ (m + 1)) ⍟ a) (n + 1) * (x : ℂ) ^ (n + 1) := by
    let eσ : (Σ n : ℕ, proj ⁻¹' {n}) ≃ ℕ × ℕ := Equiv.sigmaFiberEquiv proj
    have hFσ : Summable (fun q : Σ n : ℕ, proj ⁻¹' {n} => F (eσ q)) := eσ.summable_iff.mpr hF
    have heq : (∑' p : ℕ × ℕ, F p) = ∑' n : ℕ, ∑' p : proj ⁻¹' {n}, F p := by
      rw [← eσ.tsum_eq F, hFσ.tsum_sigma]
      rfl
    rw [heq]
    refine tsum_congr fun n => ?_
    rw [LSeries.convolution_def, Finset.sum_mul]
    -- Bijection between `proj ⁻¹' {n}` and `(n + 1).divisorsAntidiagonal`.
    let e : (proj ⁻¹' {n}) ≃ (n + 1).divisorsAntidiagonal :=
      { toFun := fun ⟨⟨d, k⟩, hp⟩ =>
          ⟨(k + 1, d + 1), by
            rw [Nat.mem_divisorsAntidiagonal]
            refine ⟨?_, Nat.succ_ne_zero n⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff, proj] at hp
            have hpos : 1 ≤ (d + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos k)
            dsimp only
            rw [mul_comm]
            omega⟩
        invFun := fun ⟨⟨u, v⟩, huv⟩ =>
          ⟨(v - 1, u - 1), by
            rw [Nat.mem_divisorsAntidiagonal] at huv
            have hu : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by simp [h0] at huv
            have hv : 1 ≤ v := Nat.pos_of_ne_zero fun h0 => by simp [h0] at huv
            simp only [Set.mem_preimage, Set.mem_singleton_iff, proj]
            rw [Nat.sub_add_cancel hv, Nat.sub_add_cancel hu, mul_comm, huv.1,
              Nat.add_sub_cancel]⟩
        left_inv := fun ⟨⟨d, k⟩, _⟩ => by simp
        right_inv := fun ⟨⟨u, v⟩, huv⟩ => by
          rw [Nat.mem_divisorsAntidiagonal] at huv
          have hu : 1 ≤ u := Nat.pos_of_ne_zero fun h0 => by simp [h0] at huv
          have hv : 1 ≤ v := Nat.pos_of_ne_zero fun h0 => by simp [h0] at huv
          ext <;> simp [Nat.sub_add_cancel hu, Nat.sub_add_cancel hv] }
    rw [← Finset.sum_coe_sort (n + 1).divisorsAntidiagonal
        (fun q => (-1 : ℂ) ^ (q.1 + 1) * a q.2 * (x : ℂ) ^ (n + 1)),
      ← (hasSum_fintype _).tsum_eq, ← e.tsum_eq]
    refine tsum_congr fun p => ?_
    rcases p with ⟨⟨d, k⟩, hp⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, proj] at hp
    have hpos : 1 ≤ (d + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos d) (Nat.succ_pos k)
    have hmul : (d + 1) * (k + 1) = n + 1 := by omega
    change a (d + 1) * (-1 : ℂ) ^ k * (x : ℂ) ^ ((d + 1) * (k + 1)) =
      (-1 : ℂ) ^ (k + 1 + 1) * a (d + 1) * (x : ℂ) ^ (n + 1)
    rw [hmul, show k + 1 + 1 = k + 2 by omega, pow_add (-1 : ℂ) k 2,
      show (-1 : ℂ) ^ 2 = 1 by norm_num, mul_one]
    ring
  exact hLHS.symm.trans hRHS

private theorem powerSeries_eq_zero_imp {d : ℕ → ℂ}
    (hsum : ∀ x : ℝ, 0 < x → x < 1 → Summable fun n : ℕ => ‖d n * (x : ℂ) ^ (n + 1)‖)
    (hzero : ∀ x : ℝ, 0 < x → x < 1 → ∑' n : ℕ, d n * (x : ℂ) ^ (n + 1) = 0) :
    ∀ n : ℕ, d n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hdn
    have hpos : 0 < ‖d n‖ := norm_pos_iff.mpr hdn
    -- Tail sum bound at `x = 1 / 2`.
    have hhalf : Summable fun n : ℕ => ‖d n * ((1 / 2 : ℝ) : ℂ) ^ (n + 1)‖ :=
      hsum (1 / 2) (by norm_num) (by norm_num)
    have htail_sum : Summable fun k : ℕ => ‖d (n + 1 + k)‖ * (1 / 2 : ℝ) ^ k := by
      have hshift := (summable_nat_add_iff (n + 1)).mpr hhalf
      refine (hshift.mul_left ((2 : ℝ) ^ (n + 2))).congr fun k => ?_
      rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hpow : (2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (k + (n + 1) + 1) = (1 / 2 : ℝ) ^ k := by
        rw [show k + (n + 1) + 1 = (n + 2) + k by omega, pow_add (1 / 2 : ℝ), ← mul_assoc,
          ← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul]
      rw [add_comm (n + 1) k]
      calc
        (2 : ℝ) ^ (n + 2) * (‖d (k + (n + 1))‖ * (1 / 2 : ℝ) ^ (k + (n + 1) + 1))
          = ‖d (k + (n + 1))‖ * ((2 : ℝ) ^ (n + 2) * (1 / 2 : ℝ) ^ (k + (n + 1) + 1)) := by ring
        _ = ‖d (k + (n + 1))‖ * (1 / 2 : ℝ) ^ k := by rw [hpow]
    set M : ℝ := ∑' k : ℕ, ‖d (n + 1 + k)‖ * (1 / 2 : ℝ) ^ k
    have hM0 : 0 ≤ M := tsum_nonneg fun k => mul_nonneg (norm_nonneg _) (by positivity)
    -- Pick `x` small enough that `x * M < ‖d n‖`.
    let x : ℝ := min (1 / 2) (‖d n‖ / (2 * (M + 1)))
    have hx₀ : 0 < x := lt_min (by norm_num) (div_pos hpos (by linarith))
    have hx_half : x ≤ 1 / 2 := min_le_left _ _
    have hx₁ : x < 1 := hx_half.trans_lt (by norm_num)
    have hxM : x * M < ‖d n‖ := by
      have h1 : x ≤ ‖d n‖ / (2 * (M + 1)) := min_le_right _ _
      calc
        x * M ≤ (‖d n‖ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right h1 hM0
        _ < ‖d n‖ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
    have hxsum : Summable fun m : ℕ => d m * (x : ℂ) ^ (m + 1) := (hsum x hx₀ hx₁).of_norm
    have hsplit := hxsum.sum_add_tsum_nat_add (n + 1)
    rw [hzero x hx₀ hx₁, Finset.sum_range_succ] at hsplit
    have hprev : ∑ i ∈ Finset.range n, d i * (x : ℂ) ^ (i + 1) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
    rw [hprev, zero_add] at hsplit
    have htail_eq :
        (∑' k : ℕ, d (k + (n + 1)) * (x : ℂ) ^ (k + (n + 1) + 1)) =
          (x : ℂ) ^ (n + 1) * ((x : ℂ) * ∑' k : ℕ, d (n + 1 + k) * (x : ℂ) ^ k) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [add_comm k (n + 1), show n + 1 + k + 1 = (n + 1) + 1 + k by omega, pow_add, pow_add,
        pow_one]
      ring
    rw [htail_eq] at hsplit
    have hxC : (x : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx₀.ne')
    have hdn_eq : d n = -((x : ℂ) * ∑' k : ℕ, d (n + 1 + k) * (x : ℂ) ^ k) := by
      have hmul : (x : ℂ) ^ (n + 1) *
          (d n + (x : ℂ) * ∑' k : ℕ, d (n + 1 + k) * (x : ℂ) ^ k) = 0 := by
        linear_combination hsplit
      have hadd := (mul_eq_zero.mp hmul).resolve_left hxC
      exact eq_neg_of_add_eq_zero_left hadd
    have hnorm_le : ‖d n‖ ≤ x * M := by
      rw [hdn_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx₀.le]
      refine mul_le_mul_of_nonneg_left ?_ hx₀.le
      refine tsum_of_norm_bounded htail_sum.hasSum fun k => ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx₀.le]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx₀.le hx_half k) (norm_nonneg _)
    linarith

end borweinEtaLambertProof

open borweinEtaLambertProof in
open scoped LSeries.notation in
/-- **Borwein's eta–Lambert correspondence.** Let $(a_n)$ and $(b_n)$ be sequences of complex
numbers and let $C$ and $K$ be real numbers with $|a_n| \le C n^K$ and $|b_n| \le C n^K$ for every
$n \ge 1$. Let $\eta(s) = \sum_{n \ge 1} (-1)^{n-1} n^{-s}$ be the Dirichlet eta function. Then
$\eta(s) \sum_{n \ge 1} a_n n^{-s} = \sum_{n \ge 1} b_n n^{-s}$ for every real number
$s > \max(K + 2, 1)$ if and only if $\sum_{n \ge 1} a_n x^n / (1 + x^n) = \sum_{n \ge 1} b_n x^n$
for every real number $x$ with $0 < x < 1$.

The source quotes the correspondence from Borwein and Borwein without growth hypotheses or
ranges for $s$ and $x$; the growth bound and the ranges above make all the series involved converge
absolutely.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 18
(`jis-2024-24.5.5-prop-18`). -/
public theorem eta_mul_LSeries_iff_lambert (a b : ℕ → ℂ) (C K : ℝ)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ C * (n : ℝ) ^ K)
    (hb : ∀ n : ℕ, 1 ≤ n → ‖b n‖ ≤ C * (n : ℝ) ^ K) :
    (∀ s : ℝ, max (K + 2) 1 < s →
      LSeries (fun n : ℕ => (-1 : ℂ) ^ (n + 1)) s * LSeries a s = LSeries b s) ↔
    ∀ x : ℝ, 0 < x → x < 1 →
      ∑' n : ℕ, a (n + 1) * (x : ℂ) ^ (n + 1) / (1 + (x : ℂ) ^ (n + 1)) =
        ∑' n : ℕ, b (n + 1) * (x : ℂ) ^ (n + 1) := by
  let η : ℕ → ℂ := fun n => (-1 : ℂ) ^ (n + 1)
  let c : ℕ → ℂ := η ⍟ a
  -- Both sides are equivalent to `∀ n ≠ 0, c n = b n`.
  have hL : (∀ s : ℝ, max (K + 2) 1 < s → LSeries η s * LSeries a s = LSeries b s) ↔
      ∀ n : ℕ, n ≠ 0 → c n = b n := by
    have hη_abs : LSeries.abscissaOfAbsConv η < ⊤ :=
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' (x := ((2 : ℝ) : EReal))
        fun s hs => lSeriesSummable_eta (by linarith [EReal.coe_lt_coe_iff.mp hs])).trans_lt
        (EReal.coe_lt_top 2)
    have ha_abs : LSeries.abscissaOfAbsConv a < ⊤ :=
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' (x := ((K + 2 : ℝ) : EReal))
        fun s hs => lSeriesSummable_of_poly_bound ha
          (by linarith [EReal.coe_lt_coe_iff.mp hs])).trans_lt (EReal.coe_lt_top (K + 2))
    have hb_abs : LSeries.abscissaOfAbsConv b < ⊤ :=
      (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' (x := ((K + 2 : ℝ) : EReal))
        fun s hs => lSeriesSummable_of_poly_bound hb
          (by linarith [EReal.coe_lt_coe_iff.mp hs])).trans_lt (EReal.coe_lt_top (K + 2))
    have hc_abs : LSeries.abscissaOfAbsConv c < ⊤ :=
      (LSeries.abscissaOfAbsConv_convolution_le η a).trans_lt (max_lt hη_abs ha_abs)
    constructor
    · intro h n hn
      refine LSeries.eq_of_LSeries_eventually_eq hc_abs hb_abs ?_ hn
      filter_upwards [Filter.eventually_gt_atTop (max (K + 2) 1)] with s hs
      have hηs : LSeriesSummable η (s : ℂ) := lSeriesSummable_eta ((le_max_right _ _).trans_lt hs)
      have has : LSeriesSummable a (s : ℂ) :=
        lSeriesSummable_of_poly_bound ha (by linarith [(le_max_left (K + 2) 1).trans_lt hs])
      rw [LSeries_convolution' hηs has, h s hs]
    · intro hcb s hs
      have hηs : LSeriesSummable η (s : ℂ) := lSeriesSummable_eta ((le_max_right _ _).trans_lt hs)
      have has : LSeriesSummable a (s : ℂ) :=
        lSeriesSummable_of_poly_bound ha (by linarith [(le_max_left (K + 2) 1).trans_lt hs])
      rw [← LSeries_convolution' hηs has]
      exact LSeries_congr (fun {n} hn => hcb n hn) s
  have hP : (∀ x : ℝ, 0 < x → x < 1 →
      ∑' n : ℕ, a (n + 1) * (x : ℂ) ^ (n + 1) / (1 + (x : ℂ) ^ (n + 1)) =
        ∑' n : ℕ, b (n + 1) * (x : ℂ) ^ (n + 1)) ↔
      ∀ n : ℕ, n ≠ 0 → c n = b n := by
    have hc_bound : ∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ max C 0 * (n : ℝ) ^ (max K 0 + 1) := by
      intro n hn
      have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [show c n = ∑ p ∈ n.divisorsAntidiagonal, η p.1 * a p.2 from
        congrFun (LSeries.convolution_def η a) n]
      calc
        ‖∑ p ∈ n.divisorsAntidiagonal, η p.1 * a p.2‖
          ≤ ∑ p ∈ n.divisorsAntidiagonal, ‖η p.1 * a p.2‖ := norm_sum_le _ _
        _ ≤ ∑ _p ∈ n.divisorsAntidiagonal, max C 0 * (n : ℝ) ^ (max K 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [norm_mul, show ‖η p.1‖ = 1 by simp [η], one_mul]
          have hp2_ne : p.2 ≠ 0 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).2
          have hp2_pos : 1 ≤ p.2 := Nat.one_le_iff_ne_zero.mpr hp2_ne
          have hp2_le : (p.2 : ℝ) ≤ (n : ℝ) := by
            have hdvd : p.2 ∣ n := ⟨p.1, by rw [mul_comm, (Nat.mem_divisorsAntidiagonal.mp hp).1]⟩
            exact_mod_cast Nat.le_of_dvd hn hdvd
          have h1le : (1 : ℝ) ≤ (p.2 : ℝ) := Nat.one_le_cast.mpr hp2_pos
          calc
            ‖a p.2‖ ≤ C * (p.2 : ℝ) ^ K := ha p.2 hp2_pos
            _ ≤ max C 0 * (p.2 : ℝ) ^ K :=
              mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by positivity) K)
            _ ≤ max C 0 * (p.2 : ℝ) ^ (max K 0) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le h1le (le_max_left K 0)) (le_max_right C 0)
            _ ≤ max C 0 * (n : ℝ) ^ (max K 0) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) hp2_le (le_max_right K 0)) (le_max_right C 0)
        _ = (n.divisorsAntidiagonal.card : ℝ) * (max C 0 * (n : ℝ) ^ (max K 0)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (max C 0 * (n : ℝ) ^ (max K 0)) := by
          refine mul_le_mul_of_nonneg_right ?_
            (mul_nonneg (le_max_right C 0) (Real.rpow_nonneg hnpos.le _))
          have hcard : n.divisorsAntidiagonal.card ≤ n := by
            have hle : n.divisorsAntidiagonal.card ≤ (Finset.Icc 1 n).card := by
              refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_)
                (fun p hp q hq heq => ?_)
              · rw [Finset.mem_coe, Finset.mem_Icc]
                have h1 := (Nat.ne_zero_of_mem_divisorsAntidiagonal hp).1
                have hdvd : p.1 ∣ n := ⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩
                exact ⟨Nat.pos_of_ne_zero h1, Nat.le_of_dvd hn hdvd⟩
              · rw [Finset.mem_coe, Nat.mem_divisorsAntidiagonal] at hp hq
                have h1 : p.1 ≠ 0 := fun h0 => hp.2 (by rw [← hp.1, h0, zero_mul])
                ext
                · exact heq
                · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h1)
                    (hp.1.trans (hq.1.symm.trans (by rw [heq])))
            simpa using hle
          exact_mod_cast hcard
        _ = max C 0 * (n : ℝ) ^ (max K 0 + 1) := by
          rw [Real.rpow_add hnpos, Real.rpow_one]; ring
    constructor
    · intro h n hn
      have hdiff : ∀ x : ℝ, 0 < x → x < 1 →
          ∑' m : ℕ, (c (m + 1) - b (m + 1)) * (x : ℂ) ^ (m + 1) = 0 := by
        intro x hx₀ hx₁
        have hcs : Summable fun m : ℕ => c (m + 1) * (x : ℂ) ^ (m + 1) :=
          (summable_poly_pow hc_bound hx₀ hx₁).of_norm
        have hbs : Summable fun m : ℕ => b (m + 1) * (x : ℂ) ^ (m + 1) :=
          (summable_poly_pow hb hx₀ hx₁).of_norm
        have heq : (∑' m : ℕ, c (m + 1) * (x : ℂ) ^ (m + 1)) =
            ∑' m : ℕ, b (m + 1) * (x : ℂ) ^ (m + 1) := by
          rw [← lambert_eq_tsum_convolution ha hx₀ hx₁]
          exact h x hx₀ hx₁
        simp [sub_mul, hcs.tsum_sub hbs, heq]
      have hdiff_sum : ∀ x : ℝ, 0 < x → x < 1 →
          Summable fun m : ℕ => ‖(c (m + 1) - b (m + 1)) * (x : ℂ) ^ (m + 1)‖ := by
        intro x hx₀ hx₁
        have hcs := summable_poly_pow hc_bound hx₀ hx₁
        have hbs := summable_poly_pow hb hx₀ hx₁
        refine (hcs.add hbs).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
        rw [sub_mul]
        exact norm_sub_le _ _
      have h0 := powerSeries_eq_zero_imp hdiff_sum hdiff (n - 1)
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)] at h0
      exact sub_eq_zero.mp h0
    · intro hcb x hx₀ hx₁
      rw [lambert_eq_tsum_convolution ha hx₀ hx₁]
      refine tsum_congr fun n => ?_
      change c (n + 1) * (x : ℂ) ^ (n + 1) = b (n + 1) * (x : ℂ) ^ (n + 1)
      rw [hcb (n + 1) (Nat.succ_ne_zero n)]
  exact hL.trans hP.symm

/-! ### Part 3: 2-adic dissection of the Gamma quadratic ratio -/

/-- **The Gamma quadratic ratio.** For complex numbers $a$, $b$ and $z$, the Gamma quadratic ratio
is $g(a, b, z) = \dfrac{b}{b - z} \cdot
\dfrac{\Gamma(a - \sqrt{a^2 - b})\, \Gamma(a + \sqrt{a^2 - b})}
{\Gamma(a - \sqrt{a^2 - b + z})\, \Gamma(a + \sqrt{a^2 - b + z})}$, where $\sqrt{\cdot}$ is the
principal complex square root (the value does not depend on the choice of root).

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 23. -/
public noncomputable def gammaQuadraticRatio (a b z : ℂ) : ℂ :=
  b / (b - z) * (Complex.Gamma (a - (a ^ 2 - b) ^ (1 / 2 : ℂ))
      * Complex.Gamma (a + (a ^ 2 - b) ^ (1 / 2 : ℂ)))
    / (Complex.Gamma (a - (a ^ 2 - b + z) ^ (1 / 2 : ℂ))
      * Complex.Gamma (a + (a ^ 2 - b + z) ^ (1 / 2 : ℂ)))

/-- **The Gamma quadratic ratio at $z = 0$.** Let $a$ and $b$ be complex numbers with $b \ne 0$
and $\Gamma(a - \sqrt{a^2 - b})\, \Gamma(a + \sqrt{a^2 - b}) \ne 0$, where $\sqrt{\cdot}$ denotes
the principal complex square root. Then the Gamma quadratic ratio $g$ satisfies $g(a, b, 0) = 1$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 23. -/
public theorem gammaQuadraticRatio_zero_right (a b : ℂ) (hb : b ≠ 0)
    (hΓ : Complex.Gamma (a - (a ^ 2 - b) ^ (1 / 2 : ℂ))
      * Complex.Gamma (a + (a ^ 2 - b) ^ (1 / 2 : ℂ)) ≠ 0) :
    gammaQuadraticRatio a b 0 = 1 := by
  simp only [gammaQuadraticRatio, sub_zero, add_zero]
  rw [div_self hb, one_mul, div_self hΓ]

namespace gammaQuadraticRatioTwoAdicProof

open Complex Filter Topology Asymptotics

private noncomputable def Q (u r₁ r₂ : ℂ) : ℂ :=
  (Gamma (u - r₁) * Gamma (u + r₁)) / (Gamma (u - r₂) * Gamma (u + r₂))

private noncomputable def dupConst (s : ℂ) : ℂ :=
  (2 : ℂ) ^ (1 - 2 * s) * (Real.sqrt Real.pi : ℂ)

private theorem dupConst_ne_zero (s : ℂ) : dupConst s ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.2 (Or.inl two_ne_zero))
    (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos))

private theorem Gamma_two_mul (s : ℂ) :
    Gamma (2 * s) = Gamma s * Gamma (s + 1 / 2) * (dupConst s)⁻¹ := by
  rw [Gamma_mul_Gamma_add_half, mul_assoc (Gamma (2 * s))]
  exact (mul_inv_cancel_right₀ (dupConst_ne_zero s) _).symm

private theorem inv_Gamma_two_mul (s : ℂ) :
    (Gamma (2 * s))⁻¹ = (Gamma s)⁻¹ * (Gamma (s + 1 / 2))⁻¹ * dupConst s := by
  rw [Gamma_two_mul, mul_inv, mul_inv, inv_inv]

private theorem dupConst_mul_dupConst (s r : ℂ) :
    dupConst (s - r) * dupConst (s + r) = dupConst s ^ 2 := by
  have h : (2 : ℂ) ^ (1 - 2 * (s - r)) * (2 : ℂ) ^ (1 - 2 * (s + r)) =
      (2 : ℂ) ^ (1 - 2 * s) * (2 : ℂ) ^ (1 - 2 * s) := by
    rw [← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]
    congr 1
    ring
  unfold dupConst
  linear_combination ((Real.sqrt Real.pi : ℂ)) ^ 2 * h

private theorem Q_two_mul (s r₁ r₂ : ℂ) :
    Q (2 * s) (2 * r₁) (2 * r₂) = Q s r₁ r₂ * Q (s + 1 / 2) r₁ r₂ := by
  have h1 : dupConst (s - r₁) * dupConst (s + r₁) = dupConst (s - r₂) * dupConst (s + r₂) := by
    rw [dupConst_mul_dupConst, dupConst_mul_dupConst]
  have h : (dupConst (s - r₁) * dupConst (s + r₁))⁻¹ *
      (dupConst (s - r₂) * dupConst (s + r₂)) = 1 := by
    rw [h1, inv_mul_cancel₀ (mul_ne_zero (dupConst_ne_zero _) (dupConst_ne_zero _))]
  have e₁ : 2 * s - 2 * r₁ = 2 * (s - r₁) := by ring
  have e₂ : 2 * s + 2 * r₁ = 2 * (s + r₁) := by ring
  have e₃ : 2 * s - 2 * r₂ = 2 * (s - r₂) := by ring
  have e₄ : 2 * s + 2 * r₂ = 2 * (s + r₂) := by ring
  have f₁ : s - r₁ + 1 / 2 = s + 1 / 2 - r₁ := by ring
  have f₂ : s + r₁ + 1 / 2 = s + 1 / 2 + r₁ := by ring
  have f₃ : s - r₂ + 1 / 2 = s + 1 / 2 - r₂ := by ring
  have f₄ : s + r₂ + 1 / 2 = s + 1 / 2 + r₂ := by ring
  unfold Q
  rw [e₁, e₂, e₃, e₄, div_eq_mul_inv (Gamma (2 * _) * _), mul_inv, Gamma_two_mul, Gamma_two_mul,
    inv_Gamma_two_mul, inv_Gamma_two_mul, f₁, f₂, f₃, f₄,
    div_eq_mul_inv (Gamma (s - r₁) * _), div_eq_mul_inv (Gamma (s + 1 / 2 - r₁) * _),
    mul_inv, mul_inv]
  rw [mul_inv] at h
  linear_combination (Gamma (s - r₁) * Gamma (s + 1 / 2 - r₁) * Gamma (s + r₁) *
    Gamma (s + 1 / 2 + r₁) * (Gamma (s - r₂))⁻¹ * (Gamma (s + 1 / 2 - r₂))⁻¹ *
    (Gamma (s + r₂))⁻¹ * (Gamma (s + 1 / 2 + r₂))⁻¹) * h

private theorem Q_eq_mul_prod (a r₁ r₂ : ℂ) (N : ℕ) :
    Q (a + 1) r₁ r₂ = Q (a / 2 ^ N + 1) (r₁ / 2 ^ N) (r₂ / 2 ^ N) *
      ∏ j ∈ Finset.range N, Q (a / 2 ^ (j + 1) + 1 / 2) (r₁ / 2 ^ (j + 1)) (r₂ / 2 ^ (j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h := Q_two_mul (a / 2 ^ (N + 1) + 1 / 2) (r₁ / 2 ^ (N + 1)) (r₂ / 2 ^ (N + 1))
    have e₁ : 2 * (a / 2 ^ (N + 1) + 1 / 2) = a / 2 ^ N + 1 := by rw [pow_succ]; field_simp
    have e₂ : 2 * (r₁ / 2 ^ (N + 1)) = r₁ / 2 ^ N := by rw [pow_succ]; field_simp
    have e₃ : 2 * (r₂ / 2 ^ (N + 1)) = r₂ / 2 ^ N := by rw [pow_succ]; field_simp
    have e₄ : a / 2 ^ (N + 1) + 1 / 2 + 1 / 2 = a / 2 ^ (N + 1) + 1 := by ring
    rw [e₁, e₂, e₃, e₄] at h
    rw [ih, h, Finset.prod_range_succ]
    ring

private theorem ne_neg_natCast_of_re_pos {c : ℂ} (hc : 0 < c.re) : ∀ m : ℕ, c ≠ -m := by
  rintro m rfl
  simp only [neg_re, natCast_re, Left.neg_pos_iff] at hc
  exact lt_irrefl _ (hc.trans_le (Nat.cast_nonneg m))

private theorem isBigO_Q_sub_one (a r₁ r₂ c : ℂ) (hc : 0 < c.re) :
    (fun t : ℂ => Q (a * t + c) (r₁ * t) (r₂ * t) - 1) =O[𝓝 0] id := by
  have hc' := ne_neg_natCast_of_re_pos hc
  have hΓ (b : ℂ) : DifferentiableAt ℂ (fun t : ℂ => Gamma (a * t + c + b * t)) 0 := by
    have h : DifferentiableAt ℂ Gamma (a * 0 + c + b * 0) := by
      simp only [mul_zero, zero_add, add_zero]
      exact differentiableAt_Gamma c hc'
    exact h.comp (0 : ℂ) (by fun_prop)
  have hinv (b : ℂ) : DifferentiableAt ℂ (fun t : ℂ => (Gamma (a * t + c + b * t))⁻¹) 0 :=
    (differentiable_one_div_Gamma _).comp (0 : ℂ) (by fun_prop)
  have hd := (((hΓ (-r₁)).mul (hΓ r₁)).mul ((hinv (-r₂)).mul (hinv r₂))).isBigO_sub
  have h₀ : (Gamma (a * 0 + c + -r₁ * 0) * Gamma (a * 0 + c + r₁ * 0)) *
      ((Gamma (a * 0 + c + -r₂ * 0))⁻¹ * (Gamma (a * 0 + c + r₂ * 0))⁻¹) = 1 := by
    simp only [mul_zero, zero_add, add_zero]
    rw [← mul_inv, ← pow_two]
    exact mul_inv_cancel₀ (pow_ne_zero 2 (Gamma_ne_zero hc'))
  simp only [Pi.mul_apply, h₀, sub_zero] at hd
  refine hd.congr_left fun t => ?_
  simp only [Q, div_eq_mul_inv, mul_inv, neg_mul, ← sub_eq_add_neg]

private theorem Q_eq_tprod (a r₁ r₂ : ℂ) :
    Q (a + 1) r₁ r₂ =
      ∏' j : ℕ, Q (a / 2 ^ (j + 1) + 1 / 2) (r₁ / 2 ^ (j + 1)) (r₂ / 2 ^ (j + 1)) := by
  have hscale (x : ℂ) (n : ℕ) : x / 2 ^ n = x * (1 / 2) ^ n := by
    rw [one_div, inv_pow, div_eq_mul_inv]
  have hgeom : Summable fun j : ℕ => ‖(1 / 2 : ℂ) ^ (j + 1)‖ := by
    simp only [norm_pow, norm_div, norm_one, Complex.norm_ofNat]
    exact summable_geometric_two.comp_injective (add_left_injective 1)
  have hsum : Summable fun j : ℕ =>
      ‖Q (a / 2 ^ (j + 1) + 1 / 2) (r₁ / 2 ^ (j + 1)) (r₂ / 2 ^ (j + 1)) - 1‖ := by
    refine ((isBigO_Q_sub_one a r₁ r₂ (1 / 2) (by norm_num)).comp_summable_norm hgeom).congr
      fun j => ?_
    simp only [hscale]
  have hmul : Multipliable fun j : ℕ =>
      Q (a / 2 ^ (j + 1) + 1 / 2) (r₁ / 2 ^ (j + 1)) (r₂ / 2 ^ (j + 1)) := by
    simpa using multipliable_one_add_of_summable hsum
  have hres : Tendsto (fun N : ℕ => Q (a / 2 ^ N + 1) (r₁ / 2 ^ N) (r₂ / 2 ^ N)) atTop (𝓝 1) := by
    have h₁ := (isBigO_Q_sub_one a r₁ r₂ 1 (by norm_num)).trans_tendsto tendsto_id
    have h₂ : Tendsto (fun N : ℕ => (1 / 2 : ℂ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by norm_num)
    have h₃ := (h₁.comp h₂).add_const 1
    rw [zero_add] at h₃
    refine h₃.congr fun N => ?_
    simp only [Function.comp, sub_add_cancel, hscale]
  have hlim := hres.mul hmul.hasProd.tendsto_prod_nat
  rw [one_mul] at hlim
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun N => Q_eq_mul_prod a r₁ r₂ N) hlim

private theorem cpow_half_sq (w : ℂ) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [cpow_def_of_ne_zero hw, sq, ← exp_add,
      show log w * (1 / 2) + log w * (1 / 2) = log w by ring, exp_log hw]

private theorem gammaQuadraticRatio_eq_Q (a b z r₁ r₂ : ℂ)
    (hb : b ≠ 0) (hz : b - z ≠ 0) (hr₁ : r₁ ^ 2 = a ^ 2 - b) (hr₂ : r₂ ^ 2 = a ^ 2 - b + z) :
    gammaQuadraticRatio a b z = Q (a + 1) r₁ r₂ := by
  have hsq₁ : ((a ^ 2 - b) ^ (1 / 2 : ℂ)) ^ 2 = r₁ ^ 2 := by rw [cpow_half_sq, hr₁]
  have hsq₂ : ((a ^ 2 - b + z) ^ (1 / 2 : ℂ)) ^ 2 = r₂ ^ 2 := by rw [cpow_half_sq, hr₂]
  have hsym (u w₁ w₂ : ℂ) (h : w₁ ^ 2 = w₂ ^ 2) :
      Gamma (u - w₁) * Gamma (u + w₁) = Gamma (u - w₂) * Gamma (u + w₂) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with rfl | rfl
    · rfl
    · rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]
  have hprod₁ : (a - r₁) * (a + r₁) = b := by linear_combination -hr₁
  have hprod₂ : (a - r₂) * (a + r₂) = b - z := by linear_combination -hr₂
  have hne₁_l : a - r₁ ≠ 0 := fun h0 => hb (by rw [← hprod₁, h0, zero_mul])
  have hne₁_r : a + r₁ ≠ 0 := fun h0 => hb (by rw [← hprod₁, h0, mul_zero])
  have hne₂_l : a - r₂ ≠ 0 := fun h0 => hz (by rw [← hprod₂, h0, zero_mul])
  have hne₂_r : a + r₂ ≠ 0 := fun h0 => hz (by rw [← hprod₂, h0, mul_zero])
  have hG₁ : Gamma (a + 1 - r₁) * Gamma (a + 1 + r₁) = b * (Gamma (a - r₁) * Gamma (a + r₁)) := by
    rw [show a + 1 - r₁ = (a - r₁) + 1 by ring, show a + 1 + r₁ = (a + r₁) + 1 by ring,
      Gamma_add_one _ hne₁_l, Gamma_add_one _ hne₁_r]
    linear_combination (Gamma (a - r₁) * Gamma (a + r₁)) * hprod₁
  have hG₂ : Gamma (a + 1 - r₂) * Gamma (a + 1 + r₂) =
      (b - z) * (Gamma (a - r₂) * Gamma (a + r₂)) := by
    rw [show a + 1 - r₂ = (a - r₂) + 1 by ring, show a + 1 + r₂ = (a + r₂) + 1 by ring,
      Gamma_add_one _ hne₂_l, Gamma_add_one _ hne₂_r]
    linear_combination (Gamma (a - r₂) * Gamma (a + r₂)) * hprod₂
  simp only [gammaQuadraticRatio, Q]
  rw [hsym a _ r₁ hsq₁, hsym a _ r₂ hsq₂, hG₁, hG₂, div_mul_eq_mul_div, div_div]

end gammaQuadraticRatioTwoAdicProof

open gammaQuadraticRatioTwoAdicProof in
/-- **$2$-adic dissection of the Gamma quadratic ratio.** Let $a, b, z$ be complex numbers such
that $m^2 + 2am + b \ne 0$ and $m^2 + 2am + b - z \ne 0$ for every integer $m$ that is nonnegative
or of the form $m = -2^j$ with $j \ge 0$ an integer. For $j \ge 0$ put $a_j = a / 2^{j+1} - 1/2$
and $b_j = 1/4 - a / 2^{j+1} + b / 2^{2j+2}$. Then the Gamma quadratic ratio $g$ satisfies
$g(a, b, z) = \prod_{j \ge 0} g(a_j, b_j, z / 2^{2j+2})$.

The source prints the parameters $a / 2^j - 1$ and $1 - a / 2^{j+1} + b / 2^{2j+2}$, which make
the identity false: for $a = 3/10$, $b = -2$, $z = 7/10$ the left side is about $1.6283$ and the
printed product about $6.18 \cdot 10^4$, while the product above matches. The parameters $a_j$,
$b_j$ come from the penultimate line of the source's proof, which writes
$m^2 + 2am + b = 2^{2j+2}(n^2 + 2 a_j n + b_j)$ for $m = (2n - 1) 2^j$. The hypotheses, absent
from the source, exclude the poles of every Gamma factor on both sides and the vanishing of $b$
and $b - z$.

Source: Christophe Vignat and Michael Milgram, *Curious Multisection Identities by
Index Factorization*, Journal of Integer Sequences 27 (2024), Article 24.5.5, Proposition 23
(`jis-2024-24.5.5-prop-23`). -/
public theorem gammaQuadraticRatio_eq_tprod_twoAdic (a b z : ℂ)
    (hb : ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) → (m : ℂ) ^ 2 + 2 * a * m + b ≠ 0)
    (hz : ∀ m : ℤ, (0 ≤ m ∨ ∃ j : ℕ, m = -2 ^ j) → (m : ℂ) ^ 2 + 2 * a * m + b - z ≠ 0) :
    gammaQuadraticRatio a b z
      = ∏' j : ℕ, gammaQuadraticRatio (a / 2 ^ (j + 1) - 1 / 2)
          (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2)) (z / 2 ^ (2 * j + 2)) := by
  let r₁ : ℂ := (a ^ 2 - b) ^ (1 / 2 : ℂ)
  let r₂ : ℂ := (a ^ 2 - b + z) ^ (1 / 2 : ℂ)
  have hb0 : b ≠ 0 := by simpa using hb 0 (Or.inl le_rfl)
  have hz0 : b - z ≠ 0 := by simpa using hz 0 (Or.inl le_rfl)
  rw [gammaQuadraticRatio_eq_Q a b z r₁ r₂ hb0 hz0 (cpow_half_sq _) (cpow_half_sq _),
    Q_eq_tprod a r₁ r₂]
  refine tprod_congr fun j => ?_
  have h2pow : (2 : ℂ) ^ (2 * j + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hbj : 1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2) ≠ 0 := by
    intro h0
    have hmul : (2 : ℂ) ^ (2 * j + 2) * (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2)) = 0 := by
      rw [h0, mul_zero]
    have hident : (2 : ℂ) ^ (2 * j + 2) * (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2)) =
        ((-2 ^ j : ℤ) : ℂ) ^ 2 + 2 * a * ((-2 ^ j : ℤ) : ℂ) + b := by
      push_cast
      have h2a : (2 : ℂ) ^ (2 * j + 2) = 4 * (2 : ℂ) ^ (2 * j) := by rw [pow_add]; ring
      have h2b : (2 : ℂ) ^ (2 * j + 2) = (2 : ℂ) ^ (j + 1) * (2 : ℂ) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      have h2c : (2 : ℂ) ^ (j + 1) = 2 * (2 : ℂ) ^ j := by rw [pow_succ]; ring
      have h2d : (2 : ℂ) ^ (2 * j) = ((2 : ℂ) ^ j) ^ 2 := by rw [mul_comm 2 j, pow_mul]
      field_simp [pow_ne_zero (j + 1) (two_ne_zero : (2 : ℂ) ≠ 0), h2pow]
      rw [h2a, h2c, h2d]
      ring
    rw [hident] at hmul
    exact hb (-2 ^ j) (Or.inr ⟨j, rfl⟩) hmul
  have hzj : 1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2) - z / 2 ^ (2 * j + 2) ≠ 0 := by
    intro h0
    have hmul : (2 : ℂ) ^ (2 * j + 2) *
        (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2) - z / 2 ^ (2 * j + 2)) = 0 := by
      rw [h0, mul_zero]
    have hident : (2 : ℂ) ^ (2 * j + 2) *
        (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2) - z / 2 ^ (2 * j + 2)) =
        ((-2 ^ j : ℤ) : ℂ) ^ 2 + 2 * a * ((-2 ^ j : ℤ) : ℂ) + b - z := by
      push_cast
      have h2a : (2 : ℂ) ^ (2 * j + 2) = 4 * (2 : ℂ) ^ (2 * j) := by rw [pow_add]; ring
      have h2c : (2 : ℂ) ^ (j + 1) = 2 * (2 : ℂ) ^ j := by rw [pow_succ]; ring
      have h2d : (2 : ℂ) ^ (2 * j) = ((2 : ℂ) ^ j) ^ 2 := by rw [mul_comm 2 j, pow_mul]
      field_simp [pow_ne_zero (j + 1) (two_ne_zero : (2 : ℂ) ≠ 0), h2pow]
      rw [h2a, h2c, h2d]
      ring
    rw [hident] at hmul
    exact hz (-2 ^ j) (Or.inr ⟨j, rfl⟩) hmul
  have hsq₁ : (r₁ / 2 ^ (j + 1)) ^ 2 =
      (a / 2 ^ (j + 1) - 1 / 2) ^ 2 - (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2)) := by
    rw [div_pow, cpow_half_sq, show (2 : ℂ) ^ (2 * j + 2) = ((2 : ℂ) ^ (j + 1)) ^ 2 by
      rw [← pow_mul]; congr 1; omega]
    ring
  have hsq₂ : (r₂ / 2 ^ (j + 1)) ^ 2 =
      (a / 2 ^ (j + 1) - 1 / 2) ^ 2 - (1 / 4 - a / 2 ^ (j + 1) + b / 2 ^ (2 * j + 2)) +
        z / 2 ^ (2 * j + 2) := by
    rw [div_pow, cpow_half_sq, show (2 : ℂ) ^ (2 * j + 2) = ((2 : ℂ) ^ (j + 1)) ^ 2 by
      rw [← pow_mul]; congr 1; omega]
    ring
  have hshift : a / 2 ^ (j + 1) - 1 / 2 + 1 = a / 2 ^ (j + 1) + 1 / 2 := by ring
  rw [gammaQuadraticRatio_eq_Q _ _ _ (r₁ / 2 ^ (j + 1)) (r₂ / 2 ^ (j + 1)) hbj hzj hsq₁ hsq₂,
    hshift]

end

end MetaMathlibExt
