/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import MathlibExt.Combinatorics.Enumerative.QBinomialTheorem

@[expose] public section

/-!
# Jacobi triple product identity

The bilateral-series/product identity of Jacobi, as stated in the source below.
This is not supplied by `MetaMathlibExt.QPochhammer.jacobiThetaProduct`, which
only defines the product-side theta function and proves no triple-product
identity, so the full identity is proved here.

The proof takes the limit of a finite identity. For $z \ne 0$ and $0 < |q| < 1$ put $Q = q^2$ and
$w = -zq$. The finite $q$-binomial theorem for $\prod_{j<2N} (1 + x Q^j)$ at $x = -w Q^{-N}$,
divided by $(-w)^N Q^{-N(N+1)/2}$, reads

$$\prod_{j<N} (1 - w Q^j)(1 - w^{-1} Q^{j+1}) =
\sum_{n=-N}^{N} \binom{2N}{N+n}_Q (-1)^n Q^{n(n-1)/2} w^n.$$

The Gaussian binomial coefficients are bounded uniformly in $N$ and $n$, and for each $n$ they tend
to $\prod_{j \ge 1} (1 - Q^j)^{-1}$ as $N \to \infty$, so the identity follows by dominated
convergence. The case $q = 0$ is checked directly.
-/

namespace MetaMathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct

open Filter Finset MathlibExt
open scoped Topology

/-! ### The bilateral series -/

/-- If `‖q‖ < 1`, then `z ^ n * q ^ (n * n)` is summable over the natural numbers for every `z`,
because `‖z * q ^ n‖ ≤ 1 / 2` for all large `n`. -/
private lemma summable_pow_mul_pow_sq (z q : ℂ) (hq : ‖q‖ < 1) :
    Summable fun n : ℕ => z ^ n * q ^ (n * n) := by
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul z).norm
  rw [mul_zero, norm_zero] at hlim
  refine .of_norm_bounded_eventually_nat summable_geometric_two ?_
  filter_upwards [hlim.eventually_le_const one_half_pos] with n hn
  rw [pow_mul, ← mul_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hn n

private lemma summable_int (z q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => z ^ n * q ^ (n * n).toNat) := by
  refine .of_nat_of_neg ?_ ?_
  · exact_mod_cast summable_pow_mul_pow_sq z q hq
  · simp_rw [neg_mul_neg, zpow_neg, ← inv_zpow]
    exact_mod_cast summable_pow_mul_pow_sq z⁻¹ q hq

/-- Triangular number `T(n) = n * (n - 1) / 2` for integers, via exact division. -/
private def jtpTri (n : ℤ) : ℤ := (n * (n - 1)) / 2

private lemma jtpTri_double (m : ℤ) : 2 * jtpTri m = m * (m - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.1 (Int.even_mul_pred_self m))

/-- The hub summand `t(n) = (-1)^n * Q^(T n) * w^n` with zpow. -/
private noncomputable def jtpTheta (Q w : ℂ) (n : ℤ) : ℂ := (-1) ^ n * Q ^ (jtpTri n) * w ^ n

/-- For `q ≠ 0`, the hub summands at `Q = q ^ 2` and `w = -z * q` are the terms
`z ^ n * q ^ (n * n)` of the bilateral series. -/
private lemma jtpTheta_sq (z q : ℂ) (hq : q ≠ 0) (n : ℤ) :
    jtpTheta (q ^ 2) (-z * q) n = z ^ n * q ^ (n * n).toNat := by
  have h : n * n = n + 2 * jtpTri n := by
    rw [jtpTri_double]
    ring
  rw [← zpow_natCast q (n * n).toNat, Int.toNat_of_nonneg (mul_self_nonneg n), h, zpow_add₀ hq,
    zpow_mul, zpow_ofNat, jtpTheta, mul_right_comm, ← mul_zpow, neg_one_mul, neg_mul, neg_neg,
    mul_zpow, mul_assoc]

/-- For `Q ≠ 0` and `‖Q‖ < 1`, the hub summands are absolutely summable for every `w`: with a square
root `q` of `Q`, they are the terms of the bilateral series at `z = -w / q`. -/
private lemma jtpTheta_summable_norm (Q w : ℂ) (hQ : Q ≠ 0) (hq : ‖Q‖ < 1) :
    Summable (fun n : ℤ => ‖jtpTheta Q w n‖) := by
  obtain ⟨q, rfl⟩ : ∃ q, q ^ 2 = Q := ⟨_, Complex.cpow_nat_inv_pow Q two_ne_zero⟩
  have hq0 : q ≠ 0 := ne_zero_pow two_ne_zero hQ
  rw [norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg q) two_ne_zero] at hq
  simpa only [← jtpTheta_sq _ q hq0, neg_div, neg_neg, div_mul_cancel₀ w hq0] using
    (summable_int (-w / q) q hq).norm

/-! ### The product factors -/

/-- The hub product family `h(m)`. -/
private noncomputable def jtpHub (Q w : ℂ) (m : ℕ) : ℂ :=
  (1 - Q ^ (m + 1)) * (1 - w * Q ^ m) * (1 - w⁻¹ * Q ^ (m + 1))

private lemma jtpHub_u1 (Q w : ℂ) (hq : ‖Q‖ < 1) :
    Multipliable (fun m : ℕ => (1 : ℂ) - w * Q ^ m) :=
  multipliable_one_sub_of_summable <| by
    simpa only [norm_mul] using (summable_norm_geometric_of_norm_lt_one hq).mul_left ‖w‖

private lemma jtpHub_u2 (Q w : ℂ) (hq : ‖Q‖ < 1) :
    Multipliable (fun m : ℕ => (1 : ℂ) - w⁻¹ * Q ^ (m + 1)) := by
  simpa only [pow_succ', mul_assoc] using jtpHub_u1 Q (w⁻¹ * Q) hq

/-! ### The finite triple product -/

/-- For `Q ≠ 0` and `w ≠ 0`, consecutive hub summands satisfy `t(n + 1) = t(n) * (-w * Q ^ n)`. -/
private lemma jtpTheta_add_one (Q w : ℂ) (hQ : Q ≠ 0) (hw : w ≠ 0) (n : ℤ) :
    jtpTheta Q w (n + 1) = jtpTheta Q w n * (-w * Q ^ n) := by
  have h : jtpTri (n + 1) = jtpTri n + n := by
    linarith [jtpTri_double n, jtpTri_double (n + 1)]
  rw [jtpTheta, h, zpow_add₀ hQ, zpow_add_one₀ hw, zpow_add_one₀ (neg_ne_zero.2 one_ne_zero),
    jtpTheta]
  ring

/-- The sum side of the `q`-binomial theorem at `x = -w * (Q ^ N)⁻¹`, for `Q ≠ 0` and `w ≠ 0`: the
factor `x ^ k * Q ^ (k choose 2)` of its `k`-th term, multiplied by `t(-N)`, is `t(k - N)`. -/
private lemma jtpTheta_sub (Q w : ℂ) (hQ : Q ≠ 0) (hw : w ≠ 0) (N k : ℕ) :
    jtpTheta Q w ((k : ℤ) - N) = jtpTheta Q w (-N) * ((-w * (Q ^ N)⁻¹) ^ k * Q ^ k.choose 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, add_sub_right_comm, jtpTheta_add_one Q w hQ hw, ih, zpow_sub₀ hQ,
      zpow_natCast, zpow_natCast, Nat.choose_succ_succ' k 1, Nat.choose_one_right]
    ring

/-- The product side of the `q`-binomial theorem at `x = -w * (Q ^ N)⁻¹`, for `Q ≠ 0` and `w ≠ 0`:
the product of `1 + x * Q ^ j` over `j < 2 * N`, multiplied by `t(-N)`, is the product of
`(1 - w * Q ^ j) * (1 - w⁻¹ * Q ^ (j + 1))` over `j < N`. -/
private lemma jtpTheta_neg_mul_prod (Q w : ℂ) (hQ : Q ≠ 0) (hw : w ≠ 0) (N : ℕ) :
    jtpTheta Q w (-N) * ∏ j ∈ range (2 * N), (1 + -w * (Q ^ N)⁻¹ * Q ^ j) =
      ∏ j ∈ range N, ((1 - w * Q ^ j) * (1 - w⁻¹ * Q ^ (j + 1))) := by
  induction N with
  | zero => simp [jtpTheta, jtpTri]
  | succ N ih =>
    have h (j : ℕ) : 1 + -w * (Q ^ (N + 1))⁻¹ * Q ^ (j + 1) = 1 + -w * (Q ^ N)⁻¹ * Q ^ j := by
      field_simp
      ring
    have h1 := jtpTheta_add_one Q w hQ hw (-(N + 1 : ℕ))
    rw [zpow_neg, zpow_natCast, Nat.cast_succ, neg_add, neg_add_cancel_right] at h1
    rw [mul_add_one, prod_range_succ, prod_range_succ', prod_range_succ, ← ih, h1,
      prod_congr rfl fun j _ => h j, Nat.cast_succ, neg_add]
    field_simp
    ring

/-- The truncated summand `f_N(n)`: the hub summand `t(n)` times the Gaussian binomial coefficient
of `2 * N` over `N + n`, which vanishes for `n > N`, and `0` for `n < -N`. -/
private noncomputable def jtpFin (Q w : ℂ) (N : ℕ) (n : ℤ) : ℂ :=
  if -(N : ℤ) ≤ n then gaussBinom Q (2 * N) (n + N).toNat * jtpTheta Q w n else 0

/-- The finite Jacobi triple product, for `Q ≠ 0` and `w ≠ 0`: the truncated summands `f_N(n)` sum
to the product of `(1 - w * Q ^ j) * (1 - w⁻¹ * Q ^ (j + 1))` over `j < N`. -/
private lemma jtpFin_hasSum (Q w : ℂ) (hQ : Q ≠ 0) (hw : w ≠ 0) (N : ℕ) :
    HasSum (jtpFin Q w N) (∏ j ∈ range N, ((1 - w * Q ^ j) * (1 - w⁻¹ * Q ^ (j + 1)))) := by
  have hinj : Function.Injective fun k : ℕ => (k : ℤ) - N := fun a b h => by simpa using h
  have hsupp (n : ℤ) (hn : n ∉ Set.range fun k : ℕ => (k : ℤ) - N) : jtpFin Q w N n = 0 :=
    ite_eq_right fun h => hn ⟨(n + N).toNat, by dsimp only; omega⟩
  rw [← hinj.hasSum_iff hsupp, ← jtpTheta_neg_mul_prod Q w hQ hw,
    prod_one_add_mul_pow_eq_sum_gaussBinom, mul_sum]
  refine (hasSum_sum_of_ne_finset_zero fun k hk => ?_).congr_fun fun k => ?_
  · rw [gaussBinom_eq_zero_of_lt _ _ _ (by simpa using hk), mul_zero, mul_zero]
  · rw [Function.comp_apply, jtpFin, ite_eq_left (by omega), sub_add_cancel, Int.toNat_natCast,
      jtpTheta_sub Q w hQ hw]
    ring

/-! ### The limit -/

/-- The infinite q-Pochhammer value `P∞`. -/
private noncomputable def jtpPochInf (Q : ℂ) : ℂ :=
  ∏' j : ℕ, ((1 : ℂ) - Q ^ (j + 1))

private lemma jtpPoch_multipliable (Q : ℂ) (hq : ‖Q‖ < 1) :
    Multipliable (fun j : ℕ => (1 : ℂ) - Q ^ (j + 1)) := by
  simpa only [pow_succ'] using jtpHub_u1 Q Q hq

private lemma jtpPoch_tendsto (Q : ℂ) (hq : ‖Q‖ < 1) :
    Tendsto (qPochFin Q) atTop (𝓝 (jtpPochInf Q)) :=
  (jtpPoch_multipliable Q hq).tendsto_prod_tprod_nat

private lemma jtpPoch_factor_ne_zero (Q : ℂ) (hq : ‖Q‖ < 1) (j : ℕ) :
    (1 : ℂ) - Q ^ (j + 1) ≠ 0 :=
  sub_ne_zero.2 <| ne_of_apply_ne norm <| by
    simpa using (pow_lt_one₀ (norm_nonneg Q) hq j.succ_ne_zero).ne'

private lemma jtpPochInf_ne_zero (Q : ℂ) (hq : ‖Q‖ < 1) : jtpPochInf Q ≠ 0 := by
  simpa only [jtpPochInf, sub_eq_add_neg] using
    tprod_one_add_ne_zero_of_summable (f := fun j : ℕ => -Q ^ (j + 1))
      (fun j => by simpa only [sub_eq_add_neg] using jtpPoch_factor_ne_zero Q hq j)
      (by simpa only [norm_neg] using
        (summable_nat_add_iff 1).2 (summable_norm_geometric_of_norm_lt_one hq))

/-- For `‖Q‖ < 1` and `k ≤ M`, the Gaussian binomial coefficient of `M` over `k` as a quotient of
finite q-Pochhammer symbols. -/
private lemma jtpGauss_eq (Q : ℂ) (hq : ‖Q‖ < 1) {M k : ℕ} (hk : k ≤ M) :
    gaussBinom Q M k = qPochFin Q M * ((qPochFin Q k)⁻¹ * (qPochFin Q (M - k))⁻¹) := by
  have h (m : ℕ) : qPochFin Q m ≠ 0 := prod_ne_zero_iff.2 fun j _ => jtpPoch_factor_ne_zero Q hq j
  rw [← gaussBinom_mul_qPochFin_mul_qPochFin Q M k hk]
  field_simp [h k, h (M - k)]

/-- For `‖Q‖ < 1`, the Gaussian binomial coefficients at `Q` are uniformly bounded. -/
private lemma jtpGauss_norm_le (Q : ℂ) (hq : ‖Q‖ < 1) :
    ∃ B : ℝ, ∀ M k : ℕ, ‖gaussBinom Q M k‖ ≤ B := by
  have h := jtpPoch_tendsto Q hq
  obtain ⟨C, hC⟩ := h.norm.bddAbove_range
  obtain ⟨D, hD⟩ := (h.inv₀ (jtpPochInf_ne_zero Q hq)).norm.bddAbove_range
  have hC0 := (norm_nonneg _).trans (hC ⟨0, rfl⟩)
  have hD0 := (norm_nonneg _).trans (hD ⟨0, rfl⟩)
  refine ⟨C * (D * D), fun M k => ?_⟩
  rcases le_or_gt k M with hk | hk
  · rw [jtpGauss_eq Q hq hk, norm_mul, norm_mul]
    gcongr
    exacts [hC ⟨M, rfl⟩, hD ⟨k, rfl⟩, hD ⟨M - k, rfl⟩]
  · rw [gaussBinom_eq_zero_of_lt Q M k hk, norm_zero]
    positivity

/-- For `Q ≠ 0` and `‖Q‖ < 1`, as `N → ∞` the sums over `n` of the truncated summands `f_N(n)` tend
to `P∞⁻¹` times the sum of the hub summands `t(n)`. -/
private lemma jtpTannery (Q w : ℂ) (hQ : Q ≠ 0) (hq : ‖Q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' n : ℤ, jtpFin Q w N n) atTop
      (𝓝 ((jtpPochInf Q)⁻¹ * ∑' n : ℤ, jtpTheta Q w n)) := by
  obtain ⟨B, hB⟩ := jtpGauss_norm_le Q hq
  rw [← tsum_mul_left]
  refine tendsto_tsum_of_dominated_convergence ((jtpTheta_summable_norm Q w hQ hq).mul_left B)
    (fun n => ?_) (.of_forall fun N n => ?_)
  · have hne := jtpPochInf_ne_zero Q hq
    have hlim (f : ℕ → ℕ) (hf : ∀ N, N - n.natAbs ≤ f N) :
        Tendsto (fun N => qPochFin Q (f N)) atTop (𝓝 (jtpPochInf Q)) :=
      (jtpPoch_tendsto Q hq).comp (tendsto_atTop_mono hf (tendsto_sub_atTop_nat _))
    have h := (hlim (fun N => 2 * N) fun N => by omega).mul
      (((hlim (fun N => (n + N).toNat) fun N => by omega).inv₀ hne).mul
        ((hlim (fun N => 2 * N - (n + N).toNat) fun N => by omega).inv₀ hne))
    rw [mul_inv_cancel_left₀ hne] at h
    refine (h.mul_const (jtpTheta Q w n)).congr' ?_
    filter_upwards [eventually_ge_atTop n.natAbs] with N hN
    rw [jtpFin, ite_eq_left (by omega), jtpGauss_eq Q hq (by omega)]
  · rw [jtpFin]
    split_ifs
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB _ _) (norm_nonneg _)
    · rw [norm_zero]
      exact mul_nonneg ((norm_nonneg _).trans (hB 0 0)) (norm_nonneg _)

/-- The Jacobi triple product in the variables `Q` and `w`: for `Q ≠ 0`, `w ≠ 0` and `‖Q‖ < 1`, the
hub summands `t(n)` sum to the infinite product of the factors `h(m)`. -/
private lemma jtpHub_hasSum (Q w : ℂ) (hQ : Q ≠ 0) (hw : w ≠ 0) (hq : ‖Q‖ < 1) :
    HasSum (jtpTheta Q w) (∏' m : ℕ, jtpHub Q w m) := by
  have hu := (jtpHub_u1 Q w hq).mul (jtpHub_u2 Q w hq)
  have huniq := tendsto_nhds_unique hu.tendsto_prod_tprod_nat
    ((jtpTannery Q w hQ hq).congr fun N => (jtpFin_hasSum Q w hQ hw N).tsum_eq)
  have hprod : ∏' m : ℕ, jtpHub Q w m = ∑' n : ℤ, jtpTheta Q w n := by
    simp only [jtpHub, mul_assoc]
    rw [(jtpPoch_multipliable Q hq).tprod_mul hu, huniq]
    exact mul_inv_cancel_left₀ (jtpPochInf_ne_zero Q hq) _
  exact hprod ▸ (jtpTheta_summable_norm Q w hQ hq).of_norm.hasSum

/-- **Jacobi triple product identity.** For complex numbers $z \ne 0$ and $q$ with $|q| < 1$,
the bilateral series $\sum_{n \in \mathbb{Z}} z^n q^{n^2}$ is summable, the family of factors
$(1 - q^{2n+2})(1 + z q^{2n+1})(1 + z^{-1} q^{2n+1})$, $n \ge 0$, is multipliable, and

$$\sum_{n \in \mathbb{Z}} z^n q^{n^2} =
\prod_{n \ge 0} (1 - q^{2n+2})(1 + z q^{2n+1})(1 + z^{-1} q^{2n+1}).$$

Proves `Wanted` entry `jacobi_triple_product`.

Source: Aritram Dhar, Avi Mukhopadhyay, and Rishabh Sarma, "Generalization of
the Extended Minimal Excludant of Andrews and Newman," Journal of Integer
Sequences 26 (2023), Article 23.3.7, theorem at source lines 455-458 of
`https://cs.uwaterloo.ca/journals/JIS/VOL26/Sarma/sarma5.tex`.
-/
theorem jacobi_triple_product (z q : ℂ) (hz : z ≠ 0) (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => z ^ n * q ^ (n * n).toNat) ∧
    Multipliable (fun n : ℕ =>
      (1 - q ^ (2 * n + 2)) * (1 + z * q ^ (2 * n + 1)) *
        (1 + z⁻¹ * q ^ (2 * n + 1))) ∧
    (∑' n : ℤ, z ^ n * q ^ (n * n).toNat) =
      ∏' n : ℕ, (1 - q ^ (2 * n + 2)) * (1 + z * q ^ (2 * n + 1)) *
        (1 + z⁻¹ * q ^ (2 * n + 1)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  refine ⟨summable_int z q hq, (((jtpHub_u1 _ (q ^ 2) hq2).mul (jtpHub_u1 _ (-(z * q)) hq2)).mul
    (jtpHub_u1 _ (-(z⁻¹ * q)) hq2)).congr fun n => by ring, ?_⟩
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [tsum_eq_single 0 fun n hn => by
      rw [zero_pow (by simpa using mul_self_pos.2 hn), mul_zero]]
    simp
  have hprod (n : ℕ) : jtpHub (q ^ 2) (-z * q) n = (1 - q ^ (2 * n + 2)) *
      (1 + z * q ^ (2 * n + 1)) * (1 + z⁻¹ * q ^ (2 * n + 1)) := by
    rw [jtpHub]
    field_simp
    ring
  simpa only [jtpTheta_sq z q hq0, hprod] using (jtpHub_hasSum (q ^ 2) (-z * q)
    (pow_ne_zero 2 hq0) (mul_ne_zero (neg_ne_zero.2 hz) hq0) hq2).tsum_eq

end MetaMathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct
