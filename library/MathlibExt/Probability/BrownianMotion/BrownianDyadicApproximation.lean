/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.BrownianMotion.BrownianDyadicControl
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The dyadic limit of the coordinate process

For `t ∈ [-N, N]` let `t_n` be the largest grid point of level `n` (mesh `256⁻ⁿ`) not exceeding
`t`. On the almost sure event of `BrownianDyadicControl`, a chaining argument shows that
`B(t_n)` is Cauchy. Its limit `brownianDyadicLimit N t ω` satisfies
`|L(s) - L(t)| ≤ 513 · 2⁻ⁿ` whenever `|s - t| < 256⁻ⁿ` and `n` is large, so it is continuous
on `[-N, N]`. This is the deterministic half of the Kolmogorov–Chentsov argument; the exponents
give local Hölder continuity of order `1/8`.

## Main definitions

* `StatMech.SLE.brownianDyadicApproxPoint N n t`: the grid point `t_n`.
* `StatMech.SLE.brownianDyadicLimit N t ω`: `lim_n B(t_n)(ω)` (`limUnder`, junk off the good
  event).

## Main results

* `StatMech.SLE.edist_brownianDyadicLimit_le`: the modulus bound `513 · 2⁻ⁿ`.
* `StatMech.SLE.continuousOn_brownianDyadicLimit`: on the good event, the limit is continuous on
  `[-N, N]`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace StatMech.SLE

/-- The index `⌊(t + N) 256ⁿ⌋` of the grid point of level `n` just below `t`. -/
noncomputable def brownianDyadicApproxIndex (N n : Nat) (t : Real) : Nat :=
  Nat.floor ((t + N) * brownianDyadicDenominator n)

/-- The largest grid point of level `n` (on `[-N, N]`) not exceeding `t`. -/
noncomputable def brownianDyadicApproxPoint (N n : Nat) (t : Real) : Real :=
  brownianDyadicPoint N n (brownianDyadicApproxIndex N n t)

@[simp]
theorem brownianDyadicDenominator_succ (n : Nat) :
    brownianDyadicDenominator (n + 1) =
      brownianDyadicDenominator n * 256 := by
  simp [brownianDyadicDenominator, pow_succ]

private theorem dyadicDenominator_cast_pos (n : Nat) :
    (0 : Real) < brownianDyadicDenominator n := by
  exact_mod_cast brownianDyadicDenominator_pos n

private theorem scaledTime_nonneg {N : Nat} {t : Real} (n : Nat) (htLower : -(N : Real) ≤ t) :
    0 ≤ (t + N) * brownianDyadicDenominator n :=
  mul_nonneg (neg_le_iff_add_nonneg.mp htLower) (dyadicDenominator_cast_pos n).le

theorem brownianDyadicApproxIndex_le (N n : Nat) {t : Real}
    (htLower : -(N : Real) ≤ t) (htUpper : t ≤ N) :
    brownianDyadicApproxIndex N n t ≤
      2 * N * brownianDyadicDenominator n := by
  rw [← Nat.cast_le (α := Real)]
  refine (Nat.floor_le (scaledTime_nonneg n htLower)).trans ?_
  push_cast
  rw [two_mul]
  gcongr

theorem brownianDyadicApproxPoint_le (N n : Nat) {t : Real}
    (htLower : -(N : Real) ≤ t) :
    brownianDyadicApproxPoint N n t ≤ t := by
  have h := (div_le_iff₀ (dyadicDenominator_cast_pos n)).2
    (Nat.floor_le (scaledTime_nonneg n htLower))
  unfold brownianDyadicApproxPoint brownianDyadicPoint brownianDyadicApproxIndex
  linarith

theorem brownianDyadicApproxPoint_lt_add_mesh (N n : Nat) (t : Real) :
    t < brownianDyadicApproxPoint N n t +
      ((brownianDyadicDenominator n : Nat) : Real)⁻¹ := by
  have h := (lt_div_iff₀ (dyadicDenominator_cast_pos n)).2
    (Nat.lt_floor_add_one ((t + N) * brownianDyadicDenominator n))
  rw [add_div, one_div] at h
  unfold brownianDyadicApproxPoint brownianDyadicPoint brownianDyadicApproxIndex
  linarith

theorem dist_brownianDyadicApproxPoint_lt_mesh (N n : Nat) {t : Real}
    (htLower : -(N : Real) ≤ t) :
    dist (brownianDyadicApproxPoint N n t) t <
      ((brownianDyadicDenominator n : Nat) : Real)⁻¹ := by
  rw [Real.dist_eq, abs_of_nonpos
    (sub_nonpos.mpr (brownianDyadicApproxPoint_le N n htLower))]
  linarith [brownianDyadicApproxPoint_lt_add_mesh N n t]

theorem brownianDyadicApproxIndex_mono (N n : Nat) {s t : Real}
    (hst : s ≤ t) :
    brownianDyadicApproxIndex N n s ≤ brownianDyadicApproxIndex N n t := by
  unfold brownianDyadicApproxIndex
  apply Nat.floor_mono
  gcongr

/-- Points closer than one mesh have approximation indices differing by at most one. -/
theorem brownianDyadicApproxIndex_lt_add_two (N n : Nat) {s t : Real}
    (hsLower : -(N : Real) ≤ s) (hst : s ≤ t)
    (hclose : t - s < ((brownianDyadicDenominator n : Nat) : Real)⁻¹) :
    brownianDyadicApproxIndex N n t <
      brownianDyadicApproxIndex N n s + 2 := by
  have hsFloor := Nat.lt_floor_add_one ((s + N) * brownianDyadicDenominator n)
  rw [← one_div, lt_div_iff₀ (dyadicDenominator_cast_pos n)] at hclose
  unfold brownianDyadicApproxIndex
  rw [Nat.floor_lt (scaledTime_nonneg n (hsLower.trans hst))]
  push_cast
  linarith only [hsFloor, hclose]

/-- Refining the level by one multiplies the approximation index by at least `256`. -/
theorem brownianDyadicApproxIndex_mul_le_succ (N n : Nat) {t : Real}
    (htLower : -(N : Real) ≤ t) :
    brownianDyadicApproxIndex N n t * 256 ≤
      brownianDyadicApproxIndex N (n + 1) t := by
  refine Nat.le_floor ?_
  rw [brownianDyadicDenominator_succ]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (scaledTime_nonneg n htLower)) (by norm_num)

/-- Refining the level by one multiplies the approximation index by less than `256` plus one
mesh. -/
theorem brownianDyadicApproxIndex_succ_lt (N n : Nat) {t : Real}
    (htLower : -(N : Real) ≤ t) :
    brownianDyadicApproxIndex N (n + 1) t <
      (brownianDyadicApproxIndex N n t + 1) * 256 := by
  refine (Nat.floor_lt (scaledTime_nonneg (n + 1) htLower)).2 ?_
  rw [brownianDyadicDenominator_succ]
  push_cast
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) (by norm_num)

/-- Grid points of level `n` are grid points of level `n + 1`. -/
theorem brownianDyadicPoint_succ_mul (N n k : Nat) :
    brownianDyadicPoint N (n + 1) (k * 256) =
      brownianDyadicPoint N n k := by
  have hdenom : Ne ((brownianDyadicDenominator n : Nat) : Real) 0 := by
    exact_mod_cast (brownianDyadicDenominator_pos n).ne'
  unfold brownianDyadicPoint
  rw [brownianDyadicDenominator_succ]
  push_cast
  field_simp

/-- On the good event, consecutive approximations `B(t_n)`, `B(t_{n+1})` differ by at most
`256 · 2^{-(n+1)}`. -/
theorem edist_brownianCoordinateProcess_approxPoint_succ_le
    (omega : Real → Real) (N n : Nat) {t : Real}
    (htLower : -(N : Real) ≤ t) (htUpper : t ≤ N)
    (hedge : ∀ k ∈ Finset.range
        (2 * N * brownianDyadicDenominator (n + 1)),
      edist
        (brownianCoordinateProcess (brownianDyadicPoint N (n + 1) k) omega)
        (brownianCoordinateProcess (brownianDyadicPoint N (n + 1) (k + 1)) omega) <
          brownianDyadicThreshold (n + 1)) :
    edist
        (brownianCoordinateProcess (brownianDyadicApproxPoint N n t) omega)
        (brownianCoordinateProcess (brownianDyadicApproxPoint N (n + 1) t) omega) ≤
      (256 : ENNReal) * brownianDyadicThreshold (n + 1) := by
  have hchain := edist_brownianCoordinateProcess_dyadicPoint_le omega N (n + 1) _ _ hedge
    (brownianDyadicApproxIndex_mul_le_succ N n htLower)
    (brownianDyadicApproxIndex_le N (n + 1) htLower htUpper)
  rw [brownianDyadicPoint_succ_mul] at hchain
  refine hchain.trans ?_
  gcongr
  norm_cast
  have hgap := brownianDyadicApproxIndex_succ_lt N n htLower
  omega

/-- On the good event, approximations of `s ≤ t` with `t - s < 256⁻ⁿ` differ by at most `2⁻ⁿ`. -/
theorem edist_brownianCoordinateProcess_approxPoint_le_of_le
    (omega : Real → Real) (N n : Nat) {s t : Real}
    (hsLower : -(N : Real) ≤ s) (htUpper : t ≤ N)
    (hst : s ≤ t)
    (hclose : t - s < ((brownianDyadicDenominator n : Nat) : Real)⁻¹)
    (hedge : ∀ k ∈ Finset.range
        (2 * N * brownianDyadicDenominator n),
      edist
        (brownianCoordinateProcess (brownianDyadicPoint N n k) omega)
        (brownianCoordinateProcess (brownianDyadicPoint N n (k + 1)) omega) <
          brownianDyadicThreshold n) :
    edist
        (brownianCoordinateProcess (brownianDyadicApproxPoint N n s) omega)
        (brownianCoordinateProcess (brownianDyadicApproxPoint N n t) omega) ≤
      brownianDyadicThreshold n := by
  have hchain := edist_brownianCoordinateProcess_dyadicPoint_le omega N n _ _ hedge
    (brownianDyadicApproxIndex_mono N n hst)
    (brownianDyadicApproxIndex_le N n (hsLower.trans hst) htUpper)
  refine hchain.trans (mul_le_of_le_one_left' ?_)
  norm_cast
  have hgap := brownianDyadicApproxIndex_lt_add_two N n hsLower hst hclose
  omega

/-- On the good event, approximations of `s, t` with `|s - t| < 256⁻ⁿ` differ by at most `2⁻ⁿ`. -/
theorem edist_brownianCoordinateProcess_approxPoint_le
    (omega : Real → Real) (N n : Nat) {s t : Real}
    (hsLower : -(N : Real) ≤ s) (hsUpper : s ≤ N)
    (htLower : -(N : Real) ≤ t) (htUpper : t ≤ N)
    (hclose : dist s t <
      ((brownianDyadicDenominator n : Nat) : Real)⁻¹)
    (hedge : ∀ k ∈ Finset.range
        (2 * N * brownianDyadicDenominator n),
      edist
        (brownianCoordinateProcess (brownianDyadicPoint N n k) omega)
        (brownianCoordinateProcess (brownianDyadicPoint N n (k + 1)) omega) <
          brownianDyadicThreshold n) :
    edist
        (brownianCoordinateProcess (brownianDyadicApproxPoint N n s) omega)
        (brownianCoordinateProcess (brownianDyadicApproxPoint N n t) omega) ≤
      brownianDyadicThreshold n := by
  rcases le_total s t with hst | hts
  · refine edist_brownianCoordinateProcess_approxPoint_le_of_le
      omega N n hsLower htUpper hst ?_ hedge
    simpa [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst)] using hclose
  · rw [edist_comm]
    refine edist_brownianCoordinateProcess_approxPoint_le_of_le
      omega N n htLower hsUpper hts ?_ hedge
    simpa [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)] using hclose

private theorem tsum_scaledThreshold (n : Nat) :
    ∑' m : Nat, (256 : ENNReal) * brownianDyadicThreshold (m + n + 1) =
      256 * brownianDyadicThreshold n := by
  simp_rw [brownianDyadicThreshold, Nat.add_assoc, pow_add _ _ (n + 1)]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
    pow_succ', ← mul_assoc 2, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- On the good event, `n ↦ B(t_n)(ω)` is Cauchy. -/
theorem cauchySeq_brownianCoordinateProcess_brownianDyadicApproxPoint
    (omega : Real → Real) (N : Nat) {t : Real}
    (htLower : -(N : Real) ≤ t) (htUpper : t ≤ N)
    (hgood : ∀ᶠ n in atTop,
      ∀ k ∈ Finset.range (2 * N * brownianDyadicDenominator n),
        edist (brownianCoordinateProcess (brownianDyadicPoint N n k) omega)
          (brownianCoordinateProcess (brownianDyadicPoint N n (k + 1)) omega) <
            brownianDyadicThreshold n) :
    CauchySeq (fun n =>
      brownianCoordinateProcess (brownianDyadicApproxPoint N n t) omega) := by
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 hgood
  rw [← cauchySeq_shift n0]
  refine cauchySeq_of_edist_le_of_tsum_ne_top
    (fun m => (256 : ENNReal) * brownianDyadicThreshold (m + n0 + 1)) ?_ ?_
  · intro m
    rw [Nat.succ_add]
    exact edist_brownianCoordinateProcess_approxPoint_succ_le
      omega N (m + n0) htLower htUpper (hn0 _ (by omega))
  · rw [tsum_scaledThreshold]
    exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero))

/-- The dyadic limit `lim_n B(t_n)(ω)` (defined by `limUnder`; meaningful on the good event). -/
noncomputable def brownianDyadicLimit (N : Nat) (t : Real)
    (omega : Real → Real) : Real :=
  limUnder atTop (fun n =>
    brownianCoordinateProcess (brownianDyadicApproxPoint N n t) omega)

/-- On the good event, `B(t_n)(ω)` converges to `brownianDyadicLimit N t ω`. -/
theorem tendsto_brownianCoordinateProcess_brownianDyadicApproxPoint
    (omega : Real → Real) (N : Nat) {t : Real}
    (htLower : -(N : Real) ≤ t) (htUpper : t ≤ N)
    (hgood : ∀ᶠ n in atTop,
      ∀ k ∈ Finset.range (2 * N * brownianDyadicDenominator n),
        edist (brownianCoordinateProcess (brownianDyadicPoint N n k) omega)
          (brownianCoordinateProcess (brownianDyadicPoint N n (k + 1)) omega) <
            brownianDyadicThreshold n) :
    Tendsto (fun n =>
      brownianCoordinateProcess (brownianDyadicApproxPoint N n t) omega)
      atTop (nhds (brownianDyadicLimit N t omega)) := by
  exact (cauchySeq_brownianCoordinateProcess_brownianDyadicApproxPoint
    omega N htLower htUpper hgood).tendsto_limUnder

/-- Rate of convergence of the dyadic approximation: at most `256 · 2⁻ⁿ`. -/
theorem edist_brownianCoordinateProcess_approxPoint_limit_le
    (omega : Real → Real) (N n : Nat) {t : Real}
    (htLower : -(N : Real) ≤ t) (htUpper : t ≤ N)
    (hgoodFrom : ∀ m, n ≤ m ->
      ∀ k ∈ Finset.range (2 * N * brownianDyadicDenominator m),
        edist (brownianCoordinateProcess (brownianDyadicPoint N m k) omega)
          (brownianCoordinateProcess (brownianDyadicPoint N m (k + 1)) omega) <
            brownianDyadicThreshold m) :
    edist
        (brownianCoordinateProcess (brownianDyadicApproxPoint N n t) omega)
        (brownianDyadicLimit N t omega) ≤
      (256 : ENNReal) * brownianDyadicThreshold n := by
  have hg := (tendsto_brownianCoordinateProcess_brownianDyadicApproxPoint omega N htLower htUpper
    ((eventually_ge_atTop n).mono hgoodFrom)).comp (tendsto_add_atTop_nat n)
  have hbound := edist_le_tsum_of_edist_le_of_tendsto₀
    (fun m => (256 : ENNReal) * brownianDyadicThreshold (m + n + 1)) (fun m => ?_) hg
  · simpa only [Function.comp_apply, zero_add, tsum_scaledThreshold] using hbound
  · simp only [Function.comp_apply, Nat.succ_add]
    exact edist_brownianCoordinateProcess_approxPoint_succ_le
      omega N (m + n) htLower htUpper (hgoodFrom _ (by omega))

/-- Modulus of continuity of the dyadic limit: `|L(s) - L(t)| ≤ 513 · 2⁻ⁿ` when
`|s - t| < 256⁻ⁿ`. -/
theorem edist_brownianDyadicLimit_le
    (omega : Real → Real) (N n : Nat) {s t : Real}
    (hsLower : -(N : Real) ≤ s) (hsUpper : s ≤ N)
    (htLower : -(N : Real) ≤ t) (htUpper : t ≤ N)
    (hclose : dist s t <
      ((brownianDyadicDenominator n : Nat) : Real)⁻¹)
    (hgoodFrom : ∀ m, n ≤ m ->
      ∀ k ∈ Finset.range (2 * N * brownianDyadicDenominator m),
        edist (brownianCoordinateProcess (brownianDyadicPoint N m k) omega)
          (brownianCoordinateProcess (brownianDyadicPoint N m (k + 1)) omega) <
            brownianDyadicThreshold m) :
    edist (brownianDyadicLimit N s omega) (brownianDyadicLimit N t omega) ≤
      (513 : ENNReal) * brownianDyadicThreshold n := by
  have hs := edist_brownianCoordinateProcess_approxPoint_limit_le
    omega N n hsLower hsUpper hgoodFrom
  have ht := edist_brownianCoordinateProcess_approxPoint_limit_le
    omega N n htLower htUpper hgoodFrom
  have hmiddle := edist_brownianCoordinateProcess_approxPoint_le omega N n
    hsLower hsUpper htLower htUpper hclose (hgoodFrom n le_rfl)
  rw [edist_comm] at hs
  refine (edist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hs hmiddle) ht).trans_eq ?_)
  ring

/-- On the good event, the dyadic limit is continuous on `[-N, N]`. -/
theorem continuousOn_brownianDyadicLimit
    (omega : Real → Real) (N : Nat)
    (hgood : ∀ᶠ n in atTop,
      ∀ k ∈ Finset.range (2 * N * brownianDyadicDenominator n),
        edist (brownianCoordinateProcess (brownianDyadicPoint N n k) omega)
          (brownianCoordinateProcess (brownianDyadicPoint N n (k + 1)) omega) <
            brownianDyadicThreshold n) :
    ContinuousOn (fun t => brownianDyadicLimit N t omega)
      (Set.Icc (-(N : Real)) N) := by
  have hlim : Tendsto (fun n => (513 : ENNReal) * brownianDyadicThreshold n) atTop (nhds 0) := by
    simpa [brownianDyadicThreshold] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num))
      (Or.inr ENNReal.ofNat_ne_top)
  intro t ht
  rw [EMetric.continuousWithinAt_iff]
  intro eps heps
  obtain ⟨n, hn, hgoodFrom⟩ :=
    ((hlim.eventually (gt_mem_nhds heps)).and (eventually_forall_ge_atTop.mpr hgood)).exists
  refine ⟨ENNReal.ofReal (brownianDyadicDenominator n : Real)⁻¹,
    ENNReal.ofReal_pos.2 (inv_pos.2 (dyadicDenominator_cast_pos n)), fun s hs hst => ?_⟩
  rw [edist_lt_ofReal] at hst
  exact (edist_brownianDyadicLimit_le omega N n hs.1 hs.2 ht.1 ht.2 hst hgoodFrom).trans_lt hn

end StatMech.SLE
