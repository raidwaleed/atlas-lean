/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import MathlibExt.NumberTheory.HurwitzQuaternionGreedy
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeQuaternionGreedyNeNormPreimage
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeCardHurwitzNormEq
public import MathlibExt.NumberTheory.HurwitzNormCountAsymptotic
public import MathlibExt.NumberTheory.HurwitzGeometricProgressionFreeSSupUpperDensityHurwitzGpFreeBounds
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.LiminfLimsup

/-!
# Upper density of Hurwitz quaternions in a lacunary union of norm intervals

Within a block, the density can attain its maximum at a right endpoint of an interval.
The Hurwitz counting asymptotic gives the limiting endpoint densities, and the contribution of
all earlier blocks tends to zero as the scales grow by repeated squaring.
-/

open Filter
open scoped Topology

namespace MetaMathlibExt

@[expose] public section

set_option quotPrecheck false in
/-- The Hurwitz order: quaternions with all coordinates in `ℤ` or all in `ℤ + 1/2`. -/
local notation "𝐇" => Set.ofPred fun q : Quaternion ℚ =>
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) ∧ q.imI = (b : ℚ) ∧ q.imJ = (c : ℚ) ∧ q.imK = (d : ℚ)) ∨
  (∃ a b c d : ℤ,
    q.re = (a : ℚ) + 1 / 2 ∧ q.imI = (b : ℚ) + 1 / 2 ∧
      q.imJ = (c : ℚ) + 1 / 2 ∧ q.imK = (d : ℚ) + 1 / 2)
set_option quotPrecheck false in
/-- `S(N)`: nonzero Hurwitz quaternions of norm at most `N`. -/
local notation "𝐒" N:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ q ≠ 0 ∧ Quaternion.normSq q ≤ ((N : ℕ) : ℚ)
set_option quotPrecheck false in
/-- `S(G)`: Hurwitz quaternions whose norm lies in `G ⊆ ℕ`. -/
local notation "𝐒ᴳ" G:max => Set.ofPred fun q : Quaternion ℚ =>
  q ∈ 𝐇 ∧ ∃ n ∈ G, Quaternion.normSq q = ((n : ℕ) : ℚ)
set_option quotPrecheck false in
/-- The density ratio `|A ∩ S(N)| / |S(N)|`. -/
local notation "ρ" A:max N:max =>
  ((Set.ncard (A ∩ 𝐒 N) : ℝ) / (Set.ncard (𝐒 N) : ℝ))
/-- The real-valued count of nonzero Hurwitz quaternions up to a natural norm cutoff. -/
private noncomputable def cutoffCount (N : ℕ) : ℝ := (𝐒 N).ncard

private theorem cutoff_subset {m n : ℕ} (h : m ≤ n) : 𝐒 m ⊆ 𝐒 n := by
  intro q hq
  exact ⟨hq.1, hq.2.1, hq.2.2.trans (by exact_mod_cast h)⟩

private theorem tendsto_cutoffCount :
    Tendsto (fun n : ℕ => cutoffCount n / (n : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2)) := by
  obtain ⟨K, hK⟩ := card_hurwitz_norm_le_asymptotic.1
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hsmall : Tendsto (fun n : ℕ => K * (Real.log n / n)) atTop (𝓝 0) := by
    simpa using (hlog.comp tendsto_natCast_atTop_atTop).const_mul K
  have herr : Tendsto (fun n : ℕ => cutoffCount n / (n : ℝ) ^ 2 - Real.pi ^ 2)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hp : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    rw [Real.norm_eq_abs, div_sub' (pow_ne_zero _ hp.ne'),
      mul_comm ((n : ℝ) ^ 2) (Real.pi ^ 2), abs_div,
      abs_of_pos (pow_pos hp _), div_le_iff₀ (pow_pos hp _)]
    calc
      _ ≤ K * (n : ℝ) * Real.log n := hK n hn
      _ = K * (Real.log n / n) * (n : ℝ) ^ 2 := by
        field_simp [hp.ne']
  have h := herr.add_const (Real.pi ^ 2)
  rw [zero_add] at h
  exact h.congr fun _ => sub_add_cancel _ _

private theorem cutoff_finite (N : ℕ) : (𝐒 N).Finite := by
  have hpos : ∀ᶠ n : ℕ in atTop, 0 < cutoffCount n / (n : ℝ) ^ 2 :=
    tendsto_cutoffCount.eventually (lt_mem_nhds (pow_pos Real.pi_pos 2))
  obtain ⟨n, hn, hN⟩ := (hpos.and (eventually_ge_atTop N)).exists
  have hncard : (𝐒 n).ncard ≠ 0 := by
    intro hz
    change 0 < ((𝐒 n).ncard : ℝ) / (n : ℝ) ^ 2 at hn
    simp only [hz, Nat.cast_zero, zero_div, lt_irrefl] at hn
  exact (Set.finite_of_ncard_ne_zero hncard).subset (cutoff_subset hN)

private theorem cutoffCount_mono : Monotone cutoffCount := by
  intro m n h
  change ((𝐒 m).ncard : ℝ) ≤ ((𝐒 n).ncard : ℝ)
  exact_mod_cast Set.ncard_le_ncard (cutoff_subset h) (cutoff_finite n)

private theorem cutoffCount_pos {N : ℕ} (hN : 0 < N) : 0 < cutoffCount N := by
  have hq : (1 : Quaternion ℚ) ∈ 𝐒 N := by
    refine ⟨Or.inl ⟨1, 0, 0, 0, by simp⟩, one_ne_zero, ?_⟩
    simpa using (show (1 : ℚ) ≤ N by exact_mod_cast hN)
  change 0 < ((𝐒 N).ncard : ℝ)
  exact_mod_cast (Set.ncard_pos (cutoff_finite N)).2 ⟨1, hq⟩

/-- The block scales, starting with (48) at index zero. -/
private def scale (i : ℕ) : ℕ := 48 ^ (2 ^ i)

private theorem scale_succ_eq (i : ℕ) : scale (i + 1) = scale i ^ 2 := by
  simp only [scale, pow_succ (2 : ℕ) i, pow_mul]

private theorem scale_monotone : Monotone scale := by
  intro i j h
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)

private theorem scale_ge_base (i : ℕ) : 48 ≤ scale i :=
  scale_monotone (Nat.zero_le i)

private theorem tendsto_scale : Tendsto scale atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (48 : ℕ))).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))

/-- The divisors defining the left endpoints of the six successive intervals. -/
private def leftDivisor : Fin 6 → ℕ := ![48, 40, 32, 24, 9, 4]

/-- The divisors defining the right endpoints of the six successive intervals. -/
private def rightDivisor : Fin 6 → ℕ := ![45, 36, 27, 12, 8, 1]

/-- The floored left endpoint of an interval in the block at scale `M`. -/
private def leftEndpoint (M : ℕ) (j : Fin 6) : ℕ := M / leftDivisor j

/-- The floored right endpoint of an interval in the block at scale `M`. -/
private def rightEndpoint (M : ℕ) (j : Fin 6) : ℕ := M / rightDivisor j

private theorem left_le_right (M : ℕ) (j : Fin 6) :
    leftEndpoint M j ≤ rightEndpoint M j :=
  Nat.div_le_div_left ((by decide : ∀ j, rightDivisor j ≤ leftDivisor j) j)
    ((by decide : ∀ j, 0 < rightDivisor j) j)

private theorem right_le_left (M : ℕ) {j k : Fin 6} (h : j < k) :
    rightEndpoint M j ≤ leftEndpoint M k :=
  Nat.div_le_div_left ((by decide : ∀ j k, j < k → leftDivisor k ≤ rightDivisor j) j k h)
    ((by decide : ∀ j, 0 < leftDivisor j) k)

private theorem right_monotone (M : ℕ) : Monotone (rightEndpoint M) := by
  intro j k hjk
  rcases hjk.eq_or_lt with rfl | hjk
  · exact le_rfl
  · exact (right_le_left M hjk).trans (left_le_right M k)

private theorem start_le_left (M : ℕ) (j : Fin 6) : M / 48 ≤ leftEndpoint M j :=
  Nat.div_le_div_left ((by decide : ∀ j, leftDivisor j ≤ 48) j)
    ((by decide : ∀ j, 0 < leftDivisor j) j)

private theorem start_pos (i : ℕ) : 0 < scale i / 48 :=
  Nat.div_pos (scale_ge_base i) (by decide)

/-- The quaternions in one interval of the block at scale `M`. -/
private def shell (M : ℕ) (j : Fin 6) : Set (Quaternion ℚ) :=
  𝐒 (rightEndpoint M j) \ 𝐒 (leftEndpoint M j)

/-- The quaternions in the six intervals at scale `M`. -/
private def block (M : ℕ) : Set (Quaternion ℚ) := ⋃ j, shell M j

private theorem mem_shell {M : ℕ} {j : Fin 6} {q : Quaternion ℚ} :
    q ∈ shell M j ↔ q ∈ 𝐇 ∧ q ≠ 0 ∧
      ((leftEndpoint M j : ℕ) : ℚ) < Quaternion.normSq q ∧
      Quaternion.normSq q ≤ ((rightEndpoint M j : ℕ) : ℚ) := by
  constructor
  · rintro ⟨⟨hH, h0, hr⟩, hl⟩
    exact ⟨hH, h0, lt_of_not_ge fun h => hl ⟨hH, h0, h⟩, hr⟩
  · rintro ⟨hH, h0, hl, hr⟩
    exact ⟨⟨hH, h0, hr⟩, fun h => hl.not_ge h.2.2⟩

private theorem shell_disjoint (M : ℕ) :
    Pairwise (fun j k => Disjoint (shell M j) (shell M k)) := by
  have hd {j k : Fin 6} (h : j < k) : Disjoint (shell M j) (shell M k) := by
    exact Set.disjoint_left.2 fun _ hj hk => hk.2 (cutoff_subset (right_le_left M h) hj.1)
  intro j k h
  rcases lt_or_gt_of_ne h with hjk | hkj
  · exact hd hjk
  · exact (hd hkj).symm

private theorem shell_count (M : ℕ) (j : Fin 6) :
    ((shell M j).ncard : ℝ) =
      cutoffCount (rightEndpoint M j) - cutoffCount (leftEndpoint M j) :=
  Set.cast_ncard_sdiff (cutoff_subset (left_le_right M j)) (cutoff_finite _)

private theorem tendsto_div_cutoff (d : ℕ) (hd : 0 < d) :
    Tendsto (fun M : ℕ => M / d) atTop atTop := by
  have h := tendsto_nat_floor_mul_atTop ((d : ℝ)⁻¹) (by positivity)
  simpa only [← div_eq_inv_mul, Nat.floor_div_eq_div] using h

private theorem tendsto_cutoffCount_scaled {u v : ℕ → ℕ} {c : ℝ}
    (hu : Tendsto u atTop atTop)
    (hratio : Tendsto (fun i => (u i : ℝ) / (v i : ℝ)) atTop (𝓝 c)) :
    Tendsto (fun i => cutoffCount (u i) / (v i : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2 * c ^ 2)) := by
  refine ((tendsto_cutoffCount.comp hu).mul (hratio.pow 2)).congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with i hi
  have hne : (u i : ℝ) ≠ 0 := by exact_mod_cast hi.ne'
  dsimp [Function.comp_def]
  rw [div_pow, div_mul_div_comm, mul_comm ((u i : ℝ) ^ 2),
    mul_div_mul_right _ _ (pow_ne_zero _ hne)]

private theorem tendsto_cutoffCount_div (d : ℕ) (hd : 0 < d) :
    Tendsto (fun M : ℕ => cutoffCount (M / d) / (M : ℝ) ^ 2) atTop
      (𝓝 (Real.pi ^ 2 * ((d : ℝ)⁻¹) ^ 2)) := by
  refine tendsto_cutoffCount_scaled (tendsto_div_cutoff d hd) ?_
  have h := (tendsto_nat_floor_mul_div_atTop (a := (d : ℝ)⁻¹) (by positivity)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def, ← div_eq_inv_mul, Nat.floor_div_eq_div] using h

private theorem block_count_at_endpoint (M : ℕ) (j : Fin 6) :
    ((block M ∩ 𝐒 (rightEndpoint M j)).ncard : ℝ) =
      ∑ k : Fin 6, if k ≤ j then
        cutoffCount (rightEndpoint M k) - cutoffCount (leftEndpoint M k) else 0 := by
  let prefixShell (k : Fin 6) := if k ≤ j then shell M k else ∅
  have he : block M ∩ 𝐒 (rightEndpoint M j) = ⋃ k, prefixShell k := by
    ext q
    constructor
    · rintro ⟨hq, hcut⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
      have hkj : k ≤ j := le_of_not_gt fun h => hk.2 (cutoff_subset (right_le_left M h) hcut)
      exact Set.mem_iUnion.mpr ⟨k, by simpa [prefixShell, hkj] using hk⟩
    · intro hq
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
      by_cases hkj : k ≤ j
      · have hmem : q ∈ shell M k := by simpa [prefixShell, hkj] using hk
        exact ⟨Set.mem_iUnion.mpr ⟨k, hmem⟩, cutoff_subset (right_monotone M hkj) hmem.1⟩
      · simp [prefixShell, hkj] at hk
  have hf (k : Fin 6) : (prefixShell k).Finite := by
    by_cases hkj : k ≤ j
    · simpa [prefixShell, hkj, shell] using (cutoff_finite (rightEndpoint M k)).sdiff
    · simp [prefixShell, hkj]
  have hd : Pairwise (fun k l => Disjoint (prefixShell k) (prefixShell l)) := by
    intro k l h
    by_cases hk : k ≤ j <;> by_cases hl : l ≤ j <;>
      simp [prefixShell, hk, hl, shell_disjoint M h]
  rw [he, Set.ncard_iUnion_of_finite hf hd, finsum_eq_sum_of_fintype, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k ≤ j <;> simp [prefixShell, hk, shell_count]

/-- The limiting count at a right endpoint, after dividing by `π² M²`. -/
private noncomputable def endpointMass (j : Fin 6) : ℝ :=
  ∑ k : Fin 6, if k ≤ j then ((rightDivisor k : ℝ)⁻¹) ^ 2 - ((leftDivisor k : ℝ)⁻¹) ^ 2 else 0

/-- The limiting density at a right endpoint. -/
private noncomputable def endpointDensity (j : Fin 6) : ℝ :=
  endpointMass j / ((rightDivisor j : ℝ)⁻¹) ^ 2

private theorem tendsto_endpointDensity (j : Fin 6) :
    Tendsto (fun M => ρ (block M) (rightEndpoint M j)) atTop (𝓝 (endpointDensity j)) := by
  have hr (k : Fin 6) := tendsto_cutoffCount_div (rightDivisor k)
    ((by decide : ∀ k, 0 < rightDivisor k) k)
  have hl (k : Fin 6) := tendsto_cutoffCount_div (leftDivisor k)
    ((by decide : ∀ k, 0 < leftDivisor k) k)
  have hsum : Tendsto (fun M : ℕ =>
      ∑ k : Fin 6, if k ≤ j then
        (cutoffCount (rightEndpoint M k) - cutoffCount (leftEndpoint M k)) / (M : ℝ) ^ 2 else 0)
      atTop (𝓝 (Real.pi ^ 2 * endpointMass j)) := by
    rw [endpointMass, Finset.mul_sum]
    apply tendsto_finsetSum
    intro k _
    by_cases hk : k ≤ j
    · simpa only [hk, ite_true, mul_sub, sub_div, leftEndpoint, rightEndpoint] using
        (hr k).sub (hl k)
    · simp [hk]
  have hn : Tendsto (fun M : ℕ => ((block M ∩ 𝐒 (rightEndpoint M j)).ncard : ℝ) / (M : ℝ) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 * endpointMass j)) := by
    refine hsum.congr fun M => ?_
    rw [block_count_at_endpoint]
    simp only [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      by_cases hk : k ≤ j <;> simp only [hk, ite_true, ite_false, zero_mul]
  have hj : 0 < (rightDivisor j : ℝ) := by
    exact_mod_cast ((by decide : ∀ k, 0 < rightDivisor k) j)
  have hlim := hn.div (hr j) (by positivity)
  rw [mul_div_mul_left _ _ (pow_ne_zero _ Real.pi_ne_zero)] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with M hM
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hM') _ _

private theorem endpointDensity_le (j : Fin 6) : endpointDensity j ≤ 17665627 / 18662400 := by
  fin_cases j <;> norm_num [endpointDensity, endpointMass, Fin.sum_univ_succ,
    leftDivisor, rightDivisor, Fin.le_iff_val_le_val]

private theorem endpointDensity_last : endpointDensity 5 = 17665627 / 18662400 := by
  norm_num [endpointDensity, endpointMass, Fin.sum_univ_succ,
    leftDivisor, rightDivisor, Fin.le_iff_val_le_val]

private theorem ratio_eq_one_sub (A : Set (Quaternion ℚ)) {N : ℕ} (hN : 0 < N) :
    ρ A N = 1 - ((𝐒 N \ A).ncard : ℝ) / cutoffCount N := by
  have hs : ((A ∩ 𝐒 N).ncard : ℝ) + ((𝐒 N \ A).ncard : ℝ) = cutoffCount N := by
    rw [Set.inter_comm A]
    change _ = ((𝐒 N).ncard : ℝ)
    exact_mod_cast Set.ncard_inter_add_ncard_sdiff_eq_ncard (𝐒 N) A (cutoff_finite N)
  change ((A ∩ 𝐒 N).ncard : ℝ) / cutoffCount N = _
  rw [eq_sub_of_add_eq hs, sub_div, div_self (cutoffCount_pos hN).ne']

private theorem blockDensity_le_endpoint (M N : ℕ) (hM : 48 ≤ M) (hN : M / 48 < N) :
    ∃ j, ρ (block M) N ≤ ρ (block M) (rightEndpoint M j) := by
  let active := Finset.univ.filter fun j : Fin 6 => leftEndpoint M j < N
  have ha : active.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hN⟩⟩
  let j := active.max' ha
  have hj : leftEndpoint M j < N := (Finset.mem_filter.mp (active.max'_mem ha)).2
  have hnext (k : Fin 6) (hk : j < k) : N ≤ leftEndpoint M k := by
    by_contra! h
    exact hk.not_ge (active.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))
  refine ⟨j, ?_⟩
  by_cases hcut : N ≤ rightEndpoint M j
  · -- Inside an interval, the count of excluded quaternions stays constant.
    have he : 𝐒 N \ block M = 𝐒 (rightEndpoint M j) \ block M := by
      apply Set.Subset.antisymm
      · exact fun _ hq => ⟨cutoff_subset hcut hq.1, hq.2⟩
      · intro q hq
        refine ⟨?_, hq.2⟩
        by_contra hn
        apply hq.2
        exact Set.mem_iUnion.mpr ⟨j, hq.1, fun h => hn (cutoff_subset hj.le h)⟩
    have hn : 0 < N := by omega
    rw [ratio_eq_one_sub _ hn, ratio_eq_one_sub _ (hn.trans_le hcut), he]
    exact sub_le_sub_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (cutoffCount_pos hn)
        (cutoffCount_mono hcut)) _
  · -- After the right endpoint, the count of included quaternions stays constant.
    have hprev : rightEndpoint M j ≤ N := (lt_of_not_ge hcut).le
    have he : block M ∩ 𝐒 N = block M ∩ 𝐒 (rightEndpoint M j) := by
      apply Set.Subset.antisymm
      · rintro q ⟨hq, hqn⟩
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hq
        have hkj : k ≤ j := le_of_not_gt fun h => hk.2 (cutoff_subset (hnext k h) hqn)
        exact ⟨hq, cutoff_subset (right_monotone M hkj) hk.1⟩
      · exact fun _ hq => ⟨hq.1, cutoff_subset hprev hq.2⟩
    rw [he]
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _)
    · exact cutoffCount_pos ((Nat.div_pos hM (by decide : 0 < 48)).trans_le
        ((start_le_left M j).trans (left_le_right M j)))
    · exact cutoffCount_mono hprev

/-- The six intervals expressed using rational endpoints. -/
private def normInBlock (M n : ℕ) : Prop :=
  let M : ℚ := (M : ℚ)
  (M / 48 < n ∧ (n : ℚ) ≤ M / 45) ∨ (M / 40 < n ∧ (n : ℚ) ≤ M / 36) ∨
    (M / 32 < n ∧ (n : ℚ) ≤ M / 27) ∨ (M / 24 < n ∧ (n : ℚ) ≤ M / 12) ∨
    (M / 9 < n ∧ (n : ℚ) ≤ M / 8) ∨ (M / 4 < n ∧ (n : ℚ) ≤ M)

private theorem normInBlock_iff (M n : ℕ) :
    normInBlock M n ↔ ∃ j, leftEndpoint M j < n ∧ n ≤ rightEndpoint M j := by
  have hl (d : ℕ) : M / d < n ↔ (M : ℚ) / d < n := by
    rw [← Nat.floor_div_eq_div (K := ℚ), Nat.floor_lt (by positivity)]
  have hr (d : ℕ) : n ≤ M / d ↔ (n : ℚ) ≤ (M : ℚ) / d := by
    rw [← Nat.floor_div_eq_div (K := ℚ), Nat.le_floor_iff (by positivity)]
  simp [normInBlock, leftEndpoint, rightEndpoint, hl, hr, Fin.exists_fin_succ,
    leftDivisor, rightDivisor]

/-- The union of the blocks with positive index. -/
private def allBlocks : Set (Quaternion ℚ) := ⋃ i : ℕ, block (scale (i + 1))

private theorem norm_preimage_eq :
    𝐒ᴳ (Set.ofPred fun n : ℕ => 0 < n ∧ ∃ i : ℕ, 1 ≤ i ∧ normInBlock (scale i) n) =
      allBlocks := by
  ext q
  constructor
  · rintro ⟨hH, n, ⟨hn, i, hi, hni⟩, he⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨j, hl, hr⟩ := (normInBlock_iff _ _).mp hni
    apply Set.mem_iUnion.mpr
    refine ⟨i, Set.mem_iUnion.mpr ⟨j, mem_shell.mpr ⟨hH, ?_, ?_, ?_⟩⟩⟩
    · exact Quaternion.normSq_ne_zero.mp (by rw [he]; exact_mod_cast hn.ne')
    · rw [he]
      exact_mod_cast hl
    · rw [he]
      exact_mod_cast hr
  · intro hq
    obtain ⟨i, hq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨j, hq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hH, _, hl, hr⟩ := mem_shell.mp hq
    obtain ⟨n, he⟩ := hurwitz_normSq_nat hH
    rw [he] at hl hr
    have hl' : leftEndpoint (scale (i + 1)) j < n := by exact_mod_cast hl
    have hr' : n ≤ rightEndpoint (scale (i + 1)) j := by exact_mod_cast hr
    exact ⟨hH, n, ⟨Nat.zero_lt_of_lt hl', i + 1, by omega,
      (normInBlock_iff _ _).mpr ⟨j, hl', hr'⟩⟩, he⟩

private theorem tendsto_scale_succ : Tendsto (fun i => scale (i + 1)) atTop atTop :=
  tendsto_atTop_mono (fun i => scale_monotone (Nat.le_succ i)) tendsto_scale

private theorem tendsto_previousShare :
    Tendsto (fun i => cutoffCount (scale i) / cutoffCount (scale (i + 1) / 48)) atTop (𝓝 0) := by
  have hs : Tendsto (fun i => (scale i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_scale
  have hratio : Tendsto (fun i => (scale i : ℝ) / (scale (i + 1) : ℝ)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hs).congr fun i => ?_
    have hi : (scale i : ℝ) ≠ 0 := by
      exact_mod_cast (show scale i ≠ 0 from (by have := scale_ge_base i; omega))
    change (scale i : ℝ)⁻¹ = _
    rw [← one_div, scale_succ_eq, Nat.cast_pow]
    field_simp
  have hnum := tendsto_cutoffCount_scaled tendsto_scale hratio
  have hden := (tendsto_cutoffCount_div 48 (by decide)).comp tendsto_scale_succ
  have hlim := hnum.div hden (by positivity)
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div] at hlim
  refine hlim.congr fun i => ?_
  have hi : (scale (i + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (show scale (i + 1) ≠ 0 from (by have := scale_ge_base (i + 1); omega))
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hi) _ _

private theorem exists_active_scale {N I : ℕ} (hN : scale (I + 1) / 48 < N) :
    ∃ i ≥ I, scale (i + 1) / 48 < N ∧ N ≤ scale (i + 2) / 48 := by
  have ht := (tendsto_div_cutoff 48 (by decide)).comp tendsto_scale_succ
  obtain ⟨k, hk⟩ := (ht.eventually_ge_atTop N).exists
  have hex : ∃ i, N ≤ scale (i + 2) / 48 :=
    ⟨k, hk.trans (Nat.div_le_div_right (scale_monotone (by omega)))⟩
  let i := Nat.find hex
  have hi : N ≤ scale (i + 2) / 48 := Nat.find_spec hex
  have hI : I ≤ i := by
    by_contra! h
    exact hN.not_ge (hi.trans (Nat.div_le_div_right (scale_monotone (by omega))))
  refine ⟨i, hI, ?_, hi⟩
  cases he : i with
  | zero =>
    have hI' : I = 0 := by omega
    simpa [he, hI'] using hN
  | succ j =>
    have hj : j < Nat.find hex := by change j < i; omega
    have h := Nat.find_min hex hj
    simpa [he, Nat.not_le] using h

private theorem density_le_block_add_previous {i N : ℕ}
    (hlo : scale (i + 1) / 48 < N) (hhi : N ≤ scale (i + 2) / 48) :
    ρ allBlocks N ≤ ρ (block (scale (i + 1))) N +
      cutoffCount (scale i) / cutoffCount (scale (i + 1) / 48) := by
  have hs : allBlocks ∩ 𝐒 N ⊆ (block (scale (i + 1)) ∩ 𝐒 N) ∪ 𝐒 (scale i) := by
    rintro q ⟨hqa, hqN⟩
    obtain ⟨k, hqk⟩ := Set.mem_iUnion.mp hqa
    rcases lt_trichotomy k i with hk | rfl | hk
    · obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp hqk
      exact Or.inr (cutoff_subset ((Nat.div_le_self _ _).trans
        (scale_monotone (by omega))) hqj.1)
    · exact Or.inl ⟨hqk, hqN⟩
    · obtain ⟨j, hqj⟩ := Set.mem_iUnion.mp hqk
      have hb : scale (i + 2) / 48 ≤ scale (k + 1) / 48 :=
        Nat.div_le_div_right (scale_monotone (by omega))
      exact (hqj.2 (cutoff_subset (hhi.trans (hb.trans (start_le_left _ j))) hqN)).elim
  have hc : ((allBlocks ∩ 𝐒 N).ncard : ℝ) ≤
      ((block (scale (i + 1)) ∩ 𝐒 N).ncard : ℝ) + cutoffCount (scale i) := by
    change _ ≤ _ + ((𝐒 (scale i)).ncard : ℝ)
    exact_mod_cast (Set.ncard_le_ncard hs
      (((cutoff_finite N).inter_of_right _).union (cutoff_finite _))).trans
        (Set.ncard_union_le _ _)
  calc
    ρ allBlocks N ≤
        (((block (scale (i + 1)) ∩ 𝐒 N).ncard : ℝ) + cutoffCount (scale i)) /
          cutoffCount N := div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [add_div]
      refine add_le_add le_rfl ?_
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (cutoffCount_pos (start_pos _))
        (cutoffCount_mono hlo.le)

private theorem allBlocks_density :
    Filter.limsup (fun N : ℕ => ρ allBlocks N) atTop = 17665627 / 18662400 := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ))
      (fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hends : ∀ᶠ i : ℕ in atTop, ∀ j : Fin 6,
        ρ (block (scale (i + 1))) (rightEndpoint (scale (i + 1)) j) <
          17665627 / 18662400 + ε / 2 := by
      apply eventually_all.mpr
      intro j
      refine ((tendsto_endpointDensity j).comp tendsto_scale_succ).eventually (gt_mem_nhds ?_)
      linarith [endpointDensity_le j]
    have hprev := tendsto_previousShare.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity))
    obtain ⟨I, hI⟩ := eventually_atTop.mp (hends.and hprev)
    filter_upwards [eventually_gt_atTop (scale (I + 1) / 48)] with N hN
    obtain ⟨i, hi, hlo, hhi⟩ := exists_active_scale hN
    obtain ⟨j, hj⟩ := blockDensity_le_endpoint _ _ (scale_ge_base _) hlo
    exact (density_le_block_add_previous hlo hhi).trans
      ((add_le_add (hj.trans ((hI i hi).1 j).le) (hI i hi).2.le).trans (by linarith))
  · apply le_limsup_of_le
    · refine ⟨1, ?_⟩
      rw [Filter.eventually_map]
      refine Eventually.of_forall fun N => ?_
      change ρ allBlocks N ≤ 1
      have hc : ((allBlocks ∩ 𝐒 N).ncard : ℝ) ≤ ((𝐒 N).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard Set.inter_subset_right (cutoff_finite N)
      exact div_le_one_of_le₀ hc (Nat.cast_nonneg _)
    intro b hb
    have hlim := (tendsto_endpointDensity 5).comp tendsto_scale_succ
    rw [endpointDensity_last] at hlim
    apply le_of_tendsto hlim
    filter_upwards [tendsto_scale_succ.eventually hb] with i hi
    let M := scale (i + 1)
    let N := rightEndpoint M 5
    calc
      ρ (block M) N ≤ ρ allBlocks N := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        exact_mod_cast Set.ncard_le_ncard
          (Set.inter_subset_inter (Set.subset_iUnion (fun i : ℕ => block (scale (i + 1))) i)
            Set.Subset.rfl) ((cutoff_finite N).inter_of_right _)
      _ ≤ b := by simpa [N, M, rightEndpoint, rightDivisor] using hi

/-- **Upper density of Hurwitz quaternions with norms in a lacunary union of intervals.** Let
$Q_{\mathrm{Hur}}$ be the set of Hurwitz quaternions, the rational quaternions whose four
coordinates are all integers or all lie in $\mathbb{Z} + \tfrac12$, and let $\mathrm{Nm}(q)$ be
the sum of the squares of the coordinates of $q$. For $N \in \mathbb{N}$ let $S(N)$ be the set of
nonzero $q \in Q_{\mathrm{Hur}}$ with $\mathrm{Nm}(q) \le N$, and define the upper density of a
set $A$ of quaternions as $\limsup_{N \to \infty} |A \cap S(N)| / |S(N)|$. For a natural number
$M$ let $T_M$ be the set of positive integers in $(M/48, M/45] \cup (M/40, M/36] \cup
(M/32, M/27] \cup (M/24, M/12] \cup (M/9, M/8] \cup (M/4, M]$, and let
$\mathcal{S} = \bigcup_{i \ge 1} T_{N_i}$ with $N_i = 48^{2^i}$. Then the set of
$q \in Q_{\mathrm{Hur}}$ with $\mathrm{Nm}(q) \in \mathcal{S}$ has upper density
$17665627/18662400$.

Source: Asada, Fang, Fourakis, Manski, McNew, Miller, Moreland, Yamin, and Zhang, *Avoiding
3-Term Geometric Progressions in Hurwitz Quaternions*, J. Integer Seq. 27 (2024), Article
24.7.7, Lemma 10 (the set `𝒮` from Section 4.1). -/
public theorem upperDensity_hurwitz_norm_in_interval_union :
    Filter.limsup (fun N : ℕ => ρ (𝐒ᴳ (Set.ofPred fun n : ℕ => 0 < n ∧
        ∃ i : ℕ, 1 ≤ i ∧
          let M : ℚ := ((48 ^ (2 ^ i) : ℕ) : ℚ)
          (M / 48 < n ∧ (n : ℚ) ≤ M / 45) ∨ (M / 40 < n ∧ (n : ℚ) ≤ M / 36) ∨
            (M / 32 < n ∧ (n : ℚ) ≤ M / 27) ∨ (M / 24 < n ∧ (n : ℚ) ≤ M / 12) ∨
            (M / 9 < n ∧ (n : ℚ) ≤ M / 8) ∨ (M / 4 < n ∧ (n : ℚ) ≤ M))) N) Filter.atTop =
      17665627 / 18662400
 := by
  change Filter.limsup (fun N : ℕ => ρ
    (𝐒ᴳ (Set.ofPred fun n : ℕ => 0 < n ∧ ∃ i : ℕ, 1 ≤ i ∧ normInBlock (scale i) n)) N)
    Filter.atTop = _
  rw [norm_preimage_eq]
  exact allBlocks_density

end

end MetaMathlibExt
