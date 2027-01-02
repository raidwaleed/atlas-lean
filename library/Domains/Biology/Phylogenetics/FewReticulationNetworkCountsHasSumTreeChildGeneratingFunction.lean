/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsVertexLabelledTreeChildCountEq
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.HyperharmonicEulerSumsCentralBinomOddHarmonicSubDivChooseHalfSqTsum

/-!
# Generating functions of tree-child networks with one, two or three reticulations

The exponential generating functions of the vertex-labelled tree-child networks with `k`
reticulation vertices, in closed form at every real `z` with `2 * z ^ 2 < 1`, for `k = 1, 2, 3`.

## References

* [M. Fuchs, B. Gittenberger and M. Mansouri, *Counting phylogenetic networks with few
  reticulation vertices: exact enumeration and corrections* (Eq. (3) and
  Theorem 1)][fuchs2021fewreticulations]
-/

public section

namespace WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open Digraph.SecondNeighborhood (outDegree)
open MetaMathlibExt (multichoose_half multichoose_product)

/-! ### Numbers of vertices with no network -/

private theorem sum_inDegree {V : Type*} [Fintype V] (G : Digraph V) :
    ∑ v, inDegree G v = ∑ v, outDegree G v := by
  have h : ∀ v, outDegree G v = Nat.card {w // G.Adj v w} := fun _ => rfl
  simp only [inDegree, h, ← Nat.card_sigma]
  exact Nat.card_congr ⟨fun p => ⟨p.2.1, p.1, p.2.2⟩, fun p => ⟨p.2.1, p.1, p.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem count_even (k : ℕ) {n : ℕ} (hn : Even n) :
    vertexLabelledTreeChildCount k n = 0 := by
  refine Finite.card_eq_zero_iff.mpr ⟨fun ⟨⟨G, r⟩, ⟨⟨_, _, hin, hout, hdeg⟩, _⟩, _⟩ => ?_⟩
  have h1 : Even (∑ v, (inDegree G v + outDegree G v)) := by
    rw [Finset.sum_add_distrib, sum_inDegree]
    exact Even.add_self _
  have h2 : ({v | Odd (inDegree G v + outDegree G v)} : Finset (Fin n)) = Finset.univ.erase r := by
    ext v
    by_cases hv : v = r
    · simp [hv, hin, hout]
    · rcases hdeg v hv with ⟨h, h' | h'⟩ | ⟨h, h'⟩ <;> simp [hv, h, h', Nat.odd_iff]
  rw [Finset.even_sum_iff_even_card_odd, h2, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_univ, Fintype.card_fin] at h1
  have := r.pos
  rw [Nat.even_iff] at hn h1
  omega

private theorem count_of_le {k n : ℕ} (hn : n ≤ k) : vertexLabelledTreeChildCount k n = 0 := by
  refine Finite.card_eq_zero_iff.mpr ⟨fun ⟨⟨G, r⟩, ⟨⟨_, _, hin, _⟩, _⟩, hk⟩ => ?_⟩
  have h : ¬ IsReticulation G r := by simp [IsReticulation, hin]
  have h1 : reticulationCount G < Nat.card (Fin n) := Finite.card_subtype_lt h
  rw [Nat.card_fin, hk] at h1
  exact h1.not_ge hn

/-! ### The coefficients of `(1 - x) ^ (-b / 2)` -/

private theorem hasSum_multichoose (b : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun j : ℕ => Ring.multichoose (b / 2 : ℝ) j * x ^ j) (1 / √(1 - x) ^ b) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (b / 2)).hasSum (y := x)
    (by simpa [eNorm_eq_nnNorm, ← NNReal.coe_lt_one] using hx)
  rw [zero_add, Real.rpow_div_two_eq_sqrt _ (by linarith [(abs_lt.mp hx).2]),
    Real.rpow_natCast] at h
  simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Ring.multichoose_eq] using h

private theorem multichoose_add_one {a b : ℝ} (hab : a + 1 = b) (j : ℕ) :
    a * Ring.multichoose b j = (j + 1) * Ring.multichoose a (j + 1) ∧
      a * Ring.multichoose b j = (a + j) * Ring.multichoose a j := by
  have h : a * ∏ i ∈ Finset.range j, (b + i) = (∏ i ∈ Finset.range j, (a + i)) * (a + j) := by
    rw [← Finset.prod_range_succ (fun i : ℕ => a + i), Finset.prod_range_succ', mul_comm]
    simp [← hab, add_comm, add_left_comm]
  rw [multichoose_product, multichoose_product, multichoose_product, ← mul_div_assoc, h,
    Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  constructor <;> field_simp

private theorem multichoose_three (j : ℕ) :
    2 * Ring.multichoose (3 : ℝ) j = (j + 1) * (j + 2) := by
  rw [(multichoose_add_one (by norm_num) j).1, Ring.multichoose_two]
  push_cast
  ring

private theorem multichoose_four (j : ℕ) :
    6 * Ring.multichoose (4 : ℝ) j = (j + 1) * (j + 2) * (j + 3) := by
  have h1 := (multichoose_add_one (by norm_num : (3 : ℝ) + 1 = 4) j).1
  have h2 := multichoose_three (j + 1)
  push_cast at h2
  linear_combination 2 * h1 + (j + 1) * h2

private theorem multichoose_five (j : ℕ) :
    24 * Ring.multichoose (5 : ℝ) j = (j + 1) * (j + 2) * (j + 3) * (j + 4) := by
  have h1 := (multichoose_add_one (by norm_num : (4 : ℝ) + 1 = 5) j).1
  have h2 := multichoose_four (j + 1)
  push_cast at h2
  linear_combination 6 * h1 + (j + 1) * h2

/-! ### The generating functions -/

/-- The explicit counts in terms of the coefficients of `(1 - x) ^ (-1 / 2)`. -/
private theorem count_eq {n : ℕ} (hn : 1 ≤ n) :
    (vertexLabelledTreeChildCount 1 (2 * n + 1) : ℝ) = (2 * n + 1).factorial *
      (2 ^ n * (Ring.multichoose (1 / 2 : ℝ) n * n - 1 / 2)) ∧
    (vertexLabelledTreeChildCount 2 (2 * n + 1) : ℝ) = (2 * n + 1).factorial *
      (2 ^ n * (Ring.multichoose (1 / 2 : ℝ) n *
        ((n * (n - 1) * (n - 2) * (3 * n - 1)) / (3 * (2 * n - 1))) -
          (n - 1) * (n - 2) / 2)) ∧
    (2 ≤ n → (vertexLabelledTreeChildCount 3 (2 * n + 1) : ℝ) = (2 * n + 1).factorial *
      (2 ^ n * (Ring.multichoose (1 / 2 : ℝ) n *
        ((n ^ 2 * (n - 1) * (n - 2) * (n - 3) * (n - 4)) / (3 * (2 * n - 1))) -
          (n - 2) * (n - 3) * (n - 4) * (48 * n - 65) / 192))) := by
  have hc : (2 : ℝ) ^ (-(n : ℤ)) * (2 * n).choose n = 2 ^ n * Ring.multichoose (1 / 2 : ℝ) n := by
    rw [multichoose_half, zpow_neg, zpow_natCast, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    field_simp
  obtain ⟨h1, h2, h3⟩ := vertexLabelledTreeChildCount_eq n hn
  refine ⟨?_, ?_, fun hn2 => ?_⟩
  · have h := congrArg (Rat.cast : ℚ → ℝ) h1
    push_cast at h
    rw [h, hc]
    ring
  · have h := congrArg (Rat.cast : ℚ → ℝ) h2
    push_cast at h
    rw [h, hc]
    ring
  · have h := congrArg (Rat.cast : ℚ → ℝ) (h3 hn2)
    push_cast at h
    rw [h, hc]
    ring

/-- The generating function of the counts for `k` reticulations, when the counts at `2 * n + 1`
vertices vanish for `n < m` and are `(2 * n + 1)! * 2 ^ n * c (n - m)` for `m ≤ n`. -/
private theorem hasSum_count {k m : ℕ} {c : ℕ → ℝ} {z S : ℝ}
    (h0 : ∀ n < m, vertexLabelledTreeChildCount k (2 * n + 1) = 0)
    (h1 : ∀ j, (vertexLabelledTreeChildCount k (2 * (j + m) + 1) : ℝ) =
      (2 * (j + m) + 1).factorial * (2 ^ (j + m) * c j))
    (hS : HasSum (fun j => c j * (2 * z ^ 2) ^ j) S) :
    HasSum (fun n : ℕ => (vertexLabelledTreeChildCount k n : ℝ) * z ^ n / n.factorial)
      (z * (2 * z ^ 2) ^ m * S) := by
  have hi : Function.Injective fun j : ℕ => 2 * (j + m) + 1 := fun i j h => by
    simp only at h
    omega
  refine (hi.hasSum_iff fun n hn => ?_).mp
    ((hS.mul_left (z * (2 * z ^ 2) ^ m)).congr_fun fun j => ?_)
  · have : vertexLabelledTreeChildCount k n = 0 := by
      rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
      · exact count_even k (even_two_mul i)
      · refine h0 i (not_le.mp fun hi => hn ⟨i - m, ?_⟩)
        simp only
        omega
    simp [this]
  · have := Nat.cast_ne_zero (R := ℝ).mpr (2 * (j + m) + 1).factorial_ne_zero
    rw [Function.comp_apply, h1, div_eq_iff this]
    ring

/-- **Generating functions of tree-child networks with one, two or three reticulations**
(Fuchs, Gittenberger and Mansouri, Eq. (3) with Theorem 1). For $k = 1, 2, 3$ and every real
$z$ with $2z^2 < 1$, the exponential generating function $T_k(z) = \sum_n T_{k,n} z^n/n!$ of the
vertex-labelled tree-child networks with $k$ reticulation vertices is

$$T_k(z) = z\,\frac{\tilde a_k^{[T]}(z^2) - \tilde b_k^{[T]}(z^2)\sqrt{1 - 2z^2}}
{(1 - 2z^2)^{2k - 1/2}},$$

with $\tilde a_1^{[T]}(z) = \tilde b_1^{[T]}(z) = z$; $\tilde a_2^{[T]}(z) = -z^4 + 8z^3$ and
$\tilde b_2^{[T]}(z) = 8z^3$; $\tilde a_3^{[T]}(z) = -35z^6 + 175z^5$ and
$\tilde b_3^{[T]}(z) = 34z^6 + 175z^5$. The sums converge for such $z$.

Source: Michael Fuchs, Bernhard Gittenberger and Marefatollah Mansouri, "Counting phylogenetic
networks with few reticulation vertices: exact enumeration and corrections", arXiv:2006.15784,
Eq. (3) and Theorem 1, whose polynomials for $k = 2, 3$ correct those of the earlier
asymptotic study. -/
theorem hasSum_treeChildGeneratingFunction (z : ℝ) (hz : 2 * z ^ 2 < 1) :
    (HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 1 n : ℝ) * z ^ n / n.factorial)
      (z * (z ^ 2 - z ^ 2 * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((3 : ℝ) / 2))) ∧
    (HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 2 n : ℝ) * z ^ n / n.factorial)
      (z * ((-(z ^ 2) ^ 4 + 8 * (z ^ 2) ^ 3) - 8 * (z ^ 2) ^ 3 * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((7 : ℝ) / 2))) ∧
    HasSum (fun n : ℕ => (vertexLabelledTreeChildCount 3 n : ℝ) * z ^ n / n.factorial)
      (z * ((-35 * (z ^ 2) ^ 6 + 175 * (z ^ 2) ^ 5) -
          (34 * (z ^ 2) ^ 6 + 175 * (z ^ 2) ^ 5) * Real.sqrt (1 - 2 * z ^ 2)) /
        (1 - 2 * z ^ 2) ^ ((11 : ℝ) / 2)) := by
  have hx : |2 * z ^ 2| < 1 := by rwa [abs_of_nonneg (by positivity)]
  have hz' : 0 < 1 - 2 * z ^ 2 := by linarith
  have hs := Real.sqrt_pos.mpr hz'
  have hs2 := Real.sq_sqrt hz'.le
  have hF := fun b : ℕ => hasSum_multichoose b hx
  rw [Real.rpow_div_two_eq_sqrt _ hz'.le, Real.rpow_div_two_eq_sqrt _ hz'.le,
    Real.rpow_div_two_eq_sqrt _ hz'.le, Real.rpow_ofNat, Real.rpow_ofNat, Real.rpow_ofNat]
  generalize √(1 - 2 * z ^ 2) = s at *
  refine ⟨?_, ?_, ?_⟩
  · have h := hasSum_count (k := 1) (m := 1) (z := z) (S := 1 / 2 * (1 / s ^ 3 - 1 / s ^ 2))
      (c := fun j => 1 / 2 * (Ring.multichoose (3 / 2 : ℝ) j - 1)) ?_ (fun j => ?_) ?_
    · convert h using 1
      field_simp
    · intro n hn
      exact count_of_le (by omega)
    · have e1 := (multichoose_add_one (by norm_num : (1 / 2 : ℝ) + 1 = 3 / 2) j).1
      rw [(count_eq (by omega)).1]
      push_cast
      linear_combination -(2 * (j + 1) + 1).factorial * 2 ^ (j + 1) * e1
    · refine (((hF 3).sub (hF 2)).mul_left (1 / 2)).congr_fun fun j => ?_
      norm_num
      ring
  · have h := hasSum_count (k := 2) (m := 3) (z := z)
      (S := 1 / 16 * (15 * (1 / s ^ 7) - 16 * (1 / s ^ 6) + 1 / s ^ 5))
      (c := fun j => 1 / 16 * (15 * Ring.multichoose (7 / 2 : ℝ) j -
        16 * Ring.multichoose (3 : ℝ) j + Ring.multichoose (5 / 2 : ℝ) j)) ?_ (fun j => ?_) ?_
    · convert h using 1
      field_simp
      linear_combination -8 * z ^ 7 * hs2
    · intro n hn
      rcases n.eq_zero_or_pos with rfl | hn1
      · exact count_of_le (by omega)
      · have h := (count_eq hn1).2.1
        interval_cases n <;> norm_num at h <;> exact h
    · have e1 := (multichoose_add_one (by norm_num : (1 / 2 : ℝ) + 1 = 3 / 2) (j + 2)).1
      have e2 := (multichoose_add_one (by norm_num : (3 / 2 : ℝ) + 1 = 5 / 2) (j + 1)).1
      obtain ⟨e3, e4⟩ := multichoose_add_one (by norm_num : (5 / 2 : ℝ) + 1 = 7 / 2) j
      have e5 := multichoose_three j
      rw [(count_eq (by omega)).2.1]
      push_cast at e1 e2 ⊢
      congr 2
      have hd : 0 < 2 * ((j : ℝ) + 3) - 1 := by linarith [j.cast_nonneg (α := ℝ)]
      field_simp
      linear_combination -32 * (j + 2) * (j + 1) * (3 * j + 8) * e1 -
        16 * (j + 1) * (3 * j + 8) * e2 - 24 * (3 * j + 8) * e3 + 12 * e4 +
        48 * (2 * j + 5) * e5
    · refine ((((hF 7).mul_left 15).sub ((hF 6).mul_left 16)).add (hF 5)).mul_left (1 / 16)
        |>.congr_fun fun j => ?_
      norm_num
      ring
  · have h := hasSum_count (k := 3) (m := 5) (z := z)
      (S := 1 / 64 * (315 * (1 / s ^ 11) - 384 * (1 / s ^ 10) + 35 * (1 / s ^ 9) +
        34 * (1 / s ^ 8)))
      (c := fun j => 1 / 64 * (315 * Ring.multichoose (11 / 2 : ℝ) j -
        384 * Ring.multichoose (5 : ℝ) j + 35 * Ring.multichoose (9 / 2 : ℝ) j +
        34 * Ring.multichoose (4 : ℝ) j)) ?_ (fun j => ?_) ?_
    · convert h using 1
      field_simp
      linear_combination -32 * z ^ 11 * (35 + 34 * s) * hs2
    · intro n hn
      rcases lt_or_ge n 2 with hn2 | hn2
      · exact count_of_le (by omega)
      · have h := (count_eq (one_le_two.trans hn2)).2.2 hn2
        interval_cases n <;> norm_num at h <;> exact h
    · have e1 := (multichoose_add_one (by norm_num : (1 / 2 : ℝ) + 1 = 3 / 2) (j + 4)).1
      have e2 := (multichoose_add_one (by norm_num : (3 / 2 : ℝ) + 1 = 5 / 2) (j + 3)).1
      have e3 := (multichoose_add_one (by norm_num : (5 / 2 : ℝ) + 1 = 7 / 2) (j + 2)).1
      have e4 := (multichoose_add_one (by norm_num : (7 / 2 : ℝ) + 1 = 9 / 2) (j + 1)).1
      obtain ⟨e5, e6⟩ := multichoose_add_one (by norm_num : (9 / 2 : ℝ) + 1 = 11 / 2) j
      have e7 := multichoose_four j
      have e8 := multichoose_five j
      rw [(count_eq (by omega)).2.2 (by omega)]
      push_cast at e1 e2 e3 e4 ⊢
      congr 2
      have hd : 0 < 2 * ((j : ℝ) + 5) - 1 := by linarith [j.cast_nonneg (α := ℝ)]
      field_simp
      linear_combination -12288 * (j + 5) * (j + 4) * (j + 3) * (j + 2) * (j + 1) * e1 -
        6144 * (j + 5) * (j + 3) * (j + 2) * (j + 1) * e2 -
        9216 * (j + 5) * (j + 2) * (j + 1) * e3 - 23040 * (j + 5) * (j + 1) * e4 -
        80640 * (j + 5) * e5 + 40320 * e6 - 3264 * (2 * j + 9) * e7 +
        9216 * (2 * j + 9) * e8
    · refine ((((hF 11).mul_left 315).sub ((hF 10).mul_left 384)).add
        ((hF 9).mul_left 35)).add ((hF 8).mul_left 34) |>.mul_left (1 / 64)
        |>.congr_fun fun j => ?_
      norm_num
      ring

end WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
