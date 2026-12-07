/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Occupancy and longevity moments from the fundamental matrix

A life cycle with finitely many living stages and an absorbing state, death, is an
absorbing Markov chain. Let `U` be the transient matrix: `U i j` is the probability that a
living individual in stage `j` is alive and in stage `i` one time step later, with spectral
radius below `1`. A path of the chain from a starting stage `j` is the list of living
stages visited before absorption (`pathWeight`); the occupancy count `occCount j l i` is
the number of time steps the path `l` spends in stage `i`, and `longevity l` is the time to
absorption along `l`.

The fundamental matrix `N = (I - U)⁻¹` (`fundamentalMatrix`) exists, and its entries are
the expected occupancy times. The variances of the occupancy times are the entries of
`V = (2 N_dg - I) N - N ⊙ N` (`occVarMatrix`), where `N_dg` is the diagonal matrix with
the diagonal of `N` and `⊙` (`Matrix.hadamard`) is the elementwise product. The longevity
`η` has mean vector `1ᵀ N` (`longMean`) and variance vector `1ᵀ N (2N - I) - η̄ᵀ ⊙ η̄ᵀ`
(`longVar`). The Neumann series `N = ∑ t, U ^ t` is
`Matrix.hasSum_pow_of_spectralRadius_lt_one`, the invertibility of `1 - U` is
`Matrix.isUnit_one_sub_of_spectralRadius_lt_one`, and that `(1 - U)⁻¹` is entrywise
nonnegative is `Matrix.inv_one_sub_nonneg`.

Sources: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell, "Interacting
effects of unobserved heterogeneity and individual stochasticity in the life history of the southern
fulmar", Journal of Animal Ecology (2018), Section 3.4.1, "Longevity and stage occupancy", Eqs.
(4)-(7), doi:10.1111/1365-2656.12752, which credits the formulas to H. Caswell, Matrix Population
Models, 2nd ed. (2001), H. Caswell, "Applications of Markov chains in demography" (2006), and H.
Caswell, "Stage, age and individual stochasticity in demography", Oikos 118 (2009). -/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import MathlibExt.Analysis.SpectralRadiusSummable
public import MathlibExt.Analysis.SpectralRadiusSummableReal
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic

@[expose] public section

namespace WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted

open scoped Topology
open Finset

/-- **Weight of a chain path.** For the transient matrix `U`, `pathWeight U j l` is the weight
of the path from stage `j` through the living stages `l = [x_1, …, x_{k-1}]` followed by
absorption: the product of the entries `U x_{t+1} x_t` along the path times
`1 - ∑ i, U i x_{k-1}` at its last stage (`1 - ∑ i, U i j` when `l = []`). -/
def pathWeight {S : Type*} [Fintype S] [DecidableEq S] (U : Matrix S S ℝ) (j : S) :
    List S → ℝ
  | [] => 1 - ∑ i, U i j
  | x :: l => U x j * pathWeight U x l

/-- **Occupancy count along a path.** `occCount j l i` is the number of time steps the path
`l` from the starting stage `j` spends in stage `i`: the count of `i` in `j :: l` (the
states at times `0, …, k - 1` for a path of length `k - 1`, absorbed at time `k`). -/
def occCount {S : Type*} [Fintype S] [DecidableEq S] (j : S) (l : List S) (i : S) : ℕ :=
  (j :: l).count i

/-- **Longevity along a path.** `longevity l = l.length + 1` is the time to absorption
along the path `l`: an individual following `l` is alive at times `0, …, l.length` and
dead from time `l.length + 1` on. -/
def longevity {S : Type*} [Fintype S] [DecidableEq S] (l : List S) : ℕ :=
  l.length + 1

/-- **Fundamental matrix** `N = (I - U)⁻¹` of the transient matrix `U` (Jenouvrier et al.
2018, Eq. (4)), with Lean's matrix inverse, which is `0` when `1 - U` is not invertible. -/
noncomputable def fundamentalMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : Matrix S S ℝ :=
  (1 - U)⁻¹

/-- **Occupancy variance matrix** `V = (2 N_dg - I) N - N ⊙ N` (Jenouvrier et al. 2018,
Eq. (5)): `N_dg` is the diagonal matrix with the diagonal of the fundamental matrix `N`, and
`⊙` (`Matrix.hadamard`) is the elementwise product. -/
noncomputable def occVarMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : Matrix S S ℝ :=
  let N := fundamentalMatrix U
  (((2 : ℝ) • Matrix.diagonal (Matrix.diag N) - 1) * N) - Matrix.hadamard N N

/-- **Mean longevity vector** `η̄ᵀ = 1ᵀ N` (Jenouvrier et al. 2018, Eq. (6)): the row vector
of ones times the fundamental matrix `N`. -/
noncomputable def longMean {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : S → ℝ :=
  Matrix.vecMul (fun _ => 1) (fundamentalMatrix U)

/-- **Longevity variance vector** `V(ηᵀ) = 1ᵀ N (2N - I) - η̄ᵀ ⊙ η̄ᵀ` (Jenouvrier et al.
2018, Eq. (7)): the row vector `1ᵀ N (2N - I)` minus the pointwise square of the mean
longevity vector. -/
noncomputable def longVar {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ) : S → ℝ :=
  let N := fundamentalMatrix U
  fun j => Matrix.vecMul (fun _ => 1) (N * (((2 : ℝ) • N) - 1)) j -
    longMean U j * longMean U j

/-! ### Private helpers: nonnegativity, summability, and one-step Markov equations -/

section Helpers

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma pathWeight_nonneg {U : Matrix S S ℝ}
    (hU0 : ∀ i j, 0 ≤ U i j) (hUsub : ∀ j, ∑ i, U i j ≤ 1) (j : S) (l : List S) :
    0 ≤ pathWeight U j l := by
  induction l generalizing j with
  | nil => simp only [pathWeight]; linarith [hUsub j]
  | cons x l ih => exact mul_nonneg (hU0 x j) (ih x)

private lemma matrix_pow_nonneg {U : Matrix S S ℝ} (hU0 : ∀ i j, 0 ≤ U i j) :
    ∀ k i j, 0 ≤ (U ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun r _ => mul_nonneg (ih i r) (hU0 r j)

omit [DecidableEq S] in
private lemma matrix_mul_le_mul {A B C D : Matrix S S ℝ}
    (hA0 : ∀ i j, 0 ≤ A i j) (hC0 : ∀ i j, 0 ≤ C i j)
    (hAB : ∀ i j, A i j ≤ B i j) (hCD : ∀ i j, C i j ≤ D i j) (i j : S) :
    (A * C) i j ≤ (B * D) i j := by
  simp only [Matrix.mul_apply]
  refine Finset.sum_le_sum fun r _ => ?_
  exact mul_le_mul (hAB i r) (hCD r j) (hC0 r j) (le_trans (hA0 i r) (hAB i r))

private lemma summable_sq_mul_pow_apply {U : Matrix S S ℝ}
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (i j : S) :
    Summable fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * (U ^ k) i j := by
  let N := fundamentalMatrix U
  have hhas : HasSum (fun k : ℕ => U ^ k) N := Matrix.hasSum_pow_of_spectralRadius_lt_one hρ
  have hhas_ij (a b : S) : HasSum (fun k : ℕ => (U ^ k) a b) (N a b) := by
    have h1 := (Pi.hasSum.mp hhas) a
    exact (Pi.hasSum.mp h1) b
  have hpartial_le (M : ℕ) (a b : S) : (∑ k ∈ range M, U ^ k) a b ≤ N a b := by
    rw [Matrix.sum_apply, ← (hhas_ij a b).tsum_eq]
    exact (hhas_ij a b).summable.sum_le_tsum (range M) fun k _ => matrix_pow_nonneg hU0 k a b
  have hpartial_nonneg (M : ℕ) (a b : S) : 0 ≤ (∑ k ∈ range M, U ^ k) a b := by
    rw [Matrix.sum_apply]
    exact Finset.sum_nonneg fun k _ => matrix_pow_nonneg hU0 k a b
  have hN0 (a b : S) : 0 ≤ N a b := Matrix.inv_one_sub_nonneg hU0 hρ a b
  refine summable_of_sum_range_le
    (fun k => mul_nonneg (sq_nonneg _) (matrix_pow_nonneg hU0 k i j)) (c := 2 * (N * N * N) i j) ?_
  intro M
  set P := ∑ k ∈ range M, U ^ k
  have hP3_le : (P * P * P) i j ≤ (N * N * N) i j := by
    have hP2_le : ∀ a b, (P * P) a b ≤ (N * N) a b := fun a b =>
      matrix_mul_le_mul (hpartial_nonneg M) (hpartial_nonneg M) (hpartial_le M) (hpartial_le M) a b
    have hP2_0 : ∀ a b, 0 ≤ (P * P) a b := fun a b => by
      simp only [Matrix.mul_apply]
      exact Finset.sum_nonneg fun r _ => mul_nonneg (hpartial_nonneg M a r) (hpartial_nonneg M r b)
    exact matrix_mul_le_mul hP2_0 (hpartial_nonneg M) hP2_le (hpartial_le M) i j
  have hP3_eq : (P * P * P) i j =
      ∑ a ∈ range M, ∑ b ∈ range M, ∑ c ∈ range M, (U ^ (a + b + c)) i j := by
    have h1 : P * P * P = ∑ a ∈ range M, ∑ b ∈ range M, ∑ c ∈ range M, U ^ (a + b + c) := by
      simp only [P, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => ?_
      rw [← pow_add, ← pow_add]
      congr 1; omega
    rw [h1]
    simp only [Matrix.sum_apply]
  have hlower :
      ∑ k ∈ range M, (((k + 1) * (k + 2) : ℕ) : ℝ) / 2 * (U ^ k) i j ≤ (P * P * P) i j := by
    rw [hP3_eq]
    let T := (range M ×ˢ range M) ×ˢ range M
    have hT_eq : (∑ a ∈ range M, ∑ b ∈ range M, ∑ c ∈ range M, (U ^ (a + b + c)) i j) =
        ∑ p ∈ T, (U ^ (p.1.1 + p.1.2 + p.2)) i j := by
      simp only [T, Finset.sum_product]
    rw [hT_eq]
    have hsub : (range M).biUnion (fun k => T.filter fun p => p.1.1 + p.1.2 + p.2 = k) ⊆ T := by
      intro p hp
      obtain ⟨_, _, hp'⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp').1
    have hdisj : ((range M) : Set ℕ).PairwiseDisjoint
        (fun k => T.filter fun p => p.1.1 + p.1.2 + p.2 = k) := by
      intro k1 _ k2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_le : ∑ k ∈ range M, ∑ p ∈ T.filter (fun p => p.1.1 + p.1.2 + p.2 = k),
        (U ^ (p.1.1 + p.1.2 + p.2)) i j ≤ ∑ p ∈ T, (U ^ (p.1.1 + p.1.2 + p.2)) i j := by
      rw [← Finset.sum_biUnion hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => matrix_pow_nonneg hU0 _ i j
    refine le_trans ?_ hsum_le
    refine Finset.sum_le_sum fun k hk => ?_
    have hkM : k < M := Finset.mem_range.mp hk
    have hcongr : ∑ p ∈ T.filter (fun p => p.1.1 + p.1.2 + p.2 = k),
        (U ^ (p.1.1 + p.1.2 + p.2)) i j =
        ((T.filter fun p => p.1.1 + p.1.2 + p.2 = k).card : ℝ) * (U ^ k) i j := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    refine mul_le_mul_of_nonneg_right ?_ (matrix_pow_nonneg hU0 k i j)
    -- Card of {(a,b,c) ∈ T | a + b + c = k} = (k + 1) * (k + 2) / 2
    have hcard : 2 * (T.filter fun p => p.1.1 + p.1.2 + p.2 = k).card = (k + 1) * (k + 2) := by
      have hfib : (T.filter fun p => p.1.1 + p.1.2 + p.2 = k).card =
          ∑ a ∈ range (k + 1), (k + 1 - a) := by
        rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (ℕ × ℕ) × ℕ => p.1.1)
          (t := range (k + 1)) (fun p hp => Finset.mem_range.mpr (by
            have := (Finset.mem_filter.mp hp).2; dsimp only; omega))]
        refine Finset.sum_congr rfl fun a ha => ?_
        have hak : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        symm
        rw [← Finset.card_range (k + 1 - a)]
        refine Finset.card_bij (fun b _ => ((a, b), k - a - b)) ?_ ?_ ?_
        · intro b hb
          have hbk : b < k + 1 - a := Finset.mem_range.mp hb
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, trivial⟩
        · intro b1 _ b2 _ heq
          exact congrArg (fun p => p.1.2) heq
        · intro p hp
          simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
          refine ⟨p.1.2, Finset.mem_range.mpr (by omega), ?_⟩
          ext <;> dsimp <;> omega
      rw [hfib]
      clear hk hkM hcongr hfib
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ']
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        rw [mul_add, ih]
        ring
    have hcardR : (2 : ℝ) * ((T.filter fun p => p.1.1 + p.1.2 + p.2 = k).card : ℝ) =
        (((k + 1) * (k + 2) : ℕ) : ℝ) := by exact_mod_cast hcard
    linarith
  have hsq_le : ∑ k ∈ range M, ((k + 1 : ℕ) : ℝ) ^ 2 * (U ^ k) i j ≤
      2 * ∑ k ∈ range M, (((k + 1) * (k + 2) : ℕ) : ℝ) / 2 * (U ^ k) i j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have h1 : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 * ((((k + 1) * (k + 2) : ℕ) : ℝ) / 2) := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; nlinarith
    have h2 : 2 * ((((k + 1) * (k + 2) : ℕ) : ℝ) / 2 * (U ^ k) i j) =
        (2 * ((((k + 1) * (k + 2) : ℕ) : ℝ) / 2)) * (U ^ k) i j := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right h1 (matrix_pow_nonneg hU0 k i j)
  linarith

private lemma sum_ofFn_pathWeight {U : Matrix S S ℝ} :
    ∀ k : ℕ, ∀ j : S,
      (∑ f : Fin k → S, pathWeight U j (List.ofFn f)) =
        ∑ i : S, (1 - ∑ r, U r i) * (U ^ k) i j := by
  intro k
  induction k with
  | zero =>
    intro j
    rw [Fintype.sum_unique]
    simp only [List.ofFn_zero, pathWeight, pow_zero, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  | succ k ih =>
    intro j
    have heq := (Equiv.sum_comp (Fin.consEquiv fun _ : Fin (k + 1) => S)
      (fun f => pathWeight U j (List.ofFn f))).symm
    rw [heq, Fintype.sum_prod_type]
    have hcons : ∀ (x : S) (f : Fin k → S),
        pathWeight U j (List.ofFn (Fin.consEquiv _ (x, f))) =
          U x j * pathWeight U x (List.ofFn f) := by
      intro x f
      simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, pathWeight]
    simp_rw [hcons, ← Finset.mul_sum, ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by ring

private lemma summable_pathWeight_longevity_sq {U : Matrix S S ℝ}
    (hU0 : ∀ i j, 0 ≤ U i j) (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    Summable fun l : List S => pathWeight U j l * (longevity l : ℝ) ^ 2 := by
  have hsum_k : Summable fun k : ℕ =>
      ∑ f : Fin k → S, pathWeight U j (List.ofFn f) * (longevity (List.ofFn f) : ℝ) ^ 2 := by
    have hsimp : ∀ k : ℕ,
        (∑ f : Fin k → S, pathWeight U j (List.ofFn f) * (longevity (List.ofFn f) : ℝ) ^ 2) =
          ((k + 1 : ℕ) : ℝ) ^ 2 * ∑ i : S, (1 - ∑ r, U r i) * (U ^ k) i j := by
      intro k
      have hlen : ∀ f : Fin k → S, (longevity (List.ofFn f) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) ^ 2 := by
        intro f; simp [longevity]
      simp_rw [hlen, ← Finset.sum_mul, sum_ofFn_pathWeight, mul_comm]
    simp_rw [hsimp]
    have hbd : Summable fun k : ℕ => ∑ i : S, ((k + 1 : ℕ) : ℝ) ^ 2 * (U ^ k) i j :=
      summable_sum fun i _ => summable_sq_mul_pow_apply hU0 hρ i j
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hbd
    · exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ =>
        mul_nonneg (by linarith [hUsub i]) (matrix_pow_nonneg hU0 k i j))
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have hle1 : 1 - ∑ r, U r i ≤ 1 := by
        linarith [Finset.sum_nonneg fun r (_ : r ∈ univ) => hU0 r i]
      have h1 : (1 - ∑ r, U r i) * (U ^ k) i j ≤ (U ^ k) i j := by
        nlinarith [matrix_pow_nonneg hU0 k i j]
      nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]
  refine summable_of_sum_le
    (fun l => mul_nonneg (pathWeight_nonneg hU0 hUsub j l) (sq_nonneg _))
    (c := ∑' k : ℕ, ∑ f : Fin k → S,
      pathWeight U j (List.ofFn f) * (longevity (List.ofFn f) : ℝ) ^ 2) ?_
  intro F
  let M := F.sup List.length + 1
  have hsub : F ⊆ (range M).biUnion fun k => (univ : Finset (Fin k → S)).image List.ofFn := by
    intro l hl
    rw [Finset.mem_biUnion]
    refine ⟨l.length, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hl)), ?_⟩
    exact Finset.mem_image.mpr ⟨l.get, Finset.mem_univ _, List.ofFn_get l⟩
  have hdisj : ((range M) : Set ℕ).PairwiseDisjoint
      (fun k => (univ : Finset (Fin k → S)).image List.ofFn) := by
    intro k1 _ k2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    obtain ⟨f1, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨f2, -, heq⟩ := Finset.mem_image.mp h2
    have hlen := congrArg List.length heq
    simp only [List.length_ofFn] at hlen
    exact hne hlen.symm
  calc ∑ l ∈ F, pathWeight U j l * (longevity l : ℝ) ^ 2
      ≤ ∑ l ∈ (range M).biUnion (fun k => (univ : Finset (Fin k → S)).image List.ofFn),
          pathWeight U j l * (longevity l : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun l _ _ =>
          mul_nonneg (pathWeight_nonneg hU0 hUsub j l) (sq_nonneg _)
    _ = ∑ k ∈ range M, ∑ f : Fin k → S,
          pathWeight U j (List.ofFn f) * (longevity (List.ofFn f) : ℝ) ^ 2 := by
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_image fun f1 _ f2 _ h => List.ofFn_injective h]
    _ ≤ ∑' k : ℕ, ∑ f : Fin k → S,
          pathWeight U j (List.ofFn f) * (longevity (List.ofFn f) : ℝ) ^ 2 :=
        hsum_k.sum_le_tsum (range M) fun k _ =>
          Finset.sum_nonneg fun f _ =>
            mul_nonneg (pathWeight_nonneg hU0 hUsub j _) (sq_nonneg _)

private lemma summable_pathWeight {U : Matrix S S ℝ}
    (hU0 : ∀ i j, 0 ≤ U i j) (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    Summable fun l : List S => pathWeight U j l := by
  refine Summable.of_nonneg_of_le (fun l => pathWeight_nonneg hU0 hUsub j l) (fun l => ?_)
    (summable_pathWeight_longevity_sq hU0 hUsub hρ j)
  have h1 : (1 : ℝ) ≤ (longevity l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (longevity l : ℝ) := by exact_mod_cast Nat.succ_pos l.length
    nlinarith
  nlinarith [pathWeight_nonneg hU0 hUsub j l]

private lemma summable_pathWeight_longevity {U : Matrix S S ℝ}
    (hU0 : ∀ i j, 0 ≤ U i j) (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    Summable fun l : List S => pathWeight U j l * (longevity l : ℝ) := by
  refine Summable.of_nonneg_of_le
    (fun l => mul_nonneg (pathWeight_nonneg hU0 hUsub j l) (Nat.cast_nonneg _)) (fun l => ?_)
    (summable_pathWeight_longevity_sq hU0 hUsub hρ j)
  have h1 : (longevity l : ℝ) ≤ (longevity l : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (longevity l : ℝ) := by exact_mod_cast Nat.succ_pos l.length
    nlinarith
  exact mul_le_mul_of_nonneg_left h1 (pathWeight_nonneg hU0 hUsub j l)

private lemma occCount_le_longevity (j : S) (l : List S) (i : S) :
    occCount j l i ≤ longevity l := by
  simpa [occCount, longevity] using List.count_le_length (a := i) (l := j :: l)

private lemma summable_pathWeight_occCount {U : Matrix S S ℝ}
    (hU0 : ∀ i j, 0 ≤ U i j) (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (i j : S) :
    Summable fun l : List S => pathWeight U j l * (occCount j l i : ℝ) := by
  refine Summable.of_nonneg_of_le
    (fun l => mul_nonneg (pathWeight_nonneg hU0 hUsub j l) (Nat.cast_nonneg _)) (fun l => ?_)
    (summable_pathWeight_longevity hU0 hUsub hρ j)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast occCount_le_longevity j l i)
    (pathWeight_nonneg hU0 hUsub j l)

private lemma summable_pathWeight_occCount_sq {U : Matrix S S ℝ}
    (hU0 : ∀ i j, 0 ≤ U i j) (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (i j : S) :
    Summable fun l : List S => pathWeight U j l * (occCount j l i : ℝ) ^ 2 := by
  refine Summable.of_nonneg_of_le
    (fun l => mul_nonneg (pathWeight_nonneg hU0 hUsub j l) (sq_nonneg _)) (fun l => ?_)
    (summable_pathWeight_longevity_sq hU0 hUsub hρ j)
  have hle : (occCount j l i : ℝ) ≤ (longevity l : ℝ) := by
    exact_mod_cast occCount_le_longevity j l i
  have hsq : (occCount j l i : ℝ) ^ 2 ≤ (longevity l : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) (occCount j l i)]
  exact mul_le_mul_of_nonneg_left hsq (pathWeight_nonneg hU0 hUsub j l)

omit [DecidableEq S] in
/-- One-step decomposition of a summable function on `List S`. -/
private lemma tsum_list_eq {f : List S → ℝ} (hf : Summable f) :
    (∑' l : List S, f l) = f [] + ∑ x : S, ∑' l : List S, f (x :: l) := by
  classical
  rw [hf.tsum_eq_add_tsum_ite ([] : List S)]
  congr 1
  let s : Set (List S) := {l | l ≠ []}
  let e : S × List S ≃ s :=
    { toFun := fun p => ⟨p.1 :: p.2, List.cons_ne_nil p.1 p.2⟩
      invFun := fun l => match l with
        | ⟨[], h⟩ => absurd rfl h
        | ⟨x :: xs, _⟩ => (x, xs)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨l, hl⟩ => by cases l with | nil => exact absurd rfl hl | cons _ _ => rfl }
  have hsub : (∑' l : List S, if l = [] then 0 else f l) = ∑' l : s, f l.1 := by
    rw [tsum_subtype s f]
    refine tsum_congr fun l => ?_
    by_cases h : l = [] <;> simp [s, Set.indicator, h]
  rw [hsub, ← e.tsum_eq (fun l : s => f l.1)]
  have hprod : Summable fun p : S × List S => f (p.1 :: p.2) :=
    hf.comp_injective fun p1 p2 h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
  have hprodx (x : S) : Summable fun l : List S => f (x :: l) :=
    hprod.comp_injective fun l1 l2 h => (Prod.mk.inj h).2
  change (∑' p : S × List S, f (p.1 :: p.2)) = _
  rw [hprod.tsum_prod' hprodx, tsum_fintype]

private lemma one_sub_mul_fundamentalMatrix {U : Matrix S S ℝ}
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    (1 - U) * fundamentalMatrix U = 1 := by
  have hdet : IsUnit (1 - U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ)
  exact Matrix.mul_nonsing_inv (1 - U) hdet

private lemma fundamentalMatrix_mul_one_sub {U : Matrix S S ℝ}
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    fundamentalMatrix U * (1 - U) = 1 := by
  have hdet : IsUnit (1 - U).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_spectralRadius_lt_one hρ)
  exact Matrix.nonsing_inv_mul (1 - U) hdet

private lemma vecMul_eq_of_vecMul_one_sub {U : Matrix S S ℝ}
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1)
    {v w : S → ℝ} (h : Matrix.vecMul v (1 - U) = w) :
    v = Matrix.vecMul w (fundamentalMatrix U) := by
  have h1 := congrArg (fun u => Matrix.vecMul u (fundamentalMatrix U)) h
  rw [Matrix.vecMul_vecMul, one_sub_mul_fundamentalMatrix hρ, Matrix.vecMul_one] at h1
  exact h1

private lemma matrix_eq_of_mul_one_sub {U : Matrix S S ℝ}
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1)
    {M B : Matrix S S ℝ} (h : M * (1 - U) = B) :
    M = B * fundamentalMatrix U := by
  have h1 := congrArg (fun A => A * fundamentalMatrix U) h
  rw [Matrix.mul_assoc, one_sub_mul_fundamentalMatrix hρ, Matrix.mul_one] at h1
  exact h1

private lemma tsum_pathWeight_eq_one {U : Matrix S S ℝ}
    (hU0 : ∀ i j, 0 ≤ U i j) (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) (j : S) :
    (∑' l : List S, pathWeight U j l) = 1 := by
  let W : S → ℝ := fun s => ∑' l : List S, pathWeight U s l
  have hstep : ∀ s : S, W s = (1 - ∑ x, U x s) + ∑ x, U x s * W x := by
    intro s
    have h := tsum_list_eq (summable_pathWeight hU0 hUsub hρ s)
    simp only [pathWeight, tsum_mul_left] at h
    exact h
  have hvec : Matrix.vecMul W (1 - U) = Matrix.vecMul (fun _ => 1) (1 - U) := by
    funext s
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, one_mul]
    have hs := hstep s
    have hcomm : ∑ x, W x * U x s = ∑ x, U x s * W x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    linarith
  have hW := vecMul_eq_of_vecMul_one_sub hρ hvec
  rw [Matrix.vecMul_vecMul, one_sub_mul_fundamentalMatrix hρ, Matrix.vecMul_one] at hW
  exact congrFun hW j

end Helpers

/-- **Occupancy times from the fundamental matrix.** Let `U` be the transient matrix of a life
cycle with finitely many living stages `S`: entries nonnegative with column sums at most `1` (the
death probabilities `1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each
path `l` from stage `j` by `pathWeight U j l`. Then the fundamental matrix `N = (1 - U)⁻¹` has as
its entry `N i j` the expected number of time steps that an individual starting in stage `j` spends
in stage `i`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (4), doi:10.1111/1365-2656.12752, crediting H. Caswell (2001,
2006, 2009). -/
public theorem fundamentalMatrix_occupancy_mean {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ i j, (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ)) = fundamentalMatrix U i j := by
  let M : Matrix S S ℝ := fun i j => ∑' l : List S, pathWeight U j l * (occCount j l i : ℝ)
  have hstep : M * (1 - U) = 1 := by
    ext i j
    have h1 := tsum_list_eq (summable_pathWeight_occCount hU0 hUsub hρ i j)
    have hcons (x : S) (l : List S) :
        pathWeight U j (x :: l) * (occCount j (x :: l) i : ℝ) =
          U x j * ((if i = j then (1 : ℝ) else 0) * pathWeight U x l +
            pathWeight U x l * (occCount x l i : ℝ)) := by
      have hcnt : occCount j (x :: l) i = (if i = j then 1 else 0) + occCount x l i := by
        simp only [occCount, List.count_cons, beq_iff_eq]
        by_cases hij : i = j <;> simp [hij, eq_comm, add_comm]
      rw [pathWeight, hcnt]
      split_ifs <;> (push_cast; ring)
    have hsum_x (x : S) :
        (∑' l : List S, pathWeight U j (x :: l) * (occCount j (x :: l) i : ℝ)) =
          U x j * ((if i = j then (1 : ℝ) else 0) + M i x) := by
      simp_rw [hcons x, tsum_mul_left]
      congr 1
      rw [((summable_pathWeight hU0 hUsub hρ x).mul_left _).tsum_add
        (summable_pathWeight_occCount hU0 hUsub hρ i x),
        tsum_mul_left, tsum_pathWeight_eq_one hU0 hUsub hρ x, mul_one]
    simp_rw [hsum_x] at h1
    have hnil : pathWeight U j [] * (occCount j [] i : ℝ) =
        (1 - ∑ x, U x j) * (if i = j then (1 : ℝ) else 0) := by
      by_cases hij : i = j <;> simp [pathWeight, occCount, hij, eq_comm]
    rw [hnil] at h1
    have hMij : M i j = (if i = j then (1 : ℝ) else 0) + ∑ x, U x j * M i x := by
      have hdist : ∑ x, U x j * ((if i = j then (1 : ℝ) else 0) + M i x) =
          (∑ x, U x j) * (if i = j then (1 : ℝ) else 0) + ∑ x, U x j * M i x := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      linarith
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    have hcomm : ∑ x, M i x * U x j = ∑ x, U x j * M i x :=
      Finset.sum_congr rfl fun x _ => mul_comm _ _
    linarith
  have hMeq := matrix_eq_of_mul_one_sub hρ hstep
  rw [Matrix.one_mul] at hMeq
  intro i j
  exact congrFun (congrFun hMeq i) j

/-- **Variances of the occupancy times.** Let `U` be the transient matrix of a life cycle with
finitely many living stages `S`: entries nonnegative with column sums at most `1` (the death
probabilities `1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path
`l` from stage `j` by `pathWeight U j l`. Then the variance of the number of time steps that an
individual starting in stage `j` spends in stage `i` is the entry `V i j` of
`V = (2 N_dg - I) N - N ⊙ N`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (5), doi:10.1111/1365-2656.12752, crediting H. Caswell (2001,
2006, 2009). -/
public theorem occVarMatrix_occupancy_variance {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ i j, (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ) ^ 2) -
        (∑' l : List S, pathWeight U j l * (occCount j l i : ℝ)) ^ 2 = occVarMatrix U i j := by
  let N := fundamentalMatrix U
  let Q : Matrix S S ℝ := fun i j => ∑' l : List S, pathWeight U j l * (occCount j l i : ℝ) ^ 2
  have hmean := fundamentalMatrix_occupancy_mean U hU0 hUsub hρ
  have hNU : N * U = N - 1 := by
    have h1 := fundamentalMatrix_mul_one_sub hρ
    rw [Matrix.mul_sub, Matrix.mul_one] at h1
    ext i j
    have := congrFun (congrFun h1 i) j
    simp only [Matrix.sub_apply] at this ⊢
    linarith
  have hstep : Q * (1 - U) = (2 : ℝ) • Matrix.diagonal (Matrix.diag N) - 1 := by
    ext i j
    have h1 := tsum_list_eq (summable_pathWeight_occCount_sq hU0 hUsub hρ i j)
    have hcons (x : S) (l : List S) :
        pathWeight U j (x :: l) * (occCount j (x :: l) i : ℝ) ^ 2 =
          U x j * ((if i = j then (1 : ℝ) else 0) * pathWeight U x l +
            (2 * (if i = j then (1 : ℝ) else 0)) * (pathWeight U x l * (occCount x l i : ℝ)) +
            pathWeight U x l * (occCount x l i : ℝ) ^ 2) := by
      have hcnt : occCount j (x :: l) i = (if i = j then 1 else 0) + occCount x l i := by
        simp only [occCount, List.count_cons, beq_iff_eq]
        by_cases hij : i = j <;> simp [hij, eq_comm, add_comm]
      rw [pathWeight, hcnt]
      split_ifs <;> (push_cast; ring)
    have hsum_x (x : S) :
        (∑' l : List S, pathWeight U j (x :: l) * (occCount j (x :: l) i : ℝ) ^ 2) =
          U x j * ((if i = j then (1 : ℝ) else 0) +
            2 * (if i = j then (1 : ℝ) else 0) * N i x + Q i x) := by
      simp_rw [hcons x, tsum_mul_left]
      congr 1
      have hs1 := (summable_pathWeight hU0 hUsub hρ x).mul_left (if i = j then (1 : ℝ) else 0)
      have hs2 := (summable_pathWeight_occCount hU0 hUsub hρ i x).mul_left
        (2 * (if i = j then (1 : ℝ) else 0))
      have hs3 := summable_pathWeight_occCount_sq hU0 hUsub hρ i x
      rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left, tsum_mul_left,
        tsum_pathWeight_eq_one hU0 hUsub hρ x, hmean i x, mul_one]
    simp_rw [hsum_x] at h1
    have hnil : pathWeight U j [] * (occCount j [] i : ℝ) ^ 2 =
        (1 - ∑ x, U x j) * (if i = j then (1 : ℝ) else 0) := by
      by_cases hij : i = j <;> simp [pathWeight, occCount, hij, eq_comm]
    rw [hnil] at h1
    have hdist : ∑ x, U x j * ((if i = j then (1 : ℝ) else 0) +
          2 * (if i = j then (1 : ℝ) else 0) * N i x + Q i x) =
        (∑ x, U x j) * (if i = j then (1 : ℝ) else 0) +
          2 * (if i = j then (1 : ℝ) else 0) * (∑ x, N i x * U x j) + ∑ x, Q i x * U x j := by
      have hterm : ∀ x, U x j * ((if i = j then (1 : ℝ) else 0) +
            2 * (if i = j then (1 : ℝ) else 0) * N i x + Q i x) =
          U x j * (if i = j then (1 : ℝ) else 0) +
            2 * (if i = j then (1 : ℝ) else 0) * (N i x * U x j) + Q i x * U x j := by
        intro x; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [hdist] at h1
    have hNU_ij : ∑ x, N i x * U x j = N i j - (1 : Matrix S S ℝ) i j := by
      have := congrFun (congrFun hNU i) j
      simpa only [Matrix.mul_apply, Matrix.sub_apply] using this
    rw [hNU_ij] at h1
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.diag_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, Matrix.one_apply_eq] at h1 ⊢
      linarith
    · simp only [hij, ↓reduceIte] at h1 ⊢
      linarith
  have hQeq := matrix_eq_of_mul_one_sub hρ hstep
  intro i j
  rw [hmean i j]
  have hQij : Q i j = (((2 : ℝ) • Matrix.diagonal (Matrix.diag N) - 1) * N) i j :=
    congrFun (congrFun hQeq i) j
  change Q i j - N i j ^ 2 = occVarMatrix U i j
  rw [hQij, occVarMatrix]
  simp only [Matrix.sub_apply, Matrix.hadamard_apply, sq, N]

/-- **Mean longevity.** Let `U` be the transient matrix of a life cycle with finitely many living
stages `S`: entries nonnegative with column sums at most `1` (the death probabilities
`1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path `l` from stage
`j` by `pathWeight U j l`. Then the mean longevity (time to absorption) of an individual starting in
stage `j` is the entry `j` of `η̄ᵀ = 1ᵀ N`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (6), doi:10.1111/1365-2656.12752, crediting H. Caswell
(2009). -/
public theorem longMean_longevity_mean {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ j, (∑' l : List S, pathWeight U j l * (longevity l : ℝ)) = longMean U j := by
  let L : S → ℝ := fun j => ∑' l : List S, pathWeight U j l * (longevity l : ℝ)
  have hstep : Matrix.vecMul L (1 - U) = fun _ => 1 := by
    funext j
    have h1 := tsum_list_eq (summable_pathWeight_longevity hU0 hUsub hρ j)
    have hcons (x : S) (l : List S) :
        pathWeight U j (x :: l) * (longevity (x :: l) : ℝ) =
          U x j * (pathWeight U x l + pathWeight U x l * (longevity l : ℝ)) := by
      simp only [pathWeight, longevity, List.length_cons]
      push_cast; ring
    have hsum_x (x : S) :
        (∑' l : List S, pathWeight U j (x :: l) * (longevity (x :: l) : ℝ)) =
          U x j * (1 + L x) := by
      simp_rw [hcons x, tsum_mul_left]
      congr 1
      rw [(summable_pathWeight hU0 hUsub hρ x).tsum_add
        (summable_pathWeight_longevity hU0 hUsub hρ x),
        tsum_pathWeight_eq_one hU0 hUsub hρ x]
    simp_rw [hsum_x] at h1
    have hnil : pathWeight U j [] * (longevity ([] : List S) : ℝ) = 1 - ∑ x, U x j := by
      simp [pathWeight, longevity]
    rw [hnil] at h1
    have hdist : ∑ x, U x j * (1 + L x) = (∑ x, U x j) + ∑ x, L x * U x j := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun x _ => mul_comm _ _
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    linarith
  have hLeq := vecMul_eq_of_vecMul_one_sub hρ hstep
  intro j
  exact congrFun hLeq j

/-- **Variance of longevity.** Let `U` be the transient matrix of a life cycle with finitely many
living stages `S`: entries nonnegative with column sums at most `1` (the death probabilities
`1 - ∑ i, U i j` are nonnegative) and spectral radius below `1`, and weigh each path `l` from stage
`j` by `pathWeight U j l`. Then the variance of the longevity of an individual starting in stage `j`
is the entry `j` of `V(ηᵀ) = 1ᵀ N (2N - I) - η̄ᵀ ⊙ η̄ᵀ`.

Source: S. Jenouvrier, L. M. Aubry, C. Barbraud, H. Weimerskirch and H. Caswell,
"Interacting effects of unobserved heterogeneity and individual stochasticity in the life
history of the southern fulmar", Journal of Animal Ecology (2018), Section 3.4.1,
"Longevity and stage occupancy", Eq. (7), doi:10.1111/1365-2656.12752, crediting H. Caswell
(2009). -/
public theorem longVar_longevity_variance {S : Type*} [Fintype S] [DecidableEq S]
    (U : Matrix S S ℝ)
    (hU0 : ∀ i j, 0 ≤ U i j)
    (hUsub : ∀ j, ∑ i, U i j ≤ 1)
    (hρ : spectralRadius ℂ (U.map (algebraMap ℝ ℂ)) < 1) :
    ∀ j, (∑' l : List S, pathWeight U j l * (longevity l : ℝ) ^ 2) -
        (∑' l : List S, pathWeight U j l * (longevity l : ℝ)) ^ 2 = longVar U j := by
  let N := fundamentalMatrix U
  let L2 : S → ℝ := fun j => ∑' l : List S, pathWeight U j l * (longevity l : ℝ) ^ 2
  have hmean := longMean_longevity_mean U hU0 hUsub hρ
  have hLU : ∀ j, ∑ x, longMean U x * U x j = longMean U j - 1 := by
    intro j
    have h1 : Matrix.vecMul (longMean U) (1 - U) = fun _ => 1 := by
      rw [longMean, Matrix.vecMul_vecMul, fundamentalMatrix_mul_one_sub hρ, Matrix.vecMul_one]
    have hj := congrFun h1 j
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hj
    linarith
  have hstep : Matrix.vecMul L2 (1 - U) = Matrix.vecMul (fun _ => 1) ((2 : ℝ) • N - 1) := by
    funext j
    have h1 := tsum_list_eq (summable_pathWeight_longevity_sq hU0 hUsub hρ j)
    have hcons (x : S) (l : List S) :
        pathWeight U j (x :: l) * (longevity (x :: l) : ℝ) ^ 2 =
          U x j * (pathWeight U x l + 2 * (pathWeight U x l * (longevity l : ℝ)) +
            pathWeight U x l * (longevity l : ℝ) ^ 2) := by
      simp only [pathWeight, longevity, List.length_cons]
      push_cast; ring
    have hsum_x (x : S) :
        (∑' l : List S, pathWeight U j (x :: l) * (longevity (x :: l) : ℝ) ^ 2) =
          U x j * (1 + 2 * longMean U x + L2 x) := by
      simp_rw [hcons x, tsum_mul_left]
      congr 1
      have hs1 := summable_pathWeight hU0 hUsub hρ x
      have hs2 := (summable_pathWeight_longevity hU0 hUsub hρ x).mul_left 2
      have hs3 := summable_pathWeight_longevity_sq hU0 hUsub hρ x
      rw [(hs1.add hs2).tsum_add hs3, hs1.tsum_add hs2, tsum_mul_left,
        tsum_pathWeight_eq_one hU0 hUsub hρ x, hmean x]
    simp_rw [hsum_x] at h1
    have hnil : pathWeight U j [] * (longevity ([] : List S) : ℝ) ^ 2 = 1 - ∑ x, U x j := by
      simp [pathWeight, longevity]
    rw [hnil] at h1
    have hdist : ∑ x, U x j * (1 + 2 * longMean U x + L2 x) =
        (∑ x, U x j) + 2 * (∑ x, longMean U x * U x j) + ∑ x, L2 x * U x j := by
      have hterm : ∀ x, U x j * (1 + 2 * longMean U x + L2 x) =
          U x j + 2 * (longMean U x * U x j) + L2 x * U x j := fun x => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hdist, hLU j] at h1
    have hrhs : Matrix.vecMul (fun _ => 1) ((2 : ℝ) • N - 1) j = 2 * longMean U j - 1 := by
      simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, longMean, N]
    rw [hrhs]
    simp only [Matrix.vecMul, dotProduct, Matrix.sub_apply, Matrix.one_apply, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    linarith
  have hL2eq := vecMul_eq_of_vecMul_one_sub hρ hstep
  rw [Matrix.vecMul_vecMul] at hL2eq
  have hcomm : ((2 : ℝ) • N - 1) * N = N * ((2 : ℝ) • N - 1) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
  rw [hcomm] at hL2eq
  intro j
  rw [hmean j]
  change L2 j - longMean U j ^ 2 = longVar U j
  rw [congrFun hL2eq j, longVar, sq]

end WantedExt.Biology.Ecology.FundamentalMatrixMomentsWanted
