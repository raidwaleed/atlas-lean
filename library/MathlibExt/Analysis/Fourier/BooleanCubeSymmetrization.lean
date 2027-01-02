/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Fintype

/-!
# Symmetrization and the approximate degree of parity

Minsky-Papert symmetrization on the Boolean cube and the approximate degree of parity (de Wolf,
arXiv:1907.09415, Ch. 11.2). A point `x` of the `n`-dimensional cube is read with `true` as `1` and
`false` as `0`, `|x|` is its number of ones, and its parity is `1` for odd `|x|` and `0` otherwise.

* Let `q` be the average of a real polynomial `p` in `n` variables over all permutations of the
  variables. Its total degree is at most that of `p`, and there is a real polynomial `r` in one
  variable, of degree at most the total degree of `p`, with `q(x) = r(|x|)` at every cube point.
* A real polynomial in `n` variables that is within `1/3` of parity at every cube point has total
  degree at least `n`. The multilinear extension of parity has total degree exactly `n`.

The query lower-bound corollary is not proved here.
-/

@[expose] public section

open scoped BigOperators
namespace BooleanCube

set_option autoImplicit false

/-- |x| -/
def hammingWeight {n : ℕ} (x : BoolCube n) : ℕ := (Finset.univ.filter fun i => x i = true).card

/-- PARITY_N -/
def parityFunction {n : ℕ} (x : BoolCube n) : Bool := decide (Odd (hammingWeight x))

/-- q = (1/N!) Σ_π p ∘ π (de Wolf 11.2) -/
noncomputable def symmetrize {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ := ((n.factorial : ℝ)⁻¹) • ∑ σ : Equiv.Perm (Fin n), MvPolynomial.rename σ p



/-- For a real polynomial `p` in `n` variables and a point `x` of the Boolean cube, read with
`true` as `1` and `false` as `0`, the symmetrization `symmetrize p`, the average of
`p (X_{σ 1}, …, X_{σ n})` over the permutations `σ`, evaluates at `x` to
`(n!)⁻¹ * ∑ σ, p (x_{σ 1}, …, x_{σ n})`. -/
theorem eval_symmetrize {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (x : BoolCube n) : MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) (symmetrize p) = (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), MvPolynomial.eval (fun i => if x (σ i) then (1 : ℝ) else 0) p := by
  simp only [symmetrize, MvPolynomial.smul_eval, map_sum, MvPolynomial.eval_rename,
    Function.comp_def]



/-- deg q ≤ deg p -/
theorem totalDegree_symmetrize_le {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : (symmetrize p).totalDegree ≤ p.totalDegree := by
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  exact MvPolynomial.totalDegree_finsetSum_le fun σ _ => MvPolynomial.totalDegree_rename_le σ p

/-- Precomposing a cube point with a permutation of the coordinates preserves its weight. -/
private theorem hammingWeight_comp_perm {n : ℕ} (x : BoolCube n) (σ : Equiv.Perm (Fin n)) :
    hammingWeight (fun i => x (σ i)) = hammingWeight x :=
  Finset.card_equiv σ fun i => by simp

/-- Let `T` be a set of `t` of the `n` coordinates and `x` a cube point with `w` true coordinates,
read with `true` as `1` and `false` as `0`. The average of `∏ i ∈ T, x (σ i)` over all permutations
`σ` of the coordinates is `w (w - 1) ⋯ (w - t + 1)` divided by `n (n - 1) ⋯ (n - t + 1)`. -/
private theorem avg_prod_perm {n : ℕ} (T : Finset (Fin n)) (x : BoolCube n) :
    (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∏ i ∈ T, (if x (σ i) then (1 : ℝ) else 0) =
      (hammingWeight x).descFactorial T.card / n.descFactorial T.card := by
  let φ (U : Finset (Fin n)) : ℝ := ∑ σ : Equiv.Perm (Fin n), ∏ i ∈ U, if x (σ i) then 1 else 0
  -- `φ U` depends only on the size of `U`: a permutation carries `T` to any `U` of the same size.
  have hφ : ∀ U ∈ Finset.univ.powersetCard T.card, φ U = φ T := by
    intro U hU
    obtain ⟨τ, rfl⟩ := Equiv.Perm.exists_map_finset_eq T U (Finset.mem_powersetCard.mp hU).2.symm
    exact Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => Finset.prod_map _ _ _
  -- For each `σ`, the sum over the sets `U` of that size counts those inside `{i | x (σ i)}`.
  have hσ (σ : Equiv.Perm (Fin n)) : ∑ U ∈ Finset.univ.powersetCard T.card,
      ∏ i ∈ U, (if x (σ i) then (1 : ℝ) else 0) = (hammingWeight x).choose T.card := by
    have hU (U : Finset (Fin n)) : ∏ i ∈ U, (if x (σ i) then (1 : ℝ) else 0) =
        if U ⊆ Finset.univ.filter fun i => x (σ i) = true then 1 else 0 := by
      simp [Finset.prod_boole, Finset.subset_iff]
    rw [← hammingWeight_comp_perm x σ, hammingWeight, ← Finset.card_powersetCard]
    simp only [hU, Finset.sum_boole]
    congr 2
    ext U
    simp [and_comm]
  -- Sum `φ` over these sets `U` and exchange the two sums.
  have h : (n.factorial : ℝ) * (hammingWeight x).choose T.card = n.choose T.card * φ T := by
    simpa [hσ, Fintype.card_perm] using Finset.sum_comm.trans (Finset.sum_congr rfl hφ)
  have hn : (n.choose T.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (card_finset_fin_le T))
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  field_simp
  linarith

/-- Minsky-Papert symmetrization: q(x) = r(|x|) with deg r ≤ deg p (de Wolf fn. 4: r(z) = Σ_i a_i C(z, i)) -/
theorem exists_polynomial_eval_symmetrize {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ∃ r : Polynomial ℝ, r.natDegree ≤ p.totalDegree ∧ ∀ x : BoolCube n, MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) (symmetrize p) = r.eval (hammingWeight x : ℝ) := by
  refine ⟨∑ s ∈ p.support, Polynomial.C (p.coeff s / n.descFactorial s.support.card) *
    descPochhammer ℝ s.support.card, ?_, fun x => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
      (Polynomial.natDegree_C_mul_le _ _).trans (le_trans ?_ (MvPolynomial.le_totalDegree hs))
    rw [descPochhammer_natDegree, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
  · have hpow (s : Fin n →₀ ℕ) (σ : Equiv.Perm (Fin n)) :
        ∏ i ∈ s.support, (if x (σ i) then (1 : ℝ) else 0) ^ s i =
          ∏ i ∈ s.support, if x (σ i) then 1 else 0 :=
      Finset.prod_congr rfl fun i hi => by simp [ite_pow, Finsupp.mem_support_iff.mp hi]
    rw [eval_symmetrize]
    simp only [MvPolynomial.eval_eq, hpow, Polynomial.eval_finsetSum, Polynomial.eval_C_mul,
      descPochhammer_eval_eq_descFactorial]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, mul_left_comm, avg_prod_perm]
    ring

/-- Symmetrization preserves approximation of parity. -/
private theorem approx_symmetrize {n : ℕ} (p : MvPolynomial (Fin n) ℝ)
    (hp : ∀ x : BoolCube n, |MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) p
      - (if parityFunction x then 1 else 0)| ≤ 1 / 3)
    (x : BoolCube n) :
    |MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) (symmetrize p)
      - (if parityFunction x then 1 else 0)| ≤ 1 / 3 := by
  have h0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  -- Permuting the coordinates of `x` keeps its parity; sum the bounds over all permutations.
  have h := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul Finset.univ _ _ fun (σ : Equiv.Perm (Fin n)) _ => hp fun i => x (σ i))
  simp only [parityFunction, hammingWeight_comp_perm, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at h ⊢
  rw [eval_symmetrize, inv_mul_eq_div, div_sub' h0.ne', abs_div, abs_of_pos h0, div_le_iff₀' h0]
  exact h

/-- deg~_{1/3}(PARITY_N) ≥ N for every real polynomial (covers any multilinear representation the principal leaf picks) -/
theorem le_totalDegree_of_approx_parityFunction {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (hp : ∀ x : BoolCube n, |MvPolynomial.eval (fun i => if x i then (1 : ℝ) else 0) p - (if parityFunction x then 1 else 0)| ≤ 1 / 3) : n ≤ p.totalDegree := by
  obtain ⟨r, hrdeg, hr⟩ := exists_polynomial_eval_symmetrize p
  refine le_trans ?_ hrdeg
  have hval : ∀ k ≤ n, |r.eval (k : ℝ) - if Odd k then 1 else 0| ≤ 1 / 3 := by
    intro k hk
    have hw : hammingWeight (fun i : Fin n => decide ((i : ℕ) < k)) = k := by
      simp [hammingWeight, Fin.card_filter_val_lt, hk]
    have h := approx_symmetrize p hp fun i => decide ((i : ℕ) < k)
    rw [hr, parityFunction, hw] at h
    simpa only [decide_eq_true_eq] using h
  -- `r` takes the value `1 / 2` between any two consecutive integers of `0, 1, …, n`.
  have hroot : ∀ j : Fin n, ∃ c ∈ Set.Ioo (j : ℝ) (j + 1), r.eval c = 1 / 2 := by
    intro j
    have h0 := abs_le.mp (hval j j.isLt.le)
    have h1 := abs_le.mp (hval (j + 1) j.isLt)
    push_cast at h1
    by_cases hj : Odd (j : ℕ) <;>
      simp only [hj, Nat.odd_add_one, not_true_eq_false, not_false_eq_true, ↓reduceIte] at h0 h1
    · exact intermediate_value_Ioo' (lt_add_one _).le r.continuousOn ⟨by linarith, by linarith⟩
    · exact intermediate_value_Ioo (lt_add_one _).le r.continuousOn ⟨by linarith, by linarith⟩
  choose c hc hc2 using hroot
  have hmono : StrictMono c := fun i j hij => (hc i).2.trans_le <|
    le_trans (by exact_mod_cast Fin.lt_def.mp hij) (hc j).1.le
  by_contra! hlt
  have h := Polynomial.eq_of_natDegree_lt_card_of_eval_eq r (Polynomial.C (1 / 2)) hmono.injective
    (by simpa using hc2) (by simpa using hlt)
  exact absurd (hval 0 n.zero_le) (by norm_num [h])

/-- The multilinear extension of parity has degree at most `n`. -/
private theorem totalDegree_multilinearExtension_parity_le (n : ℕ) :
    (multilinearExtension (parityFunction (n := n))).totalDegree ≤ n := by
  refine MvPolynomial.totalDegree_finsetSum_le fun x _ =>
    (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ 1 fun i _ => ?_).trans (by simp))
  split_ifs
  · exact (MvPolynomial.totalDegree_X _).le
  · exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- matching upper bound: the exact multilinear representation has degree N, so deg~_{1/3}(PARITY_N) = N -/
theorem booleanDegree_parityFunction (n : ℕ) : booleanDegree (parityFunction (n := n)) = n := by
  refine le_antisymm (totalDegree_multilinearExtension_parity_le n)
    (le_totalDegree_of_approx_parityFunction _ fun x => ?_)
  simp [eval_multilinearExtension]

end BooleanCube
