/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectrum of a Hermitian tridiagonal Toeplitz matrix
-/

open Matrix Polynomial
open scoped ComplexConjugate ComplexOrder

namespace MathlibExt

private theorem angle_bounds {n : ℕ} (k : Fin n) :
    ((k.val : ℝ) + 1) * Real.pi / (n + 1 : ℝ) ∈ Set.Ioo 0 Real.pi := by
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ (by positivity), mul_comm Real.pi]
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ k.isLt) Real.pi_pos

-- Padding by zeros keeps the same row formula at both ends, including a single row.
private theorem tridiagonal_row {n : ℕ} (a : ℝ) (b : ℂ) (y : ℕ → ℂ)
    (h₀ : y 0 = 0) (hₙ : y (n + 1) = 0) (i : Fin n) :
    let A := Matrix.of fun i j : Fin n => if i = j then (a : ℂ) else
      if i.val + 1 = j.val then b else if j.val + 1 = i.val then conj b else 0
    (A *ᵥ fun j => y (j.val + 1)) i = a * y (i.val + 1) + b * y (i.val + 2) + conj b * y i.val := by
  intro A
  have entry (j : Fin n) : A i j = (if i = j then (a : ℂ) else 0) +
      (if i.val + 1 = j.val then b else 0) + (if j.val + 1 = i.val then conj b else 0) := by
    simp only [A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  simp only [mulVec, dotProduct, entry, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  congr 1
  · congr 1
    by_cases h : i.val + 1 < n
    · let k : Fin n := ⟨i.val + 1, h⟩
      have he (j : Fin n) : i.val + 1 = j.val ↔ k = j := by rw [Fin.ext_iff]
      simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rfl
    · have he (j : Fin n) : i.val + 1 ≠ j.val := by omega
      simp [he, show i.val + 2 = n + 1 by omega, hₙ]
  · by_cases h : i.val = 0
    · simp [h, h₀]
    · let k : Fin n := ⟨i.val - 1, by omega⟩
      have he (j : Fin n) : j.val + 1 = i.val ↔ j = k := by
        rw [Fin.ext_iff]; dsimp [k]; omega
      simp only [he, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [show k.val + 1 = i.val by dsimp [k]; omega]

/-- For the tridiagonal matrix with real diagonal `a`, superdiagonal `b` and subdiagonal
`conj b`, set `θ = (k + 1)π/(n + 1)` and `u = conj b / ‖b‖`, taking `u = 1` when `b = 0`.
The vector with entries `u^(j+1) sin((j+1)θ)` is a nonzero eigenvector for `a + 2‖b‖ cos θ`.
Both indices start at zero. -/
public theorem tridiagonal_hermitian_eigenvector {n : ℕ} (a : ℝ) (b : ℂ) (k : Fin n) :
    let A := Matrix.of fun i j : Fin n => if i = j then (a : ℂ) else
      if i.val + 1 = j.val then b else if j.val + 1 = i.val then conj b else 0
    let θ := ((k.val : ℝ) + 1) * Real.pi / (n + 1 : ℝ)
    let u := if b = 0 then 1 else conj b / (‖b‖ : ℂ)
    let v := fun j : Fin n => u ^ (j.val + 1) * (Real.sin (((j.val : ℝ) + 1) * θ) : ℂ)
    v ≠ 0 ∧ A *ᵥ v = ((a + 2 * ‖b‖ * Real.cos θ : ℝ) : ℂ) • v := by
  intro A θ u v
  have hu : u ≠ 0 ∧ b * u = (‖b‖ : ℂ) ∧ conj b = (‖b‖ : ℂ) * u := by
    by_cases hb : b = 0
    · simp [u, hb]
    have hr : (‖b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb)
    simp only [u, ite_eq_right hb]
    refine ⟨div_ne_zero ((_root_.map_ne_zero conj).mpr hb) hr, ?_, ?_⟩
    · rw [← mul_div_assoc, Complex.mul_conj', sq, mul_div_cancel_right₀ _ hr]
    · rw [mul_div_cancel₀ _ hr]
  constructor
  · intro hv
    have h := congrFun hv (⟨0, Nat.zero_lt_of_lt k.isLt⟩ : Fin n)
    have hs := Real.sin_pos_of_pos_of_lt_pi (angle_bounds k).1 (angle_bounds k).2
    exact (mul_ne_zero hu.1 (Complex.ofReal_ne_zero.mpr hs.ne')) (by simpa [v, θ] using h)
  · let y (j : ℕ) := u ^ j * (Real.sin (j * θ) : ℂ)
    have hy : y (n + 1) = 0 := by
      have ha : ((n + 1 : ℕ) : ℝ) * θ = ((k.val + 1 : ℕ) : ℝ) * Real.pi := by
        unfold θ
        push_cast
        field_simp
      unfold y
      rw [ha, Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero]
    have hv : v = fun j => y (j.val + 1) := by funext j; simp [v, y]
    rw [hv]
    funext i
    rw [tridiagonal_row a b y (by simp [y]) hy]
    have hs := Real.two_mul_sin_mul_cos (((i.val + 1 : ℕ) : ℝ) * θ) θ
    rw [show ((i.val + 1 : ℕ) : ℝ) * θ - θ = i.val * θ by push_cast; ring,
      show ((i.val + 1 : ℕ) : ℝ) * θ + θ = ((i.val + 2 : ℕ) : ℝ) * θ by push_cast; ring] at hs
    have hs' := congrArg ((↑) : ℝ → ℂ) hs
    have hupp : b * u ^ (i.val + 2) = (‖b‖ : ℂ) * u ^ (i.val + 1) := by
      rw [pow_succ', ← mul_assoc, hu.2.1]
    have hlow : conj b * u ^ i.val = (‖b‖ : ℂ) * u ^ (i.val + 1) := by
      rw [hu.2.2, mul_assoc, pow_succ']
    simp only [Pi.smul_apply, smul_eq_mul, y, ← mul_assoc b, ← mul_assoc (conj b), hupp, hlow]
    push_cast at hs' ⊢
    rw [add_assoc, ← mul_add, add_comm (Complex.sin _) (Complex.sin _), ← hs']
    ring

/-- For an `n` by `n` matrix of positive size with real diagonal `a`, superdiagonal `b`,
subdiagonal `conj b` and all other entries zero, the eigenvalues with multiplicity are
`a + 2‖b‖ cos(kπ/(n+1))` for `k = 1, …, n`. The least is `a - 2‖b‖ cos(π/(n+1))`,
and the matrix is positive semidefinite exactly when this value is nonnegative. -/
public theorem tridiagonal_hermitian_eigenvalues (n : ℕ) (a : ℝ) (b : ℂ) (hn : 1 ≤ n) :
    let A := Matrix.of fun i j : Fin n => if i = j then (a : ℂ) else
      if i.val + 1 = j.val then b else if j.val + 1 = i.val then conj b else 0
    let e := fun i : Fin n => a + 2 * ‖b‖ * Real.cos (((i.val : ℝ) + 1) * Real.pi / (n + 1 : ℝ))
    let c := 2 * ‖b‖ * Real.cos (Real.pi / (n + 1 : ℝ))
    A.charpoly = ∏ i, (X - C (e i : ℂ)) ∧ IsLeast (Set.range e) (a - c) ∧
      (A.PosSemidef ↔ c ≤ a) := by
  intro A e c
  have hA : A.IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j => ?_
    simp only [A, Matrix.of_apply, Fin.ext_iff]
    split_ifs <;> first | omega | simp
  let θ := fun i : Fin n => ((i.val : ℝ) + 1) * Real.pi / (n + 1 : ℝ)
  have hθ : StrictMono θ := by
    intro i j hij
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.succ_lt_succ hij) Real.pi_pos
  have hcos : StrictAnti (fun i => Real.cos (θ i)) := fun i j hij =>
    Real.cos_lt_cos_of_nonneg_of_le_pi (angle_bounds i).1.le (angle_bounds j).2.le (hθ hij)
  have hroot (r : ℝ) : A.charpoly.IsRoot (r : ℂ) ↔ ∃ j, hA.eigenvalues j = r := by
    rw [hA.charpoly_eq, Polynomial.isRoot_prod]
    simp only [Finset.mem_univ, Complex.coe_algebraMap, Polynomial.IsRoot.def, eval_sub, eval_X,
      eval_C, true_and, sub_eq_zero, Complex.ofReal_inj]
    exact exists_congr fun _ => eq_comm
  -- Match the labels with the Hermitian eigenvalue list, retaining multiplicities.
  have hperm : ∃ σ : Equiv.Perm (Fin n), ∀ i, hA.eigenvalues (σ i) = e i := by
    by_cases hb : b = 0
    · have hdiag : A = Matrix.diagonal (fun _ => (a : ℂ)) := by
        ext i j
        simp [A, hb, Matrix.diagonal_apply]
      refine ⟨Equiv.refl _, fun i => ?_⟩
      have hi := (hroot (hA.eigenvalues i)).mpr ⟨i, rfl⟩
      have hd : A.charpoly = ∏ _ : Fin n, (X - C (a : ℂ)) := by
        rw [hdiag, Matrix.charpoly_diagonal]
      rw [hd, Polynomial.isRoot_prod] at hi
      obtain ⟨_, _, hi⟩ := hi
      simpa [e, hb, Polynomial.IsRoot.def, sub_eq_zero] using hi
    have hmem (i : Fin n) : ∃ j, hA.eigenvalues j = e i := by
      apply (hroot _).mp
      rw [← A.charpoly_mulVecLin, ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
      obtain ⟨hv, he⟩ := tridiagonal_hermitian_eigenvector a b i
      exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩
    choose f hf using hmem
    have he : StrictAnti e := fun _ _ hij => add_lt_add_right
      (mul_lt_mul_of_pos_left (hcos hij) (mul_pos zero_lt_two (norm_pos_iff.mpr hb))) a
    have hinj : Function.Injective f := fun i j hij => he.injective (by rw [← hf, ← hf, hij])
    exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), hf⟩
  obtain ⟨σ, hσ⟩ := hperm
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast : e last = a - c := by
    have hangle : θ last = Real.pi - Real.pi / (n + 1 : ℝ) := by
      have hval : (last.val : ℝ) + 1 = n := by exact_mod_cast Nat.sub_add_cancel hn
      unfold θ
      rw [hval]
      field_simp
      ring
    change a + 2 * ‖b‖ * Real.cos (θ last) = a - c
    rw [hangle, Real.cos_pi_sub, mul_neg, sub_eq_add_neg]
  have hleast : IsLeast (Set.range e) (a - c) := by
    refine ⟨⟨last, hlast⟩, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hi : i ≤ last := by change i.val ≤ n - 1; omega
    rw [← hlast]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hcos.antitone hi) (by positivity)) a
  refine ⟨?_, hleast, ?_⟩
  · rw [hA.charpoly_eq, ← Equiv.prod_comp σ]
    simp_rw [hσ]
    rfl
  · rw [hA.posSemidef_iff_eigenvalues_nonneg]
    constructor
    · intro h
      exact sub_nonneg.mp ((h (σ last)).trans_eq ((hσ last).trans hlast))
    · intro h j
      obtain ⟨i, rfl⟩ := σ.surjective j
      exact ((sub_nonneg.mpr h).trans (hleast.2 (Set.mem_range_self i))).trans_eq (hσ i).symm

end MathlibExt
