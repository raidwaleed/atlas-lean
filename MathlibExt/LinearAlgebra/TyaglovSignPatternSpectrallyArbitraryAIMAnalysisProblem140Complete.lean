/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Tyaglov's tridiagonal sign pattern is spectrally arbitrary (AimPL hyperbolicpoly, Problem 2.4)

AimPL: Stability and hyperbolicity, Section 2 (Matrix Theory), Problem 2.4 [M. Tyaglov]: Any real
polynomial can be written as `det(A - λI)`, where `A` has the (tridiagonal) form with rows `(+ +)`,
`(- 0 +)`, ..., `(- 0 +)`, `(- -)`: `+` on the superdiagonal and in position `(1, 1)`, `-` on the
subdiagonal and in position `(n, n)`, `0` elsewhere.

Resolved affirmatively following Garnett and Shader (2012) via the nilpotent-centralizer /
nilpotent-Jacobian method:
1. Construct an explicit nilpotent skew-symmetrized matrix `M ∈ Q(S_n)` with
   `f_k = sin((2k+1)π/(2n))`, proved nilpotent (`M ^ n = 0`, `M.charpoly = X ^ n`) via the discrete
   cosine basis `w_k^(m) = (-1)^k cos(m θ_k)` in which `D⁻¹ C` is strictly upper triangular.
2. Prove the centralizer uniqueness lemma at `M`: any `X` commuting with `M` that vanishes at
   `(0, 0)` and on the superdiagonal is `0`, via the upper-triangular energy identity
   `∑_{i < j} X_{i,j} (M X - X M)_{i,j} = ∑_{i < j} (A_i - A_j) X_{i,j}² = 0`.
3. Compute the Fréchet derivative of `A ↦ A.charpoly` at `M` via `adjugate (charmatrix M)` and
   apply the Inverse Function Theorem (`HasStrictFDerivAt.map_nhds_eq_of_equiv`) + scaling.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Wanted

/-!
Source: AimPL: Stability and hyperbolicity, Section 2 (Matrix Theory), Problem 2.4 [M. Tyaglov],
American Institute of Mathematics problem lists, http://aimpl.org/hyperbolicpoly/2/. UnsolvedMath
record UM-20000608 (`AIM-ANALYSIS-0140`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Reading: `det(A - λI)` of an `n × n` real matrix has degree `n` and leading coefficient `(-1)ⁿ`, so
'any real polynomial' is read in its normalized form: for every `n ≥ 2`, every real polynomial of
degree `n` with leading coefficient `(-1)ⁿ`, equivalently every monic real polynomial `q` of degree
`n` (as `det(X • 1 - A) = (-1)ⁿ det(A - X • 1)`), is `A.charpoly` for a matrix `A` with the
displayed signs. In sign-pattern terms the pattern `S_n` is spectrally arbitrary. `n = 1` is
excluded: the single diagonal entry would have to be both positive and negative. `S_n` is the
negative transpose `-T_nᵀ` of the pattern `T_n` of Drew, Johnson, Olesky and van den Driessche (`-`
in positions `(1, 1)` and `(j + 1, j)`, `+` in positions `(n, n)` and `(j, j + 1)`).
-/

/-- Tyaglov's tridiagonal sign pattern `S_n` (AimPL, Stability and hyperbolicity, Problem 2.4), as
a matrix of signs indexed by `Fin n`: `+` on the superdiagonal and in the first diagonal position,
`-` on the subdiagonal and in the last diagonal position, `0` elsewhere. For `n ≥ 2` the two
diagonal corners `0` and `n - 1` are distinct. -/
def tyaglovPattern (n : ℕ) (i j : Fin n) : SignType :=
  if (j : ℕ) = i + 1 then 1
  else if (i : ℕ) = j + 1 then -1
  else if i = j ∧ (i : ℕ) = 0 then 1
  else if i = j ∧ (i : ℕ) + 1 = n then -1
  else 0

/-- Tyaglov's assertion (AimPL hyperbolicpoly Problem 2.4) in its normalized form: for every
`n ≥ 2` the sign pattern `S_n` is spectrally arbitrary, i.e. every monic real polynomial of degree
`n` is the characteristic polynomial `det (X • 1 - A)` of a real matrix `A` whose entries have the
signs prescribed by `S_n` (positive where `S_n` has `+`, negative where it has `-`, zero where it
has `0`). Since `det (A - λ I) = (-1)ⁿ det (λ I - A)`, this is the statement that every real
polynomial of degree `n` with leading coefficient `(-1)ⁿ` is `det (A - λ I)` for such `A`. -/
def tyaglovPatternSpectrallyArbitrary : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ q : Polynomial ℝ, q.Monic → q.natDegree = n →
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, SignType.sign (A i j) = tyaglovPattern n i j) ∧ A.charpoly = q

noncomputable section Proof

open Matrix Polynomial Finset Filter
open scoped Topology

/-! ### Part 1: Explicit nilpotent matrix `M ∈ Q(S_n)` -/

/-- Angles `θ_k = (2k + 1) π / (2n) ∈ (0, π)`. -/
private def theta (n : ℕ) (k : ℕ) : ℝ :=
  ((2 * k + 1 : ℕ) : ℝ) * Real.pi / (2 * n : ℝ)

private lemma theta_pos {n k : ℕ} (hn : 0 < n) : 0 < theta n k := by
  unfold theta
  have h1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < (2 * n : ℝ) := by positivity
  exact div_pos (mul_pos h1 Real.pi_pos) h2

private lemma theta_lt_pi {n k : ℕ} (hk : k < n) : theta n k < Real.pi := by
  unfold theta
  have hn0 : 0 < n := by omega
  have hn : (0 : ℝ) < (2 * n : ℝ) := by positivity
  rw [div_lt_iff₀ hn]
  have h1 : ((2 * k + 1 : ℕ) : ℝ) < (2 * n : ℝ) := by
    exact_mod_cast (show 2 * k + 1 < 2 * n by omega)
  nlinarith [Real.pi_pos]

private lemma sin_theta_pos {n k : ℕ} (hk : k < n) : 0 < Real.sin (theta n k) :=
  Real.sin_pos_of_pos_of_lt_pi (theta_pos (by omega)) (theta_lt_pi hk)

private lemma theta_strictMono {n : ℕ} (hn : 0 < n) :
    StrictMono (fun k : Fin n => theta n k.val) := by
  intro i j hij
  unfold theta
  have hden : (0 : ℝ) < (2 * n : ℝ) := by positivity
  apply div_lt_div_of_pos_right _ hden
  have h1 : ((2 * i.val + 1 : ℕ) : ℝ) < ((2 * j.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 2 * i.val + 1 < 2 * j.val + 1 by omega)
  nlinarith [Real.pi_pos]

/-- Positive weights `f_k = sin(θ_k)`. -/
private def fWeight (n : ℕ) (k : Fin n) : ℝ :=
  Real.sin (theta n k.val)

private lemma fWeight_pos {n : ℕ} (k : Fin n) : 0 < fWeight n k :=
  sin_theta_pos k.isLt

/-- Constant tridiagonal matrix `C` with `+1` on `(0,0)` and superdiagonal, `-1` on `(n-1,n-1)`
and subdiagonal. -/
private def constMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if (j : ℕ) = i + 1 then 1
    else if (i : ℕ) = j + 1 then -1
    else if i = j ∧ (i : ℕ) = 0 then 1
    else if i = j ∧ (i : ℕ) + 1 = n then -1
    else 0

/-- Nilpotent matrix `D⁻¹ C` with rows scaled by `1 / f_k`. -/
private def nilpRaw (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => constMat n i j / fWeight n i

/-- Skew-symmetrized nilpotent matrix `M = S (D⁻¹ C) S⁻¹` where `S = diag(√f_k)`. -/
private def nilpMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => constMat n i j / Real.sqrt (fWeight n i * fWeight n j)

private lemma nilpMat_sign {n : ℕ} (i j : Fin n) :
    SignType.sign (nilpMat n i j) = tyaglovPattern n i j := by
  have hden : 0 < Real.sqrt (fWeight n i * fWeight n j) :=
    Real.sqrt_pos.mpr (mul_pos (fWeight_pos i) (fWeight_pos j))
  unfold nilpMat constMat tyaglovPattern
  split_ifs with h1 h2 h3 h4
  · exact sign_pos (div_pos zero_lt_one hden)
  · exact sign_neg (div_neg_of_neg_of_pos (by norm_num) hden)
  · exact sign_pos (div_pos zero_lt_one hden)
  · exact sign_neg (div_neg_of_neg_of_pos (by norm_num) hden)
  · simp

private lemma nilpMat_diag_val {n : ℕ} (i : Fin n) :
    nilpMat n i i =
      if i.val = 0 then (fWeight n i)⁻¹
      else if i.val + 1 = n then -(fWeight n i)⁻¹
      else 0 := by
  have hf : 0 ≤ fWeight n i := le_of_lt (fWeight_pos i)
  have hsq : Real.sqrt (fWeight n i * fWeight n i) = fWeight n i := Real.sqrt_mul_self hf
  unfold nilpMat constMat
  rw [hsq]
  have h1 : ¬ ((i : ℕ) = i + 1) := by omega
  simp only [h1, ↓reduceIte, true_and]
  split_ifs with h0 hlast
  · simp [one_div]
  · simp [neg_div, one_div]
  · simp

private lemma nilpMat_superdiag_pos {n : ℕ} {i j : Fin n} (h : (j : ℕ) = i + 1) :
    0 < nilpMat n i j := by
  unfold nilpMat constMat
  simp only [h, ↓reduceIte]
  exact div_pos zero_lt_one (Real.sqrt_pos.mpr (mul_pos (fWeight_pos i) (fWeight_pos j)))

private lemma nilpMat_skew_offdiag {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    nilpMat n i j = -nilpMat n j i := by
  unfold nilpMat constMat
  rw [mul_comm (fWeight n i) (fWeight n j)]
  by_cases h1 : (j : ℕ) = i + 1
  · have h2 : ¬ ((i : ℕ) = j + 1) := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), ite_eq_right_iff.mpr (fun h => absurd h h2),
      ite_eq_left_iff.mpr (fun h => absurd h1 h), neg_div, neg_neg]
  · by_cases h2 : (i : ℕ) = j + 1
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), ite_eq_left_iff.mpr (fun h => absurd h2 h),
        ite_eq_left_iff.mpr (fun h => absurd h2 h), neg_div]
    · simp only [h1, h2, hij, hij.symm, false_and, ↓reduceIte, zero_div, neg_zero]

private lemma nilpMat_zero_of_dist_gt_one {n : ℕ} {i j : Fin n}
    (h1 : (j : ℕ) ≠ i + 1) (h2 : (i : ℕ) ≠ j + 1) (h3 : i ≠ j) :
    nilpMat n i j = 0 := by
  unfold nilpMat constMat
  simp [h1, h2, h3]

/-- Diagonal similarity between `nilpMat` and `nilpRaw`: `S * nilpRaw = nilpMat * S` where
`S = diag(√f_k)`. -/
private def sqrtDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun k : Fin n => Real.sqrt (fWeight n k))

private def invSqrtDiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun k : Fin n => (Real.sqrt (fWeight n k))⁻¹)

private lemma sqrtDiag_mul_invSqrtDiag (n : ℕ) :
    sqrtDiag n * invSqrtDiag n = 1 := by
  ext i j
  rw [sqrtDiag, invSqrtDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (fWeight_pos i)))
  · rfl

private lemma invSqrtDiag_mul_sqrtDiag (n : ℕ) :
    invSqrtDiag n * sqrtDiag n = 1 := by
  ext i j
  rw [sqrtDiag, invSqrtDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (fWeight_pos i)))
  · rfl

private lemma nilpMat_eq_conj_nilpRaw (n : ℕ) :
    nilpMat n = sqrtDiag n * nilpRaw n * invSqrtDiag n := by
  ext i j
  rw [sqrtDiag, invSqrtDiag, Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold nilpMat nilpRaw
  have hfi : 0 < fWeight n i := fWeight_pos i
  have hfj : 0 < fWeight n j := fWeight_pos j
  rw [Real.sqrt_mul (le_of_lt hfi)]
  have hsi : Real.sqrt (fWeight n i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfi)
  have hsj : Real.sqrt (fWeight n j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfj)
  have hsq : Real.sqrt (fWeight n i) * Real.sqrt (fWeight n i) = fWeight n i :=
    Real.mul_self_sqrt (le_of_lt hfi)
  field_simp [hsi, hsj, ne_of_gt hfi]
  rw [Real.sq_sqrt (le_of_lt hfi)]

/-! ### Trigonometric action of `nilpRaw` on the discrete cosine basis -/

/-- Discrete cosine basis vectors `w_k^(m) = (-1)^k cos(m θ_k)`. -/
private def cosBasisMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun k m => (-1 : ℝ) ^ k.val * Real.cos ((m.val : ℝ) * theta n k.val)

/-- Action of `constMat n` on `cosBasisMat n`:
`(constMat n * cosBasisMat n) k m = (-1)^k * 2 * sin(m π / n) * sin(m θ_k)`. -/
private lemma constMat_mul_cosBasisMat {n : ℕ} (hn : 2 ≤ n) (k m : Fin n) :
    (constMat n * cosBasisMat n) k m =
      (-1 : ℝ) ^ k.val * (2 * Real.sin ((m.val : ℝ) * Real.pi / n) *
        Real.sin ((m.val : ℝ) * theta n k.val)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  by_cases hk0 : k.val = 0
  · let k1 : Fin n := ⟨1, by omega⟩
    have hsum : (constMat n * cosBasisMat n) k m =
        cosBasisMat n k m + cosBasisMat n k1 m := by
      rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {k, k1}) (Finset.subset_univ _),
        Finset.sum_pair (by intro h; exact absurd (congrArg Fin.val h) (by simp [k1, hk0]))]
      · have hkk : constMat n k k = 1 := by unfold constMat; simp [hk0]
        have hkk1 : constMat n k k1 = 1 := by unfold constMat; simp [k1, hk0]
        rw [hkk, hkk1, one_mul, one_mul]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        have h0 : constMat n k j = 0 := by
          unfold constMat
          have hne0 : j.val ≠ 0 := fun h => hj.1 (Fin.ext (by omega))
          have hne1 : j.val ≠ 1 := fun h => hj.2 (Fin.ext (by omega))
          have hne : k ≠ j := fun h => hj.1 h.symm
          simp [hk0, hne0, hne1, hne]
        rw [h0, zero_mul]
    rw [hsum]
    simp only [cosBasisMat, hk0, pow_zero, one_mul, k1, pow_one, neg_one_mul]
    rw [← sub_eq_add_neg, Real.cos_sub_cos]
    have harg1 : ((m.val : ℝ) * theta n 0 + (m.val : ℝ) * theta n 1) / 2 =
        (m.val : ℝ) * Real.pi / n := by
      unfold theta; push_cast; field_simp [hn0]; ring
    have harg2 : ((m.val : ℝ) * theta n 0 - (m.val : ℝ) * theta n 1) / 2 =
        -((m.val : ℝ) * theta n 0) := by
      unfold theta; push_cast; field_simp [hn0]; ring
    rw [harg1, harg2, Real.sin_neg]
    ring
  · by_cases hklast : k.val + 1 = n
    · let kp : Fin n := ⟨k.val - 1, by omega⟩
      have hsum : (constMat n * cosBasisMat n) k m =
          -cosBasisMat n kp m - cosBasisMat n k m := by
        rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {kp, k}) (Finset.subset_univ _),
          Finset.sum_pair (by intro h; exact absurd (congrArg Fin.val h) (by simp [kp]; omega))]
        · have hkp : constMat n k kp = -1 := by
            unfold constMat
            have h1 : ¬ ((kp : ℕ) = k + 1) := by simp [kp]
            have h2 : (k : ℕ) = kp + 1 := by simp [kp]; omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_left_iff.mpr (fun h => absurd h2 h)]
          have hkk : constMat n k k = -1 := by
            unfold constMat
            have h1 : ¬ ((k : ℕ) = k + 1) := by omega
            have h3 : ¬ (k = k ∧ (k : ℕ) = 0) := fun h => hk0 h.2
            have h4 : k = k ∧ (k : ℕ) + 1 = n := ⟨rfl, hklast⟩
            rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_right_iff.mpr (fun h => absurd h h3),
              ite_eq_left_iff.mpr (fun h => absurd h4 h)]
          rw [hkp, hkk]; ring
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h0 : constMat n k j = 0 := by
            unfold constMat
            have h1 : ¬ ((j : ℕ) = k + 1) := by omega
            have h2 : ¬ ((k : ℕ) = j + 1) := fun h => hj.1 (Fin.ext (by simp [kp]; omega))
            have hne : k ≠ j := fun h => hj.2 h.symm
            simp [h1, h2, hne]
          rw [h0, zero_mul]
      rw [hsum]
      simp only [cosBasisMat, kp]
      have hpow : (-1 : ℝ) ^ (k.val - 1) = -(-1 : ℝ) ^ k.val := by
        have hkpos : 1 ≤ k.val := by omega
        calc (-1 : ℝ) ^ (k.val - 1)
            = (-1 : ℝ) ^ (k.val - 1) * (-1) * (-1) := by ring
          _ = -((-1 : ℝ) ^ (k.val - 1 + 1)) := by rw [pow_succ]; ring
          _ = -(-1 : ℝ) ^ k.val := by rw [Nat.sub_add_cancel hkpos]
      rw [hpow]
      have hfactor :
          -(-(-1 : ℝ) ^ k.val * Real.cos ((m.val : ℝ) * theta n (k.val - 1))) -
            (-1 : ℝ) ^ k.val * Real.cos ((m.val : ℝ) * theta n k.val) =
          (-1 : ℝ) ^ k.val * (Real.cos ((m.val : ℝ) * theta n (k.val - 1)) -
            Real.cos ((m.val : ℝ) * theta n k.val)) := by ring
      rw [hfactor, Real.cos_sub_cos]
      have hkn : (k.val : ℝ) = (n : ℝ) - 1 := by
        exact_mod_cast (by omega : (k.val : ℤ) = (n : ℤ) - 1)
      have hk1n : ((k.val - 1 : ℕ) : ℝ) = (n : ℝ) - 2 := by
        exact_mod_cast (by omega : ((k.val - 1 : ℕ) : ℤ) = (n : ℤ) - 2)
      have harg1 : ((m.val : ℝ) * theta n (k.val - 1) + (m.val : ℝ) * theta n k.val) / 2 =
          (m.val : ℝ) * Real.pi - (m.val : ℝ) * Real.pi / n := by
        unfold theta; push_cast; rw [hkn, hk1n]; field_simp [hn0]; ring
      have harg2 : ((m.val : ℝ) * theta n (k.val - 1) - (m.val : ℝ) * theta n k.val) / 2 =
          -((m.val : ℝ) * Real.pi / (2 * n : ℝ)) := by
        unfold theta; push_cast; rw [hkn, hk1n]; field_simp [hn0]; ring
      have harg3 : (m.val : ℝ) * theta n k.val =
          (m.val : ℝ) * Real.pi - (m.val : ℝ) * Real.pi / (2 * n : ℝ) := by
        unfold theta; push_cast; rw [hkn]; field_simp [hn0]; ring
      rw [harg1, harg2, harg3, Real.sin_neg]
      have hsin_pi : ∀ x : ℝ, Real.sin ((m.val : ℝ) * Real.pi - x) =
          -(-1 : ℝ) ^ m.val * Real.sin x := fun x => by
        rw [Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
        ring
      rw [hsin_pi, hsin_pi]
      have hsq : (-1 : ℝ) ^ m.val * (-1 : ℝ) ^ m.val = 1 := by
        rw [← mul_pow]; norm_num
      calc (-1 : ℝ) ^ k.val *
            (-2 * (-(-1 : ℝ) ^ m.val * Real.sin ((m.val : ℝ) * Real.pi / ↑n)) *
              -Real.sin ((m.val : ℝ) * Real.pi / (2 * ↑n)))
          = (-1 : ℝ) ^ k.val * (2 * ((-1 : ℝ) ^ m.val * (-1 : ℝ) ^ m.val) *
              ((-(-1 : ℝ) ^ m.val) * Real.sin ((m.val : ℝ) * Real.pi / ↑n) *
                Real.sin ((m.val : ℝ) * Real.pi / (2 * ↑n)))) := by
            rw [hsq]; ring
        _ = (-1 : ℝ) ^ k.val * (2 * Real.sin ((m.val : ℝ) * Real.pi / ↑n) *
              (-(-1 : ℝ) ^ m.val * Real.sin ((m.val : ℝ) * Real.pi / (2 * ↑n)))) := by
            rw [hsq]; ring
    · let kp : Fin n := ⟨k.val - 1, by omega⟩
      let kn : Fin n := ⟨k.val + 1, by omega⟩
      have hsum : (constMat n * cosBasisMat n) k m =
          -cosBasisMat n kp m + cosBasisMat n kn m := by
        rw [Matrix.mul_apply, ← Finset.sum_subset (s₁ := {kp, kn}) (Finset.subset_univ _),
          Finset.sum_pair (by intro h; exact absurd (congrArg Fin.val h) (by simp [kp, kn]))]
        · have hkp : constMat n k kp = -1 := by
            unfold constMat
            have h1 : ¬ ((kp : ℕ) = k + 1) := by simp [kp]
            have h2 : (k : ℕ) = kp + 1 := by simp [kp]; omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
              ite_eq_left_iff.mpr (fun h => absurd h2 h)]
          have hkn' : constMat n k kn = 1 := by unfold constMat; simp [kn]
          rw [hkp, hkn']; ring
        · intro j _ hj
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          have h0 : constMat n k j = 0 := by
            unfold constMat
            have h1 : ¬ ((j : ℕ) = k + 1) := fun h => hj.2 (Fin.ext (by simp [kn]; omega))
            have h2 : ¬ ((k : ℕ) = j + 1) := fun h => hj.1 (Fin.ext (by simp [kp]; omega))
            simp [h1, h2, hk0, hklast]
          rw [h0, zero_mul]
      rw [hsum]
      simp only [cosBasisMat, kp, kn]
      have hpow1 : (-1 : ℝ) ^ (k.val - 1) = -(-1 : ℝ) ^ k.val := by
        have hkpos : 1 ≤ k.val := by omega
        calc (-1 : ℝ) ^ (k.val - 1)
            = (-1 : ℝ) ^ (k.val - 1) * (-1) * (-1) := by ring
          _ = -((-1 : ℝ) ^ (k.val - 1 + 1)) := by rw [pow_succ]; ring
          _ = -(-1 : ℝ) ^ k.val := by rw [Nat.sub_add_cancel hkpos]
      have hpow2 : (-1 : ℝ) ^ (k.val + 1) = -(-1 : ℝ) ^ k.val := by
        rw [pow_succ]; ring
      rw [hpow1, hpow2]
      have hfactor :
          -(-(-1 : ℝ) ^ k.val * Real.cos ((m.val : ℝ) * theta n (k.val - 1))) +
            -(-1 : ℝ) ^ k.val * Real.cos ((m.val : ℝ) * theta n (k.val + 1)) =
          (-1 : ℝ) ^ k.val * (Real.cos ((m.val : ℝ) * theta n (k.val - 1)) -
            Real.cos ((m.val : ℝ) * theta n (k.val + 1))) := by ring
      rw [hfactor, Real.cos_sub_cos]
      have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
        exact_mod_cast (by omega : ((k.val - 1 : ℕ) : ℤ) = (k.val : ℤ) - 1)
      have harg1 : ((m.val : ℝ) * theta n (k.val - 1) + (m.val : ℝ) * theta n (k.val + 1)) / 2 =
          (m.val : ℝ) * theta n k.val := by
        unfold theta; push_cast; rw [hk1]; field_simp [hn0]; ring
      have harg2 : ((m.val : ℝ) * theta n (k.val - 1) - (m.val : ℝ) * theta n (k.val + 1)) / 2 =
          -((m.val : ℝ) * Real.pi / n) := by
        unfold theta; push_cast; rw [hk1]; field_simp [hn0]; ring
      rw [harg1, harg2, Real.sin_neg]
      ring

/-- Coefficients for expanding `sin(m θ) / sin(θ) = ∑_{j < m} uCoeff m j * cos(j θ)`. -/
private def uCoeff : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, j => if j = 0 then 1 else 0
  | m + 2, j => (if j = m + 1 then 2 else 0) + uCoeff m j

private lemma uCoeff_eq_zero_of_ge : ∀ m j, m ≤ j → uCoeff m j = 0
  | 0, _, _ => rfl
  | 1, j, hj => by simp [uCoeff]; omega
  | m + 2, j, hj => by
    simp only [uCoeff]
    have h1 : j ≠ m + 1 := by omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h h1), zero_add]
    exact uCoeff_eq_zero_of_ge m j (by omega)

private lemma sin_mul_eq_sum_uCoeff (m : ℕ) (θ : ℝ) :
    Real.sin ((m : ℝ) * θ) =
      Real.sin θ * ∑ j ∈ Finset.range m, uCoeff m j * Real.cos ((j : ℝ) * θ) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp
    | 1 => simp [uCoeff]
    | m + 2 =>
      have htrig : Real.sin (((m + 2 : ℕ) : ℝ) * θ) - Real.sin ((m : ℝ) * θ) =
          2 * Real.sin θ * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
        rw [Real.sin_sub_sin]
        have h1 : (((m + 2 : ℕ) : ℝ) * θ + (m : ℝ) * θ) / 2 = ((m + 1 : ℕ) : ℝ) * θ := by
          push_cast; ring
        have h2 : (((m + 2 : ℕ) : ℝ) * θ - (m : ℝ) * θ) / 2 = θ := by
          push_cast; ring
        rw [h1, h2]
      have ihm := ih m (by omega)
      have hsum : ∑ j ∈ Finset.range (m + 2), uCoeff (m + 2) j * Real.cos ((j : ℝ) * θ) =
          2 * Real.cos (((m + 1 : ℕ) : ℝ) * θ) +
            ∑ j ∈ Finset.range m, uCoeff m j * Real.cos ((j : ℝ) * θ) := by
        simp only [uCoeff, add_mul, Finset.sum_add_distrib]
        have hfirst : ∑ j ∈ Finset.range (m + 2),
            (if j = m + 1 then (2 : ℝ) else 0) * Real.cos ((j : ℝ) * θ) =
            2 * Real.cos (((m + 1 : ℕ) : ℝ) * θ) := by
          rw [Finset.sum_eq_single (m + 1) (fun b _ hb => by simp [hb])
            (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
          simp
        have hsecond : ∑ j ∈ Finset.range (m + 2), uCoeff m j * Real.cos ((j : ℝ) * θ) =
            ∑ j ∈ Finset.range m, uCoeff m j * Real.cos ((j : ℝ) * θ) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          rw [uCoeff_eq_zero_of_ge m (m + 1) (by omega),
            uCoeff_eq_zero_of_ge m m (le_refl _)]
          simp
        rw [hfirst, hsecond]
      rw [hsum, mul_add]
      linarith

/-- Strictly upper triangular matrix `U` representing `nilpRaw` in the `cosBasisMat` basis. -/
private def upperTriMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun j m => 2 * Real.sin ((m.val : ℝ) * Real.pi / n) * uCoeff m.val j.val

private lemma upperTriMat_zero_of_le {n : ℕ} {j m : Fin n} (h : m ≤ j) :
    upperTriMat n j m = 0 := by
  unfold upperTriMat
  rw [uCoeff_eq_zero_of_ge m.val j.val h, mul_zero]

private lemma nilpRaw_mul_cosBasisMat {n : ℕ} (hn : 2 ≤ n) :
    nilpRaw n * cosBasisMat n = cosBasisMat n * upperTriMat n := by
  ext k m
  have hL : (nilpRaw n * cosBasisMat n) k m =
      (constMat n * cosBasisMat n) k m / fWeight n k := by
    simp only [nilpRaw, Matrix.mul_apply, div_eq_mul_inv, mul_right_comm, ← Finset.sum_mul]
  rw [hL, constMat_mul_cosBasisMat hn k m]
  have hfne : Real.sin (theta n k.val) ≠ 0 := ne_of_gt (sin_theta_pos k.isLt)
  rw [sin_mul_eq_sum_uCoeff m.val (theta n k.val)]
  have hdiv : (-1 : ℝ) ^ k.val * (2 * Real.sin ((m.val : ℝ) * Real.pi / n) *
      (Real.sin (theta n k.val) *
        ∑ j ∈ Finset.range m.val, uCoeff m.val j * Real.cos ((j : ℝ) * theta n k.val))) /
      fWeight n k =
      (-1 : ℝ) ^ k.val * (2 * Real.sin ((m.val : ℝ) * Real.pi / n)) *
        ∑ j ∈ Finset.range m.val, uCoeff m.val j * Real.cos ((j : ℝ) * theta n k.val) := by
    unfold fWeight
    field_simp [hfne]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by rw [mul_comm (j : ℝ)]
  rw [hdiv, Matrix.mul_apply]
  have hR : ∑ j : Fin n, cosBasisMat n k j * upperTriMat n j m =
      (-1 : ℝ) ^ k.val * (2 * Real.sin ((m.val : ℝ) * Real.pi / n)) *
        ∑ j : Fin n, uCoeff m.val j.val * Real.cos ((j.val : ℝ) * theta n k.val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold cosBasisMat upperTriMat
    ring
  rw [hR]
  congr 1
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => uCoeff m.val j * Real.cos ((j : ℝ) * theta n k.val))]
  refine Finset.sum_subset (Finset.range_mono (le_of_lt m.isLt)) fun j _ hjm => ?_
  simp only [Finset.mem_range, not_lt] at hjm
  rw [uCoeff_eq_zero_of_ge m.val j hjm, zero_mul]

private lemma chebyshev_T_eval_cos :
    ∀ m : ℕ, ∀ θ : ℝ, (Polynomial.Chebyshev.T ℝ m).eval (Real.cos θ) = Real.cos ((m : ℝ) * θ)
  | 0, θ => by simp
  | 1, θ => by simp
  | m + 2, θ => by
    have hrec : Polynomial.Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.T ℝ (m : ℤ) := by
      have h := Polynomial.Chebyshev.T_add_two ℝ (m : ℤ)
      simp only [Nat.cast_add, Nat.cast_ofNat] at h ⊢
      exact h
    rw [hrec]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      chebyshev_T_eval_cos (m + 1) θ, chebyshev_T_eval_cos m θ]
    have hcos := Real.cos_add_cos (((m + 2 : ℕ) : ℝ) * θ) ((m : ℝ) * θ)
    have h1 : (((m + 2 : ℕ) : ℝ) * θ + (m : ℝ) * θ) / 2 = ((m + 1 : ℕ) : ℝ) * θ := by
      push_cast; ring
    have h2 : (((m + 2 : ℕ) : ℝ) * θ - (m : ℝ) * θ) / 2 = θ := by
      push_cast; ring
    rw [h1, h2] at hcos
    linarith

/-- The discrete cosine matrix `cosBasisMat n` is invertible (via Chebyshev polynomials and
distinctness of `cos θ_k`). -/
private lemma cosBasisMat_isUnit {n : ℕ} (hn : 0 < n) : IsUnit (cosBasisMat n) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let p : Polynomial ℝ := ∑ m : Fin n, Polynomial.C (v m) * Polynomial.Chebyshev.T ℝ m.val
  have hp_eval : ∀ k : Fin n, p.eval (Real.cos (theta n k.val)) = 0 := by
    intro k
    have hk := congrFun hv_zero k
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, cosBasisMat] at hk
    have hpull : (-1 : ℝ) ^ k.val *
        ∑ m : Fin n, Real.cos ((m.val : ℝ) * theta n k.val) * v m = 0 := by
      rw [Finset.mul_sum]
      simpa [mul_assoc, mul_comm, mul_left_comm] using hk
    have hsum0 : ∑ m : Fin n, Real.cos ((m.val : ℝ) * theta n k.val) * v m = 0 := by
      rcases mul_eq_zero.mp hpull with h1 | h2
      · exact absurd h1 (pow_ne_zero _ (by norm_num))
      · exact h2
    have hev := map_sum (Polynomial.evalRingHom (Real.cos (theta n k.val)))
      (fun m : Fin n => Polynomial.C (v m) * Polynomial.Chebyshev.T ℝ m.val) Finset.univ
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      chebyshev_T_eval_cos] at hev
    change p.eval (Real.cos (theta n k.val)) = 0
    rw [show p.eval (Real.cos (theta n k.val)) =
      ∑ m : Fin n, v m * Real.cos ((m.val : ℝ) * theta n k.val) from hev]
    simpa [mul_comm] using hsum0
  have hp_zero : p = 0 := by
    by_contra hpne
    have hdeg : p.natDegree < n := by
      have hle : p.natDegree ≤ n - 1 := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ => ?_
        calc (Polynomial.C (v m) * Polynomial.Chebyshev.T ℝ m.val).natDegree
            ≤ (Polynomial.C (v m)).natDegree + (Polynomial.Chebyshev.T ℝ m.val).natDegree :=
              Polynomial.natDegree_mul_le
          _ = m.val := by simp [Polynomial.Chebyshev.natDegree_T]
          _ ≤ n - 1 := by omega
      omega
    have hinj : Function.Injective (fun k : Fin n => Real.cos (theta n k.val)) := by
      intro i j hij
      have hmono : StrictAntiOn Real.cos (Set.Icc 0 Real.pi) := Real.strictAntiOn_cos
      have hi : theta n i.val ∈ Set.Icc 0 Real.pi :=
        ⟨le_of_lt (theta_pos hn), le_of_lt (theta_lt_pi i.isLt)⟩
      have hj : theta n j.val ∈ Set.Icc 0 Real.pi :=
        ⟨le_of_lt (theta_pos hn), le_of_lt (theta_lt_pi j.isLt)⟩
      have hth : theta n i.val = theta n j.val := hmono.injOn hi hj hij
      exact theta_strictMono hn |>.injective hth
    have hroots : (Finset.univ.image (fun k : Fin n => Real.cos (theta n k.val))).card ≤
        p.roots.card := by
      have hsub : Finset.univ.image (fun k : Fin n => Real.cos (theta n k.val)) ⊆
          p.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne]
        exact hp_eval k
      exact le_trans (Finset.card_le_card hsub) (Multiset.toFinset_card_le _)
    have hcard : (Finset.univ.image (fun k : Fin n => Real.cos (theta n k.val))).card = n := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    have hle := Polynomial.card_roots' p
    omega
  apply hv_ne
  ext m
  suffices ∀ d : ℕ, ∀ j : Fin n, n - d ≤ j.val → v j = 0 by
    exact this n m (by omega)
  intro d
  induction d with
  | zero => intro j hj; omega
  | succ d ih =>
    intro j hj
    by_cases hgt : n - d ≤ j.val
    · exact ih j hgt
    · have hcoeff : p.coeff j.val = 0 := by rw [hp_zero, Polynomial.coeff_zero]
      have hsum_coeff : p.coeff j.val =
          v j * (Polynomial.Chebyshev.T ℝ j.val).coeff j.val := by
        have hcs := map_sum (Polynomial.lcoeff ℝ j.val)
          (fun m : Fin n => Polynomial.C (v m) * Polynomial.Chebyshev.T ℝ m.val) Finset.univ
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hcs
        change p.coeff j.val = _
        rw [show p.coeff j.val = ∑ m : Fin n, v m * (Polynomial.Chebyshev.T ℝ m.val).coeff j.val
          from hcs]
        rw [Finset.sum_eq_single j]
        · intro i _ hij
          by_cases hlt : i.val < j.val
          · have hdeg : (Polynomial.Chebyshev.T ℝ i.val).natDegree < j.val := by
              rw [Polynomial.Chebyshev.natDegree_T]; simpa using hlt
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
          · have hi_ge : n - d ≤ i.val := by
              have : i.val ≠ j.val := fun h => hij (Fin.ext h)
              omega
            rw [ih i hi_ge, zero_mul]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hsum_coeff] at hcoeff
      have hlead : (Polynomial.Chebyshev.T ℝ (j.val : ℤ)).coeff j.val ≠ 0 := by
        have hnat : (Polynomial.Chebyshev.T ℝ (j.val : ℤ)).natDegree = j.val := by
          rw [Polynomial.Chebyshev.natDegree_T]; simp
        have hlc : (Polynomial.Chebyshev.T ℝ (j.val : ℤ)).leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (by
            intro hT0
            have h1 := congrArg (fun q => Polynomial.eval 1 q) hT0
            simp at h1)
        rwa [Polynomial.leadingCoeff, hnat] at hlc
      exact (mul_eq_zero.mp hcoeff).resolve_right hlead

private lemma upperTriMat_pow_zero_of_le {n : ℕ} :
    ∀ k : ℕ, ∀ i j : Fin n, j.val < i.val + k → (upperTriMat n ^ k) i j = 0
  | 0, i, j, h => by
    rw [pow_zero, Matrix.one_apply]
    have : i ≠ j := fun heq => by subst heq; omega
    simp [this]
  | k + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hlt : r.val < i.val + k
    · rw [upperTriMat_pow_zero_of_le k i r hlt, zero_mul]
    · have hle : j ≤ r := Fin.mk_le_mk.mpr (by omega)
      rw [upperTriMat_zero_of_le hle, mul_zero]

private lemma upperTriMat_pow_eq_zero (n : ℕ) : upperTriMat n ^ n = 0 := by
  ext i j
  exact upperTriMat_pow_zero_of_le n i j (by omega)

private lemma upperTriMat_charpoly (n : ℕ) :
    (upperTriMat n).charpoly = Polynomial.X ^ n := by
  unfold Matrix.charpoly
  have htri : (Matrix.charmatrix (upperTriMat n)).BlockTriangular id := by
    intro i j hij
    have hlt : j < i := hij
    have hne : i ≠ j := ne_of_gt hlt
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, upperTriMat_zero_of_le (le_of_lt hlt),
      map_zero, neg_zero]
  rw [Matrix.det_of_isUpperTriangular htri]
  simp only [Matrix.charmatrix_apply_eq, upperTriMat_zero_of_le (le_refl _),
    map_zero, sub_zero, Finset.prod_const, Finset.card_fin]

private lemma nilpMat_pow_eq_zero {n : ℕ} (hn : 2 ≤ n) : nilpMat n ^ n = 0 := by
  have hu : IsUnit (cosBasisMat n) := cosBasisMat_isUnit (by omega)
  obtain ⟨W, hW⟩ := hu
  let Wm : Matrix (Fin n) (Fin n) ℝ := W
  let Winv : Matrix (Fin n) (Fin n) ℝ := (W⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ)
  have hWWi : Wm * Winv = 1 := W.mul_inv
  have hWiW : Winv * Wm = 1 := W.inv_mul
  have hraw : nilpRaw n = Wm * upperTriMat n * Winv := by
    have h1 : nilpRaw n * Wm = Wm * upperTriMat n := by
      simpa [Wm, hW] using nilpRaw_mul_cosBasisMat hn
    calc nilpRaw n = nilpRaw n * (Wm * Winv) := by rw [hWWi, Matrix.mul_one]
      _ = (nilpRaw n * Wm) * Winv := by rw [Matrix.mul_assoc]
      _ = (Wm * upperTriMat n) * Winv := by rw [h1]
  have hraw_pow : nilpRaw n ^ n = 0 := by
    have hconj : ∀ k : ℕ, nilpRaw n ^ k = Wm * (upperTriMat n ^ k) * Winv := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hWWi]
      | succ k ih =>
        rw [pow_succ, ih, hraw, pow_succ]
        calc Wm * upperTriMat n ^ k * Winv * (Wm * upperTriMat n * Winv)
            = Wm * upperTriMat n ^ k * (Winv * Wm) * upperTriMat n * Winv := by
              simp only [Matrix.mul_assoc]
          _ = Wm * (upperTriMat n ^ k * upperTriMat n) * Winv := by
              rw [hWiW, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
    rw [hconj n, upperTriMat_pow_eq_zero n, Matrix.mul_zero, Matrix.zero_mul]
  have hconj2 : ∀ k : ℕ, nilpMat n ^ k = sqrtDiag n * (nilpRaw n ^ k) * invSqrtDiag n := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, sqrtDiag_mul_invSqrtDiag]
    | succ k ih =>
      rw [pow_succ, ih, nilpMat_eq_conj_nilpRaw, pow_succ]
      calc sqrtDiag n * nilpRaw n ^ k * invSqrtDiag n *
            (sqrtDiag n * nilpRaw n * invSqrtDiag n)
          = sqrtDiag n * nilpRaw n ^ k * (invSqrtDiag n * sqrtDiag n) *
              nilpRaw n * invSqrtDiag n := by
            simp only [Matrix.mul_assoc]
        _ = sqrtDiag n * (nilpRaw n ^ k * nilpRaw n) * invSqrtDiag n := by
            rw [invSqrtDiag_mul_sqrtDiag, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hconj2 n, hraw_pow, Matrix.mul_zero, Matrix.zero_mul]

private lemma nilpMat_charpoly {n : ℕ} (hn : 2 ≤ n) :
    (nilpMat n).charpoly = Polynomial.X ^ n := by
  have hu : IsUnit (cosBasisMat n) := cosBasisMat_isUnit (by omega)
  obtain ⟨W, hW⟩ := hu
  let Wm : Matrix (Fin n) (Fin n) ℝ := W
  let Winv : Matrix (Fin n) (Fin n) ℝ := (W⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ)
  have hWWi : Wm * Winv = 1 := W.mul_inv
  have hWiW : Winv * Wm = 1 := W.inv_mul
  have hraw_cp : (nilpRaw n).charpoly = (upperTriMat n).charpoly := by
    have h1 : nilpRaw n * Wm = Wm * upperTriMat n := by
      simpa [Wm, hW] using nilpRaw_mul_cosBasisMat hn
    have hraw : nilpRaw n = (Wm * upperTriMat n) * Winv := by
      calc nilpRaw n = nilpRaw n * (Wm * Winv) := by rw [hWWi, Matrix.mul_one]
        _ = (nilpRaw n * Wm) * Winv := by rw [Matrix.mul_assoc]
        _ = (Wm * upperTriMat n) * Winv := by rw [h1]
    rw [hraw, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hWiW, Matrix.one_mul]
  rw [nilpMat_eq_conj_nilpRaw, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    invSqrtDiag_mul_sqrtDiag, Matrix.one_mul, hraw_cp, upperTriMat_charpoly]

/-! ### Part 2: Centralizer uniqueness lemma at `nilpMat n` -/

/-- If `X` commutes with `nilpMat n` and vanishes at `(0, 0)` and on the superdiagonal,
then `X = 0`. -/
private lemma centralizer_zero_of_pattern {n : ℕ} (hn : 2 ≤ n)
    (X : Matrix (Fin n) (Fin n) ℝ)
    (hcomm : nilpMat n * X = X * nilpMat n)
    (h00 : X ⟨0, by omega⟩ ⟨0, by omega⟩ = 0)
    (hsup : ∀ i j : Fin n, (j : ℕ) = i + 1 → X i j = 0) :
    X = 0 := by
  let M := nilpMat n
  let diagA : Fin n → ℝ := fun i => M i i
  let K : Matrix (Fin n) (Fin n) ℝ := fun i j => if i = j then 0 else M i j
  have hM_eq : ∀ i j, M i j = (if i = j then diagA i else 0) + K i j := fun i j => by
    by_cases h : i = j <;> simp [diagA, K, h]
  have hK_skew : ∀ i j, K i j = -K j i := fun i j => by
    simp only [K]
    by_cases h : i = j
    · subst h; simp
    · simp only [h, Ne.symm h, ↓reduceIte]
      exact nilpMat_skew_offdiag h
  have hK_zero : ∀ i j : Fin n, (j : ℕ) ≠ i + 1 → (i : ℕ) ≠ j + 1 → K i j = 0 := by
    intro i j h1 h2
    simp only [K]
    split_ifs with h
    · rfl
    · exact nilpMat_zero_of_dist_gt_one h1 h2 h
  have henergy : ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then X i j * ((M * X) i j - (X * M) i j) else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hcomm, sub_self, mul_zero, ite_self]
  have hsplit : ∀ i j, (M * X) i j - (X * M) i j =
      (diagA i - diagA j) * X i j + (K * X) i j - (X * K) i j := by
    intro i j
    have hMX : (M * X) i j = diagA i * X i j + (K * X) i j := by
      simp only [Matrix.mul_apply, hM_eq, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro r _ hri; simp [hri.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hXM : (X * M) i j = diagA j * X i j + (X * K) i j := by
      simp only [Matrix.mul_apply, hM_eq, mul_add, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro r _ hrj; simp [hrj]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hMX, hXM]; ring
  have hKX_zero : ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then X i j * (K * X) i j else 0) = 0 := by
    have hterm : ∀ i j : Fin n,
        (if i < j then X i j * (K * X) i j else 0) =
        ∑ r : Fin n, if i < j ∧ r < j then X i j * K i r * X r j else 0 := by
      intro i j
      by_cases hij : i < j
      · simp only [hij, true_and, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hrj : r < j
        · simp [hrj, mul_assoc]
        · simp only [hrj, ↓reduceIte]
          by_cases h1 : (r : ℕ) = i + 1
          · have hij1 : (j : ℕ) = i + 1 := by omega
            rw [hsup i j hij1, zero_mul]
          · by_cases h2 : (i : ℕ) = r + 1
            · omega
            · rw [hK_zero i r h1 h2, zero_mul, mul_zero]
      · simp [hij]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hanti : ∑ i : Fin n, ∑ r : Fin n,
        (if i < j ∧ r < j then X i j * K i r * X r j else 0) =
        -(∑ i : Fin n, ∑ r : Fin n,
          (if i < j ∧ r < j then X i j * K i r * X r j else 0)) := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_rhs => rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : i < j <;> by_cases h2 : r < j
      · simp only [h1, h2, and_self, ↓reduceIte]; rw [hK_skew r i]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    linarith
  have hXK_zero : ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then X i j * (X * K) i j else 0) = 0 := by
    have hterm : ∀ i j : Fin n,
        (if i < j then X i j * (X * K) i j else 0) =
        ∑ r : Fin n, if i < j ∧ i < r then X i j * X i r * K r j else 0 := by
      intro i j
      by_cases hij : i < j
      · simp only [hij, true_and, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hir : i < r
        · simp [hir, mul_assoc]
        · simp only [hir, ↓reduceIte]
          by_cases h1 : (j : ℕ) = r + 1
          · have hij1 : (j : ℕ) = i + 1 := by omega
            rw [hsup i j hij1, zero_mul]
          · by_cases h2 : (r : ℕ) = j + 1
            · omega
            · rw [hK_zero r j h1 h2, mul_zero, mul_zero]
      · simp [hij]
    simp_rw [hterm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hanti : ∑ j : Fin n, ∑ r : Fin n,
        (if i < j ∧ i < r then X i j * X i r * K r j else 0) =
        -(∑ j : Fin n, ∑ r : Fin n,
          (if i < j ∧ i < r then X i j * X i r * K r j else 0)) := by
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      conv_rhs => rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : i < j <;> by_cases h2 : i < r
      · simp only [h1, h2, and_self, ↓reduceIte]; rw [hK_skew j r]; ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    linarith
  have hdiag_zero : ∑ i : Fin n, ∑ j : Fin n,
      (if i < j then (diagA i - diagA j) * (X i j) ^ 2 else 0) = 0 := by
    have hcomb : ∑ i : Fin n, ∑ j : Fin n,
        (if i < j then X i j * ((M * X) i j - (X * M) i j) else 0) =
        (∑ i : Fin n, ∑ j : Fin n,
          (if i < j then (diagA i - diagA j) * (X i j) ^ 2 else 0)) +
        (∑ i : Fin n, ∑ j : Fin n, (if i < j then X i j * (K * X) i j else 0)) -
        (∑ i : Fin n, ∑ j : Fin n, (if i < j then X i j * (X * K) i j else 0)) := by
      simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · rw [hsplit]; ring
      · ring
    linarith
  have hdiag_diff_nonneg : ∀ i j : Fin n, i < j → 0 ≤ diagA i - diagA j := by
    intro i j hij
    simp only [diagA, M, nilpMat_diag_val]
    have hi_ne_last : i.val + 1 ≠ n := by omega
    have hj_ne_zero : j.val ≠ 0 := by omega
    simp only [hi_ne_last, hj_ne_zero, ↓reduceIte]
    split_ifs with h0 hlast
    · linarith [inv_pos.mpr (fWeight_pos i), inv_pos.mpr (fWeight_pos j)]
    · linarith [inv_pos.mpr (fWeight_pos i)]
    · linarith [inv_pos.mpr (fWeight_pos j)]
    · linarith
  have hdiag_term_zero : ∀ i j : Fin n, i < j → (diagA i - diagA j) * (X i j) ^ 2 = 0 := by
    have houter := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => by
        split_ifs with hij
        · exact mul_nonneg (hdiag_diff_nonneg i j hij) (sq_nonneg _)
        · exact le_refl 0).mp hdiag_zero
    intro i j hij
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
      split_ifs with hij'
      · exact mul_nonneg (hdiag_diff_nonneg i j hij') (sq_nonneg _)
      · exact le_refl 0).mp (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
    simpa [hij] using hinner
  have hrow0 : ∀ j : Fin n, X ⟨0, by omega⟩ j = 0 := by
    intro j
    by_cases hj0 : j.val = 0
    · have : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [this]; exact h00
    · have hij : (⟨0, by omega⟩ : Fin n) < j := Fin.mk_lt_mk.mpr (by omega)
      have hprod := hdiag_term_zero ⟨0, by omega⟩ j hij
      have hpos : 0 < diagA ⟨0, by omega⟩ - diagA j := by
        simp only [diagA, M, nilpMat_diag_val, hj0, ↓reduceIte]
        split_ifs with hlast
        · linarith [inv_pos.mpr (fWeight_pos (⟨0, by omega⟩ : Fin n)),
            inv_pos.mpr (fWeight_pos j)]
        · linarith [inv_pos.mpr (fWeight_pos (⟨0, by omega⟩ : Fin n))]
      have hsq0 : (X ⟨0, by omega⟩ j) ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos)
      exact sq_eq_zero_iff.mp hsq0
  have hrow : ∀ r : ℕ, (hr : r < n) → ∀ j : Fin n, X ⟨r, hr⟩ j = 0 := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      match r with
      | 0 => intro _ j; exact hrow0 j
      | r + 1 =>
        intro hr j
        let ri : Fin n := ⟨r, by omega⟩
        let r1 : Fin n := ⟨r + 1, hr⟩
        have hMX_eq : (M * X) ri j = 0 := by
          rw [hcomm, Matrix.mul_apply]
          exact Finset.sum_eq_zero fun k _ => by rw [ih r (by omega) (by omega) k, zero_mul]
        have hMX_val : (M * X) ri j = M ri r1 * X r1 j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single r1]
          · intro k _ hkr1
            by_cases hkr : k.val ≤ r
            · have hXk : X k j = 0 := ih k.val (by omega) k.isLt j
              rw [hXk, mul_zero]
            · have h1 : (k : ℕ) ≠ ri + 1 := fun h => hkr1 (Fin.ext (by simp [r1]; omega))
              have h2 : (ri : ℕ) ≠ k + 1 := by simp [ri]; omega
              have h3 : ri ≠ k := fun h => by
                have := congrArg Fin.val h; simp [ri] at this; omega
              rw [show M ri k = nilpMat n ri k from rfl,
                nilpMat_zero_of_dist_gt_one h1 h2 h3, zero_mul]
          · intro h; exact absurd (Finset.mem_univ r1) h
        rw [hMX_val] at hMX_eq
        have hsup_pos : 0 < M ri r1 := nilpMat_superdiag_pos (by simp [ri, r1])
        exact (mul_eq_zero.mp hMX_eq).resolve_left (ne_of_gt hsup_pos)
  ext i j
  exact hrow i.val i.isLt j

/-! ### Part 3: Derivative of the characteristic polynomial at `nilpMat n` -/

/-- Adjugate of `charmatrix M` when `M ^ n = 0` and `M.charpoly = X ^ n`. -/
private lemma adjugate_charmatrix_of_nilpotent {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hpow : M ^ n = 0) (hcp : M.charpoly = Polynomial.X ^ n) :
    (Matrix.charmatrix M).adjugate =
      ∑ k : Fin n,
        (Polynomial.X : Polynomial ℝ) ^ (n - 1 - k.val) • (M ^ k.val).map Polynomial.C := by
  let S : Matrix (Fin n) (Fin n) (Polynomial ℝ) :=
    ∑ k : Fin n,
      (Polynomial.X : Polynomial ℝ) ^ (n - 1 - k.val) • (M ^ k.val).map Polynomial.C
  have hmap_one : (1 : Matrix (Fin n) (Fin n) ℝ).map Polynomial.C =
      (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) := by
    ext i j; simp [Matrix.one_apply]
  have hmap_pow : ∀ k : ℕ, (M ^ k).map Polynomial.C = (M.map Polynomial.C) ^ k := fun k => by
    induction k with
    | zero => simp [hmap_one]
    | succ k ih => rw [pow_succ, pow_succ, Matrix.map_mul, ih]
  have hmul : Matrix.charmatrix M * S =
      (Polynomial.X : Polynomial ℝ) ^ n • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) := by
    have hcm : Matrix.charmatrix M =
        (Polynomial.X : Polynomial ℝ) • (1 : Matrix (Fin n) (Fin n) (Polynomial ℝ)) -
          M.map Polynomial.C := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [hij]
    rw [hcm, sub_mul, Finset.mul_sum, Finset.mul_sum]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.one_mul, ← mul_smul]
    have hS1 : ∑ k : Fin n,
        ((Polynomial.X : Polynomial ℝ) ^ (n - 1 - k.val) * (Polynomial.X : Polynomial ℝ)) •
          (M ^ k.val).map Polynomial.C =
        ∑ k ∈ Finset.range n,
          (Polynomial.X : Polynomial ℝ) ^ (n - k) • (M.map Polynomial.C) ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        ((Polynomial.X : Polynomial ℝ) ^ (n - 1 - k) * (Polynomial.X : Polynomial ℝ)) •
          (M ^ k).map Polynomial.C)]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [← pow_succ, show n - 1 - k + 1 = n - k by omega, hmap_pow]
    have hS2 : ∑ k : Fin n, (Polynomial.X : Polynomial ℝ) ^ (n - 1 - k.val) •
        (M.map Polynomial.C * (M ^ k.val).map Polynomial.C) =
        ∑ k ∈ Finset.range n,
          (Polynomial.X : Polynomial ℝ) ^ (n - (k + 1)) • (M.map Polynomial.C) ^ (k + 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k =>
        (Polynomial.X : Polynomial ℝ) ^ (n - 1 - k) •
          (M.map Polynomial.C * (M ^ k).map Polynomial.C))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hmap_pow, ← pow_succ', show n - 1 - k = n - (k + 1) by omega]
    rw [hS1, hS2, ← Finset.sum_sub_distrib]
    have htele := Finset.sum_range_sub'
      (fun k => (Polynomial.X : Polynomial ℝ) ^ (n - k) • (M.map Polynomial.C) ^ k) n
    rw [htele, Nat.sub_zero, pow_zero, Nat.sub_self, pow_zero, one_smul, ← hmap_pow, hpow,
      Matrix.map_zero _ (map_zero Polynomial.C), sub_zero]
  have hcancel : (Polynomial.X : Polynomial ℝ) ^ n • (Matrix.charmatrix M).adjugate =
      (Polynomial.X : Polynomial ℝ) ^ n • S := by
    calc (Polynomial.X : Polynomial ℝ) ^ n • (Matrix.charmatrix M).adjugate
        = (Matrix.charmatrix M).adjugate * ((Polynomial.X : Polynomial ℝ) ^ n • 1) := by
          rw [mul_smul_comm, Matrix.mul_one]
      _ = (Matrix.charmatrix M).adjugate * (Matrix.charmatrix M * S) := by rw [hmul]
      _ = ((Matrix.charmatrix M).adjugate * Matrix.charmatrix M) * S := by rw [Matrix.mul_assoc]
      _ = (Matrix.charmatrix M).det • S := by
        rw [Matrix.adjugate_mul, smul_mul_assoc, Matrix.one_mul]
      _ = (Polynomial.X : Polynomial ℝ) ^ n • S := by rw [← Matrix.charpoly, hcp]
  apply Matrix.ext
  intro i j
  have hij := congrFun (congrFun hcancel i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  exact mul_left_cancel₀ (pow_ne_zero n Polynomial.X_ne_zero) hij

/-- Polynomial-valued product derivative at `t = 0`, taken coefficientwise. -/
private lemma hasDerivAt_coeff_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B C : ι → Polynomial ℝ) :
    ∀ k : ℕ, HasDerivAt
      (fun t : ℝ => (∏ i ∈ s, (B i + Polynomial.C t * C i)).coeff k)
      ((∑ r ∈ s, C r * ∏ i ∈ s.erase r, B i).coeff k) 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simpa using hasDerivAt_const (0 : ℝ) ((1 : Polynomial ℝ).coeff k)
  | insert a s ha ih =>
    intro k
    have heq : (fun t : ℝ => (∏ i ∈ insert a s, (B i + Polynomial.C t * C i)).coeff k) =
        fun t : ℝ => ∑ p ∈ Finset.antidiagonal k,
          (B a + Polynomial.C t * C a).coeff p.1 *
            (∏ i ∈ s, (B i + Polynomial.C t * C i)).coeff p.2 := by
      ext t
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [heq]
    have hterm : ∀ p ∈ Finset.antidiagonal k,
        HasDerivAt
          (fun t : ℝ => (B a + Polynomial.C t * C a).coeff p.1 *
            (∏ i ∈ s, (B i + Polynomial.C t * C i)).coeff p.2)
          ((C a).coeff p.1 * (∏ i ∈ s, B i).coeff p.2 +
            (B a).coeff p.1 * (∑ r ∈ s, C r * ∏ i ∈ s.erase r, B i).coeff p.2) 0 := by
      intro p _
      have h1 : HasDerivAt (fun t : ℝ => (B a + Polynomial.C t * C a).coeff p.1)
          ((C a).coeff p.1) 0 := by
        have : (fun t : ℝ => (B a + Polynomial.C t * C a).coeff p.1) =
            fun t : ℝ => (B a).coeff p.1 + t * (C a).coeff p.1 := by
          ext t; simp [Polynomial.coeff_C_mul]
        rw [this]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((C a).coeff p.1)).const_add
          ((B a).coeff p.1)
      have h2 := ih p.2
      have hmul := h1.mul h2
      have h0 : (B a + Polynomial.C (0 : ℝ) * C a).coeff p.1 = (B a).coeff p.1 := by simp
      have h0' : (∏ i ∈ s, (B i + Polynomial.C (0 : ℝ) * C i)).coeff p.2 =
          (∏ i ∈ s, B i).coeff p.2 := by simp
      rw [h0, h0'] at hmul
      exact hmul
    have hsum' := HasDerivAt.sum hterm
    have hsum : HasDerivAt
        (fun t : ℝ => ∑ p ∈ Finset.antidiagonal k,
          (B a + Polynomial.C t * C a).coeff p.1 *
            (∏ i ∈ s, (B i + Polynomial.C t * C i)).coeff p.2)
        (∑ p ∈ Finset.antidiagonal k,
          ((C a).coeff p.1 * (∏ i ∈ s, B i).coeff p.2 +
            (B a).coeff p.1 * (∑ r ∈ s, C r * ∏ i ∈ s.erase r, B i).coeff p.2)) 0 := by
      convert hsum' using 1
      ext t; simp [Finset.sum_apply]
    refine hsum.congr_deriv ?_
    rw [Finset.sum_insert ha, Finset.erase_insert ha, Polynomial.coeff_add, Polynomial.coeff_mul]
    have hsum2 : (∑ r ∈ s, C r * ∏ i ∈ (insert a s).erase r, B i) =
        B a * ∑ r ∈ s, C r * ∏ i ∈ s.erase r, B i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have har : a ≠ r := fun h => ha (h ▸ hr)
      rw [Finset.erase_insert_of_ne har, Finset.prod_insert (by simp [ha])]
      ring
    rw [hsum2, Polynomial.coeff_mul, ← Finset.sum_add_distrib]

/-- Directional derivative of `t ↦ (M + t • E).charpoly.coeff k` at `t = 0` for nilpotent `M`. -/
private lemma hasDerivAt_charpoly_coeff_of_nilpotent {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hpow : M ^ n = 0) (hcp : M.charpoly = Polynomial.X ^ n)
    (E : Matrix (Fin n) (Fin n) ℝ) (k : Fin n) :
    HasDerivAt (fun t : ℝ => (M + t • E).charpoly.coeff k.val)
      (-(M ^ (n - 1 - k.val) * E).trace) 0 := by
  let B : Matrix (Fin n) (Fin n) (Polynomial ℝ) := Matrix.charmatrix M
  let Cmat : Matrix (Fin n) (Fin n) (Polynomial ℝ) := (-E).map Polynomial.C
  have hcm : ∀ t : ℝ, Matrix.charmatrix (M + t • E) = B + Polynomial.C t • Cmat := by
    intro t
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.charmatrix_apply_eq, B, Cmat, sub_eq_add_neg]
      ring
    · simp [Matrix.charmatrix_apply_ne _ _ _ hij, B, Cmat]
      ring
  have hdet_eq : (fun t : ℝ => (M + t • E).charpoly.coeff k.val) =
      fun t : ℝ => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          (∏ i : Fin n, (B (σ i) i + Polynomial.C t * Cmat (σ i) i)).coeff k.val := by
    ext t
    rw [Matrix.charpoly, hcm t, Matrix.det_apply]
    have hcoeff_sum := map_sum (Polynomial.lcoeff ℝ k.val)
      (fun σ : Equiv.Perm (Fin n) =>
        Equiv.Perm.sign σ • ∏ i : Fin n, (B + Polynomial.C t • Cmat) (σ i) i) Finset.univ
    simp only [Polynomial.lcoeff_apply] at hcoeff_sum
    rw [hcoeff_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  have hsum' := HasDerivAt.sum (u := Finset.univ)
    (A := fun (σ : Equiv.Perm (Fin n)) (t : ℝ) =>
      (Equiv.Perm.sign σ : ℝ) *
        (∏ i : Fin n, (B (σ i) i + Polynomial.C t * Cmat (σ i) i)).coeff k.val)
    (A' := fun σ : Equiv.Perm (Fin n) =>
      (Equiv.Perm.sign σ : ℝ) *
        (∑ r : Fin n, Cmat (σ r) r * ∏ i ∈ Finset.univ.erase r, B (σ i) i).coeff k.val)
    (x := (0 : ℝ))
    (fun σ _ => (hasDerivAt_coeff_prod Finset.univ (fun i => B (σ i) i)
      (fun i => Cmat (σ i) i) k.val).const_mul (Equiv.Perm.sign σ : ℝ))
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          (∏ i : Fin n, (B (σ i) i + Polynomial.C t * Cmat (σ i) i)).coeff k.val)
      (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          (∑ r : Fin n, Cmat (σ r) r * ∏ i ∈ Finset.univ.erase r, B (σ i) i).coeff k.val) 0 := by
    convert hsum' using 1
    ext t; simp [Finset.sum_apply]
  refine hsum.congr_deriv ?_
  have htrace_eq : (B.adjugate * Cmat).trace =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
        ∑ r : Fin n, Cmat (σ r) r * ∏ i ∈ Finset.univ.erase r, B (σ i) i := by
    have hcol : ∀ r : Fin n, ∑ i : Fin n, B.adjugate r i * Cmat i r =
        (B.updateCol r (fun i => Cmat i r)).det := by
      intro r
      rw [Matrix.det_eq_sum_mul_adjugate_col _ r]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.updateCol_self, mul_comm]
      congr 1
      have h1 : B.adjugate r i = (Bᵀ.updateRow r (Pi.single i 1)).det := by
        rw [← Matrix.transpose_apply (M := B.adjugate), Matrix.adjugate_transpose,
          Matrix.adjugate_apply]
      have h2 : (B.updateCol r (fun i => Cmat i r)).adjugate r i =
          ((B.updateCol r (fun i => Cmat i r))ᵀ.updateRow r (Pi.single i 1)).det := by
        rw [← Matrix.transpose_apply (M := (B.updateCol r (fun i => Cmat i r)).adjugate),
          Matrix.adjugate_transpose, Matrix.adjugate_apply]
      rw [h1, h2]
      congr 1
      ext a b
      by_cases har : a = r
      · subst har; simp [Matrix.updateRow_apply]
      · simp [Matrix.updateRow_apply, har]
    have hdet_col : ∀ r : Fin n, (B.updateCol r (fun i => Cmat i r)).det =
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
          (Cmat (σ r) r * ∏ i ∈ Finset.univ.erase r, B (σ i) i) := by
      intro r
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      simp only [Matrix.updateCol_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      exact Matrix.updateCol_ne (Finset.ne_of_mem_erase hi)
    calc (B.adjugate * Cmat).trace
        = ∑ r : Fin n, ∑ i : Fin n, B.adjugate r i * Cmat i r := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      _ = ∑ r : Fin n, ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
            (Cmat (σ r) r * ∏ i ∈ Finset.univ.erase r, B (σ i) i) := by
          refine Finset.sum_congr rfl fun r _ => by rw [hcol r, hdet_col r]
      _ = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) •
            ∑ r : Fin n, Cmat (σ r) r * ∏ i ∈ Finset.univ.erase r, B (σ i) i := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => by rw [Finset.smul_sum]
  have hadj : (B.adjugate * Cmat).trace.coeff k.val = -(M ^ (n - 1 - k.val) * E).trace := by
    have hB : B.adjugate =
        ∑ j : Fin n, (Polynomial.X : Polynomial ℝ) ^ (n - 1 - j.val) •
          (M ^ j.val).map Polynomial.C :=
      adjugate_charmatrix_of_nilpotent hpow hcp
    rw [hB, Finset.sum_mul, Matrix.trace_sum]
    have hcs := map_sum (Polynomial.lcoeff ℝ k.val)
      (fun j : Fin n =>
        (((Polynomial.X : Polynomial ℝ) ^ (n - 1 - j.val) •
          (M ^ j.val).map Polynomial.C) * Cmat).trace)
      Finset.univ
    simp only [Polynomial.lcoeff_apply] at hcs
    rw [hcs]
    have hterm : ∀ j : Fin n,
        (((Polynomial.X : Polynomial ℝ) ^ (n - 1 - j.val) •
          (M ^ j.val).map Polynomial.C) * Cmat).trace.coeff k.val =
        if n - 1 - j.val = k.val then -(M ^ j.val * E).trace else 0 := by
      intro j
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, Polynomial.coeff_X_pow_mul']
      have htr : ((M ^ j.val).map Polynomial.C * Cmat).trace =
          Polynomial.C (-(M ^ j.val * E).trace) := by
        simp only [Cmat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply,
          Matrix.neg_apply, map_sum, map_neg, map_mul, Finset.sum_neg_distrib, mul_neg]
      rw [htr]
      split_ifs with h1 h2
      · have h0 : k.val - (n - 1 - j.val) = 0 := by omega
        rw [h0, Polynomial.coeff_C_zero]
      · have hne : k.val - (n - 1 - j.val) ≠ 0 := by omega
        rw [Polynomial.coeff_C_of_ne_zero hne]
      · omega
      · rfl
    simp_rw [hterm]
    let j0 : Fin n := ⟨n - 1 - k.val, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have hj0 : n - 1 - j0.val = k.val := by simp [j0]; omega
      simp [hj0, j0]
    · intro j _ hjj0
      have hne : n - 1 - j.val ≠ k.val := by
        intro heq; apply hjj0; exact Fin.ext (by simp [j0]; omega)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ j0) h
  rw [← hadj, htrace_eq]
  have hcs := map_sum (Polynomial.lcoeff ℝ k.val)
    (fun σ : Equiv.Perm (Fin n) => (Equiv.Perm.sign σ : ℤ) •
      ∑ r : Fin n, Cmat (σ r) r * ∏ i ∈ Finset.univ.erase r, B (σ i) i) Finset.univ
  simp only [Polynomial.lcoeff_apply] at hcs
  rw [hcs]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [zsmul_eq_mul]

/-- Smoothness (`ContDiff ℝ 1`) of `v ↦ (M + step v).charpoly.coeff k` directly on `Fin n → ℝ`. -/
private lemma contDiff_coeff_prod_vec {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → Polynomial ℝ)
    (hf : ∀ i ∈ s, ∀ k : ℕ, ContDiff ℝ 1 (fun v => (f i v).coeff k)) :
    ∀ k : ℕ, ContDiff ℝ 1 (fun v => (∏ i ∈ s, f i v).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simpa using contDiff_const (c := (1 : Polynomial ℝ).coeff k)
  | insert a s ha ih =>
    intro k
    have heq : (fun v => (∏ i ∈ insert a s, f i v).coeff k) =
        fun v => ∑ p ∈ Finset.antidiagonal k,
          (f a v).coeff p.1 * (∏ i ∈ s, f i v).coeff p.2 := by
      ext v; rw [Finset.prod_insert ha, Polynomial.coeff_mul]
    rw [heq]
    refine ContDiff.sum fun p _ => ?_
    exact (hf a (Finset.mem_insert_self a s) p.1).mul
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) p.2)

private lemma contDiff_affine_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (step : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    ContDiff ℝ 1 (fun v : Fin n → ℝ => (M + step v) i j) := by
  have hfun : (fun v : Fin n → ℝ => (M + step v) i j) =
      fun v => M i j + ∑ r : Fin n, v r * (step (Pi.single r 1) i j) := by
    ext v
    simp only [Matrix.add_apply]
    congr 1
    have hv : v = ∑ r : Fin n, v r • Pi.single r (1 : ℝ) := by
      ext m; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp [Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
  rw [hfun]
  refine contDiff_const.add (ContDiff.sum fun r _ => ?_)
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) r).contDiff.mul contDiff_const

private lemma contDiff_charpoly_coeff_affine {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (step : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ContDiff ℝ 1 (fun v : Fin n → ℝ => (M + step v).charpoly.coeff k) := by
  have heq : (fun v : Fin n → ℝ => (M + step v).charpoly.coeff k) =
      fun v => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          (∏ i : Fin n, (Matrix.charmatrix (M + step v)) (σ i) i).coeff k := by
    ext v
    rw [Matrix.charpoly, Matrix.det_apply]
    have hcs := map_sum (Polynomial.lcoeff ℝ k)
      (fun σ : Equiv.Perm (Fin n) =>
        Equiv.Perm.sign σ • ∏ i : Fin n, (Matrix.charmatrix (M + step v)) (σ i) i) Finset.univ
    simp only [Polynomial.lcoeff_apply] at hcs
    rw [hcs]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [heq]
  refine ContDiff.sum fun σ _ => ContDiff.mul contDiff_const ?_
  refine contDiff_coeff_prod_vec Finset.univ
    (fun i v => (Matrix.charmatrix (M + step v)) (σ i) i) ?_ k
  intro i _ j
  by_cases hsi : σ i = i
  · have hlin : (fun v : Fin n → ℝ => ((Matrix.charmatrix (M + step v)) (σ i) i).coeff j) =
        fun v => (Polynomial.X : Polynomial ℝ).coeff j -
          (Polynomial.C ((M + step v) (σ i) i)).coeff j := by
      ext v; rw [hsi, Matrix.charmatrix_apply_eq, Polynomial.coeff_sub]
    rw [hlin]
    refine ContDiff.sub contDiff_const ?_
    by_cases hj : j = 0
    · subst hj
      simpa [Polynomial.coeff_C_zero] using contDiff_affine_entry M step (σ i) i
    · simp [Polynomial.coeff_C_of_ne_zero hj, contDiff_const]
  · have hlin : (fun v : Fin n → ℝ => ((Matrix.charmatrix (M + step v)) (σ i) i).coeff j) =
        fun v => -(Polynomial.C ((M + step v) (σ i) i)).coeff j := by
      ext v; rw [Matrix.charmatrix_apply_ne _ _ _ hsi, Polynomial.coeff_neg]
    rw [hlin]
    refine ContDiff.neg ?_
    by_cases hj : j = 0
    · subst hj
      simpa [Polynomial.coeff_C_zero] using contDiff_affine_entry M step (σ i) i
    · simp [Polynomial.coeff_C_of_ne_zero hj, contDiff_const]

/-! ### Part 4: Surjectivity of the differential, Inverse Function Theorem, and scaling -/

/-- Orthogonal projection onto the support of `tyaglovPattern n`. -/
private def projS (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ where
  toFun E i j := if tyaglovPattern n i j = 0 then 0 else E i j
  map_add' E₁ E₂ := by
    ext i j
    change (if tyaglovPattern n i j = 0 then 0 else E₁ i j + E₂ i j) =
      (if tyaglovPattern n i j = 0 then 0 else E₁ i j) +
        (if tyaglovPattern n i j = 0 then 0 else E₂ i j)
    split_ifs <;> simp
  map_smul' c E := by
    ext i j
    change (if tyaglovPattern n i j = 0 then 0 else c * E i j) =
      c * (if tyaglovPattern n i j = 0 then 0 else E i j)
    split_ifs <;> simp

private lemma nilpMat_pow_upper_zero {n : ℕ} :
    ∀ r : ℕ, ∀ i j : Fin n, i.val + r < j.val → (nilpMat n ^ r) i j = 0
  | 0, i, j, h => by
    rw [pow_zero, Matrix.one_apply]
    have : i ≠ j := fun heq => by subst heq; omega
    simp [this]
  | r + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : i.val + r < k.val
    · rw [nilpMat_pow_upper_zero r i k hk, zero_mul]
    · have h1 : (j : ℕ) ≠ k + 1 := by omega
      have h2 : (k : ℕ) ≠ j + 1 := by omega
      have h3 : k ≠ j := fun heq => by subst heq; omega
      rw [nilpMat_zero_of_dist_gt_one h1 h2 h3, mul_zero]

private lemma nilpMat_pow_superdiag_pos {n : ℕ} :
    ∀ r : ℕ, ∀ i j : Fin n, j.val = i.val + r → 0 < (nilpMat n ^ r) i j
  | 0, i, j, h => by
    have hij : i = j := Fin.ext (by omega)
    subst hij
    rw [pow_zero, Matrix.one_apply_eq]
    exact zero_lt_one
  | r + 1, i, j, h => by
    rw [pow_succ, Matrix.mul_apply]
    let k0 : Fin n := ⟨i.val + r, by omega⟩
    rw [Finset.sum_eq_single k0]
    · exact mul_pos (nilpMat_pow_superdiag_pos r i k0 (by simp [k0]))
        (nilpMat_superdiag_pos (by simp [k0]; omega))
    · intro k _ hkk0
      by_cases hk : i.val + r < k.val
      · rw [nilpMat_pow_upper_zero r i k hk, zero_mul]
      · have h1 : (j : ℕ) ≠ k + 1 := fun heq => hkk0 (Fin.ext (by simp [k0]; omega))
        have h2 : (k : ℕ) ≠ j + 1 := by omega
        have h3 : k ≠ j := fun heq => by subst heq; omega
        rw [nilpMat_zero_of_dist_gt_one h1 h2 h3, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ k0) hmem

/-- Linear independence of `{I, M, ..., M^(n-1)}` for `M = nilpMat n`. -/
private lemma nilpMat_powers_linearIndependent {n : ℕ} (hn : 2 ≤ n)
    (c : Fin n → ℝ) (hsum : ∑ k : Fin n, c k • (nilpMat n ^ (n - 1 - k.val)) = 0) :
    ∀ k : Fin n, c k = 0 := by
  suffices ∀ m : ℕ, (hm : m < n) → c ⟨m, hm⟩ = 0 by
    intro k; exact this k.val k.isLt
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    let r : ℕ := n - 1 - m
    let i0 : Fin n := ⟨0, by omega⟩
    let jr : Fin n := ⟨r, by omega⟩
    have hentry : (∑ k : Fin n, c k • (nilpMat n ^ (n - 1 - k.val))) i0 jr = 0 := by
      rw [hsum]; rfl
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hentry
    rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin n)] at hentry
    · exact (mul_eq_zero.mp hentry).resolve_right
        (ne_of_gt (nilpMat_pow_superdiag_pos r i0 jr (by simp [i0, jr, r])))
    · intro k _ hkm
      by_cases hlt : k.val < m
      · rw [ih k.val hlt k.isLt, zero_mul]
      · have hgt : m < k.val := by
          have : k.val ≠ m := fun h => hkm (Fin.ext h)
          omega
        have hlt_r : i0.val + (n - 1 - k.val) < jr.val := by simp [i0, jr, r]; omega
        rw [nilpMat_pow_upper_zero (n - 1 - k.val) i0 jr hlt_r, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- The linearized characteristic-polynomial map at `nilpMat n` restricted to `projS n`. -/
private def diffMap (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) where
  toFun E k := -(nilpMat n ^ (n - 1 - k.val) * projS n E).trace
  map_add' E₁ E₂ := by
    ext k; simp only [map_add, Matrix.mul_add, Matrix.trace_add, Pi.add_apply]; ring
  map_smul' c E := by
    ext k
    simp only [map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Pi.smul_apply,
      RingHom.id_apply]
    ring

private lemma diffMap_surjective {n : ℕ} (hn : 2 ≤ n) : Function.Surjective (diffMap n) := by
  rw [← LinearMap.range_eq_top]
  by_contra hne
  obtain ⟨φ, hφ_ne, hφ_ker⟩ :=
    Submodule.exists_le_ker_of_lt_top (LinearMap.range (diffMap n)) (lt_top_iff_ne_top.mpr hne)
  let c : Fin n → ℝ := fun k => φ (Pi.single k 1)
  have hc_ne : ∃ k : Fin n, c k ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hφ_ne
    apply LinearMap.ext
    intro v
    have hv : v = ∑ k : Fin n, v k • Pi.single k (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp [map_smul, c, hall]
  let X : Matrix (Fin n) (Fin n) ℝ := ∑ k : Fin n, c k • (nilpMat n ^ (n - 1 - k.val))
  have hcomm : nilpMat n * X = X * nilpMat n := by
    simp only [X, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    exact (Commute.pow_right (Commute.refl _) _).eq
  have htr_zero : ∀ E : Matrix (Fin n) (Fin n) ℝ, (X * projS n E).trace = 0 := by
    intro E
    have hmem : diffMap n E ∈ LinearMap.ker φ := hφ_ker (LinearMap.mem_range_self (diffMap n) E)
    rw [LinearMap.mem_ker] at hmem
    have hφ_eval : φ (diffMap n E) = ∑ k : Fin n, diffMap n E k * c k := by
      have hv : diffMap n E = ∑ k : Fin n, diffMap n E k • Pi.single k (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
    rw [hφ_eval] at hmem
    have hX_tr : (X * projS n E).trace = -∑ k : Fin n, diffMap n E k * c k := by
      simp only [X, Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul, diffMap, LinearMap.coe_mk, AddHom.coe_mk, neg_mul, Finset.sum_neg_distrib,
        neg_neg, mul_comm]
    rw [hX_tr, hmem, neg_zero]
  have hX_entry : ∀ i j : Fin n, tyaglovPattern n j i ≠ 0 → X i j = 0 := by
    intro i j hpat
    let E : Matrix (Fin n) (Fin n) ℝ := Matrix.single j i 1
    have hproj : projS n E = E := by
      ext a b
      change (if tyaglovPattern n a b = 0 then 0 else Matrix.single j i (1 : ℝ) a b) =
        Matrix.single j i (1 : ℝ) a b
      by_cases hab : a = j ∧ b = i
      · rcases hab with ⟨rfl, rfl⟩
        simp [hpat]
      · simp only [Matrix.single_apply]
        have hne : ¬ (j = a ∧ i = b) := fun h => hab ⟨h.1.symm, h.2.symm⟩
        simp [hne]
    have h0 := htr_zero E
    rw [hproj] at h0
    have htrE : (X * E).trace = X i j := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          have hne : ¬ (j = k ∧ i = i) := fun h => hkj h.1.symm
          rw [Matrix.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      · intro r _ hri
        refine Finset.sum_eq_zero fun k _ => ?_
        have hne : ¬ (j = k ∧ i = r) := fun h => hri h.2.symm
        rw [Matrix.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne), mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [htrE] at h0
    exact h0
  have hX0 : X = 0 := by
    refine centralizer_zero_of_pattern hn X hcomm ?_ ?_
    · exact hX_entry ⟨0, by omega⟩ ⟨0, by omega⟩ (by unfold tyaglovPattern; simp)
    · intro i j hij
      exact hX_entry i j (by
        unfold tyaglovPattern
        have h1 : ¬ ((i : ℕ) = j + 1) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_left_iff.mpr (fun h => absurd hij h)]
        decide)
  rcases hc_ne with ⟨k, hck⟩
  exact hck (nilpMat_powers_linearIndependent hn c hX0 k)

/-- Characteristic polynomial scaling:
`(t⁻¹ • B).charpoly.coeff k = t⁻¹ ^ (n - k) * B.charpoly.coeff k`. -/
private lemma charpoly_smul_inv {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) {t : ℝ} (ht : t ≠ 0) :
    ∀ k : ℕ, k ≤ n → (t⁻¹ • B).charpoly.coeff k = t⁻¹ ^ (n - k) * B.charpoly.coeff k := by
  intro k hk
  have hcomp : (t⁻¹ • B).charpoly =
      Polynomial.C (t⁻¹ ^ n) * B.charpoly.comp (Polynomial.C t * Polynomial.X) := by
    let f : Polynomial ℝ →+* Polynomial ℝ := Polynomial.compRingHom (Polynomial.C t * Polynomial.X)
    have hcm : Matrix.charmatrix (t⁻¹ • B) =
        Polynomial.C t⁻¹ • (Matrix.charmatrix B).map f := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.charmatrix_apply_eq, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
          f, Polynomial.coe_compRingHom, Polynomial.sub_comp, Polynomial.X_comp,
          Polynomial.C_comp]
        rw [mul_sub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul, map_mul]
      · simp only [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.smul_apply, Matrix.map_apply,
          smul_eq_mul, f, Polynomial.coe_compRingHom, Polynomial.neg_comp, Polynomial.C_comp,
          map_mul, mul_neg]
    rw [Matrix.charpoly, hcm, Matrix.det_smul, Fintype.card_fin, ← map_pow]
    have hdet : ((Matrix.charmatrix B).map f).det = f (Matrix.charmatrix B).det :=
      (RingHom.map_det f (Matrix.charmatrix B)).symm
    rw [hdet]
    rfl
  rw [hcomp, Polynomial.coeff_C_mul]
  have hcoeff_comp : (B.charpoly.comp (Polynomial.C t * Polynomial.X)).coeff k =
      t ^ k * B.charpoly.coeff k := by
    rw [Polynomial.comp_C_mul_X_coeff]
    ring
  rw [hcoeff_comp, ← mul_assoc]
  congr 1
  have hsplit : t⁻¹ ^ n = t⁻¹ ^ (n - k) * t⁻¹ ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hsplit, mul_assoc, ← mul_pow, inv_mul_cancel₀ ht, one_pow, mul_one]

end Proof

/--
Resolved true: Tyaglov's pattern `S_n = -T_nᵀ` is spectrally arbitrary for every `n ≥ 2`. Garnett
and Shader proved that the pattern `T_n` of Drew, Johnson, Olesky and van den Driessche is a SAP for
every `n ≥ 2`, and Drew et al. observe that the SAP property is preserved under negation and
transposition. Source: AimPL: Stability and hyperbolicity, Section 2 (Matrix Theory), Problem 2.4
[M. Tyaglov], American Institute of Mathematics problem lists, http://aimpl.org/hyperbolicpoly/2/;
resolution: C. Garnett and B. L. Shader, A proof of the T_n conjecture: Centralizers, Jacobians and
spectrally arbitrary sign patterns, Linear Algebra Appl. 436 (2012), 4451-4458,
doi:10.1016/j.laa.2011.06.051; with J. H. Drew, C. R. Johnson, D. D. Olesky and P. van den
Driessche, Spectrally arbitrary patterns, Linear Algebra Appl. 308 (2000), 121-137,
doi:10.1016/S0024-3795(00)00026-4, Garnett-Shader, abstract and Section 1: the pattern T_n with - in
positions (1, 1) and (j + 1, j), + in positions (n, n) and (j, j + 1) and 0 elsewhere is a SAP for
every n ≥ 2, where S is a SAP if every real monic polynomial of degree n is the characteristic
polynomial of some A in Q(S); Drew et al., Section 1, p. 122: 'if S is a SAP (IAP) then -S is also a
SAP (IAP). Each property is also preserved under transposition, permutation similarity and signature
similarity'. Tyaglov's pattern is -T_nᵀ, https://doi.org/10.1016/j.laa.2011.06.051.
-/
public theorem tyaglovPatternSpectrallyArbitrary_holds : tyaglovPatternSpectrallyArbitrary := by
  open scoped Topology in
  intro n hn q hmonic hdeg
  obtain ⟨R, hLR⟩ := LinearMap.exists_rightInverse_of_surjective (diffMap n)
    (LinearMap.range_eq_top.mpr (diffMap_surjective hn))
  let step : (Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ := (projS n).comp R
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun v k => (nilpMat n + step v).charpoly.coeff k.val
  have hG0 : G 0 = 0 := by
    ext k
    simp only [G, map_zero, add_zero, nilpMat_charpoly hn, Polynomial.coeff_X_pow,
      ne_of_lt k.isLt, ↓reduceIte, Pi.zero_apply]
  have hG_smooth : ContDiff ℝ 1 G := by
    rw [contDiff_pi]
    intro k
    exact contDiff_charpoly_coeff_affine (nilpMat n) step k.val
  have hG_fderiv : HasFDerivAt G (ContinuousLinearMap.id ℝ (Fin n → ℝ)) 0 := by
    have hdiff : DifferentiableAt ℝ G 0 :=
      (hG_smooth.differentiable one_ne_zero).differentiableAt
    have hf := hdiff.hasFDerivAt
    suffices hfd : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ (Fin n → ℝ) by
      rwa [hfd] at hf
    ext v k
    have hcomp : HasDerivAt (fun t : ℝ => G (t • v)) (fderiv ℝ G 0 v) 0 := by
      have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have hf' : HasFDerivAt G (fderiv ℝ G 0) ((0 : ℝ) • v) := by simpa using hf
      exact hf'.comp_hasDerivAt 0 hline
    have hcoord : HasDerivAt (fun t : ℝ => G (t • v) k) (fderiv ℝ G 0 v k) 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k).hasFDerivAt.comp_hasDerivAt
        0 hcomp
    have hdirect : HasDerivAt (fun t : ℝ => G (t • v) k) (v k) 0 := by
      have hG_smul : (fun t : ℝ => G (t • v) k) =
          fun t : ℝ => (nilpMat n + t • step v).charpoly.coeff k.val := by
        ext t; simp [G, map_smul]
      rw [hG_smul]
      have hd := hasDerivAt_charpoly_coeff_of_nilpotent
        (nilpMat_pow_eq_zero hn) (nilpMat_charpoly hn) (step v) k
      have hval : -(nilpMat n ^ (n - 1 - k.val) * step v).trace = v k := by
        have h1 : diffMap n (R v) k = v k := by
          have := LinearMap.congr_fun hLR v
          exact congrFun this k
        simpa [diffMap, step] using h1
      rwa [hval] at hd
    exact hcoord.unique hdirect
  have hG_strict : HasStrictFDerivAt G
      ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) :
        (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) 0 :=
    hG_smooth.contDiffAt.hasStrictFDerivAt hG_fderiv one_ne_zero
  let U : Set (Fin n → ℝ) :=
    {v | ∀ i j : Fin n, SignType.sign ((nilpMat n + step v) i j) = tyaglovPattern n i j}
  have hU_nhds : U ∈ 𝓝 (0 : Fin n → ℝ) := by
    have hcont : ∀ i j : Fin n, Continuous (fun v : Fin n → ℝ => (nilpMat n + step v) i j) :=
      fun i j => (contDiff_affine_entry (nilpMat n) step i j).continuous
    have hpair : ∀ i j : Fin n,
        {v : Fin n → ℝ | SignType.sign ((nilpMat n + step v) i j) = tyaglovPattern n i j} ∈
          𝓝 (0 : Fin n → ℝ) := by
      intro i j
      have h0 : SignType.sign (nilpMat n i j) = tyaglovPattern n i j := nilpMat_sign i j
      cases hpat : tyaglovPattern n i j
      · refine Filter.Eventually.of_forall fun v => ?_
        have hpat0 : tyaglovPattern n i j = 0 := hpat
        have hM0 : nilpMat n i j = 0 := by
          rw [hpat0] at h0
          exact sign_eq_zero_iff.mp h0
        have hS0 : step v i j = 0 := by
          change (if tyaglovPattern n i j = 0 then 0 else R v i j) = 0
          simp [hpat0]
        simp [hM0, hS0]
      · have hMneg : nilpMat n i j < 0 := by
          rw [hpat] at h0
          exact sign_eq_neg_one_iff.mp h0
        have hev : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ), (nilpMat n + step v) i j < 0 :=
          (hcont i j).continuousAt.eventually (Iio_mem_nhds (by simpa using hMneg))
        exact hev.mono fun v hv => sign_neg hv
      · have hMpos : 0 < nilpMat n i j := by
          rw [hpat] at h0
          exact sign_eq_one_iff.mp h0
        have hev : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ), 0 < (nilpMat n + step v) i j :=
          (hcont i j).continuousAt.eventually (Ioi_mem_nhds (by simpa using hMpos))
        exact hev.mono fun v hv => sign_pos hv
    have hall : ∀ᶠ v in 𝓝 (0 : Fin n → ℝ),
        ∀ i : Fin n, ∀ j : Fin n,
          SignType.sign ((nilpMat n + step v) i j) = tyaglovPattern n i j :=
      Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hpair i j
    exact hall
  have hGU_nhds : G '' U ∈ 𝓝 (0 : Fin n → ℝ) := by
    have hmap := hG_strict.map_nhds_eq_of_equiv
    rw [hG0] at hmap
    rw [← hmap]
    exact Filter.image_mem_map hU_nhds
  let scaleVec : ℝ → (Fin n → ℝ) := fun t k => t ^ (n - k.val) * q.coeff k.val
  have hscale_tendsto : Filter.Tendsto scaleVec (𝓝 (0 : ℝ)) (𝓝 (0 : Fin n → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro k
    have hpos : n - k.val ≠ 0 := by omega
    have h1 : Filter.Tendsto (fun t : ℝ => t ^ (n - k.val) * q.coeff k.val) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ (n - k.val) * q.coeff k.val)) :=
      ((continuous_pow (n - k.val)).mul continuous_const).continuousAt.tendsto
    simpa [zero_pow hpos] using h1
  have hev_scale : ∀ᶠ t in 𝓝 (0 : ℝ), scaleVec t ∈ G '' U :=
    hscale_tendsto.eventually hGU_nhds
  rcases Metric.eventually_nhds_iff.mp hev_scale with ⟨δ, hδ, hball⟩
  let t : ℝ := δ / 2
  have ht_pos : 0 < t := by positivity
  have ht_mem : scaleVec t ∈ G '' U := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    change δ / 2 < δ
    linarith
  rcases ht_mem with ⟨v, hvU, hvG⟩
  let B : Matrix (Fin n) (Fin n) ℝ := nilpMat n + step v
  refine ⟨t⁻¹ • B, ?_, ?_⟩
  · intro i j
    have hsign := hvU i j
    have htinv : 0 < t⁻¹ := inv_pos.mpr ht_pos
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [sign_mul, sign_pos htinv, one_mul]
    exact hsign
  · ext k
    by_cases hlt : k < n
    · rw [charpoly_smul_inv B (ne_of_gt ht_pos) k (le_of_lt hlt)]
      have hBcoeff : B.charpoly.coeff k = t ^ (n - k) * q.coeff k :=
        congrFun hvG ⟨k, hlt⟩
      rw [hBcoeff, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt ht_pos), one_pow, one_mul]
    · by_cases heq : k = n
      · rw [heq]
        have hdegB : (t⁻¹ • B).charpoly.natDegree = n := by
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
        have h1 : (t⁻¹ • B).charpoly.coeff n = 1 := by
          have hlc := (Matrix.charpoly_monic (t⁻¹ • B)).leadingCoeff
          rwa [Polynomial.leadingCoeff, hdegB] at hlc
        have h2 : q.coeff n = 1 := by
          have hlc := hmonic.leadingCoeff
          rwa [Polynomial.leadingCoeff, hdeg] at hlc
        rw [h1, h2]
      · have hgt : n < k := by omega
        have h1 : (t⁻¹ • B).charpoly.coeff k = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
          exact hgt
        have h2 : q.coeff k = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          rw [hdeg]
          exact hgt
        rw [h1, h2]

end MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Wanted
