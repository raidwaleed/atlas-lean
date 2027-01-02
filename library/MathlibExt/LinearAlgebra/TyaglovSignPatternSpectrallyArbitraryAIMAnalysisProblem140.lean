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
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Sign.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import MathlibExt.LinearAlgebra.Matrix.TyaglovNilpotent
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Algebra.Polynomial.RootPowerSums
import MathlibExt.LinearAlgebra.Eigenspace.CharpolyPowTrace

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

open Matrix Polynomial Real Filter
open scoped Topology

variable {n : ℕ}

/-!
### Outline of the proof

Let `A` be the nilpotent matrix with the signs of `S_n` of
`Matrix.tyaglov_nilpotent_realization`. In the basis of monomials evaluated at the nodes `cos
((2 j + 1) π / (2 n))` it is strictly lower triangular with positive subdiagonal. Hence the
traces of `A ^ j * E m`, where `E m` scales the columns of `A` by the `(m + 1)`-st powers of the
nodes for `m + 1 < n` and `E (n - 1)` is the upper left matrix unit, form a triangular matrix
with nonzero diagonal. By the inverse function theorem, the matrices with the signs of `S_n`
near `A` realize all small values of the traces of the first `n` powers. Scaling a matrix with
the wanted characteristic polynomial makes these traces small, and by Newton's identities they
determine the characteristic polynomial.

### The nilpotent realization in the monomial basis
-/

/-- The nilpotent realization of the pattern given by `Matrix.tyaglov_nilpotent_realization`. -/
private noncomputable def base (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j => (tyaglovPattern n i j : ℝ) / (2 * sin ((2 * (j : ℝ) + 1) * π / (2 * n)))

/-- The matrix whose row `b` lists the `b`-th powers of the nodes `cos ((2 j + 1) π / (2 n))`. -/
private noncomputable def powers (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun b j => cos ((2 * (j : ℝ) + 1) * π / (2 * n)) ^ (b : ℕ)

/-- The polynomials `(cos (θ - h) ^ b - cos (θ + h) ^ b) / (2 sin θ)` in the variable `cos θ`. -/
private noncomputable def lowerPoly (h : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C (sin h)
  | b + 2 => C (2 * cos h) * (X * lowerPoly h (b + 1)) - X ^ 2 * lowerPoly h b +
      C (sin h ^ 2) * lowerPoly h b

/-- The coefficients of `lowerPoly`: the action of the realization on the powers of the nodes. -/
private noncomputable def lower (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun b a => (lowerPoly (π / n) b).coeff a

private lemma lowerPoly_eval (h θ : ℝ) : ∀ b : ℕ,
    2 * sin θ * (lowerPoly h b).eval (cos θ) = cos (θ - h) ^ b - cos (θ + h) ^ b
  | 0 => by simp [lowerPoly]
  | 1 => by simp only [lowerPoly, eval_C, pow_one, Real.cos_sub, Real.cos_add]; ring
  | b + 2 => by
    have h1 := lowerPoly_eval h θ (b + 1)
    have h0 := lowerPoly_eval h θ b
    have hp : cos (θ - h) * cos (θ + h) = cos θ ^ 2 - sin h ^ 2 := by
      rw [Real.cos_sub, Real.cos_add]
      linear_combination cos θ ^ 2 * Real.sin_sq_add_cos_sq h -
        sin h ^ 2 * Real.sin_sq_add_cos_sq θ
    have hs : cos (θ - h) + cos (θ + h) = 2 * cos h * cos θ := by
      rw [Real.cos_sub, Real.cos_add]; ring
    simp only [lowerPoly, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow]
    linear_combination 2 * cos h * cos θ * h1 - (cos θ ^ 2 - sin h ^ 2) * h0 -
      (cos (θ - h) ^ (b + 1) - cos (θ + h) ^ (b + 1)) * hs +
      (cos (θ - h) ^ b - cos (θ + h) ^ b) * hp

private lemma lowerPoly_coeff_eq_zero (h : ℝ) : ∀ b k : ℕ, b ≤ k → (lowerPoly h b).coeff k = 0
  | 0, k, _ => by simp [lowerPoly]
  | 1, k, hk => by simp [lowerPoly, coeff_C, show k ≠ 0 by omega]
  | b + 2, k, hk => by
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 2 := ⟨k - 2, by omega⟩
    simp only [lowerPoly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_X_pow_mul]
    rw [lowerPoly_coeff_eq_zero h (b + 1) (k + 1) (by omega),
      lowerPoly_coeff_eq_zero h b k (by omega), lowerPoly_coeff_eq_zero h b (k + 2) (by omega)]
    ring

private lemma lowerPoly_coeff_top (h : ℝ) : ∀ b : ℕ,
    (X * lowerPoly h b).coeff b = sin (b * h)
  | 0 => by simp
  | 1 => by simp [lowerPoly]
  | b + 2 => by
    have h1 := lowerPoly_coeff_top h (b + 1)
    have h0 := lowerPoly_coeff_top h b
    have e : X * lowerPoly h (b + 2) = C (2 * cos h) * (X * (X * lowerPoly h (b + 1))) -
        X ^ 2 * (X * lowerPoly h b) + C (sin h ^ 2) * (X * lowerPoly h b) := by
      simp only [lowerPoly]; ring
    rw [e]
    simp only [coeff_add, coeff_sub, coeff_C_mul]
    rw [coeff_X_mul, h1, coeff_X_pow_mul, h0, coeff_X_mul,
      lowerPoly_coeff_eq_zero h b (b + 1) (by omega)]
    push_cast
    rw [show ((b : ℝ) + 2) * h = ((b : ℝ) + 1) * h + h by ring,
      show (b : ℝ) * h = ((b : ℝ) + 1) * h - h by ring, Real.sin_add, Real.sin_sub]
    ring

private lemma lower_eq_zero (b a : Fin n) (h : (b : ℕ) < a + 1) : lower n b a = 0 :=
  lowerPoly_coeff_eq_zero _ _ _ (by omega)

private lemma lower_pos (b a : Fin n) (h : (b : ℕ) = a + 1) : 0 < lower n b a := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast b.pos
  have hb : (b : ℝ) < n := by exact_mod_cast b.isLt
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (show 0 < (b : ℕ) by omega)
  have e : lower n b a = sin (b * (π / n)) := by
    rw [← lowerPoly_coeff_top, h, coeff_X_mul, ← h]; rfl
  rw [e]
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc, div_lt_iff₀ hn]
  nlinarith [pi_pos]

/-- The `k`-th power of `lower n` vanishes above the `k`-th subdiagonal and is positive on it. -/
private lemma lower_pow (k : ℕ) : (∀ b a : Fin n, (b : ℕ) < a + k → (lower n ^ k) b a = 0) ∧
    ∀ b a : Fin n, (b : ℕ) = a + k → 0 < (lower n ^ k) b a := by
  induction k with
  | zero =>
    constructor <;> intro b a h
    · have hne : b ≠ a := fun e => by rw [e] at h; omega
      simp [hne]
    · have he : b = a := Fin.ext (by omega)
      simp [he]
  | succ k ih =>
    constructor <;> intro b a h <;> rw [pow_succ, Matrix.mul_apply]
    · apply Finset.sum_eq_zero
      intro c _
      by_cases hc : (b : ℕ) < c + k
      · rw [ih.1 b c hc, zero_mul]
      · rw [lower_eq_zero c a (by omega), mul_zero]
    · let c : Fin n := ⟨a + 1, by omega⟩
      rw [Finset.sum_eq_single c]
      · exact mul_pos (ih.2 b c (by simp only [c]; omega)) (lower_pos c a rfl)
      · intro d _ hd
        have hne : (d : ℕ) ≠ a + 1 := fun e => hd (Fin.ext e)
        by_cases hc : (b : ℕ) < d + k
        · rw [ih.1 b d hc, zero_mul]
        · rw [lower_eq_zero d a (by omega), mul_zero]
      · simp

private lemma isUnit_det_powers (n : ℕ) : IsUnit (powers n).det := by
  have e : powers n = (vandermonde fun i : Fin n => cos ((2 * (i : ℝ) + 1) * π / (2 * n)))ᵀ := by
    ext b j; simp [powers, vandermonde_apply]
  rw [e, det_transpose]
  refine (det_vandermonde_ne_zero_iff.mpr ?_).isUnit
  intro i j hij
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have hmem (k : Fin n) : (2 * (k : ℝ) + 1) * π / (2 * n) ∈ Set.Icc 0 π := by
    have hk : (k : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    rw [Set.mem_Icc, div_le_iff₀ (by positivity)]
    exact ⟨by positivity, by nlinarith [pi_pos]⟩
  have h := mul_right_cancel₀ pi_ne_zero ((div_left_inj₀ (mul_ne_zero two_ne_zero hn.ne')).mp
    (strictAntiOn_cos.injOn (hmem i) (hmem j) hij))
  exact Fin.ext (by exact_mod_cast (by linarith : (i : ℝ) = j))

/-- Pairing column `j` of the pattern with the `b`-th powers of the nodes `cos θᵢ`, where
`θᵢ = (2 i + 1) π / (2 n)`, gives the difference of the `b`-th powers of `cos (θⱼ - π / n)` and
`cos (θⱼ + π / n)`. -/
private lemma sum_pow_mul_pattern (hn : 2 ≤ n) (b : ℕ) (j : Fin n) :
    ∑ i : Fin n, cos ((2 * (i : ℝ) + 1) * π / (2 * n)) ^ b * (tyaglovPattern n i j : ℝ) =
      cos ((2 * (j : ℝ) + 1) * π / (2 * n) - π / n) ^ b -
        cos ((2 * (j : ℝ) + 1) * π / (2 * n) + π / n) ^ b := by
  let θ (i : Fin n) : ℝ := (2 * (i : ℝ) + 1) * π / (2 * n)
  change ∑ i, cos (θ i) ^ b * (tyaglovPattern n i j : ℝ) =
    cos (θ j - π / n) ^ b - cos (θ j + π / n) ^ b
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
  let p : Fin n := ⟨j - 1, by omega⟩
  let q : Fin n := if h : (j : ℕ) + 1 < n then ⟨j + 1, h⟩ else j
  have hs (i : Fin n) : (tyaglovPattern n i j : ℝ) =
      (if i = p then (1 : ℝ) else 0) - (if i = q then 1 else 0) := by
    by_cases h : (j : ℕ) + 1 < n <;>
      simp [tyaglovPattern, p, q, h, Fin.ext_iff] <;> split_ifs <;> norm_num <;> omega
  have hp : cos (θ p) = cos (θ j - π / n) := by
    by_cases h : (j : ℕ) = 0
    · have e : θ p = -(θ j - π / n) := by simp [θ, p, h]; ring
      rw [e, cos_neg]
    · congr 1
      simp only [θ, p]
      rw [Nat.cast_sub (by omega : 1 ≤ (j : ℕ))]
      field_simp; push_cast; ring
  have hq : cos (θ q) = cos (θ j + π / n) := by
    by_cases h : (j : ℕ) + 1 < n
    · congr 1
      simp only [θ, q, h, ↓reduceDIte]
      field_simp; push_cast; ring
    · have hj : (j : ℝ) + 1 = n := by exact_mod_cast (show (j : ℕ) + 1 = n by omega)
      have e : θ j + π / n = 2 * π - θ q := by
        simp only [θ, q, h, ↓reduceDIte]
        field_simp; rw [← hj]; ring
      rw [e, cos_two_pi_sub]
  simp only [hs, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hp, hq]

private lemma powers_mul_base (hn : 2 ≤ n) : powers n * base n = lower n * powers n := by
  ext b j
  have hs : 2 * sin ((2 * (j : ℝ) + 1) * π / (2 * n)) ≠ 0 := by
    have hn0 : 0 < (n : ℝ) := by exact_mod_cast j.pos
    have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
    refine mul_ne_zero two_ne_zero (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hd : (lowerPoly (π / n) b).natDegree < n := by
    have : (lowerPoly (π / n) b).natDegree ≤ n - 1 :=
      natDegree_le_iff_coeff_eq_zero.mpr fun k hk => lowerPoly_coeff_eq_zero _ _ _ (by omega)
    omega
  have hl : (powers n * base n) b j =
      (∑ i : Fin n, cos ((2 * (i : ℝ) + 1) * π / (2 * n)) ^ (b : ℕ) *
        (tyaglovPattern n i j : ℝ)) / (2 * sin ((2 * (j : ℝ) + 1) * π / (2 * n))) := by
    rw [Matrix.mul_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => (mul_div_assoc _ _ _).symm
  have hr : (lower n * powers n) b j =
      (lowerPoly (π / n) b).eval (cos ((2 * (j : ℝ) + 1) * π / (2 * n))) := by
    rw [eval_eq_sum_range' hd, Finset.sum_range, Matrix.mul_apply]
    rfl
  rw [hl, hr, sum_pow_mul_pattern hn, ← lowerPoly_eval, mul_div_cancel_left₀ _ hs]

/-! ### Traces against the pattern directions -/

/-- The diagonal matrix of the `m`-th powers of the nodes. -/
private noncomputable def nodeDiag (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal fun j : Fin n => cos ((2 * (j : ℝ) + 1) * π / (2 * n)) ^ m

/-- Multiplication by the `m`-th power of the variable, in the monomial basis. -/
private noncomputable def shift (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  powers n * nodeDiag n m * (powers n)⁻¹

private lemma trace_pow_mul_nodeDiag (hn : 2 ≤ n) (k m : ℕ) :
    trace (base n ^ k * nodeDiag n m) = ∑ c, ∑ b, (lower n ^ k) c b * shift n m b c := by
  have hW := isUnit_det_powers n
  have hk : powers n * base n ^ k = lower n ^ k * powers n :=
    SemiconjBy.pow_right (show SemiconjBy _ _ _ from powers_mul_base hn) k
  have e : base n ^ k * nodeDiag n m =
      (powers n)⁻¹ * (lower n ^ k * powers n * nodeDiag n m) := by
    rw [← hk, Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ hW, Matrix.one_mul]
  have e' : lower n ^ k * powers n * nodeDiag n m * (powers n)⁻¹ = lower n ^ k * shift n m := by
    simp only [shift, Matrix.mul_assoc]
  rw [e, trace_mul_comm, e']
  simp only [trace, diag_apply, Matrix.mul_apply]

private lemma shift_apply (m : ℕ) (b c : Fin n) (h : (b : ℕ) + m < n) :
    shift n m b c = if (c : ℕ) = b + m then 1 else 0 := by
  let d : Fin n := ⟨b + m, h⟩
  have hrow (j : Fin n) : (powers n * nodeDiag n m) b j = powers n d j := by
    rw [nodeDiag, mul_diagonal]; simp [powers, d, pow_add]
  have e : shift n m b c = (powers n * (powers n)⁻¹) d c := by
    rw [shift, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [hrow]
  rw [e, mul_nonsing_inv _ (isUnit_det_powers n), Matrix.one_apply]
  simp [d, Fin.ext_iff, eq_comm]

private lemma trace_pow_mul_nodeDiag_eq_zero (hn : 2 ≤ n) {k m : ℕ} (h : m < k) :
    trace (base n ^ k * nodeDiag n m) = 0 := by
  rw [trace_pow_mul_nodeDiag hn]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases hc : (c : ℕ) < b + k
  · rw [(lower_pow k).1 c b hc, zero_mul]
  · rw [shift_apply m b c (by omega), ite_eq_right (by omega), mul_zero]

private lemma trace_pow_mul_nodeDiag_pos (hn : 2 ≤ n) {k : ℕ} (h : k < n) :
    0 < trace (base n ^ k * nodeDiag n k) := by
  rw [trace_pow_mul_nodeDiag hn]
  have hterm (c b : Fin n) : 0 ≤ (lower n ^ k) c b * shift n k b c := by
    rcases lt_trichotomy (c : ℕ) (b + k) with hc | hc | hc
    · rw [(lower_pow k).1 c b hc, zero_mul]
    · rw [shift_apply k b c (by omega), ite_eq_left hc, mul_one]
      exact ((lower_pow k).2 c b hc).le
    · rw [shift_apply k b c (by omega), ite_eq_right (by omega), mul_zero]
  refine Finset.sum_pos' (fun c _ => Finset.sum_nonneg fun b _ => hterm c b)
    ⟨⟨k, h⟩, Finset.mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun b _ => hterm _ b) ⟨⟨0, by omega⟩, Finset.mem_univ _, ?_⟩
  rw [shift_apply k _ _ (by simpa using h), ite_eq_left (by simp), mul_one]
  exact (lower_pow k).2 _ _ (by simp)

/-- A vector killed by a matrix with nonzero superdiagonal and nothing above it vanishes as soon
as its first entry does. -/
private lemma eq_zero_of_mulVec (B : Matrix (Fin n) (Fin n) ℝ)
    (h0 : ∀ i j : Fin n, (i : ℕ) + 1 < j → B i j = 0)
    (h1 : ∀ i j : Fin n, (j : ℕ) = i + 1 → B i j ≠ 0)
    (v : Fin n → ℝ) (hv : B *ᵥ v = 0) (hv0 : ∀ i : Fin n, (i : ℕ) = 0 → v i = 0) : v = 0 := by
  have key : ∀ k : ℕ, ∀ i : Fin n, (i : ℕ) = k → v i = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i hi
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hv0 i hi
      · let r : Fin n := ⟨k - 1, by omega⟩
        have hr : ∑ j, B r j * v j = 0 := congrFun hv r
        rw [Finset.sum_eq_single i] at hr
        · exact (mul_eq_zero.mp hr).resolve_left (h1 r i (by simp only [r]; omega))
        · intro j _ hj
          have hne : (j : ℕ) ≠ k := fun e => hj (Fin.ext (e.trans hi.symm))
          by_cases hlt : (j : ℕ) < k
          · rw [ih j hlt j rfl, mul_zero]
          · rw [h0 r j (by simp only [r]; omega), zero_mul]
        · simp
  exact funext fun i => key i i rfl

/-- The last nonzero power of a nilpotent realization has a nonzero corner. -/
private lemma corner_ne_zero (A : Matrix (Fin n) (Fin n) ℝ) (z : Fin n) (hz : (z : ℕ) = 0)
    (hs : ∀ i j, SignType.sign (A i j) = tyaglovPattern n i j) (hnil : A ^ n = 0)
    (hne : A ^ (n - 1) ≠ 0) : (A ^ (n - 1)) z z ≠ 0 := by
  intro h
  have hpow : n - 1 + 1 = n := Nat.sub_add_cancel z.pos
  have band (i j : Fin n) (hij : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) : A i j = 0 := by
    apply sign_eq_zero_iff.mp
    rw [hs]
    simp [tyaglovPattern, Fin.ext_iff, show (j : ℕ) ≠ i + 1 by omega,
      show (i : ℕ) ≠ j + 1 by omega, show (i : ℕ) ≠ j by omega]
  have up (i j : Fin n) (hij : (j : ℕ) = i + 1) : A i j ≠ 0 := by
    apply sign_ne_zero.mp
    rw [hs]
    simp [tyaglovPattern, hij]
  have down (i j : Fin n) (hij : (i : ℕ) = j + 1) : A i j ≠ 0 := by
    apply sign_ne_zero.mp
    rw [hs]
    simp [tyaglovPattern, hij, show (j : ℕ) ≠ j + 1 + 1 by omega]
  have hrow : (A ^ (n - 1)) z = 0 := by
    refine eq_zero_of_mulVec Aᵀ (fun i j hij => band j i (Or.inr hij))
      (fun i j hij => down j i hij) _ ?_ fun i hi => ?_
    · rw [mulVec_transpose]
      have e : A ^ (n - 1) * A = 0 := by rw [← pow_succ, hpow, hnil]
      exact funext fun j => congrFun (congrFun e z) j
    · rwa [Fin.ext (hi.trans hz.symm) (a := i) (b := z)]
  apply hne
  ext i j
  have hcol : (fun i => (A ^ (n - 1)) i j) = 0 := by
    refine eq_zero_of_mulVec A (fun i j hij => band i j (Or.inl hij)) up _ ?_ fun i hi => ?_
    · have e : A * A ^ (n - 1) = 0 := by rw [← pow_succ', hpow, hnil]
      exact funext fun i => congrFun (congrFun e i) j
    · rw [Fin.ext (hi.trans hz.symm) (a := i) (b := z), hrow]; rfl
  exact congrFun hcol i

/-- The directions of perturbation: columns scaled by powers of the nodes, and the corner. -/
private noncomputable def dir (n : ℕ) (m : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  if (m : ℕ) + 1 < n then base n * nodeDiag n (m + 1)
  else single ⟨0, m.pos⟩ ⟨0, m.pos⟩ 1

private lemma dir_apply_eq_zero (m i j : Fin n) (h : tyaglovPattern n i j = 0) :
    dir n m i j = 0 := by
  unfold dir
  split_ifs with hm
  · rw [nodeDiag, mul_diagonal]
    simp [base, h]
  · rw [single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    simp [tyaglovPattern] at h

private lemma det_dir_ne_zero (hn : 2 ≤ n) :
    (of fun j m : Fin n => trace (base n ^ (j : ℕ) * dir n m)).det ≠ 0 := by
  obtain ⟨hs, hnil, hne⟩ := tyaglov_nilpotent_realization n hn
  have hdir (j m : Fin n) (hm : (m : ℕ) + 1 < n) : trace (base n ^ (j : ℕ) * dir n m) =
      trace (base n ^ ((j : ℕ) + 1) * nodeDiag n (m + 1)) := by
    rw [dir, ite_eq_left hm, ← Matrix.mul_assoc, ← pow_succ]
  rw [det_of_isUpperTriangular]
  · refine Finset.prod_ne_zero_iff.mpr fun m _ => ?_
    rw [of_apply]
    by_cases hm : (m : ℕ) + 1 < n
    · rw [hdir m m hm]
      exact (trace_pow_mul_nodeDiag_pos hn hm).ne'
    · rw [dir, ite_eq_right hm, trace_mul_single, show (m : ℕ) = n - 1 by omega]
      simpa using corner_ne_zero (base n) ⟨0, m.pos⟩ rfl hs hnil hne
  · intro j m hjm
    have hlt : (m : ℕ) < j := hjm
    rw [of_apply, hdir j m (by omega)]
    exact trace_pow_mul_nodeDiag_eq_zero hn (by omega)

/-! ### Traces of powers near a nilpotent matrix -/

/-- The derivative of a power along a linear family through `a` in a normed algebra. -/
private lemma exists_hasStrictFDerivAt_pow {F R : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedRing R] [NormedAlgebra ℝ R] (a : R) (G : F →L[ℝ] R) (k : ℕ) :
    ∃ L : F →L[ℝ] R, HasStrictFDerivAt (fun c => (a + G c) ^ (k + 1)) L 0 ∧
      ∀ d, L d = ∑ i ∈ Finset.range (k + 1), a ^ (k - i) * (G d * a ^ i) := by
  have hf : HasStrictFDerivAt (fun c => a + G c) G 0 := G.hasStrictFDerivAt.const_add a
  refine ⟨_, hf.fun_pow' (k + 1), fun d => ?_⟩
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_assoc]

section Local

open scoped Matrix.Norms.Operator

/-- The derivative of the trace of a power along a linear family through `A`. -/
private lemma exists_hasStrictFDerivAt_trace_pow (A : Matrix (Fin n) (Fin n) ℝ)
    (G : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    ∃ D : (Fin n → ℝ) →L[ℝ] ℝ, HasStrictFDerivAt (fun c => trace ((A + G c) ^ (k + 1))) D 0 ∧
      ∀ d, D d = ((k : ℝ) + 1) * trace (A ^ k * G d) := by
  let τ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (traceLinearMap (Fin n) ℝ ℝ)
  obtain ⟨L, hL, hLd⟩ := exists_hasStrictFDerivAt_pow A G k
  refine ⟨τ.comp L, τ.hasStrictFDerivAt.comp (0 : Fin n → ℝ) hL, fun d => ?_⟩
  have hterm : ∀ i ∈ Finset.range (k + 1),
      trace (A ^ (k - i) * (G d * A ^ i)) = trace (A ^ k * G d) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hi']
  change trace (L d) = _
  rw [hLd, trace_sum]
  refine (Finset.sum_congr rfl hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  rfl

/-- If the traces of `A ^ j * E m` form a nonsingular matrix and `A` is nilpotent, then the traces
of the first `n` powers of the matrices `A + ∑ m, c m • E m`, with `c` small, realize those of
some positive multiple of any given matrix. -/
private lemma exists_trace_pow_eq (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ^ n = 0)
    (E : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hJ : (of fun j m : Fin n => trace (A ^ (j : ℕ) * E m)).det ≠ 0)
    (P : Matrix (Fin n) (Fin n) ℝ → Prop)
    (hP : ∀ᶠ c in 𝓝 (0 : Fin n → ℝ), P (A + ∑ m, c m • E m)) (B : Matrix (Fin n) (Fin n) ℝ) :
    ∃ t : ℝ, 0 < t ∧ ∃ M, P M ∧
      ∀ k : ℕ, 0 < k → k ≤ n → trace (M ^ k) = trace ((t • B) ^ k) := by
  obtain ⟨G, hG⟩ : ∃ G : (Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ,
      ∀ c, G c = ∑ m, c m • E m :=
    ⟨LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ E),
      fun c => Fintype.linearCombination_apply ℝ E c⟩
  choose D hD hDapp using fun j : Fin n => exists_hasStrictFDerivAt_trace_pow A G j
  have hsurj : (ContinuousLinearMap.pi D).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro y
    let J : Matrix (Fin n) (Fin n) ℝ := of fun j m : Fin n => trace (A ^ (j : ℕ) * E m)
    let d : Fin n → ℝ := J⁻¹ *ᵥ fun j => y j / ((j : ℝ) + 1)
    have hd : J *ᵥ d = fun j => y j / ((j : ℝ) + 1) := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hJ.isUnit, one_mulVec]
    refine ⟨d, funext fun j => ?_⟩
    have hj : trace (A ^ (j : ℕ) * G d) = y j / ((j : ℝ) + 1) := by
      rw [← congrFun hd j, hG, Matrix.mul_sum, trace_sum]
      simp only [mulVec, dotProduct, J, of_apply, Matrix.mul_smul, trace_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun m _ => mul_comm _ _
    have hj0 : (j : ℝ) + 1 ≠ 0 := by positivity
    change D j d = y j
    rw [hDapp, hj, mul_div_cancel₀ _ hj0]
  have hmap := (hasStrictFDerivAt_pi.mpr hD).map_nhds_eq_of_surj hsurj
  have hzero : (fun j : Fin n => trace ((A + G 0) ^ ((j : ℕ) + 1))) = 0 := by
    funext j
    have hnil : IsNilpotent (A ^ ((j : ℕ) + 1)) := IsNilpotent.pow_succ _ ⟨n, hA⟩
    simpa using (isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [hzero] at hmap
  have himage : ∀ᶠ y in 𝓝 (0 : Fin n → ℝ),
      ∃ c, P (A + G c) ∧ (fun j : Fin n => trace ((A + G c) ^ ((j : ℕ) + 1))) = y := by
    rw [← hmap, eventually_map]
    filter_upwards [hP] with c hc
    exact ⟨c, by rwa [hG], rfl⟩
  have hpath : Tendsto (fun (t : ℝ) (j : Fin n) => trace ((t • B) ^ ((j : ℕ) + 1)))
      (𝓝 0) (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro j
    have hc : Continuous fun t : ℝ => t ^ ((j : ℕ) + 1) * trace (B ^ ((j : ℕ) + 1)) := by
      fun_prop
    simpa [smul_pow, trace_smul] using hc.tendsto 0
  obtain ⟨t, ⟨c, hc, he⟩, ht⟩ :=
    (((hpath.mono_left nhdsWithin_le_nhds).eventually himage).and
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨t, ht, A + G c, hc, fun k hk hkn => ?_⟩
  have := congrFun he ⟨k - 1, by omega⟩
  simpa [Nat.sub_add_cancel hk] using this

end Local

/-! ### Characteristic polynomials -/

/-- Over `ℝ`, the traces of the first `n` powers determine the characteristic polynomial. -/
private lemma charpoly_eq_of_trace_pow (A B : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ k : ℕ, 0 < k → k ≤ n → trace (A ^ k) = trace (B ^ k)) : A.charpoly = B.charpoly := by
  have e (M : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
      ((M.charpoly.map (algebraMap ℝ ℂ)).roots.map (fun z => z ^ k)).sum =
        algebraMap ℝ ℂ (trace (M ^ k)) := by
    have := LinearMap.sum_roots_charpoly_map_pow_eq_trace_pow ℂ (toLin' M) k
    rwa [Matrix.charpoly_toLin', ← Matrix.toLin'_pow, Matrix.trace_toLin'_eq] at this
  apply Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
  refine Polynomial.eq_of_forall_sum_roots_pow_eq _ _ (A.charpoly_monic.map _)
    (B.charpoly_monic.map _) (IsAlgClosed.splits _) (IsAlgClosed.splits _) ?_ fun k hk hkn => ?_
  · simp [natDegree_map, charpoly_natDegree_eq_dim]
  · rw [e, e, h k hk (by simpa [natDegree_map, charpoly_natDegree_eq_dim] using hkn)]

/-- Every monic polynomial is the characteristic polynomial of some matrix. -/
private lemma exists_charpoly_eq (q : ℝ[X]) (hq : q.Monic) (hd : q.natDegree = n) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, B.charpoly = q := by
  subst hd
  have h := charpoly_leftMulMatrix (AdjoinRoot.powerBasis' hq)
  rw [AdjoinRoot.powerBasis'_gen, AdjoinRoot.minpoly_root hq.ne_zero, hq.leadingCoeff, inv_one,
    map_one, mul_one] at h
  exact ⟨_, h⟩

/-- Small perturbations along `dir` keep the signs of the pattern. -/
private lemma eventually_sign (hn : 2 ≤ n) : ∀ᶠ c in 𝓝 (0 : Fin n → ℝ), ∀ i j,
    SignType.sign ((base n + ∑ m, c m • dir n m) i j) = tyaglovPattern n i j := by
  have hs : ∀ i j, SignType.sign (base n i j) = tyaglovPattern n i j :=
    (tyaglov_nilpotent_realization n hn).1
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have hentry (c : Fin n → ℝ) : (base n + ∑ m, c m • dir n m) i j =
      base n i j + ∑ m, c m * dir n m i j := by
    simp [Matrix.add_apply, Matrix.sum_apply]
  simp only [hentry]
  by_cases h : tyaglovPattern n i j = 0
  · refine Eventually.of_forall fun c => ?_
    have h0 : base n i j = 0 := sign_eq_zero_iff.mp ((hs i j).trans h)
    simp [dir_apply_eq_zero _ i j h, h0, h]
  · have hne : base n i j ≠ 0 := by
      apply sign_ne_zero.mp
      rwa [hs]
    have hc : Tendsto (fun c : Fin n → ℝ => base n i j + ∑ m, c m * dir n m i j) (𝓝 0)
        (𝓝 (base n i j)) := by
      have : Continuous fun c : Fin n → ℝ => base n i j + ∑ m, c m * dir n m i j := by fun_prop
      simpa using this.tendsto 0
    rcases hne.lt_or_gt with hlt | hgt
    · filter_upwards [hc.eventually_lt_const hlt] with c hc'
      rw [← hs, sign_neg hc', sign_neg hlt]
    · filter_upwards [hc.eventually_const_lt hgt] with c hc'
      rw [← hs, sign_pos hc', sign_pos hgt]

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
  intro n hn q hq hd
  obtain ⟨B, rfl⟩ := exists_charpoly_eq q hq hd
  obtain ⟨t, ht, M, hM, htr⟩ := exists_trace_pow_eq (base n)
    (tyaglov_nilpotent_realization n hn).2.1 (dir n) (det_dir_ne_zero hn)
    (fun M => ∀ i j, SignType.sign (M i j) = tyaglovPattern n i j) (eventually_sign hn) B
  refine ⟨t⁻¹ • M, fun i j => ?_, charpoly_eq_of_trace_pow _ _ fun k hk hkn => ?_⟩
  · rw [Matrix.smul_apply, smul_eq_mul, sign_mul, sign_pos (inv_pos.mpr ht), one_mul, hM]
  · rw [smul_pow, trace_smul, htr k hk hkn, smul_pow, trace_smul, smul_smul, ← mul_pow,
      inv_mul_cancel₀ ht.ne', one_pow, one_smul]

end MathlibExt.LinearAlgebra.TyaglovSignPatternSpectrallyArbitraryAIMAnalysisProblem140Wanted
