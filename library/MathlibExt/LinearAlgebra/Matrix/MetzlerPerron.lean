/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedStability
public import MathlibExt.LinearAlgebra.Matrix.Irreducible
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Algebra.Monoid
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence

/-!
# The Perron root of an irreducible Metzler matrix and the linear system it drives

A real square matrix `W` is *Metzler* when its off-diagonal entries are nonnegative, and it is
*irreducible* when its off-diagonal support is strongly connected
(`MetaMathlibExt.Matrix.IsSupportIrreducible`). Adding a large enough multiple of the identity
makes it an irreducible nonnegative matrix (`IsSupportIrreducible.isIrreducible_add_smul_one`), to
which the Perron–Frobenius theorem for irreducible nonnegative matrices
(`Matrix.IsIrreducible.perron_frobenius`) applies. The results below derive from it the
Perron–Frobenius theorem for irreducible Metzler matrices and the long-term behaviour of the
linear system `x' = W x`.

## Main results

For a Metzler matrix `W` with irreducible support on a nonempty finite index type:

* `IsSupportIrreducible.exists_perron`: there are a real `r` and vectors `u`, `v` with positive
  entries such that `W v = r v` and `uᵀ W = r uᵀ`.
* `IsSupportIrreducible.eq_smul_of_mulVec_eq_smul`: every real eigenvector for `r` is a multiple
  of `v`.
* `IsSupportIrreducible.rootMultiplicity_charpoly_eq_one`: `r` is a simple root of the
  characteristic polynomial (algebraic multiplicity one).
* `IsSupportIrreducible.re_lt_of_mem_spectrum`: every other complex eigenvalue `μ` has
  `Re μ < r`, so `r` is the dominant eigenvalue.
* `IsSupportIrreducible.isHurwitz_sub`: the deflated matrix `W - r • 1 - (u ⬝ᵥ v)⁻¹ • v uᵀ` is
  Hurwitz.
* `IsSupportIrreducible.tendsto_exp_neg_mul_smul`: every solution of `x' = W x` on `[0, ∞)`
  satisfies `e^{-r t} x(t) → ((u ⬝ᵥ x(0)) / (u ⬝ᵥ v)) v`.
* `IsSupportIrreducible.tendsto_normalize`, `IsSupportIrreducible.tendsto_log_sum_div`: when
  `x(0)` is nonnegative and nonzero, `x(t) / ∑ᵢ xᵢ(t) → v / ∑ᵢ vᵢ` and
  `log (∑ᵢ xᵢ(t)) / t → r`.

For any real square matrix on a finite index type, `eigenvalue_eq_of_dotProduct_ne_zero`: a right
and a left eigenvector whose dot product is nonzero have the same eigenvalue.
-/

@[expose] public section

open Filter Topology Polynomial
open scoped Matrix

namespace MetaMathlibExt.Matrix

variable {ι : Type*} [Fintype ι] {W : Matrix ι ι ℝ}

/-! ### Shifting to a nonnegative matrix -/

omit [Fintype ι] in
/-- **Shifting an irreducible Metzler matrix.** Let `W` be a real square matrix on a finite index
type whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly
connected. If `c` is a real number with `W i i + c > 0` for every `i`, then `W + c • 1` is an
irreducible nonnegative matrix in the sense of `Matrix.IsIrreducible`. -/
theorem IsSupportIrreducible.isIrreducible_add_smul_one [Finite ι] [DecidableEq ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {c : ℝ}
    (hc : ∀ i, 0 < W i i + c) : (W + c • (1 : Matrix ι ι ℝ)).IsIrreducible := by
  have := Fintype.ofFinite ι
  have hA : ∀ i j, (W + c • (1 : Matrix ι ι ℝ)) i j = W i j + if i = j then c else 0 := by
    intro i j
    by_cases h : i = j <;> simp [h]
  have hA0 : ∀ i j, 0 ≤ (W + c • (1 : Matrix ι ι ℝ)) i j := by
    intro i j
    rw [hA]
    by_cases h : i = j
    · subst h
      simp only [ite_true]
      linarith [hc i]
    · simp only [h, ite_false, add_zero]
      exact hW i j h
  rw [Matrix.isIrreducible_iff_exists_pow_pos hA0]
  intro i j
  have key : ∀ k, Relation.ReflTransGen (fun k l ↦ k ≠ l ∧ W k l ≠ 0) i k →
      ∃ n : ℕ, 0 < ((W + c • (1 : Matrix ι ι ℝ)) ^ (n + 1)) i k := by
    intro k hk
    induction hk with
    | refl => exact ⟨0, by simpa [hA] using hc i⟩
    | @tail k l _ hkl ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      have hpos : 0 < (W + c • (1 : Matrix ι ι ℝ)) k l := by
        rw [hA]
        simp only [hkl.1, ite_false, add_zero]
        exact lt_of_le_of_ne (hW k l hkl.1) (Ne.symm hkl.2)
      exact (Finset.sum_pos_iff_of_nonneg (fun x _ => mul_nonneg
        (Matrix.pow_apply_nonneg hA0 _ i x) (hA0 x l))).2
          ⟨k, Finset.mem_univ _, mul_pos hn hpos⟩
  obtain ⟨n, hn⟩ := key j (hirr i j)
  exact ⟨n + 1, Nat.succ_pos n, hn⟩

-- A shift that makes every diagonal entry positive.
private theorem diag_add_shift_pos (W : Matrix ι ι ℝ) (i : ι) :
    0 < W i i + (1 + ∑ j, |W j j|) := by
  have h1 : |W i i| ≤ ∑ j, |W j j| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (W j j)) (Finset.mem_univ i)
  have h2 : -|W i i| ≤ W i i := neg_abs_le _
  linarith

-- If `(W + c • 1) x = s x`, then `W x = (s - c) x`.
private theorem mulVec_eq_of_add_smul_one [DecidableEq ι] {c s : ℝ} {x : ι → ℝ}
    (h : (W + c • (1 : Matrix ι ι ℝ)) *ᵥ x = s • x) : W *ᵥ x = (s - c) • x := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  rw [sub_smul, ← h, add_sub_cancel_right]

private theorem dotProduct_pos_of_pos [Nonempty ι] {u v : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) : 0 < u ⬝ᵥ v :=
  Finset.sum_pos (fun i _ => mul_pos (hu i) (hv i)) Finset.univ_nonempty

/-- **A left and a right eigenvector with nonzero dot product share their eigenvalue.** Let `W`
be a real square matrix on a finite index type, and let `u`, `v` be real vectors with
`u ⬝ᵥ v ≠ 0`, `W v = s v` and `uᵀ W = r uᵀ`. Then `s = r`.

Source: derived here (both eigenvalues are `uᵀ W v / u ⬝ᵥ v`). -/
theorem eigenvalue_eq_of_dotProduct_ne_zero {r s : ℝ} {u v : ι → ℝ} (huv : u ⬝ᵥ v ≠ 0)
    (hWv : W *ᵥ v = s • v) (huW : u ᵥ* W = r • u) : s = r := by
  have h1 : u ⬝ᵥ (W *ᵥ v) = s * (u ⬝ᵥ v) := by
    rw [hWv, dotProduct_smul, smul_eq_mul]
  have h2 : u ⬝ᵥ (W *ᵥ v) = r * (u ⬝ᵥ v) := by
    rw [Matrix.dotProduct_mulVec, huW, smul_dotProduct, smul_eq_mul]
  exact mul_right_cancel₀ huv (h1.symm.trans h2)

-- Two eigenvalues, one with a positive right and one with a positive left eigenvector, agree.
private theorem eigenvalue_eq_of_pos [Nonempty ι] {r s : ℝ} {u v : ι → ℝ} (hu : ∀ i, 0 < u i)
    (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = s • v) (huW : u ᵥ* W = r • u) : s = r :=
  eigenvalue_eq_of_dotProduct_ne_zero (dotProduct_pos_of_pos hu hv).ne' hWv huW

/-! ### The Perron root -/

/-- **Perron root of an irreducible Metzler matrix.** Let `W` be a real square matrix on a
nonempty finite index type whose off-diagonal entries are nonnegative and whose off-diagonal
support is strongly connected. Then there are a real number `r` and vectors `u`, `v` with
positive entries such that `W v = r v` and `uᵀ W = r uᵀ`. -/
theorem IsSupportIrreducible.exists_perron [Nonempty ι] (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) :
    ∃ (r : ℝ) (u v : ι → ℝ), (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ W *ᵥ v = r • v ∧
      u ᵥ* W = r • u := by
  classical
  have hA := hirr.isIrreducible_add_smul_one hW (diag_add_shift_pos W)
  obtain ⟨s, v, -, hv, hAv, -⟩ := hA.perron_frobenius
  obtain ⟨s', u, -, hu, hAu, -⟩ := hA.transpose.perron_frobenius
  have hWv := mulVec_eq_of_add_smul_one hAv
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one] at hAu
  have huW := (Matrix.mulVec_transpose W u).symm.trans (mulVec_eq_of_add_smul_one hAu)
  exact ⟨_, u, v, hu, hv, hWv, eigenvalue_eq_of_pos hu hv hWv huW ▸ huW⟩

/-- **The Perron eigenspace is a line.** Let `W` be a real square matrix on a finite index type
whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly connected,
and let `v` have positive entries with `W v = r v`. Then every real vector `x` with `W x = r x`
is a multiple of `v`. -/
theorem IsSupportIrreducible.eq_smul_of_mulVec_eq_smul (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hWv : W *ᵥ v = r • v) {x : ι → ℝ} (hx : W *ᵥ x = r • x) : ∃ a : ℝ, x = a • v := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨k, -, hk⟩ := Finset.exists_min_image Finset.univ (fun i => x i / v i)
    Finset.univ_nonempty
  refine ⟨x k / v k, sub_eq_zero.1 ?_⟩
  set y : ι → ℝ := x - (x k / v k) • v with hy
  have hy0 (i) : 0 ≤ y i := sub_nonneg.2 ((le_div_iff₀ (hv i)).1 (hk i (Finset.mem_univ i)))
  have hyk : y k = 0 := sub_eq_zero.2 (div_mul_cancel₀ _ (hv k).ne').symm
  have hA := hirr.isIrreducible_add_smul_one hW (diag_add_shift_pos W)
  set c : ℝ := 1 + ∑ j, |W j j|
  set A := W + c • (1 : Matrix ι ι ℝ) with hAdef
  have hAy : A *ᵥ y = (r + c) • y := by
    rw [hAdef, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hy, Matrix.mulVec_sub,
      Matrix.mulVec_smul, hx, hWv, smul_comm _ r, ← smul_sub, ← add_smul]
  have hpow (n : ℕ) : (A ^ n) *ᵥ y = (r + c) ^ n • y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, hAy, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  funext j
  obtain ⟨n, -, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hA.nonneg).1 hA k j
  have hsum : ∑ l, (A ^ n) k l * y l = 0 := (congrFun (hpow n) k).trans (by simp [hyk])
  exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    mul_nonneg (Matrix.pow_apply_nonneg hA.nonneg n k l) (hy0 l)).1 hsum j
      (Finset.mem_univ j))).resolve_left hn.ne'

/-- **The Perron root is algebraically simple.** Let `W` be a real square matrix on a nonempty
finite index type whose off-diagonal entries are nonnegative and whose off-diagonal support is
strongly connected, and let `u`, `v` have positive entries with `W v = r v` and `uᵀ W = r uᵀ`.
Then `r` is a root of multiplicity one of the characteristic polynomial of `W`. -/
theorem IsSupportIrreducible.rootMultiplicity_charpoly_eq_one [DecidableEq ι] [Nonempty ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) (huW : u ᵥ* W = r • u) :
    W.charpoly.rootMultiplicity r = 1 := by
  set f : Module.End ℝ (ι → ℝ) := Matrix.toLin' W
  have hf (x) : (f - r • 1) x = W *ᵥ x - r • x := by simp [f, Matrix.toLin'_apply]
  have hv0 : v ≠ 0 := fun h => (hv (Classical.arbitrary ι)).ne' (congrFun h _)
  have hE : f.maxGenEigenspace r = Submodule.span ℝ {v} := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace f r x).1 hx
      clear hx
      induction k generalizing x with
      | zero => simp_all
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp] at hk
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (ih _ hk)
        -- `u` annihilates the range of `W - r`
        have hdot : a * (u ⬝ᵥ v) = 0 := by
          rw [← smul_eq_mul, ← dotProduct_smul, ha, hf, dotProduct_sub, Matrix.dotProduct_mulVec,
            huW, smul_dotProduct, dotProduct_smul, sub_self]
        rw [(mul_eq_zero.1 hdot).resolve_right (dotProduct_pos_of_pos hu hv).ne', zero_smul, hf,
          eq_comm, sub_eq_zero] at ha
        obtain ⟨b, hb⟩ := hirr.eq_smul_of_mulVec_eq_smul hW hv hWv ha
        exact Submodule.mem_span_singleton.2 ⟨b, hb.symm⟩
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        Module.End.mem_maxGenEigenspace]
      exact ⟨1, by rw [pow_one, hf, hWv, sub_self]⟩
  rw [← Matrix.charpoly_toLin', ← LinearMap.finrank_maxGenEigenspace_eq, hE,
    finrank_span_singleton hv0]

/-! ### Dominance -/

-- Membership in the complex spectrum of a real matrix, as the vanishing of a determinant.
private theorem mem_spectrum_iff_det [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      (μ • (1 : Matrix ι ι ℂ) - A.map Complex.ofReal).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Algebra.algebraMap_eq_smul_one]
  rfl

-- Membership in the complex spectrum of a real matrix, as the existence of a nonzero complex
-- eigenvector.
private theorem mem_spectrum_iff_exists [DecidableEq ι] {A : Matrix ι ι ℝ} {μ : ℂ} :
    μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      ∃ z : ι → ℂ, z ≠ 0 ∧ A.map Complex.ofReal *ᵥ z = μ • z := by
  rw [mem_spectrum_iff_det, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- **The Perron root is dominant.** Let `W` be a real square matrix on a finite index type whose
off-diagonal entries are nonnegative and whose off-diagonal support is strongly connected, and
let `u` have positive entries with `uᵀ W = r uᵀ`. Then every complex eigenvalue `μ ≠ r` of `W`
(a point of the spectrum of its complexification) has `Re μ < r`. -/
theorem IsSupportIrreducible.re_lt_of_mem_spectrum [DecidableEq ι]
    (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u : ι → ℝ} (hu : ∀ i, 0 < u i)
    (huW : u ᵥ* W = r • u) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)))
    (hne : μ ≠ r) : μ.re < r := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact absurd hμ (by simp [spectrum.of_subsingleton])
  have hA := hirr.isIrreducible_add_smul_one hW (diag_add_shift_pos W)
  set c : ℝ := 1 + ∑ j, |W j j|
  obtain ⟨s, w, hs, hw, hAw, hbound⟩ := hA.perron_frobenius
  have hsr : s - c = r := eigenvalue_eq_of_pos hu hw (mulVec_eq_of_add_smul_one hAw) huW
  have hn := hbound (μ + c) (by
    rw [mem_spectrum_iff_det] at hμ
    convert hμ using 2
    ext i j
    by_cases h : i = j <;> simp [h, add_smul])
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hsq
  simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im,
    add_zero] at hsq
  by_contra! hle
  exact hne (Complex.ext (by simp only [Complex.ofReal_re]; nlinarith [sq_nonneg μ.im])
    (by simp only [Complex.ofReal_im]; nlinarith [sq_nonneg μ.im]))

/-- **An eigenvalue with a real eigenvector lies in the complex spectrum.** Let `W` be a real
square matrix on a finite index type. If `v ≠ 0` and `W v = r v`, then `r` lies in the complex
spectrum of `W` (the spectrum of its complexification). -/
theorem mem_spectrum_of_mulVec_eq_smul [DecidableEq ι] {r : ℝ} {v : ι → ℝ} (hv : v ≠ 0)
    (hWv : W *ᵥ v = r • v) : (r : ℂ) ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ)) := by
  refine mem_spectrum_iff_exists.2 ⟨fun i => (v i : ℂ), fun h => hv (funext fun i => ?_), ?_⟩
  · simpa using congrFun h i
  · funext i
    exact (Complex.ofRealHom.map_mulVec W v i).symm.trans (by simp [hWv])

-- Complex eigenvectors for the Perron root are complex multiples of `v`.
private theorem IsSupportIrreducible.eq_smul_of_mulVec_eq_smul_complex
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) {z : ι → ℂ}
    (hz : W.map Complex.ofReal *ᵥ z = (r : ℂ) • z) :
    ∃ a : ℂ, z = a • fun i => (v i : ℂ) := by
  obtain ⟨a, ha⟩ := hirr.eq_smul_of_mulVec_eq_smul hW hv hWv (x := fun i => (z i).re)
    (funext fun i => by
      simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (congrFun hz i))
  obtain ⟨b, hb⟩ := hirr.eq_smul_of_mulVec_eq_smul hW hv hWv (x := fun i => (z i).im)
    (funext fun i => by
      simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im (congrFun hz i))
  exact ⟨⟨a, b⟩, funext fun i => Complex.ext (by simpa using congrFun ha i)
    (by simpa using congrFun hb i)⟩

/-- **Deflating the Perron root gives a Hurwitz matrix.** Let `W` be a real square matrix on a
nonempty finite index type whose off-diagonal entries are nonnegative and whose off-diagonal
support is strongly connected, and let `u`, `v` have positive entries with `W v = r v` and
`uᵀ W = r uᵀ`. Then every complex eigenvalue of `W - r • 1 - (u ⬝ᵥ v)⁻¹ • v uᵀ` has negative real
part. -/
theorem IsSupportIrreducible.isHurwitz_sub [DecidableEq ι] [Nonempty ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) (huW : u ᵥ* W = r • u) :
    (W - r • (1 : Matrix ι ι ℝ) - (u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v u).IsHurwitz := by
  intro μ hμ
  by_contra! hre
  have huv := (dotProduct_pos_of_pos hu hv).ne'
  set M := W - r • (1 : Matrix ι ι ℝ) - (u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v u with hM
  obtain ⟨z, hz0, hz⟩ := mem_spectrum_iff_exists.1 hμ
  set uc : ι → ℂ := fun i => (u i : ℂ) with huc
  set vc : ι → ℂ := fun i => (v i : ℂ)
  -- `u` is a left eigenvector of `M` for `-1`, so `u ⬝ᵥ z = 0`
  have huM : u ᵥ* M = (-1 : ℝ) • u := by
    rw [hM, Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_smul,
      Matrix.vecMul_one, huW, sub_self, Matrix.vecMul_vecMulVec, smul_smul, inv_mul_cancel₀ huv,
      one_smul, zero_sub, neg_one_smul]
  have huz : uc ⬝ᵥ z = 0 := by
    have h1 : uc ᵥ* M.map Complex.ofReal = (-1 : ℂ) • uc := by
      funext i
      exact (Complex.ofRealHom.map_vecMul M u i).symm.trans (by simp [huM, huc])
    have h2 := congrArg (uc ⬝ᵥ ·) hz
    simp only [Matrix.dotProduct_mulVec, h1, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h2
    refine (mul_eq_zero.1 (by linear_combination -h2 : (μ + 1) * (uc ⬝ᵥ z) = 0)).resolve_left ?_
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  have hWz : W.map Complex.ofReal *ᵥ z = ((r : ℂ) + μ) • z := by
    have h : W.map Complex.ofReal = M.map Complex.ofReal + (r : ℂ) • (1 : Matrix ι ι ℂ) +
        (((u ⬝ᵥ v)⁻¹ : ℝ) : ℂ) • Matrix.vecMulVec vc uc := by
      ext i j
      simp only [M, uc, vc, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    rw [h, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.vecMulVec_mulVec, huz, MulOpposite.op_zero, zero_smul, smul_zero,
      add_zero, hz, add_smul, add_comm]
  have hμ0 : μ = 0 := by
    by_contra hμ0
    have := hirr.re_lt_of_mem_spectrum hW hu huW (mem_spectrum_iff_exists.2 ⟨z, hz0, hWz⟩)
      (by simpa using hμ0)
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith
  rw [hμ0, add_zero] at hWz
  obtain ⟨a, rfl⟩ := hirr.eq_smul_of_mulVec_eq_smul_complex hW hv hWv hWz
  have hne : uc ⬝ᵥ vc ≠ 0 := by
    rw [show uc ⬝ᵥ vc = ((u ⬝ᵥ v : ℝ) : ℂ) by simp [uc, vc, dotProduct]]
    exact_mod_cast huv
  rw [dotProduct_smul, smul_eq_mul] at huz
  exact hz0 (by rw [(mul_eq_zero.1 huz).resolve_right hne, zero_smul])

/-! ### The linear system `x' = W x` -/

/-- **Long-term behaviour of `x' = W x`.** Let `W` be a real square matrix on a nonempty finite
index type whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly
connected, and let `u`, `v` have positive entries with `W v = r v` and `uᵀ W = r uᵀ`. Then every
`x : ℝ → (ι → ℝ)` with `x'(t) = W x(t)` at every `t ≥ 0` satisfies
`e^{-r t} x(t) → ((u ⬝ᵥ x(0)) / (u ⬝ᵥ v)) v` as `t → ∞`. -/
theorem IsSupportIrreducible.tendsto_exp_neg_mul_smul [Nonempty ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {u v : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) (huW : u ᵥ* W = r • u)
    {x : ℝ → ι → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (W *ᵥ x t) t) :
    Tendsto (fun t => Real.exp (-(r * t)) • x t) atTop
      (𝓝 (((u ⬝ᵥ x 0) / (u ⬝ᵥ v)) • v)) := by
  classical
  set κ := (u ⬝ᵥ x 0) / (u ⬝ᵥ v)
  set z : ℝ → ι → ℝ := fun t => Real.exp (-(r * t)) • x t
  have huv := dotProduct_pos_of_pos hu hv
  have hz : ∀ t, 0 ≤ t → HasDerivAt z ((W - r • (1 : Matrix ι ι ℝ)) *ᵥ z t) t := by
    intro t ht
    have he : HasDerivAt (fun s => Real.exp (-(r * s))) (Real.exp (-(r * t)) * (-r)) t := by
      have := ((hasDerivAt_id t).const_mul r).neg.exp
      simpa [mul_comm] using this
    convert he.smul (hx t ht) using 1
    funext i
    simp only [z, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul,
      Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  -- the weighted total `u ⬝ᵥ z` is constant
  have hs : ∀ t, 0 ≤ t → u ⬝ᵥ z t = u ⬝ᵥ x 0 := by
    intro t ht
    have hderiv : ∀ s, 0 ≤ s → HasDerivAt (fun s => u ⬝ᵥ z s) 0 s := by
      intro s hs0
      have h := (hz s hs0)
      have hlin : HasDerivAt (fun s => u ⬝ᵥ z s) (u ⬝ᵥ ((W - r • (1 : Matrix ι ι ℝ)) *ᵥ z s))
          s := by
        have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          ((hasDerivAt_pi.1 h) i).const_mul (u i)
        simpa [dotProduct] using this
      convert hlin using 1
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one,
        huW, sub_self, zero_dotProduct]
    have hc := constant_of_has_deriv_right_zero (f := fun s => u ⬝ᵥ z s) (a := 0) (b := t)
      (fun s hs => (hderiv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => (hderiv s hs.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
    simpa [z] using hc
  set y : ℝ → ι → ℝ := fun t => z t - κ • v
  have huy : ∀ t, 0 ≤ t → u ⬝ᵥ y t = 0 := by
    intro t ht
    simp only [y, dotProduct_sub, dotProduct_smul, smul_eq_mul, hs t ht, κ]
    field_simp
    ring
  let M := W - r • (1 : Matrix ι ι ℝ) - (u ⬝ᵥ v)⁻¹ • Matrix.vecMulVec v u
  have hy : ∀ t, 0 ≤ t → HasDerivAt y (M *ᵥ y t) t := by
    intro t ht
    have h := (hz t ht).sub_const (κ • v)
    convert h using 1
    have hWr : (W - r • (1 : Matrix ι ι ℝ)) *ᵥ v = 0 := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hWv, sub_self]
    have hzy : (W - r • (1 : Matrix ι ι ℝ)) *ᵥ z t = (W - r • (1 : Matrix ι ι ℝ)) *ᵥ y t := by
      simp only [y, Matrix.mulVec_sub, Matrix.mulVec_smul, hWr, smul_zero, sub_zero]
    rw [hzy, Matrix.sub_mulVec _ _ (y t), Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, huy t ht, zero_smul, smul_zero, sub_zero]
  obtain ⟨C, α, -, hα, hdecay⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.linear_globalSolution_decay
      (hirr.isHurwitz_sub hW hu hv hWv huW)
  have hexp : Tendsto (fun t => C * Real.exp (-(α * t)) * ‖y 0‖) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hα)).const_mul C).mul_const ‖y 0‖
  have hy0 : Tendsto y atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop 0).mono (hdecay y hy)) hexp
  have := hy0.add_const (κ • v)
  simpa [y] using this

-- Let `W` be Metzler with irreducible support, let `v` have positive entries with `W v = r v`, and
-- let `x' = W x` on `[0, ∞)` with `x(0)` nonnegative and nonzero. Then for some `κ > 0`,
-- `e^{-r t} x(t) → κ v` and `e^{-r t} ∑ᵢ xᵢ(t) → κ ∑ᵢ vᵢ`, where `∑ᵢ vᵢ > 0`.
private theorem IsSupportIrreducible.exists_tendsto_exp_neg_mul_smul [Nonempty ι]
    (hirr : IsSupportIrreducible W) (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hWv : W *ᵥ v = r • v) {x : ℝ → ι → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (W *ᵥ x t) t) (hx0 : ∀ i, 0 ≤ x 0 i) (hx0' : x 0 ≠ 0) :
    ∃ κ, 0 < κ ∧ Tendsto (fun t => Real.exp (-(r * t)) • x t) atTop (𝓝 (κ • v)) ∧
      Tendsto (fun t => Real.exp (-(r * t)) * ∑ i, x t i) atTop (𝓝 (κ * ∑ i, v i)) ∧
      0 < ∑ i, v i := by
  obtain ⟨r', u, v', hu, hv', hWv', huW⟩ := hirr.exists_perron hW
  obtain rfl : r = r' := eigenvalue_eq_of_pos hu hv hWv huW
  have hlim := hirr.tendsto_exp_neg_mul_smul hW hu hv hWv huW hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0'
  refine ⟨_, div_pos (Finset.sum_pos' (fun j _ => mul_nonneg (hu j).le (hx0 j)) ⟨i,
    Finset.mem_univ _, mul_pos (hu i) ((hx0 i).lt_of_ne' hi)⟩) (dotProduct_pos_of_pos hu hv),
    hlim, ?_, Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty⟩
  simp only [Finset.mul_sum]
  exact tendsto_finsetSum _ fun i _ => (tendsto_pi_nhds.1 hlim) i

/-- **The composition settles on the Perron vector.** Let `W` be a real square matrix on a
nonempty finite index type whose off-diagonal entries are nonnegative and whose off-diagonal
support is strongly connected, and let `v` have positive entries with `W v = r v`. Then every
`x : ℝ → (ι → ℝ)` with `x'(t) = W x(t)` at every `t ≥ 0`, whose initial value `x(0)` is
nonnegative and nonzero, satisfies `x(t) / ∑ᵢ xᵢ(t) → v / ∑ᵢ vᵢ` as `t → ∞`. -/
theorem IsSupportIrreducible.tendsto_normalize [Nonempty ι] (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hWv : W *ᵥ v = r • v) {x : ℝ → ι → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (W *ᵥ x t) t)
    (hx0 : ∀ i, 0 ≤ x 0 i) (hx0' : x 0 ≠ 0) :
    Tendsto (fun t => (∑ i, x t i)⁻¹ • x t) atTop (𝓝 ((∑ i, v i)⁻¹ • v)) := by
  obtain ⟨κ, hκ, hlim, hsum, hsv⟩ :=
    hirr.exists_tendsto_exp_neg_mul_smul hW hv hWv hx hx0 hx0'
  have hmain := (hsum.inv₀ (mul_pos hκ hsv).ne').smul hlim
  rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hκ.ne', one_mul] at hmain
  refine hmain.congr fun t => ?_
  rw [smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

/-- **Long-run growth rate.** Let `W` be a real square matrix on a nonempty finite index type
whose off-diagonal entries are nonnegative and whose off-diagonal support is strongly connected,
and let `v` have positive entries with `W v = r v`. Then every `x : ℝ → (ι → ℝ)` with
`x'(t) = W x(t)` at every `t ≥ 0`, whose initial value `x(0)` is nonnegative and nonzero,
satisfies `log (∑ᵢ xᵢ(t)) / t → r` as `t → ∞`. -/
theorem IsSupportIrreducible.tendsto_log_sum_div [Nonempty ι] (hirr : IsSupportIrreducible W)
    (hW : ∀ i j, i ≠ j → 0 ≤ W i j) {r : ℝ} {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hWv : W *ᵥ v = r • v) {x : ℝ → ι → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (W *ᵥ x t) t)
    (hx0 : ∀ i, 0 ≤ x 0 i) (hx0' : x 0 ≠ 0) :
    Tendsto (fun t => Real.log (∑ i, x t i) / t) atTop (𝓝 r) := by
  obtain ⟨κ, hκ, -, hS, hsv⟩ := hirr.exists_tendsto_exp_neg_mul_smul hW hv hWv hx hx0 hx0'
  have hpos := mul_pos hκ hsv
  have := (((Real.continuousAt_log hpos.ne').tendsto.comp hS).div_atTop tendsto_id).const_add r
  rw [add_zero] at this
  refine this.congr' ?_
  filter_upwards [hS.eventually (lt_mem_nhds hpos), eventually_gt_atTop 0] with t hSt ht
  have hxpos := pos_of_mul_pos_right hSt (Real.exp_pos _).le
  simp only [Function.comp_apply, id_eq]
  rw [Real.log_mul (Real.exp_pos _).ne' hxpos.ne', Real.log_exp]
  field_simp
  ring

end MetaMathlibExt.Matrix
