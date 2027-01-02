/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# The Lyapunov equation of a transposed rate matrix

Let `L` be a real square matrix whose transpose is a rate matrix: its off-diagonal entries are
nonnegative and its columns sum to `0`, as for the transposed generator `L = Qᵀ` of a finite
continuous-time Markov chain acting on occupation vectors. On the space `𝒴` of symmetric
matrices with zero column sums, the Lyapunov operator `C ↦ L C + C Lᵀ` maps `𝒴` into itself.
If the kernel of `L` is one-dimensional and contains a nonzero nonnegative vector, this operator
is a bijection of `𝒴`: for every `F ∈ 𝒴` the equation `L C + C Lᵀ = F` has exactly one solution
`C ∈ 𝒴` (Lemma 1 of Schmidt, Galán and Thomas). If moreover `L` is diagonalizable over `ℝ`, that
solution is `C = -∫₀^∞ e^{tL} F (e^{tL})ᵀ dt`, entrywise.

## Main definitions

* `ProbabilityTheory.symmZeroColSum ι`: the subspace `𝒴` of symmetric real `ι × ι` matrices
  whose columns sum to `0`.

## Main results

* `ProbabilityTheory.existsUnique_lyapunov_mem_symmZeroColSum`: Lemma 1, existence and
  uniqueness of the solution in `𝒴`.
* `ProbabilityTheory.lyapunov_solution_eq_neg_integral`: the integral formula for the solution
  when `L = V diag(d) V⁻¹`.

## References

* [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance for
  Markov chains with timescale separation* (Results, Definition 1 and Lemma 1; Methods, Proof of
  Lemma 1)][schmidt2018stochastic]
-/

@[expose] public section

open Finset Matrix

namespace ProbabilityTheory

/-- **Symmetric matrices with zero column sums.** For a finite index set $\iota$, the real
subspace $\mathcal{Y}$ of the $\iota \times \iota$ real matrices $C$ with $C^\top = C$ and
$\sum_i C_{ij} = 0$ for every $j$.

Source: [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance
for Markov chains with timescale separation* (Results, Definition 1)][schmidt2018stochastic]. -/
def symmZeroColSum (ι : Type*) [Fintype ι] : Submodule ℝ (Matrix ι ι ℝ) where
  carrier := {C | Cᵀ = C ∧ ∀ j, ∑ i, C i j = 0}
  add_mem' := fun {A B} hA hB => by
    refine ⟨by rw [transpose_add, hA.1, hB.1], fun j => ?_⟩
    rw [show ∑ i, (A + B) i j = ∑ i, A i j + ∑ i, B i j from sum_add_distrib, hA.2 j, hB.2 j,
      add_zero]
  zero_mem' := ⟨transpose_zero, fun j => by simp⟩
  smul_mem' := fun c A hA => by
    refine ⟨by rw [transpose_smul, hA.1], fun j => ?_⟩
    rw [show ∑ i, (c • A) i j = c * ∑ i, A i j by simp [mul_sum], hA.2 j, mul_zero]

variable {ι : Type*} [Fintype ι]

theorem mem_symmZeroColSum {C : Matrix ι ι ℝ} :
    C ∈ symmZeroColSum ι ↔ Cᵀ = C ∧ ∀ j, ∑ i, C i j = 0 :=
  Iff.rfl

/-- The Lyapunov operator maps `𝒴` into itself when the columns of `L` sum to zero. -/
private theorem lyapunov_mem {L : Matrix ι ι ℝ} (hcol : ∀ j, ∑ i, L i j = 0) {C : Matrix ι ι ℝ}
    (hC : C ∈ symmZeroColSum ι) : L * C + C * Lᵀ ∈ symmZeroColSum ι := by
  obtain ⟨hs, hc⟩ := hC
  refine ⟨?_, fun j => ?_⟩
  · rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, hs, add_comm]
  · have h1 : ∑ i, (L * C) i j = 0 := by
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp [← sum_mul, hcol]
    have h2 : ∑ i, (C * Lᵀ) i j = 0 := by
      simp only [Matrix.mul_apply, transpose_apply]
      rw [sum_comm]
      simp [← sum_mul, hc]
    calc ∑ i, (L * C + C * Lᵀ) i j = ∑ i, (L * C) i j + ∑ i, (C * Lᵀ) i j := by
          simp only [Matrix.add_apply, sum_add_distrib]
      _ = 0 := by rw [h1, h2, add_zero]

/-- Gershgorin's theorem for the columns of `L`: if `Lᵀ` is a rate matrix, then `det (L - μ) ≠ 0`
for every nonzero complex number `μ` with nonnegative real part. -/
private theorem det_sub_ne_zero [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsRateMatrix Lᵀ) {μ : ℂ}
    (h : 0 ≤ μ.re) (h0 : μ ≠ 0) : (L.map ((↑) : ℝ → ℂ) - μ • (1 : Matrix ι ι ℂ)).det ≠ 0 := by
  refine det_ne_zero_of_sum_col_lt_diag fun k => ?_
  have hs : ∑ i ∈ univ.erase k, ‖(L.map ((↑) : ℝ → ℂ) - μ • (1 : Matrix ι ι ℂ)) i k‖ = -L k k := by
    rw [← transpose_apply L, hL.diag_eq k, neg_neg]
    exact sum_congr rfl fun i hi => by
      have hp : 0 ≤ L i k := hL.nonneg_of_ne (ne_of_mem_erase hi).symm
      simp [ne_of_mem_erase hi, abs_of_nonneg hp]
  have hd : L k k ≤ 0 := hL.diag_nonpos k
  rw [hs]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have hμ : 0 < μ.re ^ 2 + μ.im ^ 2 := by
    simpa [Complex.normSq_apply, sq] using Complex.normSq_pos.2 h0
  simp only [Matrix.sub_apply, map_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
    Complex.ofReal_im]
  nlinarith

/- Proof of injectivity (the source proves uniqueness from the shape of the kernel, and existence
by the Fredholm alternative together with an integral formula valid under detailed balance; the
argument here works without detailed balance). If `L C + C Lᵀ = 0` with `C ∈ 𝒴`, then `C`
intertwines `-Lᵀ` with `L`, so it maps the generalized eigenspace of `-Lᵀ` over `ℂ` for `μ` into
that of `L` for `μ`. If `μ.re < 0`, the former is zero by Gershgorin's theorem. Otherwise `L - μ`
maps the vectors with zero sum, among them the range of `C`, injectively into themselves: by
Gershgorin's theorem if `μ ≠ 0`, and because `ker L` is spanned by `v`, whose sum is positive, if
`μ = 0`. So `C` vanishes on every generalized eigenspace of `-Lᵀ`, and `C = 0`. Surjectivity
follows because `𝒴` is finite-dimensional. -/

/-- Injectivity of the Lyapunov operator on `𝒴` (the uniqueness half of Lemma 1). -/
private theorem eq_zero_of_lyapunov_eq_zero {L : Matrix ι ι ℝ} (hL : IsRateMatrix Lᵀ)
    (hker : Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1) {v : ι → ℝ} (hv : L *ᵥ v = 0)
    (hv0 : v ≠ 0) (hvnn : ∀ i, 0 ≤ v i) {C : Matrix ι ι ℝ} (hC : C ∈ symmZeroColSum ι)
    (h : L * C + C * Lᵀ = 0) : C = 0 := by
  classical
  -- a vector of `ker L` with zero sum vanishes, over `ℝ` and over `ℂ`
  have hR (w : ι → ℝ) (hw : L *ᵥ w = 0) (hs : ∑ i, w i = 0) : w = 0 := by
    have hv' : (⟨v, by simpa using hv⟩ : LinearMap.ker L.mulVecLin) ≠ 0 := fun h0 =>
      hv0 (congrArg Subtype.val h0)
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_ne_zero' _ hv').1 hker ⟨w, by simpa using hw⟩
    obtain rfl : a • v = w := congrArg Subtype.val ha
    have hvs : ∑ i, v i ≠ 0 := fun h0 => hv0 (funext fun i =>
      (sum_eq_zero_iff_of_nonneg fun i _ => hvnn i).1 h0 i (mem_univ i))
    simp_all [← mul_sum]
  set L' := L.map ((↑) : ℝ → ℂ) with hL'
  set C' := C.map ((↑) : ℝ → ℂ) with hC'
  have hK (w : ι → ℂ) (hw : L' *ᵥ w = 0) (hs : ∑ i, w i = 0) : w = 0 := by
    have hre := hR (fun i => (w i).re) (funext fun i => by
      simpa [hL', mulVec, dotProduct] using congrArg Complex.re (congrFun hw i))
      (by simpa using congrArg Complex.re hs)
    have him := hR (fun i => (w i).im) (funext fun i => by
      simpa [hL', mulVec, dotProduct] using congrArg Complex.im (congrFun hw i))
      (by simpa using congrArg Complex.im hs)
    exact funext fun i => Complex.ext (congrFun hre i) (congrFun him i)
  -- a matrix with zero column sums maps every vector to a vector with zero sum
  have sum0 {A : Matrix ι ι ℝ} (hA : ∀ j, ∑ i, A i j = 0) (x : ι → ℂ) :
      ∑ i, (A.map ((↑) : ℝ → ℂ) *ᵥ x) i = 0 := by
    simp only [mulVec, dotProduct, map_apply]
    rw [sum_comm]
    simp [← sum_mul, ← Complex.ofReal_sum, hA]
  have hcomm : (toLin' L').comp (toLin' C') = (toLin' C').comp (toLin' (-L'ᵀ)) := by
    rw [← toLin'_mul, ← toLin'_mul]
    have e : L * C = C * -Lᵀ := by rw [Matrix.mul_neg]; exact eq_neg_of_add_eq_zero_left h
    have e' := congrArg (Matrix.map · Complex.ofRealHom) e
    simp only [Matrix.map_mul] at e'
    exact congrArg _ (e'.trans (congrArg _ (by ext; simp [hL'])))
  -- `C` vanishes on every generalized eigenspace of `-Lᵀ`
  have hall : ⊤ ≤ LinearMap.ker (toLin' C') := by
    rw [← Module.End.iSup_maxGenEigenspace_eq_top (toLin' (-L'ᵀ))]
    refine iSup_le fun μ x hx => ?_
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 hx
    rcases lt_or_ge μ.re 0 with hμ | hμ
    · have hdet := det_sub_ne_zero hL (μ := -μ) (by simpa using hμ.le)
        (neg_ne_zero.2 fun h0 => by simp [h0] at hμ)
      have hi : Function.Injective (toLin' (-L'ᵀ) - μ • 1 : Module.End ℂ (ι → ℂ)) := by
        refine (injective_iff_map_eq_zero _).2 fun y hy =>
          eq_zero_of_mulVec_eq_zero (M := (L' - (-μ) • 1)ᵀ) (by rwa [det_transpose]) ?_
        rw [← neg_eq_zero, ← hy]
        simp [add_mulVec, smul_mulVec, sub_eq_add_neg, add_comm, mulVec_transpose]
      rw [FunLike.coe_pow_eq_iterate] at hk
      rw [hi.iterate k (hk.trans ((Function.iterate_fixed (map_zero _) k).symm))]
      exact zero_mem _
    · have hk' := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute
        (g₂ := toLin' L' - μ • 1) (g := toLin' (-L'ᵀ) - μ • 1) (f := toLin' C')
        (by rw [LinearMap.sub_comp, LinearMap.comp_sub, hcomm]; ext; simp) k) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hk, map_zero] at hk'
      have hs : ∑ i, toLin' C' x i = 0 := by simpa using sum0 hC.2 x
      rw [LinearMap.mem_ker]
      generalize toLin' C' x = y at hk' hs
      clear hk
      induction k generalizing y with
      | zero => simpa using hk'
      | succ k ih =>
        rw [pow_succ, mul_apply_eq_comp] at hk'
        have hy := ih _ hk' (by
          simpa [sum_sub_distrib, ← mul_sum, hs] using sum0 (fun j => hL.sum_row j) y)
        by_cases h0 : μ = 0
        · exact hK y (by simpa [h0] using hy) hs
        · exact eq_zero_of_mulVec_eq_zero (det_sub_ne_zero hL hμ h0)
            (by simpa [sub_mulVec, smul_mulVec] using hy)
  have hz : C' = 0 := toLin'.injective (by
    rw [map_zero]; exact LinearMap.ker_eq_top.1 (top_le_iff.1 hall))
  ext i j
  simpa [hC'] using congrFun (congrFun hz i) j

/-- **Lyapunov equation on symmetric matrices with zero column sums.** Let $L$ be a real
$\iota \times \iota$ matrix, $\iota$ finite, with $L_{ij} \geq 0$ for $i \neq j$ and
$\sum_i L_{ij} = 0$ for every $j$ (that is, $L^\top$ is a rate matrix), whose kernel is
one-dimensional and contains a nonzero vector $v$ with $v_i \geq 0$ for every $i$.
Then for every $F \in \mathcal{Y}$, the space of symmetric real $\iota \times \iota$ matrices
whose columns sum to $0$, the Lyapunov equation $L C + C L^\top = F$ has exactly one solution
$C \in \mathcal{Y}$.

Source: [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance
for Markov chains with timescale separation* (Results, Lemma 1, Eq. 27)][schmidt2018stochastic]. -/
theorem existsUnique_lyapunov_mem_symmZeroColSum {L : Matrix ι ι ℝ} (hL : IsRateMatrix Lᵀ)
    (hker : Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1) {v : ι → ℝ} (hv : L *ᵥ v = 0)
    (hv0 : v ≠ 0) (hvnn : ∀ i, 0 ≤ v i) {F : Matrix ι ι ℝ} (hF : F ∈ symmZeroColSum ι) :
    ∃! C, C ∈ symmZeroColSum ι ∧ L * C + C * Lᵀ = F := by
  have hcol : ∀ j, ∑ i, L i j = 0 := fun j => by simpa [transpose_apply] using hL.sum_row j
  let A : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun C => L * C + C * Lᵀ
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun a X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  let T : symmZeroColSum ι →ₗ[ℝ] symmZeroColSum ι := A.restrict fun C hC => lyapunov_mem hcol hC
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro C hC
    exact Subtype.ext (eq_zero_of_lyapunov_eq_zero hL hker hv hv0 hvnn C.2
      (congrArg Subtype.val hC))
  obtain ⟨C, hC⟩ := LinearMap.injective_iff_surjective.1 hinj ⟨F, hF⟩
  have hCF : L * C.1 + C.1 * Lᵀ = F := congrArg Subtype.val hC
  refine ⟨C.1, ⟨C.2, hCF⟩, fun C' hC' => ?_⟩
  have hd : C' - C.1 ∈ symmZeroColSum ι := sub_mem hC'.1 C.2
  have he : L * (C' - C.1) + (C' - C.1) * Lᵀ = 0 := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    have := hC'.2
    rw [← hCF] at this
    rw [sub_add_sub_comm, ← this]
    abel
  exact sub_eq_zero.1 (eq_zero_of_lyapunov_eq_zero hL hker hv hv0 hvnn hd he)

/- Proof of the integral formula. With `M = V⁻¹ F V⁻ᵀ`, Gershgorin's theorem for `Lᵀ` gives
`d a ≤ 0`, and a row of `V⁻¹` with `d a = 0` is a left null vector of `L`, hence a multiple of the
all-ones vector, so `M a b = 0` unless `d a < 0` and `d b < 0`. Entrywise, `e^{tL} F (e^{tL})ᵀ` is
the finite sum `∑_{a,b} V i a M a b V j b e^{(d a + d b) t}`, whose integral over `(0, ∞)` is
`-(V N Vᵀ) i j` with `N a b = M a b / (d a + d b)`; the matrix `V N Vᵀ` lies in `𝒴` and solves the
equation, so it is `C` by uniqueness. No decay estimate for the exponential is needed. -/

/-- **Integral formula for the Lyapunov solution on symmetric zero-sum matrices.** Let $L$ be a
real $\iota \times \iota$ matrix, $\iota$ finite, with $L_{ij} \geq 0$ for $i \neq j$ and
$\sum_i L_{ij} = 0$ for every $j$, whose kernel is one-dimensional and contains a nonzero vector
$v$ with $v_i \geq 0$ for every $i$, and suppose that $L = V \operatorname{diag}(d) V^{-1}$ for an
invertible real matrix $V$ and a real vector $d$. Let $F$ and $C$ be symmetric real
$\iota \times \iota$ matrices whose columns sum to $0$, with $L C + C L^\top = F$. Then for all
$i, j$ the function $t \mapsto \bigl(e^{tL} F (e^{tL})^\top\bigr)_{ij}$ is integrable on
$(0, \infty)$, and

$$C_{ij} = -\int_0^\infty \bigl(e^{tL} F (e^{tL})^\top\bigr)_{ij}\,dt.$$

Source: [D. R. Schmidt, R. F. Galán and P. J. Thomas, *Stochastic shielding and edge importance
for Markov chains with timescale separation* (Results, Theorem 1, Eqs. 30–31, and its
proof)][schmidt2018stochastic], where the formula is stated for $F = -B B^\top$, with $B$ the noise
matrix of a first-order transition network, and an $L$ satisfying detailed balance with a real
biorthogonal eigenbasis (Methods, Notation, Eqs. 33–36). -/
theorem lyapunov_solution_eq_neg_integral [DecidableEq ι] {L : Matrix ι ι ℝ}
    (hL : IsRateMatrix Lᵀ) (hker : Module.finrank ℝ (LinearMap.ker L.mulVecLin) = 1)
    {v : ι → ℝ} (hv : L *ᵥ v = 0) (hv0 : v ≠ 0) (hvnn : ∀ i, 0 ≤ v i) {V : Matrix ι ι ℝ}
    {d : ι → ℝ} (hV : IsUnit V) (hLV : L = V * diagonal d * V⁻¹) {F C : Matrix ι ι ℝ}
    (hF : F ∈ symmZeroColSum ι) (hC : C ∈ symmZeroColSum ι) (hCF : L * C + C * Lᵀ = F)
    (i j : ι) :
    MeasureTheory.IntegrableOn
        (fun t : ℝ => (NormedSpace.exp (t • L) * F * (NormedSpace.exp (t • L))ᵀ) i j)
        (Set.Ioi 0) ∧
      C i j = -∫ t in Set.Ioi (0 : ℝ),
        (NormedSpace.exp (t • L) * F * (NormedSpace.exp (t • L))ᵀ) i j := by
  classical
  obtain ⟨hFs, hFc⟩ := hF
  have hdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hVW : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hdet
  have hWV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet
  have hcol : ∀ j, ∑ i, L i j = 0 := fun j => by simpa [transpose_apply] using hL.sum_row j
  have hLVd : L * V = V * diagonal d := by
    rw [hLV, Matrix.mul_assoc (V * diagonal d) V⁻¹ V, hWV, Matrix.mul_one]
  have hWL : V⁻¹ * L = diagonal d * V⁻¹ := by
    rw [hLV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWV, Matrix.one_mul]
  -- each row of `V⁻¹` is a left eigenvector of `L`
  have hrowW : ∀ a, (fun k => V⁻¹ a k) ≠ 0 := by
    intro a h
    have h1 := congrFun (congrFun hWV a) a
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h0 : ∀ k, V⁻¹ a k = 0 := fun k => congrFun h k
    simp [h0] at h1
  have hleft : ∀ a, Lᵀ *ᵥ (fun k => V⁻¹ a k) = d a • (fun k => V⁻¹ a k) := by
    intro a
    ext k
    have h1 := congrFun (congrFun hWL a) k
    rw [Matrix.mul_apply, diagonal_mul] at h1
    simp only [mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul]
    rw [← h1]
    exact sum_congr rfl fun l _ => mul_comm _ _
  -- the eigenvalues are nonpositive (Gershgorin's theorem for `Lᵀ`)
  have hdle : ∀ a, d a ≤ 0 := by
    intro a
    have hev : Module.End.HasEigenvalue (Matrix.toLin' Lᵀ) (d a) := by
      refine Module.End.hasEigenvalue_of_hasEigenvector (x := fun k => V⁻¹ a k) ⟨?_, hrowW a⟩
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
      exact hleft a
    obtain ⟨k, hk⟩ := eigenvalue_mem_ball hev
    rw [Metric.mem_closedBall, Real.dist_eq] at hk
    have hsum : ∑ l ∈ univ.erase k, ‖Lᵀ k l‖ = -Lᵀ k k := by
      rw [hL.diag_eq k, neg_neg]
      exact sum_congr rfl fun l hl => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hL.nonneg_of_ne (ne_of_mem_erase hl).symm)]
    rw [hsum] at hk
    have := (abs_le.1 hk).2
    linarith
  -- the kernel of `Lᵀ` is spanned by the all-ones vector
  have hne : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hv0 (funext fun i => (h.false i).elim)
  have hkerT : ∀ w : ι → ℝ, Lᵀ *ᵥ w = 0 → ∃ c : ℝ, c • (1 : ι → ℝ) = w := by
    have hfin : Module.finrank ℝ (LinearMap.ker Lᵀ.mulVecLin) = 1 := by
      have h1 := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
      have h2 := LinearMap.finrank_range_add_finrank_ker Lᵀ.mulVecLin
      have hr := Matrix.rank_transpose L
      simp only [← Matrix.finrank_range_mulVecLin] at hr
      omega
    have hone : (⟨1, LinearMap.mem_ker.2 hL.mulVec_one⟩ : LinearMap.ker Lᵀ.mulVecLin) ≠ 0 := by
      intro h
      obtain ⟨i⟩ := hne
      simpa using congrFun (congrArg Subtype.val h) i
    intro w hw
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hone).1 hfin ⟨w, LinearMap.mem_ker.2 hw⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  -- the matrix `M = V⁻¹ F V⁻ᵀ` vanishes on rows and columns of zero eigenvalues
  set M : Matrix ι ι ℝ := V⁻¹ * F * (V⁻¹)ᵀ with hMdef
  have hMsymm : ∀ a b, M b a = M a b := by
    intro a b
    have h : Mᵀ = M := by
      rw [hMdef, transpose_mul, transpose_mul, transpose_transpose, hFs, Matrix.mul_assoc]
    rw [← transpose_apply M a b, h]
  have hMzero : ∀ a b, d a = 0 → M a b = 0 := by
    intro a b hda
    have hw : Lᵀ *ᵥ (fun k => V⁻¹ a k) = 0 := by rw [hleft a, hda, zero_smul]
    obtain ⟨c, hc⟩ := hkerT _ hw
    have hk : ∀ k, V⁻¹ a k = c := fun k => by simpa using (congrFun hc k).symm
    have e : M a b = ∑ l, (∑ k, V⁻¹ a k * F k l) * (V⁻¹)ᵀ l b := by
      simp only [hMdef, Matrix.mul_apply]
    rw [e]
    refine sum_eq_zero fun l _ => ?_
    simp only [hk, ← mul_sum, hFc l, mul_zero, zero_mul]
  have hdneg : ∀ a b, M a b ≠ 0 → d a < 0 := fun a b h =>
    lt_of_le_of_ne (hdle a) fun h0 => h (hMzero a b h0)
  have hdneg' : ∀ a b, M a b ≠ 0 → d b < 0 := fun a b h =>
    hdneg b a (by rwa [hMsymm a b])
  -- the columns of `V` with nonzero eigenvalue sum to zero
  have hVsum : ∀ a, d a ≠ 0 → ∑ i, V i a = 0 := by
    intro a ha
    have h1 : ∑ i, (L * V) i a = 0 := by
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      simp [← sum_mul, hcol]
    rw [hLVd] at h1
    simp only [mul_diagonal, ← sum_mul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h ha
  -- the candidate solution `V N Vᵀ`
  set N : Matrix ι ι ℝ := Matrix.of fun a b => M a b / (d a + d b) with hNdef
  have hNsymm : Nᵀ = N := by
    ext a b
    simp only [hNdef, transpose_apply, of_apply, hMsymm a b, add_comm (d b)]
  have hDN : diagonal d * N + N * diagonal d = M := by
    ext a b
    rw [Matrix.add_apply, diagonal_mul, mul_diagonal]
    simp only [hNdef, of_apply]
    by_cases hM : M a b = 0
    · simp [hM]
    · have hs : d a + d b ≠ 0 := by
        have := hdneg a b hM
        have := hdneg' a b hM
        linarith
      field_simp
  set C' : Matrix ι ι ℝ := V * N * Vᵀ with hC'def
  have hVL : Vᵀ * Lᵀ = diagonal d * Vᵀ := by
    rw [← transpose_mul, hLVd, transpose_mul, diagonal_transpose]
  have hC'eq : L * C' + C' * Lᵀ = F := by
    have e1 : L * (V * N * Vᵀ) = V * (diagonal d * N) * Vᵀ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hLVd, Matrix.mul_assoc V (diagonal d) N]
    have e2 : V * N * Vᵀ * Lᵀ = V * (N * diagonal d) * Vᵀ := by
      rw [Matrix.mul_assoc (V * N), hVL, ← Matrix.mul_assoc, Matrix.mul_assoc V N]
    rw [hC'def, e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hDN, hMdef, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hVW, Matrix.one_mul, Matrix.mul_assoc, ← transpose_mul, hVW,
      transpose_one, Matrix.mul_one]
  have hC'mem : C' ∈ symmZeroColSum ι := by
    refine ⟨?_, fun b => ?_⟩
    · rw [hC'def, transpose_mul, transpose_mul, transpose_transpose, hNsymm, Matrix.mul_assoc]
    · have e : ∑ i, C' i b = ∑ a, (∑ i, V i a) * (N * Vᵀ) a b := by
        have hx : ∀ x, C' x b = ∑ a, V x a * (N * Vᵀ) a b := fun x => by
          rw [hC'def, Matrix.mul_assoc, Matrix.mul_apply]
        simp only [hx]
        rw [sum_comm]
        simp only [sum_mul]
      rw [e]
      refine sum_eq_zero fun a _ => ?_
      by_cases hda : d a = 0
      · have h0 : (N * Vᵀ) a b = 0 := by
          simp [Matrix.mul_apply, hNdef, hMzero a _ hda]
        rw [h0, mul_zero]
      · rw [hVsum a hda, zero_mul]
  have hCC' : C = C' :=
    (existsUnique_lyapunov_mem_symmZeroColSum hL hker hv hv0 hvnn ⟨hFs, hFc⟩).unique ⟨hC, hCF⟩
      ⟨hC'mem, hC'eq⟩
  -- the exponential in the eigenbasis
  have hexp : ∀ t : ℝ,
      NormedSpace.exp (t • L) = V * diagonal (fun a => Real.exp (t * d a)) * V⁻¹ := by
    intro t
    have e : t • L = V * diagonal (t • d) * V⁻¹ := by
      rw [hLV, diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    rw [e, Matrix.exp_conj V _ hV, Matrix.exp_diagonal, Pi.exp_def]
    simp only [Pi.smul_apply, smul_eq_mul, ← Real.exp_eq_exp_ℝ]
  have hconj : ∀ (X : Matrix ι ι ℝ) (i j : ι),
      (V * X * Vᵀ) i j = ∑ a, ∑ b, V i a * X a b * V j b := by
    intro X i j
    simp only [Matrix.mul_apply, transpose_apply, sum_mul]
    rw [sum_comm]
  have hentry : ∀ t : ℝ,
      (NormedSpace.exp (t • L) * F * (NormedSpace.exp (t • L))ᵀ) i j =
        ∑ a, ∑ b, V i a * M a b * V j b * Real.exp ((d a + d b) * t) := by
    intro t
    rw [hexp t]
    set E : Matrix ι ι ℝ := diagonal (fun a => Real.exp (t * d a)) with hEdef
    have e : V * E * V⁻¹ * F * (V * E * V⁻¹)ᵀ = V * (E * M * E) * Vᵀ := by
      rw [transpose_mul, transpose_mul, hEdef, diagonal_transpose, hMdef]
      simp only [Matrix.mul_assoc]
    have hEME : ∀ a b, (E * M * E) a b = Real.exp (t * d a) * M a b * Real.exp (t * d b) := by
      intro a b
      rw [hEdef, mul_diagonal, diagonal_mul]
    rw [e, hconj]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [hEME, add_mul, Real.exp_add, mul_comm (d a) t, mul_comm (d b) t]
    ring
  have hterm : ∀ a b,
      MeasureTheory.IntegrableOn
          (fun t : ℝ => V i a * M a b * V j b * Real.exp ((d a + d b) * t)) (Set.Ioi 0) ∧
        ∫ t in Set.Ioi (0 : ℝ), V i a * M a b * V j b * Real.exp ((d a + d b) * t) =
          -(V i a * N a b * V j b) := by
    intro a b
    by_cases hM : M a b = 0
    · simp [hM, hNdef]
    · have hs : d a + d b < 0 := by
        have := hdneg a b hM
        have := hdneg' a b hM
        linarith
      refine ⟨(integrableOn_exp_mul_Ioi hs 0).const_mul _, ?_⟩
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi hs 0]
      simp only [hNdef, of_apply, mul_zero, Real.exp_zero]
      field_simp
  have hfun : (fun t : ℝ => (NormedSpace.exp (t • L) * F * (NormedSpace.exp (t • L))ᵀ) i j) =
      fun t => ∑ a, ∑ b, V i a * M a b * V j b * Real.exp ((d a + d b) * t) := funext hentry
  have hint : MeasureTheory.IntegrableOn
      (fun t : ℝ => ∑ a, ∑ b, V i a * M a b * V j b * Real.exp ((d a + d b) * t))
      (Set.Ioi 0) :=
    MeasureTheory.integrable_finsetSum _ fun a _ =>
      MeasureTheory.integrable_finsetSum _ fun b _ => (hterm a b).1
  refine ⟨hfun ▸ hint, ?_⟩
  rw [hfun, MeasureTheory.integral_finsetSum _ fun a _ =>
    MeasureTheory.integrable_finsetSum _ fun b _ => (hterm a b).1]
  have hinner : ∀ a, ∫ t in Set.Ioi (0 : ℝ),
      ∑ b, V i a * M a b * V j b * Real.exp ((d a + d b) * t) = ∑ b, -(V i a * N a b * V j b) := by
    intro a
    rw [MeasureTheory.integral_finsetSum _ fun b _ => (hterm a b).1]
    exact sum_congr rfl fun b _ => (hterm a b).2
  simp only [hinner, sum_neg_distrib, neg_neg]
  rw [hCC', hC'def, hconj]

end ProbabilityTheory
