/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.LinearBandit.EllipticalPotential
public import MathlibExt.Analysis.Convex.QuadraticLiftCertificate
public import MathlibExt.LinearAlgebra.Matrix.LogDetTrace
public import MathlibExt.LinearAlgebra.Matrix.PosSemidefDeterminant
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

/-!
# The elliptical potential for positive semidefinite increments

Fix $d\ge1$ and $\lambda>0$. Add real symmetric positive semidefinite $d\times d$ matrices
$X_1, \dots, X_T$, each of trace at most $1$, to $\lambda I$:
$M_t = \lambda I + \sum_{s \le t} X_s$. The size of the increment $X_t$ measured by the matrix
before it is $\operatorname{tr}(X_t M_{t-1}^{-1})$. The sum of these sizes is controlled by the
growth of the determinant:
$\sum_{t=1}^T \operatorname{tr}(X_t M_{t-1}^{-1}) \le (1 + 1/\lambda) \log(\det M_T / \det M_0)$,
and for $d\ge1$, $\log(\det M_T/\det M_0)\le d\log(1+T/(d\lambda))$. For an outer product
$X_t = a_t a_t^{\mathsf T}$ the size is $a_t^{\mathsf T} M_{t-1}^{-1} a_t$.

**Setting.** The matrices are real, indexed by a finite type $\iota$ with $d$ elements and decidable
equality; positive semidefinite matrices are symmetric. The increments are numbered from $0$: the
increment $X_t$ above is the increment at time $t - 1$ here, and
$M_t = \lambda I + \sum_{s < t} X_s$ is the same matrix. Logarithms are natural, and $P \le Q$ for
symmetric matrices means that $Q - P$ is positive semidefinite.

* `dotProduct_mulVec_le_trace_mul`: $x^{\mathsf T} X x \le \operatorname{tr}(X)\, x^{\mathsf T} x$
  for positive semidefinite $X$.
* `posSemidef_inv_sub_inv`, `trace_mul_inv_le_trace_mul_inv`: for positive definite $A$, $B$ with
  $B - A$ positive semidefinite, $A^{-1} - B^{-1}$ is positive semidefinite, so
  $\operatorname{tr}(X B^{-1}) \le \operatorname{tr}(X A^{-1})$ for positive semidefinite $X$.
* `trace_mul_inv_le_mul_log_det_sub`: one step,
  $\operatorname{tr}(X A^{-1}) \le (1 + 1/\lambda)(\log\det(A + X) - \log\det A)$ when
  $\lambda>0$, $A$ is positive definite, $A-\lambda I$ and $X$ are positive semidefinite and
  $\operatorname{tr}X\le1$.
* `regularizedGram`, `regularizedGram_succ`, `posDef_regularizedGram`: the matrices $M_t$,
  $M_{t+1}=M_t+X_t$, and, for $\lambda>0$ and positive semidefinite increments before $T$,
  $M_t$ is positive definite and $M_t-\lambda I$ is positive semidefinite for $t\le T$.
* `sum_trace_mul_inv_le_mul_log_det_div`, `log_det_div_le`, `sum_trace_mul_inv_le`: the two
  inequalities for $\lambda>0$ and positive semidefinite increments of trace at most $1$;
  the second inequality and the chain use $d\ge1$.
* `regularizedGram_vecMulVec`, `sum_ellipticalQuadratic_le`: outer products give the Gram
  matrices of linear bandits. For $\lambda>0$ and $a_t^{\mathsf T}a_t\le1$ for $t<T$, the sum
  $\sum_{t<T} a_t^{\mathsf T}M_t^{-1}a_t$ is at most $(1+1/\lambda)\log(\det M_T/\det M_0)$.

**Proof.** In one-based notation, with $A=M_{t-1}$ and $B=M_t=A+X_t$, the inequality
$\log\det(A B^{-1}) \le \operatorname{tr}(A B^{-1}) - d$ gives
$\operatorname{tr}(X_t B^{-1}) \le \log\det B - \log\det A$; since
$X_t \le (\operatorname{tr} X_t) I \le I \le A/\lambda$, $B \le (1 + 1/\lambda) A$, so
$B^{-1} \ge A^{-1}/(1 + 1/\lambda)$ and
$\operatorname{tr}(X_t A^{-1}) \le (1 + 1/\lambda) \operatorname{tr}(X_t B^{-1})$. The steps
telescope. For the second inequality, $\det M_T \le (\operatorname{tr} M_T / d)^d$ with
$\operatorname{tr} M_T \le d\lambda + T$, and $\det M_0 = \lambda^d$.

**Reading.** For $d=1$, $\lambda=1$, $T=1$ and $X_0=1$ in zero-based notation, the sum is $1$
and the middle term is $2\log 2$ (tests).

## References

* A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
  Representation Learning of Low Rank MDPs*, Advances in Neural Information Processing Systems 33
  (NeurIPS 2020), arXiv:2006.10814v2, Appendix F, Lemma 26.
-/

@[expose] public section

noncomputable section

namespace CSLibExt.MachineLearning.LinearBandit.EllipticalPotentialPSD

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- **For a real positive semidefinite matrix $X$ indexed by a finite type and every real vector
$x$, $x^{\mathsf T}Xx\le\operatorname{tr}(X)\,x^{\mathsf T}x$.**

Source: derived here. -/
theorem dotProduct_mulVec_le_trace_mul {X : Matrix ι ι ℝ} (hX : X.PosSemidef) (x : ι → ℝ) :
    x ⬝ᵥ (X *ᵥ x) ≤ X.trace * (x ⬝ᵥ x) := by
  obtain ⟨m, v, rfl⟩ := posSemidef_iff_eq_sum_vecMulVec.mp hX
  simp only [star_trivial, sum_mulVec, dotProduct_sum, trace_sum, trace_vecMulVec, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [vecMulVec_mulVec, dotProduct_smul, op_smul_eq_mul, dotProduct_comm x (v i)]
  have h := sum_mul_sq_le_sq_mul_sq univ (v i) x
  simp only [dotProduct, ← sq] at h ⊢
  simpa only [sq] using h

/-- **For real positive definite matrices $A$ and $B$ indexed by a finite type with decidable
equality, with $B - A$ positive semidefinite, the matrix $A^{-1} - B^{-1}$ is positive
semidefinite.**

Source: derived here. -/
theorem posSemidef_inv_sub_inv {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (hA.1.inv.sub hB.1.inv) fun x => ?_
  simp only [star_trivial]
  have hAu : IsUnit A.det := hA.isUnit.map detMonoidHom
  have hBu : IsUnit B.det := hB.isUnit.map detMonoidHom
  set u := A⁻¹ *ᵥ x
  set w := B⁻¹ *ᵥ x
  have hxu : A *ᵥ u = x := by simp [u, mulVec_mulVec, mul_nonsing_inv _ hAu]
  have hxw : B *ᵥ w = x := by simp [w, mulVec_mulVec, mul_nonsing_inv _ hBu]
  have hsymA : ∀ p q : ι → ℝ, p ⬝ᵥ (A *ᵥ q) = q ⬝ᵥ (A *ᵥ p) := fun p q => by
    rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    congr 2
    exact hA.1.eq.symm.trans (conjTranspose_eq_transpose_of_trivial A) |>.symm
  have h0 := hA.posSemidef.dotProduct_mulVec_nonneg (u - w)
  have h1 := hAB.dotProduct_mulVec_nonneg w
  simp only [star_trivial, sub_mulVec, dotProduct_sub, sub_dotProduct, mulVec_sub] at h0 h1
  rw [sub_mulVec, dotProduct_sub]
  have e1 : u ⬝ᵥ (A *ᵥ u) = x ⬝ᵥ u := by rw [hxu, dotProduct_comm]
  have e2 : w ⬝ᵥ (A *ᵥ u) = x ⬝ᵥ w := by rw [hxu, dotProduct_comm]
  have e3 : u ⬝ᵥ (A *ᵥ w) = x ⬝ᵥ w := by rw [hsymA, e2]
  have e4 : w ⬝ᵥ (B *ᵥ w) = x ⬝ᵥ w := by rw [hxw, dotProduct_comm]
  change 0 ≤ x ⬝ᵥ u - x ⬝ᵥ w
  linarith

/-- **For real positive definite matrices $A$ and $B$ indexed by a finite type with decidable
equality, with $B - A$ positive semidefinite, and a real positive semidefinite matrix $X$ of the
same size, $\operatorname{tr}(X B^{-1}) \le \operatorname{tr}(X A^{-1})$.**

Source: derived here. -/
theorem trace_mul_inv_le_trace_mul_inv {A B X : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : (B - A).PosSemidef) (hX : X.PosSemidef) : (X * B⁻¹).trace ≤ (X * A⁻¹).trace := by
  have h := PosSemidef.trace_mul_nonneg hX (posSemidef_inv_sub_inv hA hB hAB)
  rw [Matrix.mul_sub, trace_sub] at h
  linarith

/-- **For $\lambda > 0$, a real positive definite matrix $A$ indexed by a finite type with decidable
equality, with $A - \lambda I$ positive semidefinite, and a real positive semidefinite matrix $X$ of
the same size with $\operatorname{tr} X \le 1$,
$\operatorname{tr}(X A^{-1}) \le (1 + 1/\lambda)(\log\det(A + X) - \log\det A)$.**

Source: derived here. -/
theorem trace_mul_inv_le_mul_log_det_sub {lam : ℝ} (hlam : 0 < lam) {A X : Matrix ι ι ℝ}
    (hA : A.PosDef) (hAl : (A - lam • 1).PosSemidef) (hX : X.PosSemidef) (htr : X.trace ≤ 1) :
    (X * A⁻¹).trace ≤ (1 + 1 / lam) * (Real.log (A + X).det - Real.log A.det) := by
  have hB : (A + X).PosDef := hA.add_posSemidef hX
  have hAu : IsUnit A.det := hA.isUnit.map detMonoidHom
  have hBu : IsUnit (A + X).det := hB.isUnit.map detMonoidHom
  have hdA := hA.det_pos
  have hdB := hB.det_pos
  -- the trace against the new matrix is at most the log-determinant increment
  have h1 : (X * (A + X)⁻¹).trace ≤ Real.log (A + X).det - Real.log A.det := by
    have h := PosDef.log_det_mul_le_trace hA hB.inv
    rw [det_nonsing_inv, Ring.inverse_eq_inv', Real.log_mul hdA.ne' (inv_pos.2 hdB).ne',
      Real.log_inv] at h
    have htrace : (A * (A + X)⁻¹).trace = Fintype.card ι - (X * (A + X)⁻¹).trace := by
      have : A * (A + X)⁻¹ = (A + X) * (A + X)⁻¹ - X * (A + X)⁻¹ := by
        rw [← Matrix.sub_mul, add_sub_cancel_right]
      rw [this, mul_nonsing_inv _ hBu, trace_sub, trace_one]
    linarith
  -- the new matrix is at most `1 + 1/λ` times the old one
  have hc : 0 < 1 + 1 / lam := by positivity
  have hcA : ((1 + 1 / lam) • A).PosDef := hA.smul hc
  have h2 : ((1 + 1 / lam) • A - (A + X)).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · exact hcA.isHermitian.sub hB.isHermitian
    · simp only [star_trivial, sub_mulVec, add_mulVec, smul_mulVec, dotProduct_sub,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hq := dotProduct_mulVec_le_trace_mul hX x
      have hl := hAl.dotProduct_mulVec_nonneg x
      simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul] at hl
      have hxx : 0 ≤ x ⬝ᵥ x := by
        simpa only [dotProduct, ← sq] using sum_nonneg fun i _ => sq_nonneg (x i)
      have hXx : X.trace * (x ⬝ᵥ x) ≤ x ⬝ᵥ x := by nlinarith
      have hAx : x ⬝ᵥ x ≤ 1 / lam * (x ⬝ᵥ (A *ᵥ x)) := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlam]
        linarith
      nlinarith
  have h3 := trace_mul_inv_le_trace_mul_inv hB hcA h2 hX
  have : Invertible (1 + 1 / lam) := invertibleOfNonzero hc.ne'
  rw [Matrix.inv_smul A (1 + 1 / lam) hAu, invOf_eq_inv, Matrix.mul_smul, trace_smul,
    smul_eq_mul] at h3
  calc (X * A⁻¹).trace = (1 + 1 / lam) * ((1 + 1 / lam)⁻¹ * (X * A⁻¹).trace) := by
        field_simp
    _ ≤ (1 + 1 / lam) * (X * (A + X)⁻¹).trace := mul_le_mul_of_nonneg_left h3 hc.le
    _ ≤ (1 + 1 / lam) * (Real.log (A + X).det - Real.log A.det) :=
        mul_le_mul_of_nonneg_left h1 hc.le

/-- **The regularized sum of increments: for a real number $\lambda$, real square matrices
$X_0, X_1, \dots$ indexed by a type with decidable equality and a time $t$, the matrix
$M_t = \lambda I + \sum_{s < t} X_s$.** So $M_0 = \lambda I$.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, Advances in Neural Information Processing Systems 33
(NeurIPS 2020), arXiv:2006.10814v2, Appendix F, Lemma 26, the matrices $\Sigma_t$ there for
$\lambda = 1$. -/
def regularizedGram (lam : ℝ) (X : ℕ → Matrix ι ι ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  lam • 1 + ∑ s ∈ range t, X s

omit [Fintype ι] in
/-- **For a real number $\lambda$, real square matrices $X_0, X_1, \dots$ indexed by a type with
decidable equality and a time $t$, the matrices $M_t = \lambda I + \sum_{s < t} X_s$ satisfy
$M_{t+1} = M_t + X_t$.**

Source: derived here. -/
theorem regularizedGram_succ (lam : ℝ) (X : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    regularizedGram lam X (t + 1) = regularizedGram lam X t + X t := by
  rw [regularizedGram, regularizedGram, sum_range_succ, add_assoc]

omit [Fintype ι] in
/-- **For $\lambda > 0$, real square matrices $X_0, X_1, \dots$ indexed by a type with decidable
equality, with $X_0, \dots, X_{T-1}$ positive semidefinite, and a time $t \le T$, the matrix
$M_t = \lambda I + \sum_{s < t} X_s$ is positive definite and $M_t - \lambda I$ is positive
semidefinite.**

Source: derived here. -/
theorem posDef_regularizedGram {lam : ℝ} (hlam : 0 < lam) {X : ℕ → Matrix ι ι ℝ} {T : ℕ}
    (hX : ∀ t < T, (X t).PosSemidef) {t : ℕ} (ht : t ≤ T) :
    (regularizedGram lam X t).PosDef ∧ (regularizedGram lam X t - lam • 1).PosSemidef := by
  have hsum : (∑ s ∈ range t, X s).PosSemidef :=
    posSemidef_sum _ fun s hs => hX s ((mem_range.1 hs).trans_le ht)
  refine ⟨?_, ?_⟩
  · exact (PosDef.one.smul hlam).add_posSemidef hsum
  · rw [regularizedGram, add_sub_cancel_left]
    exact hsum

/-- **For $\lambda > 0$ and real square matrices $X_0, X_1, \dots$ indexed by a finite type with
decidable equality, with $X_0, \dots, X_{T-1}$ positive semidefinite and of trace at most $1$, the
matrices $M_t = \lambda I + \sum_{s < t} X_s$ satisfy
$\sum_{t < T} \operatorname{tr}(X_t M_t^{-1}) \le (1 + 1/\lambda) \log(\det M_T / \det M_0)$.**

Source: in substance, A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural
Complexity and Representation Learning of Low Rank MDPs*, Advances in Neural Information Processing
Systems 33 (NeurIPS 2020), arXiv:2006.10814v2, Appendix F, Lemma 26, for $\lambda = 1$. The form for
every $\lambda > 0$ and its proof are derived here. -/
theorem sum_trace_mul_inv_le_mul_log_det_div {lam : ℝ} (hlam : 0 < lam) {X : ℕ → Matrix ι ι ℝ}
    {T : ℕ} (hX : ∀ t < T, (X t).PosSemidef) (htr : ∀ t < T, (X t).trace ≤ 1) :
    ∑ t ∈ range T, (X t * (regularizedGram lam X t)⁻¹).trace ≤
      (1 + 1 / lam) * Real.log ((regularizedGram lam X T).det / (regularizedGram lam X 0).det) := by
  have hstep : ∀ t ∈ range T, (X t * (regularizedGram lam X t)⁻¹).trace ≤
      (1 + 1 / lam) *
        (Real.log (regularizedGram lam X (t + 1)).det - Real.log (regularizedGram lam X t).det) :=
    fun t ht => by
      have ht' := mem_range.1 ht
      obtain ⟨hP, hl⟩ := posDef_regularizedGram hlam hX ht'.le
      rw [regularizedGram_succ]
      exact trace_mul_inv_le_mul_log_det_sub hlam hP hl (hX t ht') (htr t ht')
  refine (sum_le_sum hstep).trans ?_
  rw [← mul_sum, sum_range_sub (fun t => Real.log (regularizedGram lam X t).det),
    Real.log_div (posDef_regularizedGram hlam hX le_rfl).1.det_pos.ne'
      (posDef_regularizedGram hlam hX (Nat.zero_le T)).1.det_pos.ne']

/-- **For $\lambda > 0$ and real square matrices $X_0, X_1, \dots$ indexed by a finite nonempty type
with $d$ elements and decidable equality, with $X_0, \dots, X_{T-1}$ positive semidefinite and of
trace at most $1$, the matrices $M_t = \lambda I + \sum_{s < t} X_s$ satisfy
$\log(\det M_T / \det M_0) \le d \log(1 + T / (d\lambda))$.**

Source: in substance, A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural
Complexity and Representation Learning of Low Rank MDPs*, Advances in Neural Information Processing
Systems 33 (NeurIPS 2020), arXiv:2006.10814v2, Appendix F, Lemma 26, for $\lambda = 1$. The form for
every $\lambda > 0$ is derived here. -/
theorem log_det_div_le [Nonempty ι] {lam : ℝ} (hlam : 0 < lam) {X : ℕ → Matrix ι ι ℝ} {T : ℕ}
    (hX : ∀ t < T, (X t).PosSemidef) (htr : ∀ t < T, (X t).trace ≤ 1) :
    Real.log ((regularizedGram lam X T).det / (regularizedGram lam X 0).det) ≤
      Fintype.card ι * Real.log (1 + T / (Fintype.card ι * lam)) := by
  set d : ℕ := Fintype.card ι with hd
  have hd0 : 0 < d := Fintype.card_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨hP, -⟩ := posDef_regularizedGram hlam hX le_rfl
  have hdet0 : (regularizedGram lam X 0).det = lam ^ d := by
    simp [regularizedGram, hd]
  have htrace : (regularizedGram lam X T).trace ≤ d * lam + T := by
    rw [regularizedGram, trace_add, trace_smul, trace_one, trace_sum, smul_eq_mul]
    have : ∑ s ∈ range T, (X s).trace ≤ ∑ s ∈ range T, (1 : ℝ) :=
      sum_le_sum fun s hs => htr s (mem_range.1 hs)
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    rw [← hd]
    linarith
  have hamgm := PosSemidef.det_le_pow_trace_div_card hP.posSemidef hd0
  rw [← hd] at hamgm
  have hpos := hP.det_pos
  rw [hdet0, Real.log_div hpos.ne' (pow_pos hlam d).ne', Real.log_pow]
  have h1 : Real.log (regularizedGram lam X T).det ≤ d * Real.log ((d * lam + T) / d) := by
    rw [← Real.log_pow]
    refine Real.log_le_log hpos (hamgm.trans ?_)
    exact pow_le_pow_left₀ (div_nonneg hP.posSemidef.trace_nonneg hdR.le)
      (div_le_div_of_nonneg_right htrace hdR.le) d
  have h2 : Real.log ((d * lam + T) / d) = Real.log lam + Real.log (1 + T / (d * lam)) := by
    rw [← Real.log_mul hlam.ne' (by positivity)]
    congr 1
    field_simp
  rw [h2] at h1
  linarith

/-- **For $d \ge 1$, $\lambda > 0$ and real symmetric positive semidefinite $d \times d$ matrices
$X_1, \dots, X_T$ with $\operatorname{tr} X_t \le 1$, indexed by a finite type with $d$ elements and
decidable equality, the matrices $M_t = \lambda I + \sum_{s \le t} X_s$, $0 \le t \le T$, satisfy
$\sum_{t=1}^T \operatorname{tr}(X_t M_{t-1}^{-1}) \le (1 + 1/\lambda) \log(\det M_T / \det M_0)$ and
$(1 + 1/\lambda) \log(\det M_T / \det M_0) \le (1 + 1/\lambda)\, d \log(1 + T / (d\lambda))$.** The
increments are numbered from $0$ here: the increment $X_t$ of the statement is the one at time
$t - 1$, and $M_t$ is the same matrix.

Source: A. Agarwal, S. Kakade, A. Krishnamurthy and W. Sun, *FLAMBE: Structural Complexity and
Representation Learning of Low Rank MDPs*, Advances in Neural Information Processing Systems 33
(NeurIPS 2020), arXiv:2006.10814v2, Appendix F, Lemma 26, there with $\log(1 + T/d)$, which agrees
with the bound here for $\lambda = 1$. The form for every $\lambda > 0$ and its proof are derived
here. -/
theorem sum_trace_mul_inv_le [Nonempty ι] {lam : ℝ} (hlam : 0 < lam)
    {X : ℕ → Matrix ι ι ℝ} {T : ℕ} (hX : ∀ t < T, (X t).PosSemidef)
    (htr : ∀ t < T, (X t).trace ≤ 1) :
    ∑ t ∈ range T, (X t * (regularizedGram lam X t)⁻¹).trace ≤
        (1 + 1 / lam) * Real.log ((regularizedGram lam X T).det / (regularizedGram lam X 0).det) ∧
      (1 + 1 / lam) * Real.log ((regularizedGram lam X T).det / (regularizedGram lam X 0).det) ≤
        (1 + 1 / lam) * (Fintype.card ι * Real.log (1 + T / (Fintype.card ι * lam))) :=
  ⟨sum_trace_mul_inv_le_mul_log_det_div hlam hX htr,
    mul_le_mul_of_nonneg_left (log_det_div_le hlam hX htr) (by positivity)⟩

/-- **For a real number $\lambda$, real vectors $a_0, a_1, \dots$ indexed by a finite type with
decidable equality and a time $t$, the sum $\lambda I + \sum_{s < t} a_s a_s^{\mathsf T}$ of the
outer products $a_s a_s^{\mathsf T}$ is the Gram matrix
$V_t = V_0 + \sum_{s < t} a_s a_s^{\mathsf T}$ of the actions with $V_0 = \lambda I$.**

Source: derived here. -/
theorem regularizedGram_vecMulVec (lam : ℝ) (a : ℕ → ι → ℝ) (t : ℕ) :
    regularizedGram lam (fun k => vecMulVec (a k) (a k)) t =
      Cslib.MachineLearning.LinearBandit.ellipticalGram (lam • 1) a t :=
  rfl

/-- **For $\lambda > 0$ and real vectors $a_0, a_1, \dots$ indexed by a finite type with decidable
equality, with $a_k^{\mathsf T} a_k \le 1$ for $k < n$, the Gram matrices
$V_k = \lambda I + \sum_{j < k} a_j a_j^{\mathsf T}$ satisfy
$\sum_{k < n} a_k^{\mathsf T} V_k^{-1} a_k \le (1 + 1/\lambda) \log(\det V_n / \det(\lambda I))$.**


Source: derived here by specializing the positive semidefinite increment bound to outer products. -/
theorem sum_ellipticalQuadratic_le {lam : ℝ} (hlam : 0 < lam) (a : ℕ → ι → ℝ) {n : ℕ}
    (ha : ∀ k < n, a k ⬝ᵥ a k ≤ 1) :
    ∑ k ∈ range n, Cslib.MachineLearning.LinearBandit.ellipticalQuadratic (lam • 1) a k ≤
      (1 + 1 / lam) * Real.log
        ((Cslib.MachineLearning.LinearBandit.ellipticalGram (lam • 1) a n).det /
          (lam • (1 : Matrix ι ι ℝ)).det) := by
  have hX : ∀ k < n, (vecMulVec (a k) (a k)).PosSemidef := fun k _ => by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star (a k)
  have htr : ∀ k < n, (vecMulVec (a k) (a k)).trace ≤ 1 := fun k hk => by
    rw [trace_vecMulVec]
    exact ha k hk
  have h := sum_trace_mul_inv_le_mul_log_det_div hlam hX htr
  simp only [regularizedGram_vecMulVec, Cslib.MachineLearning.LinearBandit.ellipticalGram_zero] at h
  refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_) h
  rw [Cslib.MachineLearning.LinearBandit.ellipticalQuadratic, vecMulVec_mul, trace_vecMulVec,
    dotProduct_mulVec, dotProduct_comm]

end CSLibExt.MachineLearning.LinearBandit.EllipticalPotentialPSD
