/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Tactic.Linarith

/-!
**Difference targets from apical feedback.** For a hidden state $x$, forward map $\beta$ and
feedback map $\gamma$, the hidden target for an output $y$ is $x+\gamma(y)-\gamma(\beta(x))$.
The first variation of the residual is $I-J_\beta J_\gamma$. Its Euclidean operator norm
is strictly below one if the largest eigenvalue of its Gram matrix is below one.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Eqs. 5–10 and 21–43;
Theorem 1)][guerguiev2017dendrites]
(not read; unverified). The local estimate and the biased Jacobian are derived here.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.ApicalTargets

open Matrix WithLp
open scoped Matrix.Norms.L2Operator Topology

private lemma gram_contraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {μ : ℝ} (hm : IsGreatest (spectrum ℝ (Aᵀ * A)) μ) (hlt : μ < 1) :
    ‖A‖ < 1 := by
  have hp := A.posSemidef_conjTranspose_mul_self
  rw [← A.conjTranspose_eq_transpose_of_trivial] at hm
  have hg : ‖Aᴴ * A‖ < 1 := by
    rw [← cfc_id ℝ (Aᴴ * A) hp.isHermitian.isSelfAdjoint]
    apply norm_cfc_lt zero_lt_one
    intro z hz
    obtain ⟨i, rfl⟩ := hp.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hz
    rw [id_eq, Real.norm_eq_abs, abs_of_nonneg (hp.eigenvalues_nonneg i)]
    exact (hm.2 (hp.isHermitian.eigenvalues_mem_spectrum_real i)).trans_lt hlt
  rw [A.l2_opNorm_conjTranspose_mul_self] at hg
  nlinarith

private lemma local_loss {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : E → E} {a : E} {D : E →L[ℝ] E} (hr : HasFDerivAt r D a) (h0 : r a = 0)
    (hD : ‖D‖ < 1) : ∃ δ > 0, ∀ y, ‖y - a‖ < δ →
      ‖r y‖ ^ 2 ≤ ‖y - a‖ ^ 2 ∧ (y - a ≠ 0 → ‖r y‖ ^ 2 < ‖y - a‖ ^ 2) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (hr.isLittleO.bound (half_pos (sub_pos.mpr hD)))
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hrem := hball (y := y) (dist_eq_norm y a ▸ hy)
  simp only [h0, sub_zero] at hrem
  by_cases he : y - a = 0
  · simp [sub_eq_zero.mp he, h0]
  · have hpos := norm_pos_iff.mpr he
    have hnorm : ‖r y‖ < ‖y - a‖ := calc
      ‖r y‖ ≤ ‖r y - D (y - a)‖ + ‖D (y - a)‖ := by
        simpa using norm_add_le (r y - D (y - a)) (D (y - a))
      _ ≤ (1 - ‖D‖) / 2 * ‖y - a‖ + ‖D‖ * ‖y - a‖ := add_le_add hrem (D.le_opNorm _)
      _ < ‖y - a‖ := by nlinarith [mul_pos (sub_pos.mpr hD) hpos]
    have hs := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hnorm
    exact ⟨hs.le, fun _ ↦ hs⟩

/-- **Output loss after a hidden target step.** Suppose $\beta$ at $x$ and $\gamma$ at $\beta(x)$
have Jacobians $B,G$. If the largest eigenvalue of $(I-BG)^\top(I-BG)$ is less than one,
then for all sufficiently close targets $y$ the updated squared Euclidean loss
$\|y-\beta(x+\gamma(y)-\gamma(\beta(x)))\|^2$ is at most $\|y-\beta(x)\|^2$,
strictly so unless $y=\beta(x)$.

Source: the ATLAS roadmap attributes the result to [J. Guerguiev, T. P. Lillicrap and
B. A. Richards, *Towards deep learning with segregated dendrites*
(Theorem 1)][guerguiev2017dendrites]
(not read; unverified). -/
theorem output_loss {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {β : EuclideanSpace ℝ m → EuclideanSpace ℝ n} {γ : EuclideanSpace ℝ n → EuclideanSpace ℝ m}
    {x : EuclideanSpace ℝ m} {B : Matrix n m ℝ} {G : Matrix m n ℝ} {μ : ℝ}
    (hβ : HasFDerivAt β (toEuclideanLin B).toContinuousLinearMap x)
    (hγ : HasFDerivAt γ (toEuclideanLin G).toContinuousLinearMap (β x))
    (hμ : IsGreatest (spectrum ℝ ((1 - B * G)ᵀ * (1 - B * G))) μ) (hlt : μ < 1) :
    ∃ δ > 0, ∀ y, ‖y - β x‖ < δ →
      ‖y - β (x + γ y - γ (β x))‖ ^ 2 ≤ ‖y - β x‖ ^ 2 ∧
        (y - β x ≠ 0 → ‖y - β (x + γ y - γ (β x))‖ ^ 2 < ‖y - β x‖ ^ 2) := by
  have htarget := (hγ.const_add x).sub_const (γ (β x))
  have hf : HasFDerivAt β (toEuclideanLin B).toContinuousLinearMap
      (x + γ (β x) - γ (β x)) := by simpa using hβ
  apply local_loss ((hasFDerivAt_id (β x)).sub (hf.comp (β x) htarget)) (by simp)
  convert gram_contraction (1 - B * G) hμ hlt using 1
  rw [l2_opNorm_def]
  congr 1
  apply ContinuousLinearMap.coe_injective
  change LinearMap.id - (toLpLin 2 2 B).comp (toLpLin 2 2 G) = toLpLin 2 2 (1 - B * G)
  rw [map_sub, toLpLin_one, toLpLin_mul 2 2 2]

/-- **Sigmoid rate or feedback map.** The layer with output scale $p$, gain $k$, weights $W$
 and bias $b$ sends $u$ to the vector with entries $p\sigma(k((Wu)_i+b_i))$. The forward map
 uses the maximal rate for $p$; feedback uses $p=k=1$ and $b=0$.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Theorem 1)][guerguiev2017dendrites]
(not read; unverified). -/
noncomputable def sigmoidLayer {m n : Type*} [Fintype m] (σ : ℝ → ℝ) (p k : ℝ)
    (W : Matrix n m ℝ) (b : n → ℝ) (u : EuclideanSpace ℝ m) : EuclideanSpace ℝ n :=
  toLp 2 fun i ↦ p * σ (k * ((W *ᵥ u) i + b i))

/-- **Layer Jacobian.** For $z_i=k((Wu)_i+b_i)$ the Jacobian entries are
$J_{ij}=pk\sigma'(z_i)W_{ij}$. The bias has no additive derivative, but enters $z_i$.
For the feedback layer the formula specializes to $\sigma'((Yu)_i)Y_{ij}$.

Source: derived here for the maps attributed by the ATLAS roadmap to
[J. Guerguiev, T. P. Lillicrap and B. A. Richards, *Towards deep learning with segregated
dendrites* (Theorem 1)][guerguiev2017dendrites] (not read; unverified). -/
noncomputable def layerJacobian {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (σ : ℝ → ℝ) (p k : ℝ)
    (W : Matrix n m ℝ) (b : n → ℝ) (u : EuclideanSpace ℝ m) : Matrix n m ℝ :=
  diagonal (fun i ↦ p * k * deriv σ (k * ((W *ᵥ u) i + b i))) * W

/-- **Exact derivative of a sigmoid layer.** For differentiable $\sigma$, the linear map
$h\mapsto Jh$ with $J_{ij}=pk\sigma'(k((Wu)_i+b_i))W_{ij}$ is the Fréchet derivative of
$u\mapsto p\sigma(k(Wu+b))$; both formulas apply componentwise.

Source: derived here for the maps attributed by the ATLAS roadmap to
[J. Guerguiev, T. P. Lillicrap and B. A. Richards, *Towards deep learning with segregated
dendrites* (Theorem 1)][guerguiev2017dendrites] (not read; unverified). -/
theorem hasFDerivAt_layer {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p k : ℝ) (W : Matrix n m ℝ) (b : n → ℝ)
    (u : EuclideanSpace ℝ m) : HasFDerivAt (sigmoidLayer σ p k W b)
      (toEuclideanLin (layerJacobian σ p k W b u)).toContinuousLinearMap u := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).comp_hasFDerivAt_iff.mp
  apply hasFDerivAt_pi'.mpr
  intro i
  have hrow := ((EuclideanSpace.proj i).comp (toEuclideanLin W).toContinuousLinearMap).hasFDerivAt
    (x := u)
  have hz := (hrow.add_const (b i)).const_mul k
  convert ((hσ _).hasDerivAt.comp_hasFDerivAt u hz).const_mul p using 1
  · rfl
  ext h
  change (∑ j, layerJacobian σ p k W b u i j * h j) =
    p * (deriv σ (k * ((W *ᵥ u) i + b i)) * (k * (∑ j, W i j * h j)))
  simp only [layerJacobian, diagonal_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Local improvement for the two explicit layers.** Put $\beta(u)=p\sigma(k(Wu+b))$ and
$\gamma(v)=\sigma(Yv)$, with the entrywise derivatives given above. If the largest eigenvalue
of $(I-J_\beta J_\gamma)^\top(I-J_\beta J_\gamma)$ is below one, write
$e=\phi^{1*}-\beta(x)$ and $\tilde\phi^{0*}=x+\gamma(\phi^{1*})-\gamma(\beta(x))$.
For all sufficiently small errors, $\|\phi^{1*}-\beta(\tilde\phi^{0*})\|_2^2\le\|e\|_2^2$,
with strict inequality whenever $e\ne0$.

Source: the ATLAS roadmap credits [J. Guerguiev, T. P. Lillicrap and B. A. Richards,
*Towards deep learning with segregated dendrites* (Theorem 1)][guerguiev2017dendrites]
(not read; unverified). -/
theorem sigmoid_output_loss {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) (p k : ℝ) (W : Matrix n m ℝ) (Y : Matrix m n ℝ)
    (b : n → ℝ) (x : EuclideanSpace ℝ m) {μ : ℝ}
    (hμ : IsGreatest (spectrum ℝ
      ((1 - layerJacobian σ p k W b x * layerJacobian σ 1 1 Y 0 (sigmoidLayer σ p k W b x))ᵀ *
       (1 - layerJacobian σ p k W b x * layerJacobian σ 1 1 Y 0 (sigmoidLayer σ p k W b x)))) μ)
    (hlt : μ < 1) : ∃ δ > 0, ∀ y, ‖y - sigmoidLayer σ p k W b x‖ < δ →
      ‖y - sigmoidLayer σ p k W b
        (x + sigmoidLayer σ 1 1 Y 0 y - sigmoidLayer σ 1 1 Y 0 (sigmoidLayer σ p k W b x))‖ ^ 2 ≤
          ‖y - sigmoidLayer σ p k W b x‖ ^ 2 ∧
        (y - sigmoidLayer σ p k W b x ≠ 0 → ‖y - sigmoidLayer σ p k W b
          (x + sigmoidLayer σ 1 1 Y 0 y - sigmoidLayer σ 1 1 Y 0 (sigmoidLayer σ p k W b x))‖ ^ 2 <
            ‖y - sigmoidLayer σ p k W b x‖ ^ 2) :=
  output_loss (hasFDerivAt_layer hσ p k W b x) (hasFDerivAt_layer hσ 1 1 Y 0 _) hμ hlt

-- The unfolding equation describes the same matrix as its definition.
attribute [inherit_doc layerJacobian] layerJacobian.eq_1

end Domains.Biology.Neuroscience.ApicalTargets
