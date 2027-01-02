/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Probability.BrownianQuadraticVariation
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import MathlibExt.Analysis.Fourier.AddCircle.IntegrableUniqueness
import Mathlib.Tactic

/-! **Information partial directed coherence and directed transfer.** In spectral Hilbert space,
Fourier characters realize integer time shifts. Orthogonalizing against all shifts of the other
channels yields the inverse partial spectrum and both directed coherence identities. Innovation
covariance may be complex Hermitian; real symmetric covariance recovers the row formula for
real signals. Spectral identities hold almost everywhere:
$S_{\eta_j\eta_j}=1/(S_x^{-1})_{jj}$, $\iota\pi_{ij}=C_{w_i\eta_j}$ and
$\iota\gamma_{ij}=C_{x_i\zeta_j}$. The information-rate corollaries use the Gaussian
Gelfand–Yaglom identity as a hypothesis for normalized finite-block KL divergences.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2, Lemma 1, Theorems 1–3 and Corollaries 1–2;
not read; unverified)][takahashi2010frequency]. -/

@[expose] public section

open MeasureTheory Submodule Filter Matrix
open AddCircle (haarAddCircle)
open scoped ComplexInnerProductSpace ComplexOrder Topology

namespace Domains.Biology.Neuroscience.InformationDirectedCoherence
noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {T : ℝ} [Fact (0 < T)]

/-- **Spectral signal space.** For frequency period $T>0$, the spectral signal space is
$L^2(\mathbb R/T\mathbb Z,m;E)$, with normalized Haar measure $m$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read; unverified)][takahashi2010frequency]. -/
abbrev Signal (E : Type*) [NormedAddCommGroup E] (T : ℝ) [Fact (0 < T)] :=
  Lp E 2 (haarAddCircle (T := T))

/-- **Time shift in spectral coordinates.** A shift by $m\in\mathbb Z$ acts by
$(U_mf)(\omega)=e^{2\pi i m\omega/T}f(\omega)$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read; unverified)][takahashi2010frequency]. -/
noncomputable def timeShift (f : Signal E T) (m : ℤ) : Signal E T :=
  (by
    apply (Lp.memLp f).of_le
    · exact (AddCircle.fourier m).continuous.aestronglyMeasurable.smul (Lp.aestronglyMeasurable f)
    · exact .of_forall fun ω => by simp [norm_smul, fourier_apply, Circle.norm_coe] :
    MemLp (fun ω => AddCircle.fourier m ω • f ω) 2 haarAddCircle).toLp _

private lemma shifted_ae (v : Signal E T) (m : ℤ) :
    ⇑(timeShift v m) =ᵐ[haarAddCircle] fun ω => AddCircle.fourier m ω • v ω := MemLp.coeFn_toLp _

/-- **Two-sided linear prediction space.** For channel $j$ the conditioning space is
$V_j=\overline{\operatorname{span}}\{U_m x_k:k\ne j,\ m\in\mathbb Z\}$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Lemma 1; not read;
unverified)][takahashi2010frequency]. -/
noncomputable abbrev otherChannelSpan {n : Type*} (v : n → Signal E T) (j : n) :=
  (span ℂ (Set.range fun p : {k // k ≠ j} × ℤ => timeShift (v p.1) p.2)).topologicalClosure

private lemma point_orth_of_orth {n : Type*} (v : n → Signal E T) (j : n)
    {u : Signal E T} (hu : u ∈ (otherChannelSpan v j)ᗮ) (k : n) (hk : k ≠ j) :
    ∀ᵐ ω ∂haarAddCircle, ⟪v k ω, u ω⟫ = 0 := by
  apply AddCircle.ae_eq_zero_of_integrable_of_fourierCoeff_zero (L2.integrable_inner _ _)
  intro m
  have hmem : timeShift (v k) m ∈ otherChannelSpan v j :=
    (Submodule.le_topologicalClosure _) (subset_span ⟨(⟨k, hk⟩, m), rfl⟩)
  have hzero := hu _ hmem
  rw [← hzero, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shifted_ae (v k) m] with ω hω
  change _ = ⟪timeShift (v k) m ω, u ω⟫
  rw [hω, inner_smul_left, fourier_neg]
  rfl

private def fiberSpan {n : Type*} (v : n → Signal E T) (j : n) (ω : AddCircle T) :=
  (span ℂ (Set.range fun k : {k // k ≠ j} => v k ω)).topologicalClosure

private def inFiber {n : Type*} (v : n → Signal E T) (j : n) : Submodule ℂ (Signal E T) where
  carrier := {f | ∀ᵐ ω ∂haarAddCircle, f ω ∈ fiberSpan v j ω}
  zero_mem' := (Lp.coeFn_zero E 2 haarAddCircle).mono fun ω h => h ▸ (fiberSpan v j ω).zero_mem
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, Lp.coeFn_add f g] with ω h₁ h₂ he
    rw [he]
    exact add_mem h₁ h₂
  smul_mem' c f hf := by
    filter_upwards [hf, Lp.coeFn_smul c f] with ω h₁ he
    rw [he]
    exact (fiberSpan v j ω).smul_mem c h₁

private theorem fiber_closed {n : Type*} (v : n → Signal E T) (j : n) :
    IsClosed ((inFiber v j : Submodule ℂ (Signal E T)) : Set (Signal E T)) := by
  apply IsSeqClosed.isClosed
  intro f g hf hg
  obtain ⟨u, -, hu⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have hall : ∀ᵐ ω ∂haarAddCircle, ∀ m : ℕ, f (u m) ω ∈ fiberSpan v j ω :=
    ae_all_iff.mpr fun m => hf (u m)
  filter_upwards [hall, hu] with ω h₁ h₂
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto h₂ (.of_forall h₁)

private lemma span_le_fiber {n : Type*} (v : n → Signal E T) (j : n) :
    otherChannelSpan v j ≤ inFiber v j := by
  apply Submodule.topologicalClosure_minimal _ _ (fiber_closed v j)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨k, hk⟩, m⟩, rfl⟩
  filter_upwards [shifted_ae (v k) m] with ω he
  rw [he]
  exact (fiberSpan v j ω).smul_mem _ ((Submodule.le_topologicalClosure _)
    (subset_span ⟨⟨k, hk⟩, rfl⟩))

/-- **Partialized process.** In spectral coordinates the two-sided orthogonal residual is
$\eta_j=x_j-P_{V_j}x_j$, with $V_j$ spanned by all integer shifts of the other channels.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Lemma 1; not read;
unverified)][takahashi2010frequency]. -/
noncomputable def partializedProcess {n : Type*} [CompleteSpace E] (v : n → Signal E T) (j : n) :=
  v j - (otherChannelSpan v j).starProjection (v j)

private lemma resid_fiber {n : Type*} [Countable n] [CompleteSpace E] (v : n → Signal E T) (j : n) :
    ∀ᵐ ω ∂haarAddCircle,
      (v j ω - partializedProcess v j ω ∈ fiberSpan v j ω) ∧
      (∀ k, k ≠ j → ⟪v k ω, partializedProcess v j ω⟫ = 0) := by
  have hp : (otherChannelSpan v j).starProjection (v j) ∈ otherChannelSpan v j :=
    Submodule.starProjection_apply_mem _ _
  have hr : partializedProcess v j ∈ (otherChannelSpan v j)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal _
  have hall : ∀ᵐ ω ∂haarAddCircle, ∀ k : {k // k ≠ j}, ⟪v k ω, partializedProcess v j ω⟫ = 0 :=
    ae_all_iff.mpr fun k => point_orth_of_orth v j hr k.1 k.2
  filter_upwards [span_le_fiber v j hp, hall,
    Lp.coeFn_sub (v j) ((otherChannelSpan v j).starProjection (v j))] with ω hf ho he
  refine ⟨?_, fun k hk => ho ⟨k, hk⟩⟩
  delta partializedProcess
  rw [he, Pi.sub_apply, sub_sub_cancel]
  exact hf

end

section

variable {E n : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype n]

/-- **Cross-spectrum in spectral coordinates.** The entry $S_{ij}=\langle v_j,v_i\rangle$
uses an inner product linear in the second argument. Thus $S_{ii}=\lVert v_i\rVert^2$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read; unverified)][takahashi2010frequency]. -/
def spectrum (v : n → E) : Matrix n n ℂ := of fun i j => ⟪v j, v i⟫
/-- **Linear mixing of channels.** A matrix $M$ acts on a family of Hilbert-space vectors
by $(Mv)_i=\sum_k M_{ik}v_k$. The same formula describes filtering at each frequency.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read; unverified)][takahashi2010frequency]. -/
def mix (M : Matrix n n ℂ) (v : n → E) (i : n) := ∑ k, M i k • v k
private noncomputable abbrev off (v : n → E) (j : n) :=
  (span ℂ (Set.range fun k : {k // k ≠ j} => v k)).topologicalClosure

private lemma prod_inner (M : Matrix n n ℂ) (v : n → E) (i j : n) :
    ⟪v j, mix M v i⟫ = (M * spectrum v) i j := by
  delta mix spectrum
  simp [inner_sum, inner_smul_right, Matrix.mul_apply]

private lemma mix_diag_one (M : Matrix n n ℂ) (v : n → E) (j : n) (h : M j j = 1) :
    v j - mix M v j ∈ off v j := by
  classical
  delta mix
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), h, one_smul,
    sub_add_cancel_right]
  apply neg_mem
  apply Submodule.sum_mem
  intro k hk
  exact (off v j).smul_mem _ ((Submodule.le_topologicalClosure _)
    (subset_span ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, rfl⟩))

omit [Fintype n] in
private lemma orth_of_cross_zero (v : n → E) (j : n) (r : E)
    (h : ∀ k, k ≠ j → ⟪v k, r⟫ = 0) : r ∈ (off v j)ᗮ := by
  rw [off, Submodule.orthogonal_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact inner_eq_zero_symm.mpr (h k k.2)
  | zero => exact inner_zero_right _
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx => rw [inner_smul_right, hx, mul_zero]

private lemma identify (v : n → E) (j : n) (r : E) (M : Matrix n n ℂ)
    (hdiag : M j j = 1) (hn : ∀ k, k ≠ j → (M * spectrum v) j k = 0)
    (hp : v j - r ∈ off v j) (ho : ∀ k, k ≠ j → ⟪v k, r⟫ = 0) : r = mix M v j := by
  have hc := mix_diag_one M v j hdiag
  have hm := orth_of_cross_zero v j (mix M v j) (fun k hk => (prod_inner M v j k).trans (hn k hk))
  have hs : r - mix M v j ∈ off v j := by
    convert (off v j).sub_mem hc hp using 1
    abel
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp (off v j).orthogonal_disjoint _ hs
    ((off v j)ᗮ.sub_mem (orth_of_cross_zero v j r ho) hm))

private lemma gram_mix (M : Matrix n n ℂ) (v : n → E) :
    spectrum (mix M v) = M * spectrum v * Mᴴ := by
  ext i j
  change ⟪∑ k, M j k • v k, mix M v i⟫ = _
  simp only [sum_inner, inner_smul_left, prod_inner, Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm]
  rfl

end

section

variable {n : Type*} [Fintype n] [DecidableEq n]

private noncomputable def power (S : Matrix n n ℂ) (i : n) : ℂ := (S⁻¹ i i)⁻¹
private noncomputable def filterMatrix (S : Matrix n n ℂ) : Matrix n n ℂ :=
  diagonal (power S) * S⁻¹

private lemma unit_diagonal {S : Matrix n n ℂ} (hS : S.PosDef) (i : n) :
    filterMatrix S i i = 1 := by
  simp [filterMatrix, power, Matrix.diagonal_mul, (hS.inv.diag_pos (i := i)).ne']

private lemma right_normal {S : Matrix n n ℂ} (hS : S.PosDef) :
    filterMatrix S * S = diagonal (power S) := by
  rw [filterMatrix, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (S.isUnit_iff_isUnit_det.mp hS.isUnit),
    Matrix.mul_one]

private lemma left_normal {S : Matrix n n ℂ} (hS : S.PosDef) :
    S * (filterMatrix S)ᴴ = diagonal (power S) := by
  have hd : (diagonal (power S)).IsHermitian := by
    refine Matrix.isHermitian_diagonal_iff.mpr fun i => ?_
    change star ((S⁻¹ i i)⁻¹) = (S⁻¹ i i)⁻¹
    rw [star_inv₀, hS.inv.isHermitian.apply i i]
  simpa only [Matrix.conjTranspose_mul, hS.isHermitian.eq, hd.eq] using
    congrArg Matrix.conjTranspose (right_normal hS)

private theorem residual_spectrum {S : Matrix n n ℂ} (hS : S.PosDef) (i : n) :
    (filterMatrix S * S * (filterMatrix S)ᴴ) i i = power S i ∧ 0 < power S i := by
  constructor
  · rw [right_normal hS, Matrix.diagonal_mul, Matrix.conjTranspose_apply, unit_diagonal hS,
      star_one, mul_one]
  · exact inv_pos.mpr hS.inv.diag_pos

private theorem factorization {S W H A : Matrix n n ℂ} (hs : S = H * W * Hᴴ) (hah : A * H = 1) :
    S⁻¹ = Aᴴ * W⁻¹ * A := by
  rw [hs, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.conjTranspose_nonsing_inv,
    Matrix.inv_eq_left_inv hah, Matrix.mul_assoc]

end

variable {n E : Type*} [Fintype n] [DecidableEq n]
variable [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {T : ℝ} [Fact (0 < T)]

omit [CompleteSpace E] in
private lemma filter_identify (v : n → E) (h : (spectrum v).PosDef) (j : n) (u : E)
    (hp : v j - u ∈ off v j) (ho : ∀ k, k ≠ j → ⟪v k, u⟫ = 0) :
    u = mix (filterMatrix (spectrum v)) v j := by
  apply identify v j u _ (unit_diagonal h j) _ hp ho
  intro k hk
  rw [right_normal h, Matrix.diagonal_apply_ne _ hk.symm]

private lemma resid_as_filter (v : n → Signal E T) (j : n)
    (hs : ∀ᵐ ω ∂haarAddCircle, (spectrum (fun k => v k ω)).PosDef) :
    ∀ᵐ ω ∂haarAddCircle, partializedProcess v j ω =
      mix (filterMatrix (spectrum (fun k => v k ω))) (fun k => v k ω) j := by
  filter_upwards [resid_fiber v j, hs] with ω hf hω
  exact filter_identify _ hω j _ hf.1 hf.2

/-- **Partialized innovation.** The instantaneous residual is
$\zeta_j=w_j-P_{\overline{\mathrm{span}}\{w_k:k\ne j\}}w_j$. The innovations have constant
spectral representatives; the projection uses linear predictors, not arbitrary measurable ones.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Theorem 2; not read;
unverified)][takahashi2010frequency]. -/
def partializedInnovation (w : n → E) (j : n) :=
  w j - (span ℂ (Set.range fun k : {k // k ≠ j} => w k)).topologicalClosure.starProjection (w j)

private lemma instant_filter (w : n → E) (h : (spectrum w).PosDef) (j : n) :
    partializedInnovation w j = mix (filterMatrix (spectrum w)) w j := by
  apply filter_identify _ h
  · delta partializedInnovation
    simp
  · intro k hk
    exact (Submodule.sub_starProjection_mem_orthogonal (w j)) _
      ((Submodule.le_topologicalClosure _) (subset_span ⟨⟨k, hk⟩, rfl⟩))

section
omit [CompleteSpace E]

omit [DecidableEq n] in
private lemma cross_mix (B D : Matrix n n ℂ) (v : n → E) (i j : n) :
    ⟪mix D v j, mix B v i⟫ = (B * spectrum v * Dᴴ) i j := by
  change ⟪∑ k, D j k • v k, mix B v i⟫ = _
  simp only [sum_inner, inner_smul_left, prod_inner, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

omit [DecidableEq n] in
private lemma mix_comp (B D : Matrix n n ℂ) (w : n → E) :
    mix B (mix D w) = mix (B * D) w := by
  funext i
  delta mix
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]

private lemma mix_one (v : n → E) : mix (1 : Matrix n n ℂ) v = v := by
  funext i
  delta mix
  simp [Matrix.one_apply, ite_smul]

/-- **Complex coherence.** For spectral vectors $u,v$ with positive powers,
$C_{uv}=\langle v,u\rangle/(\lVert u\rVert\,\lVert v\rVert)$. The formula returns zero on
a zero denominator; such a value is not a coherence of positive-power channels.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read; unverified)][takahashi2010frequency]. -/
def coherence (u v : E) : ℂ := ⟪v, u⟫ / ((‖u‖ * ‖v‖ : ℝ) : ℂ)

/-- **Coherence has modulus at most one.** For any spectral vectors $u,v$,
$|C_{uv}|\le1$ by Cauchy–Schwarz, including the zero-power extension.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Theorems 1–2; not read;
unverified)][takahashi2010frequency]. -/
lemma norm_coherence_le_one (u v : E) : ‖coherence u v‖ ≤ 1 := by
  by_cases h : ‖u‖ * ‖v‖ = 0
  · delta coherence
    simp [h]
  · have hpos : 0 < ‖u‖ * ‖v‖ := lt_of_le_of_ne (by positivity) (Ne.symm h)
    delta coherence
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      div_le_one hpos, mul_comm]
    exact norm_inner_le_norm _ _

/-- **Information partial directed coherence.** From $j$ to $i$ the complex coefficient is
$\iota\pi_{ij}=A_{ij}/(\sqrt{W_{ii}}\sqrt{(A^H W^{-1}A)_{jj}})$, for the autoregressive
frequency response $A$ and positive-definite innovation covariance $W$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2, Theorem 1; not read;
unverified)][takahashi2010frequency]. -/
def informationPDC (A W : Matrix n n ℂ) (i j : n) :=
  A i j / (Real.sqrt (W i i).re : ℂ) / (Real.sqrt ((Aᴴ * W⁻¹ * A) j j).re : ℂ)

/-- **Information directed transfer function.** From $j$ to $i$ use
$\iota\gamma_{ij}=H_{ij}\sqrt{1/(W^{-1})_{jj}}/\sqrt{(HWH^H)_{ii}}$, for transfer matrix
$H$ and positive-definite innovation covariance $W$. The target power is indexed by $i$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2, Theorem 2; not read;
unverified)][takahashi2010frequency]. -/
def informationDTF (H W : Matrix n n ℂ) (i j : n) :=
  H i j * (Real.sqrt (W⁻¹ j j).re⁻¹ : ℂ) / (Real.sqrt ((H * W * Hᴴ) i i).re : ℂ)

private lemma mix_power (v : n → E) (h : (spectrum v).PosDef) (j : n) :
    ((‖mix (filterMatrix (spectrum v)) v j‖ ^ 2 : ℝ) : ℂ) = power (spectrum v) j := by
  calc
    _ = ⟪mix (filterMatrix (spectrum v)) v j, mix (filterMatrix (spectrum v)) v j⟫ := by simp
    _ = _ := (cross_mix _ _ _ j j).trans (residual_spectrum h j).1

omit [Fintype n] [DecidableEq n] in
private lemma diag_real {S : Matrix n n ℂ} (hS : S.PosDef) (j : n) :
    ((S j j).re : ℂ) = S j j := by
  apply Complex.ext
  · rfl
  · exact (Complex.pos_iff.mp (hS.diag_pos (i := j))).2

private lemma norm_mix (v : n → E) (h : (spectrum v).PosDef) (j : n) :
    ‖mix (filterMatrix (spectrum v)) v j‖ = (Real.sqrt (((spectrum v)⁻¹ j j).re))⁻¹ := by
  have he := congrArg Complex.re (mix_power v h j)
  unfold power at he
  rw [← diag_real h.inv j, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_re] at he
  simpa [Real.sqrt_inv] using congrArg Real.sqrt he

omit [Fintype n] [DecidableEq n] in
private lemma norm_channel (v : n → E) (j : n) : ‖v j‖ = Real.sqrt ((spectrum v) j j).re := by
  delta spectrum
  simp [← Complex.ofReal_pow]

private lemma normalize_filter (v : n → E) (h : (spectrum v).PosDef) (u : n → E)
    (B : Matrix n n ℂ) (hu : u = mix B v) (i j : n) :
    coherence (u i) (mix (filterMatrix (spectrum v)) v j) =
      B i j / (‖u i‖ : ℂ) / (Real.sqrt (((spectrum v)⁻¹ j j).re) : ℂ) := by
  have hc : ⟪mix (filterMatrix (spectrum v)) v j, u i⟫ = B i j * power (spectrum v) j := by
    rw [hu, cross_mix, Matrix.mul_assoc, left_normal h, Matrix.mul_diagonal]
  have hpos := (Complex.pos_iff.mp (h.inv.diag_pos (i := j))).1
  have hs : (Real.sqrt (((spectrum v)⁻¹ j j).re) : ℂ) ^ 2 = (((spectrum v)⁻¹ j j).re : ℂ) := by
    exact_mod_cast Real.sq_sqrt (le_of_lt hpos)
  have hpow : power (spectrum v) j = (((Real.sqrt (((spectrum v)⁻¹ j j).re) : ℂ)) ^ 2)⁻¹ := by
    rw [hs, diag_real h.inv j, power]
  delta coherence
  rw [hc, hpow, norm_mix _ h, Complex.ofReal_mul, Complex.ofReal_inv]
  generalize (Real.sqrt (((spectrum v)⁻¹ j j).re) : ℂ) = t
  generalize (‖u i‖ : ℂ) = s
  by_cases ht : t = 0
  · simp [ht]
  by_cases hsz : s = 0
  · simp [hsz]
  field_simp

end

/-- **Directed measures are coherences of linear residuals.** Let the innovation family have
positive-definite Gram matrix $W$. Suppose the spectral
representatives satisfy $x(\omega)=H(\omega)w$ and $A(\omega)H(\omega)=I$ almost everywhere.
For channels $i,j$, almost everywhere $\iota\pi_{ij}=C_{w_i\eta_j}$,
$\iota\gamma_{ij}=C_{x_i\zeta_j}$ and $S_{\eta_j\eta_j}=1/(S_x^{-1})_{jj}$.
The residual $\eta_j$ removes every integer lag of every other channel.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Lemma 1 and Theorems 1–2; not read;
unverified)][takahashi2010frequency]. -/
theorem directedMeasures_eq_coherence (w : n → E) (v : n → Signal E T)
    (A H : AddCircle T → Matrix n n ℂ) (hw : (spectrum w).PosDef)
    (hah : ∀ᵐ ω ∂haarAddCircle, A ω * H ω = 1)
    (hv : ∀ᵐ ω ∂haarAddCircle, (fun k => v k ω) = mix (H ω) w) (i j : n) :
    ∀ᵐ ω ∂haarAddCircle,
      informationPDC (A ω) (spectrum w) i j = coherence (w i) (partializedProcess v j ω) ∧
      informationDTF (H ω) (spectrum w) i j = coherence (v i ω) (partializedInnovation w j) ∧
      ((‖partializedProcess v j ω‖ ^ 2 : ℝ) : ℂ) = ((spectrum (fun k => v k ω))⁻¹ j j)⁻¹ := by
  have hs : ∀ᵐ ω ∂haarAddCircle, (spectrum (fun k => v k ω)).PosDef := by
    filter_upwards [hv, hah] with ω he ha
    rw [he, gram_mix]
    apply hw.mul_mul_conjTranspose_same
    apply Matrix.vecMul_injective_of_isUnit
    exact (H ω).isUnit_iff_isUnit_det.mpr (Matrix.isUnit_det_of_left_inverse ha)
  filter_upwards [hs, hv, hah, resid_as_filter v j hs] with ω h he ha hr
  have hx : spectrum (fun k => v k ω) = H ω * spectrum w * (H ω)ᴴ := by rw [he, gram_mix]
  have hp := factorization hx ha
  have hu : w = mix (A ω) (fun k => v k ω) := by rw [he, mix_comp, ha, mix_one]
  have hπ := normalize_filter (fun k => v k ω) h w _ hu i j
  have hγ := normalize_filter w hw (fun k => v k ω) _ he i j
  rw [hr, instant_filter w hw]
  refine ⟨?_, ?_, mix_power _ h j⟩
  · rw [hπ, hp, norm_channel w i]
    rfl
  · delta informationDTF
    rw [hγ, ← hx, ← norm_channel (fun k => v k ω) i, Real.sqrt_inv]
    push_cast
    ring

/-- **Innovation residual variance.** For a family with positive-definite Gram
matrix $W$, the squared length of its instantaneous residual is $1/(W^{-1})_{jj}>0$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Lemma 1 and Theorem 2; not read;
unverified)][takahashi2010frequency]. -/
theorem partializedInnovation_variance (w : n → E) (hw : (spectrum w).PosDef) (j : n) :
    ((‖partializedInnovation w j‖ ^ 2 : ℝ) : ℂ) = ((spectrum w)⁻¹ j j)⁻¹ ∧
      0 < ((spectrum w)⁻¹ j j)⁻¹ := by
  rw [instant_filter w hw]
  exact ⟨mix_power w hw j, inv_pos.mpr hw.inv.diag_pos⟩

/-- **Column and row normalization.** The column form is $(A^HW^{-1}A)_{jj}=
a_j^HW^{-1}a_j$. For $h_i$ the transpose of row $i$, $(HWH^H)_{ii}=h_i^HW^{\mathsf T}h_i$.
If $W$ is symmetric, in particular for real innovation covariance, this is $h_i^HWh_i$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2 and Theorem 2; not read;
unverified)][takahashi2010frequency]. -/
theorem directedMeasures_normalizers (A H W : Matrix n n ℂ) (i j : n) :
    (Aᴴ * W⁻¹ * A) j j = star (A.col j) ⬝ᵥ (W⁻¹ *ᵥ A.col j) ∧
    (H * W * Hᴴ) i i = star (H i) ⬝ᵥ (Wᵀ *ᵥ H i) ∧
    (Wᵀ = W → (H * W * Hᴴ) i i = star (H i) ⬝ᵥ (W *ᵥ H i)) := by
  have hrow : (H * W * Hᴴ) i i = star (H i) ⬝ᵥ (Wᵀ *ᵥ H i) := by
    rw [Matrix.dotProduct_transpose_mulVec, Matrix.dotProduct_mulVec]
    rfl
  refine ⟨?_, hrow, fun ht => by simpa only [ht] using hrow⟩
  rw [Matrix.dotProduct_mulVec]
  rfl

/-- **Identity innovation covariance.** At $W=I$, the information measures reduce
to classical column-normalized PDC $A_{ij}/\sqrt{\sum_k|A_{kj}|^2}$ and row-normalized DTF
$H_{ij}/\sqrt{\sum_k|H_{ik}|^2}$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read; unverified)][takahashi2010frequency]. -/
theorem directedMeasures_identityCovariance (A H : Matrix n n ℂ) (i j : n) :
    informationPDC A 1 i j = A i j / (Real.sqrt (∑ k, Complex.normSq (A k j)) : ℂ) ∧
    informationDTF H 1 i j = H i j / (Real.sqrt (∑ k, Complex.normSq (H i k)) : ℂ) := by
  delta informationPDC informationDTF
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Complex.normSq_apply]

/-- **Angular frequency period.** Angular frequency is measured in radians per sample,
so the frequency circle has period $T=2\pi$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read; unverified)][takahashi2010frequency]. -/
noncomputable abbrev angularPeriod := 2 * Real.pi
/-- **Positivity of the angular period.** The period $T=2\pi$ is strictly positive.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read; unverified)][takahashi2010frequency]. -/
instance instFactPositiveAngularPeriod : Fact (0 < angularPeriod) :=
  ⟨mul_pos (by norm_num) Real.pi_pos⟩

open scoped ENNReal

/-- **Gaussian spectral information density.** For $|z|<1$ the nonnegative
density is $-\log(1-|z|^2)$, with value $+\infty$ for $|z|=1$. No value outside
the coherence disk is used in the Gaussian formula.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Theorem 3; not read;
unverified)][takahashi2010frequency]. -/
def informationDensity (z : ℂ) : ℝ≥0∞ :=
  if ‖z‖ = 1 then ⊤ else ENNReal.ofReal (-Real.log (1 - ‖z‖ ^ 2))

/-- **Gelfand–Yaglom spectral integral.** For a coherence $C$, the nonnegative
extended integral is $-(4\pi)^{-1}\int_{-\pi}^{\pi}\log(1-|C(\omega)|^2)\,d\omega$.
Unit coherence on a positive-measure set gives infinite spectral information.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Theorem 3; not read;
unverified)][takahashi2010frequency]. -/
def spectralIntegral (C : AddCircle angularPeriod → ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / (4 * Real.pi)) *
    ∫⁻ t in Set.Ioc (-Real.pi) Real.pi, informationDensity (C t)

private lemma integral_congr {C D : AddCircle angularPeriod → ℂ} (h : C =ᵐ[haarAddCircle] D) :
    spectralIntegral C = spectralIntegral D := by
  have hv : C =ᵐ[volume] D := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]
    exact Measure.ae_smul_measure h _
  have he :=
    (AddCircle.measurePreserving_mk angularPeriod (-Real.pi)).quasiMeasurePreserving.ae_eq_comp hv
  have hend : -Real.pi + angularPeriod = Real.pi := by unfold angularPeriod; ring
  rw [hend] at he
  unfold spectralIntegral
  exact congrArg _ (lintegral_congr_ae (he.mono fun t ht => congrArg informationDensity ht))

/-- **Substitution in the two Gaussian rate integrals.** Under $AH=I$, $x=Hw$ almost everywhere,
and positive-definite innovation covariance,
replacing $C_{w_i\eta_j}$ by $\iota\pi_{ij}$ and $C_{x_i\zeta_j}$ by $\iota\gamma_{ij}$
in the spectral integral preserves its value, including infinity. This is the substitution in
the corollaries; it does not by itself identify a block-information limit.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Corollaries 1–2; not read;
unverified)][takahashi2010frequency]. -/
theorem gaussianSpectralIntegral_substitutions (w : n → E) (v : n → Signal E angularPeriod)
    (A H : AddCircle angularPeriod → Matrix n n ℂ) (hw : (spectrum w).PosDef)
    (hah : ∀ᵐ ω ∂haarAddCircle, A ω * H ω = 1)
    (hv : ∀ᵐ ω ∂haarAddCircle, (fun k => v k ω) = mix (H ω) w) (i j : n) :
    spectralIntegral (fun ω => coherence (w i) (partializedProcess v j ω)) =
        spectralIntegral (fun ω => informationPDC (A ω) (spectrum w) i j) ∧
      spectralIntegral (fun ω => coherence (v i ω) (partializedInnovation w j)) =
        spectralIntegral (fun ω => informationDTF (H ω) (spectrum w) i j) := by
  have he := directedMeasures_eq_coherence w v A H hw hah hv i j
  exact ⟨integral_congr (he.mono fun ω h => h.1.symm),
    integral_congr (he.mono fun ω h => h.2.1.symm)⟩

/-- **Bounds and autoregressive expression for the residual spectrum.** Under $AH=I$ and
$x=Hw$ with $W\succ0$, almost everywhere the directed moduli are at most one and
$S_{\eta_j\eta_j}=1/(A^H W^{-1}A)_{jj}$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Lemma 1 and Theorems 1–2; not read;
unverified)][takahashi2010frequency]. -/
theorem bounds_and_partialSpectrum (w : n → E) (v : n → Signal E T)
    (A H : AddCircle T → Matrix n n ℂ) (hw : (spectrum w).PosDef)
    (ha : ∀ᵐ ω ∂haarAddCircle, A ω * H ω = 1)
    (hx : ∀ᵐ ω ∂haarAddCircle, (fun k => v k ω) = mix (H ω) w) (i j : n) :
    ∀ᵐ ω ∂haarAddCircle, ‖informationPDC (A ω) (spectrum w) i j‖ ≤ 1 ∧
      ‖informationDTF (H ω) (spectrum w) i j‖ ≤ 1 ∧
      ((‖partializedProcess v j ω‖ ^ 2 : ℝ) : ℂ) = (((A ω)ᴴ * (spectrum w)⁻¹ * A ω) j j)⁻¹ := by
  filter_upwards [ha, hx, directedMeasures_eq_coherence w v A H hw ha hx i j] with ω hA hH he
  have hs : spectrum (fun k => v k ω) = H ω * spectrum w * (H ω)ᴴ := by rw [hH, gram_mix]
  exact ⟨he.1 ▸ norm_coherence_le_one _ _, he.2.1 ▸ norm_coherence_le_one _ _,
    (factorization hs hA) ▸ he.2.2⟩

open ProbabilityTheory

/-- **Real Gaussian block law.** The length-$m=N+1$ joint law of two centered Gaussian
channels is $\mathcal N(0,K_m)$, with covariance entries
$\operatorname{Re}\langle U_t a,U_s b\rangle$
for $a,b\in\{u,v\}$ and $0\le t,s<m$. The output separates the two coordinate blocks. Because
the covariance is a real Gram matrix, this covers singular blocks as well.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Theorem 3; not read;
unverified)][takahashi2010frequency]. -/
noncomputable def gaussianBlockLaw (u v : Signal E angularPeriod) (N : ℕ) :
    Measure ((Fin (N + 1) → ℝ) × (Fin (N + 1) → ℝ)) :=
  (multivariateGaussian 0 (Matrix.of fun (k l : Fin (N + 1) ⊕ Fin (N + 1)) =>
    (inner ℂ (k.elim (fun t => timeShift u t.val) (fun t => timeShift v t.val))
      (l.elim (fun t => timeShift u t.val) (fun t => timeShift v t.val))).re)).map
    (fun z => (fun t => z (Sum.inl t), fun t => z (Sum.inr t)))

/-- **Block information per sample.** For the real joint Gaussian block law $P_m$ and its
marginals $P_m^u,P_m^v$, the per-sample information is
$D_{\rm KL}(P_m\Vert P_m^u\otimes P_m^v)/m$ nats, where $m=N+1$.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Theorem 3; not read;
unverified)][takahashi2010frequency]. -/
noncomputable def blockInformationPerSample (u v : Signal E angularPeriod) (N : ℕ) : ℝ≥0∞ :=
  InformationTheory.klDiv (gaussianBlockLaw u v N)
    ((gaussianBlockLaw u v N).fst.prod (gaussianBlockLaw u v N).snd) /
    (N + 1 : ℕ)

/-- **Constant innovation spectrum.** A white innovation with spectral vector $w$
is represented at time zero by $f(\omega)=w$ in the normalized frequency measure.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read;
unverified)][takahashi2010frequency]. -/
noncomputable def whiteSignal (w : E) : Signal E angularPeriod :=
  (memLp_const w).toLp _

/-- **Mutual information rates for both directed measures.** For centered jointly stationary real
Gaussian channels in the spectral representation,
assume the Gelfand–Yaglom identity for each pair: its normalized block KL divergences converge
to the coherence integral. Under $AH=I$, $x=Hw$ and $W\succ0$, their limits are respectively
$-(4\pi)^{-1}\int_{-\pi}^{\pi}\log(1-|\iota\pi_{ij}|^2)$ and
$-(4\pi)^{-1}\int_{-\pi}^{\pi}\log(1-|\iota\gamma_{ij}|^2)$. Both integrals are with respect to
angular frequency. The Gaussian rate identity is a hypothesis; no Toeplitz determinant limit
is assumed to have been proved here.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (Theorem 3 and Corollaries 1–2; not read;
unverified)][takahashi2010frequency]. -/
theorem gaussianRate_corollaries (w : n → E)
    (v : n → Signal E angularPeriod) (A H : AddCircle angularPeriod → Matrix n n ℂ)
    (hw : (spectrum w).PosDef) (ha : ∀ᵐ ω ∂haarAddCircle, A ω * H ω = 1)
    (hx : ∀ᵐ ω ∂haarAddCircle, (fun k => v k ω) = mix (H ω) w) (i j : n)
    (hπ : Tendsto (blockInformationPerSample (whiteSignal (w i)) (partializedProcess v j)) atTop
      (𝓝 (spectralIntegral fun ω => coherence (w i) (partializedProcess v j ω))))
    (hγ : Tendsto (blockInformationPerSample (v i) (whiteSignal (partializedInnovation w j))) atTop
      (𝓝 (spectralIntegral fun ω => coherence (v i ω) (partializedInnovation w j)))) :
    Tendsto (blockInformationPerSample (whiteSignal (w i)) (partializedProcess v j)) atTop
        (𝓝 (spectralIntegral fun ω => informationPDC (A ω) (spectrum w) i j)) ∧
      Tendsto (blockInformationPerSample (v i) (whiteSignal (partializedInnovation w j))) atTop
        (𝓝 (spectralIntegral fun ω => informationDTF (H ω) (spectrum w) i j)) := by
  have hc := gaussianSpectralIntegral_substitutions w v A H hw ha hx i j
  exact ⟨hc.1 ▸ hπ, hc.2 ▸ hγ⟩

private noncomputable abbrev law := gaussianReal 0 1
private noncomputable def quadratic (x : ℝ) : ℝ := x ^ 2 - 1

private lemma pow_int (n : ℕ) : Integrable (fun x : ℝ => x ^ n) law :=
  integrable_pow_of_mem_interior_integrableExpSet (X := id)
    (by simp [integrableExpSet_id_gaussianReal]) n

private lemma moment_two : (∫ x : ℝ, x ^ 2 ∂law) = 1 := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using
    (variance_fun_id_gaussianReal (μ := 0) (v := 1))

private lemma centered : (∫ x : ℝ, quadratic x ∂law) = 0 := by
  simp [quadratic, integral_sub (pow_int 2) (integrable_const _), moment_two]

private lemma expand_square (x : ℝ) : quadratic x ^ 2 = x ^ 4 - 2 * x ^ 2 + 1 := by
  unfold quadratic
  ring

private lemma mem_two : MemLp quadratic 2 law := by
  refine (memLp_two_iff_integrable_sq (by unfold quadratic; fun_prop)).2 ?_
  simp_rw [expand_square]
  exact ((pow_int 4).sub ((pow_int 2).const_mul 2)).add (integrable_const _)

private lemma orthogonal_moment : (∫ x : ℝ, x * quadratic x ∂law) = 0 := by
  have hflip : law.map (fun x : ℝ => -x) = law := by simp [gaussianReal_map_neg]
  have hs := integral_map (μ := law) (φ := fun x : ℝ => -x) (f := fun x => x * quadratic x)
    (by fun_prop) (by unfold quadratic; fun_prop)
  rw [hflip] at hs
  simp only [quadratic, even_two.neg_pow, neg_mul, integral_neg] at hs
  unfold quadratic
  linarith

private lemma id_two : MemLp (id : ℝ → ℝ) 2 law := memLp_id_gaussianReal 2

private theorem check :
    Var[id; law] = 1 ∧ cov[id, quadratic; law] = 0 ∧ Var[quadratic; law] = 2 ∧
    law[quadratic | MeasurableSpace.comap (id : ℝ → ℝ) inferInstance] = quadratic ∧
    (ℝ ∙ id_two.toLp id).starProjection
      (mem_two.toLp quadratic) = 0 := by
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · simpa [covariance, centered] using orthogonal_moment
  · rw [variance_eq_integral mem_two.aemeasurable, centered]
    simp only [sub_zero, expand_square]
    have hd : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) law :=
      (pow_int 4).sub ((pow_int 2).const_mul 2)
    have hc : Integrable (fun x : ℝ => 2 * x ^ 2) law := (pow_int 2).const_mul 2
    rw [integral_add hd (integrable_const 1), integral_sub (pow_int 4) hc, integral_const_mul,
      moment_two, integral_pow_four_gaussianReal]
    norm_num
  · rw [MeasurableSpace.comap_id]
    exact condExp_of_stronglyMeasurable le_rfl (by unfold quadratic; fun_prop)
      (mem_two.integrable (by norm_num))
  · rw [Submodule.starProjection_singleton]
    have hinner : inner ℝ (id_two.toLp id)
        (mem_two.toLp quadratic) = 0 := by
      rw [MeasureTheory.L2.inner_def, ← orthogonal_moment]
      apply integral_congr_ae
      filter_upwards [id_two.coeFn_toLp,
        mem_two.coeFn_toLp] with x hx hy
      simp [hx, hy, mul_comm]
    rw [hinner, zero_div, zero_smul]

private noncomputable def channel : Fin 2 → ℝ → ℝ := ![id, quadratic]

private noncomputable def covarianceMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => (covariance (channel i) (channel j) law : ℂ)

private lemma matrix_value : covarianceMatrix = Matrix.diagonal ![1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [covarianceMatrix, channel, covariance_self id_two.aemeasurable,
      covariance_self mem_two.aemeasurable, check.1, check.2.1, check.2.2.1,
      covariance_comm quadratic id]

private theorem sharpness : (covarianceMatrix⁻¹ 1 1).re⁻¹ = 2 ∧
    informationPDC 1 covarianceMatrix 1 1 = 1 ∧ informationDTF 1 covarianceMatrix 1 1 = 1 ∧
    (fun x => quadratic x - law[quadratic | MeasurableSpace.comap (id : ℝ → ℝ) inferInstance] x)
      = 0 := by
  have hi : covarianceMatrix⁻¹ = Matrix.diagonal ![1, (2 : ℂ)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [matrix_value]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_mul, Matrix.one_apply]
  delta informationPDC informationDTF
  simp only [Matrix.conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, check.2.2.2.1, sub_self]
  rw [hi, matrix_value]
  norm_num [Real.sqrt_inv, ← Complex.ofReal_inv]
  rfl

private lemma not_normal : law.map quadratic ≠ gaussianReal 0 2 := by
  intro h
  have hz : (law.map quadratic) (Set.Iio (-1 : ℝ)) = 0 := by
    rw [Measure.map_apply (by unfold quadratic; fun_prop) measurableSet_Iio]
    have hempty : quadratic ⁻¹' Set.Iio (-1 : ℝ) = ∅ := by
      ext x
      simp [quadratic, Set.mem_Iio, sq_nonneg]
    rw [hempty, measure_empty]
  rw [h] at hz
  have hv := gaussianReal_absolutelyContinuous' 0 (by norm_num : (2 : NNReal) ≠ 0) hz
  simp at hv

/-- **Nonlinear prediction need not equal partialization.** Let $X$ be standard normal and
$Y=X^2-1$. Then $Y$ has mean zero, variance two and zero covariance with $X$, but it is not
normal. The linear projection of $Y$ onto $X$ is zero, while $Y-\mathbb E[Y\mid X]=0$.
For the white model with these innovation pairs, $W=\mathrm{diag}(1,2)$, $\rho_{22}=2$ and
$\iota\pi_{22}=\iota\gamma_{22}=1$. The counterexample is derived here; the source is cited
for the definitions of the directed measures.

Source: [D. Y. Takahashi, L. A. Baccalá and K. Sameshima, *Information theoretic interpretation
of frequency domain connectivity measures* (§2; not read; unverified)][takahashi2010frequency]. -/
theorem quadraticInnovation_counterexample (μ : Measure ℝ) (Y : ℝ → ℝ)
    (hμ : μ = gaussianReal 0 1) (hY : Y = fun x => x ^ 2 - 1) :
    (∫ x, Y x ∂μ) = 0 ∧ Var[id; μ] = 1 ∧ cov[id, Y; μ] = 0 ∧ Var[Y; μ] = 2 ∧
    μ.map Y ≠ gaussianReal 0 2 ∧
    (∃ (hX : MemLp (id : ℝ → ℝ) 2 μ) (hZ : MemLp Y 2 μ),
      (ℝ ∙ hX.toLp id).starProjection (hZ.toLp Y) = 0) ∧
    (fun x => Y x - μ[Y | MeasurableSpace.comap (id : ℝ → ℝ) inferInstance] x) = 0 ∧
    (Matrix.of fun i j : Fin 2 => (covariance (![id, Y] i) (![id, Y] j) μ : ℂ)) =
      Matrix.diagonal ![1, 2] ∧
    ((Matrix.diagonal ![1, 2] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ 1 1).re⁻¹ = 2 ∧
    informationPDC 1 (Matrix.diagonal ![1, 2]) 1 1 = 1 ∧
    informationDTF 1 (Matrix.diagonal ![1, 2]) 1 1 = 1 := by
  subst μ Y
  refine ⟨centered, check.1, check.2.1, check.2.2.1, not_normal, ⟨id_two, mem_two, check.2.2.2.2⟩,
    sharpness.2.2.2, matrix_value, ?_⟩
  rw [← matrix_value]
  exact ⟨sharpness.1, sharpness.2.1, sharpness.2.2.1⟩

end
end Domains.Biology.Neuroscience.InformationDirectedCoherence
