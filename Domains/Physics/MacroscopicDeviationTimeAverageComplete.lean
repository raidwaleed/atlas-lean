/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Chemistry.Quantum.FinitePostulates
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Time-averaged macroscopic deviation for a Hamiltonian without resonances

Proves J. von Neumann's 1929 quantum ergodic theorem / time-average macroscopic deviation
identities and uniform initial-state bound under the no-resonance condition (von Neumann 1929,
§2.3 Eqs. 72–82; Goldstein–Lebowitz–Tumulka–Zanghì 2010, Eqs. 15–20).
-/

open Filter Topology Matrix

namespace WantedExt.Physics

section Helpers

open scoped Matrix.Norms.L2Operator

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert y t hy iht =>
    have h1 : IntervalIntegrable (f y) MeasureTheory.volume a b :=
      hf y (Finset.mem_insert_self y t)
    have h2 : IntervalIntegrable (fun u => ∑ i ∈ t, f i u) MeasureTheory.volume a b :=
      iht (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun u => ∑ i ∈ insert y t, f i u) = fun u => f y u + ∑ i ∈ t, f i u := by
      ext u; exact Finset.sum_insert hy
    rw [heq]
    exact h1.add h2

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hfx : IntervalIntegrable (f x) MeasureTheory.volume a b :=
      hf x (Finset.mem_insert_self x s)
    have hfs : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b :=
      intervalIntegrable_finset_sum s f a b hfs
    have heq : (fun u => ∑ i ∈ insert x s, f i u) = fun u => f x u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert hx
    rw [heq, intervalIntegral.integral_add hfx hsum, Finset.sum_insert hx, ih hfs]

private lemma tendsto_finset_sum_complex {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℂ) (L : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (L i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun y => ∑ i ∈ insert x s, f i y) = fun y => f x y + ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert hx
    rw [heq, Finset.sum_insert hx]
    exact h1.add h2

private lemma mulVec_exp_eigenvector {D : ℕ} (H : Matrix (Fin D) (Fin D) ℂ)
    (v : Fin D → ℂ) (E : ℝ) (hv : H *ᵥ v = (E : ℂ) • v) (t : ℝ) :
    NormedSpace.exp (-t • (Complex.I • H)) *ᵥ v =
      Complex.exp (-(t : ℂ) * Complex.I * (E : ℂ)) • v := by
  by_cases hD : D = 0
  · subst hD; ext i; exact Fin.elim0 i
  let j0 : Fin D := ⟨0, Nat.pos_of_ne_zero hD⟩
  let B : Matrix (Fin D) (Fin D) ℂ := -(Complex.I • H)
  let V : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i _ => v i
  have hBV : B * V = (-(Complex.I * (E : ℂ))) • V := by
    ext i j
    simp only [B, V, Matrix.mul_apply, Matrix.of_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    have hvi : ∑ k : Fin D, H i k * v k = (E : ℂ) * v i := by
      have := congrFun hv i
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using this
    have hpull : (∑ k : Fin D, -(Complex.I * H i k) * v k) =
        (-Complex.I) * ∑ k : Fin D, H i k * v k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hpull, hvi]
    ring
  let G : ℝ → Matrix (Fin D) (Fin D) ℂ := fun s =>
    Complex.exp ((s : ℂ) * Complex.I * (E : ℂ)) • (NormedSpace.exp (s • B) * V)
  have hG_deriv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have hscalar : HasDerivAt (fun u : ℝ => Complex.exp ((u : ℂ) * Complex.I * (E : ℂ)))
        (Complex.exp ((s : ℂ) * Complex.I * (E : ℂ)) * (Complex.I * (E : ℂ))) s := by
      have hlin : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I * (E : ℂ))
          (Complex.I * (E : ℂ)) s := by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I).mul_const (E : ℂ)
        simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using h1
      exact hlin.cexp
    have hexp : HasDerivAt (fun u : ℝ => NormedSpace.exp (u • B) * V)
        (NormedSpace.exp (s • B) * B * V) s :=
      (hasDerivAt_exp_smul_const B s).mul_const V
    have hprod := hscalar.smul hexp
    convert hprod using 1
    rw [Matrix.mul_assoc, hBV, Matrix.mul_smul, smul_smul, ← add_smul]
    have hzero : Complex.exp ((s : ℂ) * Complex.I * (E : ℂ)) * -(Complex.I * (E : ℂ)) +
        Complex.exp ((s : ℂ) * Complex.I * (E : ℂ)) * (Complex.I * (E : ℂ)) = 0 := by ring
    rw [hzero, zero_smul]
  have hG_const : G t = G 0 :=
    is_const_of_deriv_eq_zero (fun s => (hG_deriv s).differentiableAt)
      (fun s => (hG_deriv s).deriv) t 0
  have hG0 : G 0 = V := by
    simp [G, NormedSpace.exp_zero]
  rw [hG0] at hG_const
  have hmat : NormedSpace.exp (t • B) * V = Complex.exp (-(t : ℂ) * Complex.I * (E : ℂ)) • V := by
    have h := congrArg (fun M : Matrix (Fin D) (Fin D) ℂ =>
      Complex.exp (-(t : ℂ) * Complex.I * (E : ℂ)) • M) hG_const
    dsimp only [G] at h
    rw [smul_smul, ← Complex.exp_add] at h
    have h0 : -(t : ℂ) * Complex.I * (E : ℂ) + (t : ℂ) * Complex.I * (E : ℂ) = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul] at h
    exact h
  have hB_eq : -t • (Complex.I • H) = t • B := by
    simp [B]
  rw [hB_eq]
  ext i
  have hcol := congrFun (congrFun hmat i) j0
  simpa only [V, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct,
    Pi.smul_apply, smul_eq_mul] using hcol

private lemma inner_proj_self_eq_norm_sq {D : ℕ} (P : Matrix (Fin D) (Fin D) ℂ)
    (hPidem : P * P = P) (hPherm : P.IsHermitian) (x : EuclideanSpace ℂ (Fin D)) :
    ((‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 : ℝ) : ℂ) = inner ℂ x (WithLp.toLp 2 (P *ᵥ x.ofLp)) := by
  have h1 : ((‖WithLp.toLp 2 (P *ᵥ x.ofLp)‖ ^ 2 : ℝ) : ℂ) =
      inner ℂ (WithLp.toLp 2 (P *ᵥ x.ofLp)) (WithLp.toLp 2 (P *ᵥ x.ofLp)) := by
    rw [inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h1]
  simp only [EuclideanSpace.inner_eq_star_dotProduct]
  rw [Matrix.star_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    hPherm.eq, hPidem, ← Matrix.dotProduct_mulVec, dotProduct_comm]

private lemma tendsto_timeAverage_exp_I_mul (ω : ℝ) :
    Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (ω : ℂ) * t))
      atTop (𝓝 (if ω = 0 then (1 : ℂ) else 0)) := by
  by_cases hω : ω = 0
  · subst hω
    simp only [↓reduceIte, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
    have hev : (fun T : ℝ => (T : ℂ)⁻¹ * (T : ℂ)) =ᶠ[atTop] fun _ => (1 : ℂ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hT))
    exact tendsto_const_nhds.congr' hev.symm
  · simp only [hω, ↓reduceIte]
    have hIω_ne : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    have hint : ∀ T : ℝ,
        ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (ω : ℂ) * t) =
          (Complex.exp (Complex.I * (ω : ℂ) * T) - 1) / (Complex.I * (ω : ℂ)) := by
      intro T
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
          HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (ω : ℂ) * s) / (Complex.I * (ω : ℂ)))
            (Complex.exp (Complex.I * (ω : ℂ) * t)) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ => Complex.I * (ω : ℂ) * (s : ℂ))
            (Complex.I * (ω : ℂ)) t := by
          have := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ))
          simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using this
        have hexp := hlin.cexp
        have hdiv := hexp.div_const (Complex.I * (ω : ℂ))
        convert hdiv using 1
        rw [mul_div_cancel_right₀ _ hIω_ne]
      have hcont : Continuous (fun s : ℝ => Complex.exp (Complex.I * (ω : ℂ) * (s : ℂ))) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
      ring
    have hnorm_bound : ∀ T : ℝ, 0 < T →
        ‖(T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * (ω : ℂ) * t)‖ ≤
          (2 / |ω|) * T⁻¹ := by
      intro T hT
      rw [hint T, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hT, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hnum : ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖ ≤ 2 := by
        calc ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖
            ≤ ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by
              rw [show Complex.I * (ω : ℂ) * (T : ℂ) = ((ω * T : ℝ) : ℂ) * Complex.I by
                push_cast; ring]
              rw [Complex.norm_exp_ofReal_mul_I, norm_one]
          _ = 2 := by norm_num
      have hdiv : ‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖ / |ω| ≤ 2 / |ω| :=
        div_le_div_of_nonneg_right hnum (abs_nonneg ω)
      calc T⁻¹ * (‖Complex.exp (Complex.I * (ω : ℂ) * (T : ℂ)) - 1‖ / |ω|)
          ≤ T⁻¹ * (2 / |ω|) := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr (le_of_lt hT))
        _ = (2 / |ω|) * T⁻¹ := mul_comm _ _
    have hlim : Tendsto (fun T : ℝ => (2 / |ω|) * T⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_inv_atTop_zero.const_mul (2 / |ω|)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact hnorm_bound T hT

private lemma tendsto_ofReal_timeAverage {f : ℝ → ℝ} {g : ℝ → ℂ} {L : ℂ}
    (hf : Continuous f) (hfg : ∀ t, (f t : ℂ) = g t)
    (hg : Tendsto (fun T : ℝ => (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, g t) atTop (𝓝 L)) :
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, f t) atTop (𝓝 L.re) := by
  have heq : ∀ T : ℝ, T⁻¹ * ∫ t in (0 : ℝ)..T, f t =
      ((T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T, g t).re := by
    intro T
    have hcomm : ∫ t in (0 : ℝ)..T, (f t : ℂ) = ((∫ t in (0 : ℝ)..T, f t : ℝ) : ℂ) :=
      Complex.ofRealCLM.intervalIntegral_comp_comm (hf.intervalIntegrable 0 T)
    have hg_int : ∫ t in (0 : ℝ)..T, g t = ((∫ t in (0 : ℝ)..T, f t : ℝ) : ℂ) := by
      rw [← hcomm]
      congr 1
      ext t
      exact (hfg t).symm
    rw [hg_int, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [heq]
  exact (Complex.continuous_re.continuousAt.tendsto).comp hg

end Helpers

/-- Let the energy shell be `EuclideanSpace ℂ (Fin D)` with `0 < D`, and let `H` be a Hermitian
matrix with orthonormal eigenbasis `φ` and real eigenvalues `E`, so `H *ᵥ φ α = E α • φ α`.
Assume `H` has no resonances: `E α - E β = E α' - E β'` only if `α = α'` and `β = β'`, or
`α = β` and `α' = β'` (in particular the eigenvalues are pairwise distinct). Let `P` be an
orthogonal projection (`P * P = P`, `P` Hermitian) of rank `d`, with matrix elements
`Pm α β = ⟪φ α, P φ β⟫`, and let
`F = (⨆ α ≠ β, ‖Pm α β‖ ^ 2) + ⨆ α, (re (Pm α α) - d / D) ^ 2`, where the first supremum is `0`
when `D = 1` (a real supremum over an empty index). For a unit vector `ψ₀`, let
`ψ t = exp (-t • (I • H)) ψ₀` (units with `ħ = 1`; the propagator of
`Chemistry.Quantum.unitary_time_evolution`), `c α = ⟪φ α, ψ₀⟫` and `w t = ‖P ψ t‖ ^ 2`. Then:

1. `T⁻¹ * ∫ t in 0..T, w t` tends to `∑ α, ‖c α‖ ^ 2 * re (Pm α α)` as `T → ∞`;
2. `T⁻¹ * ∫ t in 0..T, (w t - d / D) ^ 2` tends to
   `(∑ α, ‖c α‖ ^ 2 * (re (Pm α α) - d / D)) ^ 2 + ∑ α ≠ β, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2`,
   and this limit is at most `F`.

The diagonal elements `Pm α α` are real because `P` is Hermitian; the statement uses their real
parts. The bound holds uniformly in the initial state `ψ₀`.

Sources: J. von Neumann, *Beweis des Ergodensatzes und des H-Theorems in der neuen Mechanik*,
Zeitschrift für Physik 57 (1929), 30–70 (English translation by R. Tumulka, The European Physical
Journal H 35 (2010), 201–237), Section 2.3, equations (72)–(78), with the bound at (79)–(82),
in the numbering of the translation, arXiv:1003.2133v2; S. Goldstein, J. L. Lebowitz,
R. Tumulka and N. Zanghì, *Long-time behavior of macroscopic quantum systems*, The European
Physical Journal H 35 (2010), 173–200, equations (15)–(20). -/
public theorem timeAverage_macroscopicDeviation_of_noResonances {D : ℕ} (hD : 0 < D)
    (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian)
    (φ : OrthonormalBasis (Fin D) ℂ (EuclideanSpace ℂ (Fin D))) (E : Fin D → ℝ)
    (hφ : ∀ α, H *ᵥ (φ α).ofLp = (E α : ℂ) • (φ α).ofLp)
    (hRes : ∀ α β α' β' : Fin D, E α - E β = E α' - E β' →
      (α = α' ∧ β = β') ∨ (α = β ∧ α' = β'))
    (P : Matrix (Fin D) (Fin D) ℂ) (hPidem : P * P = P) (hPherm : P.IsHermitian)
    {d : ℕ} (hd : P.rank = d)
    (ψ₀ : EuclideanSpace ℂ (Fin D)) (hψ₀ : Quantum.FiniteState.IsNormalized ψ₀) :
    let Pm : Fin D → Fin D → ℂ := fun α β => inner ℂ (φ α) (WithLp.toLp 2 (P *ᵥ (φ β).ofLp))
    let F : ℝ := (⨆ p : {p : Fin D × Fin D // p.1 ≠ p.2}, ‖Pm p.1.1 p.1.2‖ ^ 2) +
      ⨆ α : Fin D, ((Pm α α).re - (d : ℝ) / D) ^ 2
    let ψ : ℝ → EuclideanSpace ℂ (Fin D) := fun t =>
      WithLp.toLp 2 (NormedSpace.exp (-t • (Complex.I • H)) *ᵥ ψ₀.ofLp)
    let c : Fin D → ℂ := fun α => inner ℂ (φ α) ψ₀
    let w : ℝ → ℝ := fun t => ‖WithLp.toLp 2 (P *ᵥ (ψ t).ofLp)‖ ^ 2
    Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t) atTop
        (𝓝 (∑ α, ‖c α‖ ^ 2 * (Pm α α).re)) ∧
      Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (w t - (d : ℝ) / D) ^ 2) atTop
        (𝓝 ((∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - (d : ℝ) / D)) ^ 2 +
          ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2)) ∧
      (∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - (d : ℝ) / D)) ^ 2 +
          ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 ≤ F := by
  intro Pm F ψ c w
  have _ := hH
  have _ := hd
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  -- Parseval: ∑ α, ‖c α‖^2 = 1
  have hsum_c : ∑ α : Fin D, ‖c α‖ ^ 2 = 1 :=
    Quantum.FiniteState.sum_bornProb_eq_one φ hψ₀
  -- Diagonal matrix elements Pm α α are real
  have hPm_diag_real : ∀ α : Fin D, Pm α α = ((Pm α α).re : ℂ) := by
    intro α
    exact Quantum.FiniteState.inner_mulVec_self_eq_expectationValue hPherm (φ α)
  -- Eigenbasis expansion of ψ t
  have hψ_expand : ∀ t : ℝ,
      ψ t = ∑ α : Fin D, (c α * Complex.exp (-(t : ℂ) * Complex.I * (E α : ℂ))) • φ α := by
    intro t
    have hrepr : ψ₀ = ∑ α : Fin D, c α • φ α := (φ.sum_repr' ψ₀).symm
    have hofLp : ψ₀.ofLp = ∑ α : Fin D, c α • (φ α).ofLp := by
      have h := congrArg WithLp.ofLp hrepr
      simpa only [WithLp.ofLp_sum, WithLp.ofLp_smul] using h
    apply WithLp.ofLp_injective 2
    simp only [ψ, hofLp, Matrix.mulVec_sum, Matrix.mulVec_smul, WithLp.ofLp_sum, WithLp.ofLp_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [mulVec_exp_eigenvector H (φ α).ofLp (E α) (hφ α) t, smul_smul]
  -- Complex exponential expansion of (w t : ℂ)
  let a : Fin D → Fin D → ℂ := fun α β => star (c α) * c β * Pm α β
  have hw_complex : ∀ t : ℝ,
      (w t : ℂ) = ∑ α : Fin D, ∑ β : Fin D,
        a α β * Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * t) := by
    intro t
    have hproj : (w t : ℂ) = inner ℂ (ψ t) (WithLp.toLp 2 (P *ᵥ (ψ t).ofLp)) :=
      inner_proj_self_eq_norm_sq P hPidem hPherm (ψ t)
    rw [hproj, hψ_expand t]
    have hP_sum : WithLp.toLp 2 (P *ᵥ (∑ β : Fin D,
        (c β * Complex.exp (-(t : ℂ) * Complex.I * (E β : ℂ))) • φ β).ofLp) =
        ∑ β : Fin D, (c β * Complex.exp (-(t : ℂ) * Complex.I * (E β : ℂ))) •
          WithLp.toLp 2 (P *ᵥ (φ β).ofLp) := by
      apply WithLp.ofLp_injective 2
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [hP_sum, sum_inner]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [inner_smul_left, inner_smul_right]
    change star (c α * Complex.exp (-(t : ℂ) * Complex.I * (E α : ℂ))) *
        ((c β * Complex.exp (-(t : ℂ) * Complex.I * (E β : ℂ))) * Pm α β) =
      a α β * Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * (t : ℂ))
    rw [Complex.star_def, map_mul, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-(t : ℂ) * Complex.I * (E α : ℂ)) =
        (t : ℂ) * Complex.I * (E α : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    have hexp_mul :
        Complex.exp ((t : ℂ) * Complex.I * (E α : ℂ)) *
          Complex.exp (-(t : ℂ) * Complex.I * (E β : ℂ)) =
        Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [a, Complex.star_def]
    calc (starRingEnd ℂ) (c α) * Complex.exp ((t : ℂ) * Complex.I * (E α : ℂ)) *
          (c β * Complex.exp (-(t : ℂ) * Complex.I * (E β : ℂ)) * Pm α β)
        = ((starRingEnd ℂ) (c α) * c β * Pm α β) *
            (Complex.exp ((t : ℂ) * Complex.I * (E α : ℂ)) *
              Complex.exp (-(t : ℂ) * Complex.I * (E β : ℂ))) := by ring
      _ = (starRingEnd ℂ) (c α) * c β * Pm α β *
            Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * (t : ℂ)) := by rw [hexp_mul]
  -- Continuity of w
  have hw_cont : Continuous w := by
    have hC : Continuous (fun t : ℝ => (w t : ℂ)) := by
      simp_rw [hw_complex]
      fun_prop
    have hre : (fun t => ((w t : ℂ)).re) = w := by ext t; exact Complex.ofReal_re (w t)
    rw [← hre]
    exact Complex.continuous_re.comp hC
  -- Distinct energies from no-resonance
  have hE_inj : ∀ α β : Fin D, E α - E β = 0 ↔ α = β := by
    intro α β
    constructor
    · intro h0
      have h := hRes α β α α (by linarith)
      rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2.symm
      · exact h1
    · intro h; subst h; ring
  -- Part 1: Time average of w
  have hpart1 : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, w t) atTop
      (𝓝 (∑ α, ‖c α‖ ^ 2 * (Pm α α).re)) := by
    have hL_eq : (∑ α : Fin D, ‖c α‖ ^ 2 * (Pm α α).re) =
        (∑ α : Fin D, ∑ β : Fin D, a α β * (if E α - E β = 0 then (1 : ℂ) else 0)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Complex.re_sum]
      have hinner : ∑ β : Fin D, (a α β * if E α - E β = 0 then (1 : ℂ) else 0).re =
          (a α α).re := by
        rw [Finset.sum_eq_single α]
        · simp
        · intro β _ hβα
          have hne : E α - E β ≠ 0 := fun h => hβα ((hE_inj α β).mp h).symm
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ α) h
      rw [hinner]
      have haa : a α α = ((‖c α‖ ^ 2 * (Pm α α).re : ℝ) : ℂ) := by
        simp only [a, Complex.star_def]
        rw [mul_comm ((starRingEnd ℂ) (c α)) (c α), Complex.mul_conj', Complex.ofReal_mul]
        conv_lhs => rw [hPm_diag_real α]
        push_cast
        rfl
      rw [haa, Complex.ofReal_re]
    rw [hL_eq]
    refine tendsto_ofReal_timeAverage hw_cont hw_complex ?_
    have hsplit : ∀ T : ℝ,
        (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
            (∑ α : Fin D, ∑ β : Fin D,
              a α β * Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * t)) =
          ∑ α : Fin D, ∑ β : Fin D,
            a α β * ((T : ℂ)⁻¹ *
              ∫ t in (0 : ℝ)..T, Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * t)) := by
      intro T
      rw [intervalIntegral_finset_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [intervalIntegral_finset_sum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [intervalIntegral.integral_const_mul]
          ring
        · intro β _
          have hcont : Continuous (fun t : ℝ =>
              a α β * Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * t)) := by fun_prop
          exact hcont.intervalIntegrable 0 T
      · intro α _
        have hcont : Continuous (fun t : ℝ => ∑ β : Fin D,
            a α β * Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * t)) := by fun_prop
        exact hcont.intervalIntegrable 0 T
    simp_rw [hsplit]
    refine tendsto_finset_sum_complex _ _ _ fun α _ =>
      tendsto_finset_sum_complex _ _ _ fun β _ => ?_
    exact (tendsto_timeAverage_exp_I_mul (E α - E β)).const_mul (a α β)
  -- Part 2: Time average of (w t - d / D)^2
  let r : ℝ := (d : ℝ) / D
  let b : Fin D → Fin D → ℂ := fun α β =>
    if α = β then ((‖c α‖ ^ 2 * ((Pm α α).re - r) : ℝ) : ℂ) else a α β
  have hw_sub_complex : ∀ t : ℝ,
      ((w t - r : ℝ) : ℂ) = ∑ α : Fin D, ∑ β : Fin D,
        b α β * Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * t) := by
    intro t
    rw [Complex.ofReal_sub, hw_complex t]
    have hr_sum : (r : ℂ) = ∑ α : Fin D, ((‖c α‖ ^ 2 * r : ℝ) : ℂ) := by
      have h1 : r = ∑ α : Fin D, ‖c α‖ ^ 2 * r := by
        rw [← Finset.sum_mul, hsum_c, one_mul]
      conv_lhs => rw [h1]
      exact Complex.ofReal_sum _ _
    rw [hr_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hdiag : ((‖c α‖ ^ 2 * r : ℝ) : ℂ) =
        ∑ β : Fin D, (if α = β then ((‖c α‖ ^ 2 * r : ℝ) : ℂ) else 0) := by
      simp
    rw [hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    by_cases hαβ : α = β
    · subst hαβ
      simp only [b, ↓reduceIte, sub_self, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero, mul_one, a, Complex.star_def]
      rw [mul_comm ((starRingEnd ℂ) (c α)) (c α), Complex.mul_conj']
      conv_lhs => rw [hPm_diag_real α]
      push_cast
      ring
    · simp only [b, hαβ, ↓reduceIte, sub_zero]
  have hw_sq_complex : ∀ t : ℝ,
      (((w t - r) ^ 2 : ℝ) : ℂ) =
        ∑ α : Fin D, ∑ β : Fin D, ∑ α' : Fin D, ∑ β' : Fin D,
          (b α β * star (b α' β')) *
            Complex.exp (Complex.I * (((E α - E β) - (E α' - E β') : ℝ) : ℂ) * t) := by
    intro t
    have h1 : (((w t - r) ^ 2 : ℝ) : ℂ) =
        ((w t - r : ℝ) : ℂ) * star ((w t - r : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow, sq]
    rw [h1, hw_sub_complex t, star_sum]
    simp_rw [star_sum, Complex.star_def, map_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' _ => ?_
    have hconj : (starRingEnd ℂ) (Complex.exp (Complex.I * ((E α' - E β' : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (-(Complex.I * ((E α' - E β' : ℝ) : ℂ) * (t : ℂ))) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    rw [hconj]
    have hexp_mul :
        Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-(Complex.I * ((E α' - E β' : ℝ) : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (((E α - E β) - (E α' - E β') : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc b α β * Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * (t : ℂ)) *
          ((starRingEnd ℂ) (b α' β') *
            Complex.exp (-(Complex.I * ((E α' - E β' : ℝ) : ℂ) * (t : ℂ))))
        = (b α β * (starRingEnd ℂ) (b α' β')) *
            (Complex.exp (Complex.I * ((E α - E β : ℝ) : ℂ) * (t : ℂ)) *
              Complex.exp (-(Complex.I * ((E α' - E β' : ℝ) : ℂ) * (t : ℂ)))) := by ring
      _ = b α β * (starRingEnd ℂ) (b α' β') *
            Complex.exp (Complex.I * (((E α - E β) - (E α' - E β') : ℝ) : ℂ) * (t : ℂ)) := by
          rw [hexp_mul]
  have hpart2 : Tendsto (fun T : ℝ => T⁻¹ * ∫ t in (0 : ℝ)..T, (w t - r) ^ 2) atTop
      (𝓝 ((∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - r)) ^ 2 +
        ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2)) := by
    let L2 : ℂ := ∑ α : Fin D, ∑ β : Fin D, ∑ α' : Fin D, ∑ β' : Fin D,
      (b α β * star (b α' β')) * (if (E α - E β) - (E α' - E β') = 0 then (1 : ℂ) else 0)
    have hL2_val : L2.re = (∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - r)) ^ 2 +
        ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 := by
      have hL2_eq : L2 =
          (((∑ α : Fin D, ‖c α‖ ^ 2 * ((Pm α α).re - r)) ^ 2 +
            ∑ α : Fin D, ∑ β ∈ Finset.univ.filter (fun β => β ≠ α),
              ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 : ℝ) : ℂ) := by
        have hsplit_inner : ∀ α : Fin D,
            (∑ β : Fin D, ∑ α' : Fin D, ∑ β' : Fin D,
              (b α β * star (b α' β')) *
                (if (E α - E β) - (E α' - E β') = 0 then (1 : ℂ) else 0)) =
            (b α α * ∑ α' : Fin D, star (b α' α')) +
              ∑ β ∈ Finset.univ.filter (fun β => β ≠ α), b α β * star (b α β) := by
          intro α
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ α)]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α' _ => ?_
            rw [Finset.sum_eq_single α']
            · simp only [sub_self, ↓reduceIte, mul_one]
            · intro β' _ hβα'
              have hne : (E α - E α) - (E α' - E β') ≠ 0 := by
                intro h
                have h0 : E α' - E β' = 0 := by linarith
                exact hβα' ((hE_inj α' β').mp h0).symm
              simp only [hne, ↓reduceIte, mul_zero]
            · intro h; exact absurd (Finset.mem_univ α') h
          · have hfilt : Finset.univ.erase α = Finset.univ.filter (fun β => β ≠ α) := by
              ext β; simp
            rw [hfilt]
            refine Finset.sum_congr rfl fun β hβ => ?_
            have hβα : β ≠ α := (Finset.mem_filter.mp hβ).2
            rw [Finset.sum_eq_single α]
            · rw [Finset.sum_eq_single β]
              · simp only [sub_self, ↓reduceIte, mul_one]
              · intro β' _ hβ'
                have hne : (E α - E β) - (E α - E β') ≠ 0 := by
                  intro h
                  rcases hRes α β α β' (by linarith) with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact hβ' h2.symm
                  · exact hβα h1.symm
                simp only [hne, ↓reduceIte, mul_zero]
              · intro h; exact absurd (Finset.mem_univ β) h
            · intro α' _ hα'
              refine Finset.sum_eq_zero fun β' _ => ?_
              have hne : (E α - E β) - (E α' - E β') ≠ 0 := by
                intro h
                rcases hRes α β α' β' (by linarith) with ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hα' h1.symm
                · exact hβα h1.symm
              simp only [hne, ↓reduceIte, mul_zero]
            · intro h; exact absurd (Finset.mem_univ α) h
        simp only [L2]
        simp_rw [hsplit_inner, Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [Complex.ofReal_add]
        congr 1
        · have hb_diag : ∀ α : Fin D,
              b α α = ((‖c α‖ ^ 2 * ((Pm α α).re - r) : ℝ) : ℂ) := fun α => by
            simp [b]
          simp_rw [hb_diag, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_sum, ← Complex.ofReal_mul, sq]
        · rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun β hβ => ?_
          have hαβ : α ≠ β := (Finset.mem_filter.mp hβ).2.symm
          simp only [b, hαβ, ↓reduceIte, a]
          rw [Complex.star_def, Complex.mul_conj', norm_mul, norm_mul, RCLike.norm_conj]
          push_cast
          ring
      rw [hL2_eq, Complex.ofReal_re]
    rw [← hL2_val]
    refine tendsto_ofReal_timeAverage ((hw_cont.sub continuous_const).pow 2) hw_sq_complex ?_
    have hsplit : ∀ T : ℝ,
        (T : ℂ)⁻¹ * ∫ t in (0 : ℝ)..T,
            (∑ α : Fin D, ∑ β : Fin D, ∑ α' : Fin D, ∑ β' : Fin D,
              (b α β * star (b α' β')) *
                Complex.exp (Complex.I * (((E α - E β) - (E α' - E β') : ℝ) : ℂ) * t)) =
          ∑ α : Fin D, ∑ β : Fin D, ∑ α' : Fin D, ∑ β' : Fin D,
            (b α β * star (b α' β')) * ((T : ℂ)⁻¹ *
              ∫ t in (0 : ℝ)..T,
                Complex.exp (Complex.I * (((E α - E β) - (E α' - E β') : ℝ) : ℂ) * t)) := by
      intro T
      rw [intervalIntegral_finset_sum]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [intervalIntegral_finset_sum]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun β _ => ?_
          rw [intervalIntegral_finset_sum]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α' _ => ?_
            rw [intervalIntegral_finset_sum]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun β' _ => ?_
              rw [intervalIntegral.integral_const_mul]
              ring
            · intro β' _
              have hc : Continuous (fun t : ℝ => (b α β * star (b α' β')) *
                  Complex.exp (Complex.I * (((E α - E β) - (E α' - E β') : ℝ) : ℂ) * t)) := by
                fun_prop
              exact hc.intervalIntegrable 0 T
          · intro α' _
            have hc : Continuous (fun t : ℝ => ∑ β' : Fin D, (b α β * star (b α' β')) *
                Complex.exp (Complex.I * (((E α - E β) - (E α' - E β') : ℝ) : ℂ) * t)) := by
              fun_prop
            exact hc.intervalIntegrable 0 T
        · intro β _
          have hc : Continuous (fun t : ℝ => ∑ α' : Fin D, ∑ β' : Fin D,
              (b α β * star (b α' β')) *
                Complex.exp (Complex.I * (((E α - E β) - (E α' - E β') : ℝ) : ℂ) * t)) := by
            fun_prop
          exact hc.intervalIntegrable 0 T
      · intro α _
        have hc : Continuous (fun t : ℝ => ∑ β : Fin D, ∑ α' : Fin D, ∑ β' : Fin D,
            (b α β * star (b α' β')) *
              Complex.exp (Complex.I * (((E α - E β) - (E α' - E β') : ℝ) : ℂ) * t)) := by
          fun_prop
        exact hc.intervalIntegrable 0 T
    simp_rw [hsplit]
    refine tendsto_finset_sum_complex _ _ _ fun α _ =>
      tendsto_finset_sum_complex _ _ _ fun β _ =>
      tendsto_finset_sum_complex _ _ _ fun α' _ =>
      tendsto_finset_sum_complex _ _ _ fun β' _ => ?_
    exact (tendsto_timeAverage_exp_I_mul ((E α - E β) - (E α' - E β'))).const_mul
      (b α β * star (b α' β'))
  -- Part 3: Uniform bound ≤ F
  have hbound : (∑ α, ‖c α‖ ^ 2 * ((Pm α α).re - r)) ^ 2 +
      ∑ α, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 ≤ F := by
    have hdiag_bound : (∑ α : Fin D, ‖c α‖ ^ 2 * ((Pm α α).re - r)) ^ 2 ≤
        ⨆ α : Fin D, ((Pm α α).re - r) ^ 2 := by
      have hcs : (∑ α : Fin D, ‖c α‖ ^ 2 * ((Pm α α).re - r)) ^ 2 ≤
          (∑ α : Fin D, ‖c α‖ ^ 2) *
            (∑ α : Fin D, ‖c α‖ ^ 2 * ((Pm α α).re - r) ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin D))
          (fun α => ‖c α‖) (fun α => ‖c α‖ * ((Pm α α).re - r))
        have h1 : (∑ α : Fin D, ‖c α‖ * (‖c α‖ * ((Pm α α).re - r))) =
            ∑ α : Fin D, ‖c α‖ ^ 2 * ((Pm α α).re - r) :=
          Finset.sum_congr rfl fun α _ => by ring
        have h2 : (∑ α : Fin D, (‖c α‖ * ((Pm α α).re - r)) ^ 2) =
            ∑ α : Fin D, ‖c α‖ ^ 2 * ((Pm α α).re - r) ^ 2 :=
          Finset.sum_congr rfl fun α _ => by ring
        rw [h1, h2] at h
        exact h
      rw [hsum_c, one_mul] at hcs
      have hb_above : BddAbove (Set.range (fun α : Fin D => ((Pm α α).re - r) ^ 2)) :=
        (Set.finite_range _).bddAbove
      calc (∑ α : Fin D, ‖c α‖ ^ 2 * ((Pm α α).re - r)) ^ 2
          ≤ ∑ α : Fin D, ‖c α‖ ^ 2 * ((Pm α α).re - r) ^ 2 := hcs
        _ ≤ ∑ α : Fin D, ‖c α‖ ^ 2 * (⨆ γ : Fin D, ((Pm γ γ).re - r) ^ 2) := by
            refine Finset.sum_le_sum fun α _ => ?_
            exact mul_le_mul_of_nonneg_left (le_ciSup hb_above α) (sq_nonneg _)
        _ = (∑ α : Fin D, ‖c α‖ ^ 2) * (⨆ γ : Fin D, ((Pm γ γ).re - r) ^ 2) :=
            (Finset.sum_mul _ _ _).symm
        _ = ⨆ γ : Fin D, ((Pm γ γ).re - r) ^ 2 := by rw [hsum_c, one_mul]
    have hoff_bound : (∑ α : Fin D, ∑ β with β ≠ α, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2) ≤
        ⨆ p : {p : Fin D × Fin D // p.1 ≠ p.2}, ‖Pm p.1.1 p.1.2‖ ^ 2 := by
      by_cases hne_idx : Nonempty {p : Fin D × Fin D // p.1 ≠ p.2}
      · let M : ℝ := ⨆ p : {p : Fin D × Fin D // p.1 ≠ p.2}, ‖Pm p.1.1 p.1.2‖ ^ 2
        have hb_above : BddAbove
            (Set.range (fun p : {p : Fin D × Fin D // p.1 ≠ p.2} => ‖Pm p.1.1 p.1.2‖ ^ 2)) :=
          (Set.finite_range _).bddAbove
        have hM_nonneg : 0 ≤ M := by
          obtain ⟨p₀⟩ := hne_idx
          exact le_trans (sq_nonneg _) (le_ciSup hb_above p₀)
        calc ∑ α : Fin D, ∑ β ∈ Finset.univ.filter (fun β => β ≠ α),
              ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2
            ≤ ∑ α : Fin D, ∑ β ∈ Finset.univ.filter (fun β => β ≠ α),
                ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * M := by
              refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β hβ => ?_
              have hαβ : α ≠ β := (Finset.mem_filter.mp hβ).2.symm
              exact mul_le_mul_of_nonneg_left
                (le_ciSup hb_above ⟨(α, β), hαβ⟩) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ ≤ ∑ α : Fin D, ∑ β : Fin D, ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * M := by
              refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.filter_subset _ _) fun β _ _ =>
                  mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hM_nonneg
          _ = (∑ α : Fin D, ‖c α‖ ^ 2) * (∑ β : Fin D, ‖c β‖ ^ 2) * M := by
              simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              rw [← Finset.sum_mul]
          _ = M := by rw [hsum_c, one_mul, one_mul]
      · have : IsEmpty {p : Fin D × Fin D // p.1 ≠ p.2} := not_nonempty_iff.mp hne_idx
        have hzero : ∑ α : Fin D, ∑ β ∈ Finset.univ.filter (fun β => β ≠ α),
            ‖c α‖ ^ 2 * ‖c β‖ ^ 2 * ‖Pm α β‖ ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β hβ => ?_
          exact False.elim (IsEmpty.false
            (⟨(α, β), (Finset.mem_filter.mp hβ).2.symm⟩ : {p : Fin D × Fin D // p.1 ≠ p.2}))
        rw [hzero, Real.iSup_of_isEmpty]
    dsimp only [F]
    linarith
  exact ⟨hpart1, hpart2, hbound⟩

end WantedExt.Physics
