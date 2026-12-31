/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.SquaredExcessRisk
public import MathlibExt.Probability.Statistics.LinearModel.OLSConsistency
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Independence.Integration
import MathlibExt.Probability.Statistics.LinearModel.OLSAsymptoticNormality
import Mathlib.Probability.Moments.Covariance

/-!
# Linear aggregation with a known Gram matrix

Linear aggregation asks for a linear predictor $x \mapsto \langle w, x\rangle$ on $\mathbb R^d$
whose squared risk is close to the best one. When the Gram matrix $\Sigma = \mathbb E[XX^\top]$ of
the predictors is known and invertible, the projection estimate
$\widehat w=\Sigma^{-1}\frac1n\sum_{i\le n}Y_iX_i$ needs no other tuning: for $n\ge1$ independent
copies of $(X,Y)$, square-integrable coordinates of $X$ and $\mathbb E[Y^2\mid X]\le m^2$ almost
surely, its expected excess risk is at most $m^2d/n$.

* `CSLibExt.MachineLearning.GeneralizationBounds.knownGramEstimate`: the projection estimate.
* `CSLibExt.MachineLearning.GeneralizationBounds.integral_risk_knownGramEstimate_sub_iInf_le`: the
  bound on the expected excess risk.

The squared loss and the risk come from `CSLibExt.ComputerScience.SquaredExcessRisk` and
`CSLibExt.MachineLearning.GeneralizationBounds.FiniteClass`, and the Gram matrix of the law of
$(X, Y)$ is `popGram Prod.fst` of `MathlibExt.Probability.Statistics.LinearModel.OLSConsistency`.

## References

* J. Mourtada, T. Vaškevičius and N. Zhivotovskiy, *Distribution-free robust linear regression*,
  Mathematical Statistics and Learning 4 (2021), <https://doi.org/10.4171/MSL/27>.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Matrix
open MathlibExt.Probability.Statistics.LinearModel (popGram popGram_transpose)
open scoped ENNReal

namespace CSLibExt.MachineLearning.GeneralizationBounds

variable {d : ℕ}

/-- **Projection estimate with a known Gram matrix: for integers $d, n \ge 0$, a $d \times d$ real
matrix $\Sigma$ and a sample $(X_1, Y_1), \dots, (X_n, Y_n)$ in $\mathbb R^d \times \mathbb R$, the
estimate is $\widehat w = \Sigma^{-1} \frac1n \sum_{i \le n} Y_i X_i$.** Here $\Sigma^{-1}$ is the
inverse of $\Sigma$ when $\Sigma$ is invertible, and $0$ otherwise. For $n=0$ the estimate is
zero by convention.

Source: J. Mourtada, T. Vaškevičius and N. Zhivotovskiy, *Distribution-free robust linear
regression*, Mathematical Statistics and Learning 4 (2021),
<https://doi.org/10.4171/MSL/27>, Section 2, (2.3); introduced here, as notation. -/
noncomputable def knownGramEstimate {n : ℕ} (G : Matrix (Fin d) (Fin d) ℝ)
    (S : Fin n → (Fin d → ℝ) × ℝ) : Fin d → ℝ :=
  G⁻¹ *ᵥ ((n : ℝ)⁻¹ • ∑ i, (S i).2 • (S i).1)

variable {ν : Measure ((Fin d → ℝ) × ℝ)} {m : ℝ}

-- The quadratic form of a matrix, written over the coordinates.
private theorem dotProduct_mulVec_self (S : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    v ⬝ᵥ (S *ᵥ v) = ∑ k, ∑ l, S k l * (v k * v l) := by
  simp only [dotProduct, mulVec, mul_sum]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

-- The square of a linear form, written over the coordinates.
private theorem dotProduct_sq (v x : Fin d → ℝ) :
    (v ⬝ᵥ x) ^ 2 = ∑ k, ∑ l, v k * v l * (x k * x l) := by
  rw [sq, dotProduct, sum_mul_sum]
  exact sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ by ring

-- Under the moment condition, `p.2 * f p.1` is square integrable when `f p.1` is.
private theorem memLp_snd_mul
    (hY : ∀ g : (Fin d → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * g p.1 ∂ν ≤ ENNReal.ofReal (m ^ 2) * ∫⁻ p, g p.1 ∂ν)
    {f : (Fin d → ℝ) → ℝ} (hf : Measurable f)
    (hf2 : MemLp (fun p : (Fin d → ℝ) × ℝ ↦ f p.1) 2 ν) :
    MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.2 * f p.1) 2 ν := by
  have hmeas : Measurable fun p : (Fin d → ℝ) × ℝ ↦ p.2 * f p.1 :=
    measurable_snd.mul (hf.comp measurable_fst)
  have hfin : ∫⁻ p, ENNReal.ofReal (f p.1 ^ 2) ∂ν < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ sq_nonneg _)).1 hf2.integrable_sq.2
  refine (memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable).2
    ⟨(hmeas.pow_const 2).aestronglyMeasurable, ?_⟩
  refine (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p ↦ sq_nonneg _)).2 ?_
  calc ∫⁻ p, ENNReal.ofReal ((p.2 * f p.1) ^ 2) ∂ν
      = ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * ENNReal.ofReal (f p.1 ^ 2) ∂ν :=
        lintegral_congr fun p ↦ by rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
    _ ≤ ENNReal.ofReal (m ^ 2) * ∫⁻ p, ENNReal.ofReal (f p.1 ^ 2) ∂ν :=
        hY (fun x ↦ ENNReal.ofReal (f x ^ 2)) (ENNReal.measurable_ofReal.comp (hf.pow_const 2))
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

-- The quadratic form of the Gram matrix is the second moment of the linear form.
private theorem integral_dotProduct_sq
    (hX : ∀ k, MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.1 k) 2 ν) (v : Fin d → ℝ) :
    ∫ p, (v ⬝ᵥ p.1) ^ 2 ∂ν = v ⬝ᵥ (popGram Prod.fst ν *ᵥ v) := by
  have hi : ∀ k l, Integrable (fun p : (Fin d → ℝ) × ℝ ↦ p.1 k * p.1 l) ν :=
    fun k l ↦ (hX k).integrable_mul (hX l)
  rw [dotProduct_mulVec_self]
  simp_rw [dotProduct_sq]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hi k l).const_mul _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ (hi k l).const_mul _]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, popGram, of_apply]
  ring

-- The risk of a linear predictor is a quadratic function of its coefficients.
private theorem risk_eq [IsProbabilityMeasure ν]
    (hX : ∀ k, MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.1 k) 2 ν)
    (hY : ∀ g : (Fin d → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * g p.1 ∂ν ≤ ENNReal.ofReal (m ^ 2) * ∫⁻ p, g p.1 ∂ν)
    (w : Fin d → ℝ) :
    risk squaredLoss ν (fun x ↦ w ⬝ᵥ x) = w ⬝ᵥ (popGram Prod.fst ν *ᵥ w) -
      2 * (w ⬝ᵥ fun k ↦ ∫ p, p.2 * p.1 k ∂ν) + ∫ p, p.2 ^ 2 ∂ν := by
  have hyx : ∀ k, Integrable (fun p : (Fin d → ℝ) × ℝ ↦ p.2 * p.1 k) ν := fun k ↦
    (memLp_snd_mul hY (measurable_pi_apply k) (hX k)).integrable one_le_two
  have hy : MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.2) 2 ν := by
    simpa using memLp_snd_mul hY (f := fun _ ↦ (1 : ℝ)) measurable_const (memLp_const 1)
  have hsq : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ (w ⬝ᵥ p.1) ^ 2) ν := by
    simp_rw [dotProduct_sq]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      ((hX k).integrable_mul (hX l)).const_mul _
  have hcross : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ ∑ k, w k * (p.2 * p.1 k)) ν :=
    integrable_finsetSum _ fun k _ ↦ (hyx k).const_mul _
  have e : ∀ p : (Fin d → ℝ) × ℝ, squaredLoss (fun x ↦ w ⬝ᵥ x) p =
      (w ⬝ᵥ p.1) ^ 2 - 2 * ∑ k, w k * (p.2 * p.1 k) + p.2 ^ 2 := fun p ↦ by
    have : ∑ k, w k * (p.2 * p.1 k) = p.2 * (w ⬝ᵥ p.1) := by
      rw [dotProduct, mul_sum]
      exact sum_congr rfl fun k _ ↦ by ring
    rw [this, squaredLoss]
    ring
  have h1 : Integrable (fun p : (Fin d → ℝ) × ℝ ↦
      (w ⬝ᵥ p.1) ^ 2 - 2 * ∑ k, w k * (p.2 * p.1 k)) ν := hsq.sub (hcross.const_mul 2)
  have h2 : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ 2 * ∑ k, w k * (p.2 * p.1 k)) ν :=
    hcross.const_mul 2
  rw [risk]
  simp_rw [e]
  rw [integral_add h1 hy.integrable_sq, integral_sub hsq h2, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ (hyx k).const_mul _, integral_dotProduct_sq hX]
  simp_rw [integral_const_mul]
  rfl

-- For independent observations of law `ν` and centred square-integrable `φ`, `ψ`, the mean product
-- of the sample means of `φ` and `ψ` is the mean product of `φ` and `ψ` divided by `n`.
private theorem integral_mean_mul_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n : ℕ} [NeZero n] {Z : Fin n → Ω → (Fin d → ℝ) × ℝ}
    (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P) (hlaw : ∀ i, P.map (Z i) = ν)
    {φ ψ : (Fin d → ℝ) × ℝ → ℝ} (hφ : Measurable φ) (hψ : Measurable ψ) (hφ2 : MemLp φ 2 ν)
    (hψ2 : MemLp ψ 2 ν) (hφ0 : ∫ p, φ p ∂ν = 0) :
    ∫ ω, ((n : ℝ)⁻¹ * ∑ i, φ (Z i ω)) * ((n : ℝ)⁻¹ * ∑ j, ψ (Z j ω)) ∂P =
      (n : ℝ)⁻¹ * ∫ p, φ p * ψ p ∂ν := by
  have hP : ∀ i {f : (Fin d → ℝ) × ℝ → ℝ}, Measurable f → MemLp f 2 ν →
      MemLp (fun ω ↦ f (Z i ω)) 2 P := fun i f hf hf2 ↦ by
    rw [← hlaw i] at hf2
    exact (memLp_map_measure_iff hf.aestronglyMeasurable (hZm i).aemeasurable).1 hf2
  have hint : ∀ i j, Integrable (fun ω ↦ φ (Z i ω) * ψ (Z j ω)) P := fun i j ↦
    (hP i hφ hφ2).integrable_mul (hP j hψ hψ2)
  have hmap : ∀ i {f : (Fin d → ℝ) × ℝ → ℝ}, Measurable f →
      ∫ ω, f (Z i ω) ∂P = ∫ p, f p ∂ν := fun i f hf ↦ by
    rw [← hlaw i, integral_map (hZm i).aemeasurable hf.aestronglyMeasurable]
  have hij : ∀ i j, ∫ ω, φ (Z i ω) * ψ (Z j ω) ∂P =
      if i = j then ∫ p, φ p * ψ p ∂ν else 0 := by
    intro i j
    split_ifs with h
    · subst h
      exact hmap i (hφ.mul hψ)
    · have hm := ((hind.indepFun h).comp hφ hψ).integral_fun_mul_eq_mul_integral
        (hφ.comp (hZm i)).aestronglyMeasurable (hψ.comp (hZm j)).aestronglyMeasurable
      have h0 : ∫ ω, (φ ∘ Z i) ω ∂P = 0 := (hmap i hφ).trans hφ0
      rwa [h0, zero_mul] at hm
  calc ∫ ω, ((n : ℝ)⁻¹ * ∑ i, φ (Z i ω)) * ((n : ℝ)⁻¹ * ∑ j, ψ (Z j ω)) ∂P
      = ∫ ω, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ i, ∑ j, φ (Z i ω) * ψ (Z j ω) ∂P := by
        congr 1 with ω
        rw [← sum_mul_sum]
        ring
    _ = (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ i, ∑ j, ∫ ω, φ (Z i ω) * ψ (Z j ω) ∂P := by
        rw [integral_const_mul,
          integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
        congr 1
        exact sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint i j
    _ = (n : ℝ)⁻¹ * ∫ p, φ p * ψ p ∂ν := by
        simp_rw [hij, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
        field_simp

-- When the Gram matrix is invertible, its inverse is positive semidefinite.
private theorem dotProduct_inv_mulVec_nonneg
    (hX : ∀ k, MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.1 k) 2 ν) (hG : IsUnit (popGram Prod.fst ν).det)
    (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ ((popGram Prod.fst ν)⁻¹ *ᵥ v) := by
  have h := integral_dotProduct_sq hX ((popGram Prod.fst ν)⁻¹ *ᵥ v)
  rw [mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec, dotProduct_comm] at h
  rw [← h]
  exact integral_nonneg fun p ↦ sq_nonneg _

-- The excess risk of a linear predictor over the predictor of `Σ⁻¹ E[Y X]` is a quadratic form.
private theorem risk_eq_add [IsProbabilityMeasure ν]
    (hX : ∀ k, MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.1 k) 2 ν) (hG : IsUnit (popGram Prod.fst ν).det)
    (hY : ∀ g : (Fin d → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * g p.1 ∂ν ≤ ENNReal.ofReal (m ^ 2) * ∫⁻ p, g p.1 ∂ν)
    (w : Fin d → ℝ) :
    risk squaredLoss ν (fun x ↦ w ⬝ᵥ x) = risk squaredLoss ν
      (fun x ↦ ((popGram Prod.fst ν)⁻¹ *ᵥ fun k ↦ ∫ p, p.2 * p.1 k ∂ν) ⬝ᵥ x) +
      (w - (popGram Prod.fst ν)⁻¹ *ᵥ fun k ↦ ∫ p, p.2 * p.1 k ∂ν) ⬝ᵥ
        (popGram Prod.fst ν *ᵥ (w - (popGram Prod.fst ν)⁻¹ *ᵥ fun k ↦ ∫ p, p.2 * p.1 k ∂ν)) := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = popGram Prod.fst ν := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin d → ℝ, b = fun k ↦ ∫ p, p.2 * p.1 k ∂ν := ⟨_, rfl⟩
  rw [risk_eq hX hY, risk_eq hX hY, ← hGdef, ← hb]
  rw [← hGdef] at hG
  have hGw : G *ᵥ (G⁻¹ *ᵥ b) = b := by rw [mulVec_mulVec, mul_nonsing_inv G hG, one_mulVec]
  have hc : (G⁻¹ *ᵥ b) ⬝ᵥ (G *ᵥ w) = w ⬝ᵥ b := by
    have hS : G.IsSymm := hGdef ▸ popGram_transpose Prod.fst ν
    rw [hS.dotProduct_mulVec_comm, hGw]
  rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, hGw, hc]
  ring

-- The mean of the quadratic form of `Σ⁻¹` at the centred products `Y X - E[Y X]` is at most
-- `m² d`.
private theorem sum_inv_mul_integral_le [IsProbabilityMeasure ν]
    (hX : ∀ k, MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.1 k) 2 ν) (hG : IsUnit (popGram Prod.fst ν).det)
    (hY : ∀ g : (Fin d → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * g p.1 ∂ν ≤ ENNReal.ofReal (m ^ 2) * ∫⁻ p, g p.1 ∂ν) :
    ∑ k, ∑ l, (popGram Prod.fst ν)⁻¹ k l * ∫ p, (p.2 * p.1 k - ∫ q, q.2 * q.1 k ∂ν) *
      (p.2 * p.1 l - ∫ q, q.2 * q.1 l ∂ν) ∂ν ≤ m ^ 2 * d := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = popGram Prod.fst ν := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin d → ℝ, b = fun k ↦ ∫ p, p.2 * p.1 k ∂ν := ⟨_, rfl⟩
  have hbk : ∀ k, ∫ p, p.2 * p.1 k ∂ν = b k := fun k ↦ by rw [hb]
  simp_rw [hbk, ← hGdef]
  have hyx2 : ∀ k, MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.2 * p.1 k) 2 ν := fun k ↦
    memLp_snd_mul hY (measurable_pi_apply k) (hX k)
  obtain ⟨qA, hqA_def⟩ : ∃ q : (Fin d → ℝ) → ℝ, q = fun x ↦ ∑ k, ∑ l, G⁻¹ k l * (x k * x l) :=
    ⟨_, rfl⟩
  have hqA_nonneg : ∀ x, 0 ≤ qA x := fun x ↦ by
    have h := dotProduct_inv_mulVec_nonneg hX hG x
    rw [dotProduct_mulVec_self, ← hGdef] at h
    simpa only [hqA_def] using h
  have hqA_meas : Measurable qA := hqA_def ▸ Finset.measurable_sum _ fun k _ ↦
    Finset.measurable_sum _ fun l _ ↦
      ((measurable_pi_apply k).mul (measurable_pi_apply l)).const_mul _
  have e2 : ∀ p : (Fin d → ℝ) × ℝ, p.2 ^ 2 * qA p.1 =
      ∑ k, ∑ l, G⁻¹ k l * ((p.2 * p.1 k) * (p.2 * p.1 l)) := fun p ↦ by
    rw [hqA_def, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ ↦ by ring
  have hi2 : ∀ k l, Integrable (fun p : (Fin d → ℝ) × ℝ ↦ (p.2 * p.1 k) * (p.2 * p.1 l)) ν :=
    fun k l ↦ (hyx2 k).integrable_mul (hyx2 l)
  have hqA_int : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ qA p.1) ν := hqA_def ▸
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦
      ((hX k).integrable_mul (hX l)).const_mul _
  have hyqA_int : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ p.2 ^ 2 * qA p.1) ν := by
    simp_rw [e2]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hi2 k l).const_mul _
  -- the moment condition at `g = qA`
  have hI : ∫ p, p.2 ^ 2 * qA p.1 ∂ν ≤ m ^ 2 * ∫ p, qA p.1 ∂ν := by
    have h := hY (fun x ↦ ENNReal.ofReal (qA x)) (ENNReal.measurable_ofReal.comp hqA_meas)
    rw [← ofReal_integral_eq_lintegral_ofReal hqA_int (ae_of_all _ fun p ↦ hqA_nonneg p.1)] at h
    have h' : ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * ENNReal.ofReal (qA p.1) ∂ν =
        ENNReal.ofReal (∫ p, p.2 ^ 2 * qA p.1 ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal hyqA_int
        (ae_of_all _ fun p ↦ mul_nonneg (sq_nonneg _) (hqA_nonneg p.1))]
      exact lintegral_congr fun p ↦ by rw [ENNReal.ofReal_mul (sq_nonneg _)]
    rw [h', ← ENNReal.ofReal_mul (sq_nonneg m)] at h
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (sq_nonneg m) (integral_nonneg fun p : (Fin d → ℝ) × ℝ ↦ hqA_nonneg p.1))).1 h
  -- the mean of `qA` is the trace of `Σ⁻¹ Σ`
  have htrace : ∫ p, qA p.1 ∂ν = d := by
    have hGT : Gᵀ = G := hGdef ▸ popGram_transpose Prod.fst ν
    simp only [hqA_def]
    rw [integral_finsetSum]
    swap
    · exact fun k _ ↦ integrable_finsetSum _ fun l _ ↦ ((hX k).integrable_mul (hX l)).const_mul _
    have h : ∀ k, ∫ p : (Fin d → ℝ) × ℝ, ∑ l, G⁻¹ k l * (p.1 k * p.1 l) ∂ν = (G⁻¹ * G) k k :=
      fun k ↦ by
        rw [integral_finsetSum, Matrix.mul_apply]
        · refine sum_congr rfl fun l _ ↦ ?_
          rw [integral_const_mul, ← hGT, transpose_apply, hGdef, popGram, of_apply]
        · exact fun l _ ↦ ((hX k).integrable_mul (hX l)).const_mul _
    simp_rw [h]
    rw [nonsing_inv_mul G (hGdef ▸ hG)]
    simp
  -- each mean product of centred products
  have hC : ∀ k l, ∫ p, (p.2 * p.1 k - b k) * (p.2 * p.1 l - b l) ∂ν =
      ∫ p, (p.2 * p.1 k) * (p.2 * p.1 l) ∂ν - b k * b l := fun k l ↦ by
    rw [hb]
    exact covariance_eq_sub (hyx2 k) (hyx2 l)
  have hsplit : ∑ k, ∑ l, G⁻¹ k l * ∫ p, (p.2 * p.1 k - b k) * (p.2 * p.1 l - b l) ∂ν =
      ∫ p, p.2 ^ 2 * qA p.1 ∂ν - b ⬝ᵥ (G⁻¹ *ᵥ b) := by
    have hsum : ∫ p, ∑ k, ∑ l, G⁻¹ k l * ((p.2 * p.1 k) * (p.2 * p.1 l)) ∂ν =
        ∑ k, ∑ l, G⁻¹ k l * ∫ p, (p.2 * p.1 k) * (p.2 * p.1 l) ∂ν := by
      rw [integral_finsetSum]
      · refine sum_congr rfl fun k _ ↦ ?_
        rw [integral_finsetSum]
        · exact sum_congr rfl fun l _ ↦ integral_const_mul _ _
        · exact fun l _ ↦ (hi2 k l).const_mul _
      · exact fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hi2 k l).const_mul _
    simp_rw [hC, mul_sub, sum_sub_distrib, e2]
    rw [dotProduct_mulVec_self, hsum]
  have hbAb : 0 ≤ b ⬝ᵥ (G⁻¹ *ᵥ b) := hGdef ▸ dotProduct_inv_mulVec_nonneg hX hG b
  rw [hsplit]
  nlinarith [hI, htrace]

/-- **Linear aggregation upper bound with a known Gram matrix. Let $d \ge 0$ and $n \ge 1$ be
integers and let $(X_1, Y_1), \dots, (X_n, Y_n)$ be independent measurable random variables in
$\mathbb R^d \times \mathbb R$ under a probability measure, each with law $\nu$, a probability
measure. Suppose that every coordinate of $X$ is square integrable under $\nu$, that the Gram
matrix $\Sigma = \mathbb E[XX^\top]$ is invertible, and that, for a real $m$,
$\mathbb E[Y^2 g(X)] \le m^2\,\mathbb E[g(X)]$ for every measurable $g \ge 0$. With the risk
$R(w) = \mathbb E[(\langle w, X\rangle - Y)^2]$ of the linear predictor
$x \mapsto \langle w, x\rangle$, the projection estimate
$\widehat w = \Sigma^{-1} \frac1n \sum_{i \le n} Y_i X_i$ satisfies
$\mathbb E R(\widehat w) - \inf_{w \in \mathbb R^d} R(w) \le m^2 d / n$.** Here $(X, Y)$ has law
$\nu$, $R$ is computed under $\nu$ on a fresh pair, and the outer mean is over the sample. The
condition on $Y$ is the statement $\mathbb E[Y^2 \mid X] \le m^2$ almost surely, written without
conditional expectations. A bound for every $x$ implies this almost-sure bound, which need not
hold at null inputs for a particular version of the conditional law. The test integrals use
$[0,\infty]$, so no separate integrability assumption on $Y^2$ is needed.

Source: J. Mourtada, T. Vaškevičius and N. Zhivotovskiy, *Distribution-free robust linear
regression*, Mathematical Statistics and Learning 4 (2021),
<https://doi.org/10.4171/MSL/27>, Section 2, (2.2)–(2.4) and footnote 1. -/
theorem integral_risk_knownGramEstimate_sub_iInf_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure ν] {n : ℕ} [NeZero n]
    {Z : Fin n → Ω → (Fin d → ℝ) × ℝ} (hZm : ∀ i, Measurable (Z i)) (hind : iIndepFun Z P)
    (hlaw : ∀ i, P.map (Z i) = ν) (hX : ∀ k, MemLp (fun p : (Fin d → ℝ) × ℝ ↦ p.1 k) 2 ν)
    (hG : IsUnit (popGram Prod.fst ν).det)
    (hY : ∀ g : (Fin d → ℝ) → ℝ≥0∞, Measurable g →
      ∫⁻ p, ENNReal.ofReal (p.2 ^ 2) * g p.1 ∂ν ≤ ENNReal.ofReal (m ^ 2) * ∫⁻ p, g p.1 ∂ν) :
    ∫ ω, risk squaredLoss ν
        (fun x ↦ knownGramEstimate (popGram Prod.fst ν) (fun i ↦ Z i ω) ⬝ᵥ x) ∂P -
      ⨅ w : Fin d → ℝ, risk squaredLoss ν (fun x ↦ w ⬝ᵥ x) ≤ m ^ 2 * d / n := by
  have hT := sum_inv_mul_integral_le hX hG hY
  have hexcess := risk_eq_add hX hG hY
  have hq : ∀ v, 0 ≤ v ⬝ᵥ (popGram Prod.fst ν *ᵥ v) := fun v ↦
    integral_dotProduct_sq hX v ▸ integral_nonneg fun p ↦ sq_nonneg _
  obtain ⟨G, hGdef⟩ : ∃ G, G = popGram Prod.fst ν := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin d → ℝ, b = fun k ↦ ∫ p, p.2 * p.1 k ∂ν := ⟨_, rfl⟩
  have hbk : ∀ k, ∫ p, p.2 * p.1 k ∂ν = b k := fun k ↦ by rw [hb]
  rw [← hGdef] at hG hT hexcess hq ⊢
  rw [← hb] at hexcess
  simp_rw [hbk] at hT
  obtain ⟨wstar, hwstar⟩ : ∃ w, w = G⁻¹ *ᵥ b := ⟨_, rfl⟩
  rw [← hwstar] at hexcess
  have hinf : ⨅ w : Fin d → ℝ, risk squaredLoss ν (fun x ↦ w ⬝ᵥ x) =
      risk squaredLoss ν (fun x ↦ wstar ⬝ᵥ x) := by
    refine le_antisymm (ciInf_le ⟨risk squaredLoss ν (fun x ↦ wstar ⬝ᵥ x), ?_⟩ wstar)
      (le_ciInf fun w ↦ ?_)
    · rintro _ ⟨w, rfl⟩
      linarith [hexcess w, hq (w - wstar)]
    · linarith [hexcess w, hq (w - wstar)]
  -- the centred products `Y X_k - b_k` and their sample means
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin d → (Fin d → ℝ) × ℝ → ℝ, φ = fun k p ↦ p.2 * p.1 k - b k :=
    ⟨_, rfl⟩
  have hφm : ∀ k, Measurable (φ k) := fun k ↦ hφ ▸
    (measurable_snd.mul ((measurable_pi_apply k).comp measurable_fst)).sub_const _
  have hφ2 : ∀ k, MemLp (φ k) 2 ν := fun k ↦ hφ ▸
    (memLp_snd_mul hY (measurable_pi_apply k) (hX k)).sub (memLp_const _)
  have hφ0 : ∀ k, ∫ p, φ k p ∂ν = 0 := fun k ↦ by
    simp only [hφ]
    rw [integral_sub ((memLp_snd_mul hY (measurable_pi_apply k) (hX k)).integrable one_le_two)
      (integrable_const _), integral_const, probReal_univ, one_smul, hbk, sub_self]
  have hφP : ∀ i k, MemLp (fun ω ↦ φ k (Z i ω)) 2 P := fun i k ↦
    (memLp_map_measure_iff (hφm k).aestronglyMeasurable (hZm i).aemeasurable).1
      ((hlaw i).symm ▸ hφ2 k)
  have hu : ∀ k, MemLp (fun ω ↦ (n : ℝ)⁻¹ * ∑ i, φ k (Z i ω)) 2 P := fun k ↦ by
    have h : MemLp (fun ω ↦ ∑ i, φ k (Z i ω)) 2 P := memLp_finsetSum _ fun i _ ↦ hφP i k
    exact h.const_mul _
  have huu : ∀ k l, Integrable (fun ω ↦
      ((n : ℝ)⁻¹ * ∑ i, φ k (Z i ω)) * ((n : ℝ)⁻¹ * ∑ j, φ l (Z j ω))) P := fun k l ↦
    (hu k).integrable_mul (hu l)
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  -- the excess risk of the estimate, written through the sample means
  have hR : ∀ ω, risk squaredLoss ν (fun x ↦ knownGramEstimate G (fun i ↦ Z i ω) ⬝ᵥ x) =
      risk squaredLoss ν (fun x ↦ wstar ⬝ᵥ x) + ∑ k, ∑ l, G⁻¹ k l *
        (((n : ℝ)⁻¹ * ∑ i, φ k (Z i ω)) * ((n : ℝ)⁻¹ * ∑ j, φ l (Z j ω))) := fun ω ↦ by
    have hŵ : knownGramEstimate G (fun i ↦ Z i ω) - wstar =
        G⁻¹ *ᵥ fun k ↦ (n : ℝ)⁻¹ * ∑ i, φ k (Z i ω) := by
      rw [knownGramEstimate, hwstar, ← mulVec_sub]
      congr 1
      funext k
      have := hn.ne'
      simp only [hφ, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [hexcess, hŵ, mulVec_mulVec, mul_nonsing_inv G hG, one_mulVec, dotProduct_comm,
      dotProduct_mulVec_self]
  have hsum_int : Integrable (fun ω ↦ ∑ k, ∑ l, G⁻¹ k l *
      (((n : ℝ)⁻¹ * ∑ i, φ k (Z i ω)) * ((n : ℝ)⁻¹ * ∑ j, φ l (Z j ω)))) P :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (huu k l).const_mul _
  simp_rw [hR]
  rw [integral_add (integrable_const _) hsum_int, integral_const, probReal_univ, one_smul, hinf,
    add_sub_cancel_left, integral_finsetSum]
  swap
  · exact fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (huu k l).const_mul _
  calc ∑ k, ∫ ω, ∑ l, G⁻¹ k l * (((n : ℝ)⁻¹ * ∑ i, φ k (Z i ω)) *
        ((n : ℝ)⁻¹ * ∑ j, φ l (Z j ω))) ∂P
      = (n : ℝ)⁻¹ * ∑ k, ∑ l, G⁻¹ k l * ∫ p, φ k p * φ l p ∂ν := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [integral_finsetSum, mul_sum]
        swap
        · exact fun l _ ↦ (huu k l).const_mul _
        refine sum_congr rfl fun l _ ↦ ?_
        rw [integral_const_mul, integral_mean_mul_mean hZm hind hlaw (hφm k) (hφm l) (hφ2 k)
          (hφ2 l) (hφ0 k)]
        ring
    _ ≤ (n : ℝ)⁻¹ * (m ^ 2 * d) := by
        refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hT) (inv_nonneg.2 hn.le)
        simp only [hφ]
    _ = m ^ 2 * d / n := by ring

end CSLibExt.MachineLearning.GeneralizationBounds
