/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.CableTimeDependent
import Domains.Biology.Neuroscience.SlowFeature
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
**Reflecting interval with uniform probability.** On $[0,\pi]$ take $p=1/\pi$ and $K=1$.
The normalized constant and cosine modes have eigenvalues $0,1,4,9,\ldots$.
-/

noncomputable section

namespace DomainsTest.Biology.Neuroscience.SlowFeature

open Real MeasureTheory Set Filter Domains.Biology.Neuroscience.SlowFeature
open scoped NNReal ENNReal Topology BoundedContinuousFunction

private abbrev V := Icc (0 : ℝ) π
private abbrev ν := volume.restrict V
private def density : ℝ≥0 := ⟨π⁻¹, inv_nonneg.mpr pi_pos.le⟩
private abbrev p := fun _ : ℝ ↦ density
private abbrev μ := ν.withDensity (fun x ↦ (p x : ℝ≥0∞))
private abbrev axis := fun _ : Fin 1 ↦ (1 : ℝ)
private abbrev K := fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
private abbrev D := operator axis p K
private abbrev B (f g : ℝ → ℝ) := ∫ x, energyDensity axis p K f g x ∂ν
private abbrev A : Set (ℝ → ℝ) := {g | ContDiff ℝ 2 g ∧ deriv g 0 = 0 ∧ deriv g π = 0}

private theorem measure_integral (f : ℝ → ℝ) : (∫ x, f x ∂μ) = π⁻¹ * ∫ x in 0..π, f x := by
  rw [integral_withDensity_eq_integral_smul measurable_const, intervalIntegral.integral_of_le
    pi_pos.le, setIntegral_congr_set Ioc_ae_eq_Icc]
  exact integral_const_mul _ _

private theorem density_normalized : (∫ x, (p x : ℝ) ∂ν) = 1 := by
  change (∫ _ in V, π⁻¹) = 1
  simp [Real.volume_Icc, pi_pos.le, pi_ne_zero, Measure.real]

private instance instProbabilityInterval : IsProbabilityMeasure μ := by
  apply isProbabilityMeasure_iff_real.mpr
  calc
    μ.real univ = ∫ _, (1 : ℝ) ∂μ := by simp
    _ = 1 := by
      rw [integral_withDensity_eq_integral_smul measurable_const]
      simpa only [NNReal.smul_def, smul_eq_mul, mul_one] using density_normalized

private theorem interval_flux (g : ℝ → ℝ) (x : ℝ) (i : Fin 1) :
    flux axis p K g x i = π⁻¹ * deriv g x := by
  change π⁻¹ * (Matrix.mulVec (K x) (grad axis g x)) i = _
  simp [grad, K, axis]

private theorem interval_operator {g : ℝ → ℝ} (hg : Differentiable ℝ (deriv g)) (x : ℝ) :
    D g x = -deriv (deriv g) x := by
  simp only [D, operator, div, grad, Fin.sum_univ_one, interval_flux, axis,
    fderiv_apply_one_eq_deriv, deriv_const_mul _ (hg x)]
  change -(π⁻¹ * _) / π⁻¹ = _
  field_simp [pi_ne_zero]

private theorem interval_energy (f g : ℝ → ℝ) :
    B f g = π⁻¹ * ∫ x in 0..π, deriv f x * deriv g x := by
  rw [← measure_integral]
  rw [integral_withDensity_eq_integral_smul measurable_const]
  simp [energyDensity, grad, K, axis, B, dotProduct, NNReal.smul_def]

private theorem interval_green : GreenOn A ν axis p K := by
  intro f hf g hg
  have hfc : ContDiff ℝ 1 (deriv f) := hf.1.deriv'
  have hgc : ContDiff ℝ 1 (deriv g) := hg.1.deriv'
  have hgcc : ContDiff ℝ 0 (deriv (deriv g)) := hgc.deriv'
  have hdg := hgc.differentiable (by norm_num)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (a := 0) (b := π) (fun x _ ↦ (hf.1.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ ↦ (hdg x).hasDerivAt) (hfc.continuous.intervalIntegrable ..)
    (hgcc.continuous.intervalIntegrable ..)
  change (∫ x, f x * D g x ∂μ) = B f g
  rw [measure_integral, interval_energy]
  simp only [interval_operator hdg, mul_neg, intervalIntegral.integral_neg]
  rw [hibp, hg.2.1, hg.2.2]
  ring

open MathlibExt.Biology.Biophysics.CableTimeDependent

private def amplitude (k : ℕ) : ℝ := if k = 0 then 1 else √2
private def mode (k : ℕ) (x : ℝ) := amplitude k * cosMode π k x

private theorem mode_eq (k : ℕ) (x : ℝ) : mode k x = amplitude k * cos (k * x) := by
  simp [mode, cosMode, pi_ne_zero]

private theorem mode_deriv (k : ℕ) :
    deriv (mode k) = fun x ↦ amplitude k * deriv (cosMode π k) x := by
  funext x
  exact ((hasDerivAt_cosMode π k x).differentiableAt.hasDerivAt.const_mul (amplitude k)).deriv

private theorem mode_mem (k : ℕ) : mode k ∈ A := by
  refine ⟨?_, ?_, ?_⟩
  · unfold mode cosMode
    fun_prop
  · simp only [mode_deriv, deriv_cosMode_zero, mul_zero]
  · simp only [mode_deriv, deriv_cosMode_length pi_ne_zero, mul_zero]

private theorem mode_eigen (k : ℕ) (x : ℝ) : D (mode k) x = (k : ℝ) ^ 2 * mode k x := by
  have hc : ContDiff ℝ 1 (deriv (mode k)) := (mode_mem k).1.deriv'
  rw [interval_operator (hc.differentiable (by norm_num))]
  rw [mode_deriv, ((hasDerivAt_deriv_cosMode π k x).const_mul (amplitude k)).deriv]
  simp [mode, pi_ne_zero]
  ring

private theorem mode_gram (i j : ℕ) :
    (∫ x, mode i x * mode j x ∂μ) = if i = j then 1 else 0 := by
  rw [measure_integral]
  have hmul (x : ℝ) : mode i x * mode j x =
      (amplitude i * amplitude j) * (cosMode π i x * cosMode π j x) := by unfold mode; ring
  simp_rw [hmul, intervalIntegral.integral_const_mul, integral_cosMode_mul_cosMode pi_ne_zero]
  by_cases hij : i = j
  · subst i
    by_cases hj : j = 0
    · simp [amplitude, hj, pi_ne_zero]
    · simp [amplitude, hj, Real.mul_self_sqrt]
      field_simp
  · simp [hij]

private def wave (k : ℤ) : C(V, ℝ) := ⟨fun x ↦ cos (k * (x : ℝ)), by fun_prop⟩
private abbrev waves := Submodule.span ℝ (range wave)

private theorem wave_mem (k : ℤ) : wave k ∈ waves := Submodule.subset_span (mem_range_self k)

private theorem wave_mul (m n : ℤ) : wave m * wave n ∈ waves := by
  have hprod : wave m * wave n = (1 / 2 : ℝ) • (wave (m - n) + wave (m + n)) := by
    ext x
    change cos _ * cos _ = (1 / 2 : ℝ) * (cos _ + cos _)
    push_cast
    rw [sub_mul, add_mul, ← two_mul_cos_mul_cos]
    ring
  rw [hprod]
  exact waves.smul_mem _ (waves.add_mem (wave_mem _) (wave_mem _))

private theorem wave_zero : wave 0 = 1 := by ext; simp [wave]

private def waveAlgebra : Subalgebra ℝ C(V, ℝ) where
  carrier := waves
  add_mem' := waves.add_mem
  zero_mem' := waves.zero_mem
  mul_mem' {x y} hx hy := by
    have hmul : waves * waves ≤ waves := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨m, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
      exact wave_mul m n
    exact hmul (Submodule.mul_mem_mul hx hy)
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← wave_zero]
    exact waves.smul_mem _ (wave_mem 0)
  one_mem' := wave_zero ▸ wave_mem 0

private theorem waves_dense (f : C(V, ℝ)) : f ∈ closure (waves : Set C(V, ℝ)) := by
  apply ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints waveAlgebra
  intro x y hxy
  refine ⟨wave 1, ⟨wave 1, wave_mem 1, rfl⟩, ?_⟩
  simp only [wave, ContinuousMap.coe_mk, Int.cast_one, one_mul]
  exact fun he ↦ hxy (Subtype.ext (strictAntiOn_cos.injOn x.property y.property he))

private def clip : C(ℝ, V) := ⟨projIcc 0 π pi_pos.le, continuous_projIcc⟩

private def extend : C(V, ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (BoundedContinuousFunction.compContinuousCLM ℝ ℝ clip).comp
    (ContinuousMap.linearIsometryBoundedOfCompact V ℝ ℝ).toLinearIsometry.toContinuousLinearMap

private abbrev H := Lp ℝ 2 μ
private def toHilbert : C(V, ℝ) →L[ℝ] H := (BoundedContinuousFunction.toLp 2 μ ℝ).comp extend

private theorem supported : ∀ᵐ x ∂μ, x ∈ V :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

private theorem toHilbert_rep (f : C(V, ℝ)) :
    ⇑(toHilbert f) =ᵐ[μ] fun x ↦ f (clip x) := (extend f).coeFn_toLp 2 μ ℝ

private def vector (k : ℕ) : H := amplitude k • toHilbert (wave k)

private theorem vector_rep (k : ℕ) : ⇑(vector k) =ᵐ[μ] mode k := by
  filter_upwards [Lp.coeFn_smul (amplitude k) (toHilbert (wave k)), toHilbert_rep (wave k),
    supported] with x hs hc hx
  rw [vector, hs]
  change amplitude k * (toHilbert (wave k)) x = _
  rw [hc, mode_eq]
  simp [clip, projIcc_of_mem _ hx, wave]

private theorem vectors_orthonormal : Orthonormal ℝ vector := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [L2.inner_def, ← mode_gram]
  apply integral_congr_ae
  filter_upwards [vector_rep i, vector_rep j] with x hi hj
  simp [hi, hj, mul_comm]

private theorem wave_abs (k : ℤ) : wave k = wave (k.natAbs : ℤ) := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    ext x
    change cos ((Int.negSucc n : ℤ) * (x : ℝ)) = cos (((n + 1 : ℕ) : ℤ) * (x : ℝ))
    push_cast
    rw [← cos_neg ((↑n + 1) * (x : ℝ))]
    congr 1
    ring

private theorem vectors_complete : ⊤ ≤ (Submodule.span ℝ (range vector)).topologicalClosure := by
  set M := (Submodule.span ℝ (range vector)).topologicalClosure
  have hgen (k : ℤ) : toHilbert (wave k) ∈ M := by
    have hv : vector k.natAbs ∈ M :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self _))
    have ha : amplitude k.natAbs ≠ 0 := by unfold amplitude; split <;> positivity
    rw [wave_abs k]
    simpa [vector, smul_smul, ha] using M.smul_mem (amplitude k.natAbs)⁻¹ hv
  have hsub : waves ≤ M.comap toHilbert.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact hgen k
  have hclosed : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
  have hall (f : C(V, ℝ)) : toHilbert f ∈ M :=
    closure_minimal hsub (hclosed.preimage toHilbert.continuous) (waves_dense f)
  intro v _
  have hdense := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  apply hdense.induction_on (p := fun z ↦ z ∈ M) v hclosed
  intro f
  have heq : BoundedContinuousFunction.toLp 2 μ ℝ f =
      toHilbert (f.domRestrict V).toContinuousMap := by
    apply Lp.ext
    filter_upwards [f.coeFn_toLp 2 μ ℝ, toHilbert_rep (f.domRestrict V).toContinuousMap,
      supported] with x hf hr hx
    rw [hf, hr]
    change f x = f (projIcc 0 π pi_pos.le x : V)
    rw [projIcc_of_mem _ hx]
  exact heq ▸ hall _

private def basis : HilbertBasis ℕ ℝ H := HilbertBasis.mk vectors_orthonormal vectors_complete

private theorem basis_rep (k : ℕ) : ⇑(basis k) =ᵐ[μ] mode k := by
  simpa only [basis, HilbertBasis.coe_mk] using vector_rep k

private theorem mode_zero : mode 0 = fun _ ↦ 1 := by
  funext x
  simp [mode_eq, amplitude]

private theorem rate_mono : Monotone (fun k : ℕ ↦ (k : ℝ) ^ 2) := by
  intro i j hij
  change (i : ℝ) ^ 2 ≤ (j : ℝ) ^ 2
  exact_mod_cast Nat.pow_le_pow_left hij 2

private theorem interval_psd : ∀ᵐ x ∂ν, (K x).PosSemidef := by
  apply Eventually.of_forall
  intro x
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_one, fun v ↦ ?_⟩
  simpa [K, dotProduct] using mul_self_nonneg (v 0)

private theorem interval_memLp {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 μ := by
  set fc : C(V, ℝ) := ⟨fun x ↦ f x, hf.comp continuous_subtype_val⟩
  apply (Lp.memLp (toHilbert fc)).ae_eq
  filter_upwards [toHilbert_rep fc, supported] with x hr hx
  simpa [fc, clip, projIcc_of_mem _ hx] using hr

private theorem image_memLp {f : ℝ → ℝ} (hf : f ∈ A) : MemLp (D f) 2 μ := by
  have h₁ : ContDiff ℝ 1 (deriv f) := hf.1.deriv'
  have h₂ : ContDiff ℝ 0 (deriv (deriv f)) := h₁.deriv'
  apply interval_memLp
  rw [funext (interval_operator (h₁.differentiable (by norm_num)))]
  exact continuous_neg.comp h₂.continuous

private theorem interval_const_kernel {f : ℝ → ℝ} (hf : f ∈ A) (hz : D f =ᵐ[μ] fun _ ↦ 0) :
    ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c := by
  set v := (interval_memLp hf.1.continuous).toLp f
  have hv : ⇑v =ᵐ[μ] f := MemLp.coeFn_toLp _
  have horth (j : ℕ) (hj : j ≠ 0) : inner ℝ (basis j) v = 0 := by
    obtain ⟨hl, hrev, _⟩ := symmetry_nonneg interval_green interval_psd (mode_mem j) hf
    have hz' : (∫ x, mode j x * D f x ∂μ) = 0 := by
      simpa using integral_congr_ae (hz.mono fun x hx ↦
        (show mode j x * D f x = 0 by simp [hx]))
    rw [hl, hrev] at hz'
    have hprod (x : ℝ) : D (mode j) x * f x = (j : ℝ) ^ 2 * (mode j x * f x) := by
      rw [mode_eigen, mul_assoc]
    change (∫ x, D (mode j) x * f x ∂μ) = 0 at hz'
    simp_rw [hprod, integral_const_mul] at hz'
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (mul_eq_zero.mp hz' |>.resolve_left (by positivity))
    filter_upwards [basis_rep j, hv] with x hx hy
    simp [hx, hy, mul_comm]
  set c := inner ℝ (basis 0) v
  have heq : v = c • basis 0 := by
    apply basis.repr.injective
    ext j
    simp only [HilbertBasis.repr_apply_apply, real_inner_smul_right]
    by_cases hj : j = 0
    · subst j
      simp [c, basis.orthonormal.norm_eq_one]
    · simp [horth j hj, basis.orthonormal.inner_eq_zero hj]
  refine ⟨c, hv.symm.trans ?_⟩
  rw [heq]
  filter_upwards [Lp.coeFn_smul c (basis 0), basis_rep 0] with x hx h0
  simpa [Pi.smul_apply, h0, mode_zero] using hx

private theorem mode_cost (k : ℕ) : B (mode k) (mode k) = (k : ℝ) ^ 2 :=
  eigen_slowness interval_green (mode_mem k) (.of_forall (mode_eigen k))
    (by simpa [pow_two] using mode_gram k k)

private theorem reflecting_pair_test (f g : ℝ → ℝ) (hf : f ∈ A) (hg : g ∈ A) :
    (∫ x, f x * D g x ∂μ) = B f g ∧ B f g = (∫ x, D f x * g x ∂μ) ∧
    (∫ x, f x * D f x ∂μ) = B f f ∧ 0 ≤ B f f :=
  symmetry_nonneg interval_green interval_psd hf hg

private theorem normalized_mode_test (k : ℕ) : B (mode k) (mode k) = k ^ 2 := mode_cost k

private theorem constraints_test (j : ℕ) :
    (∫ x, mode (j + 1) x ∂μ) = 0 ∧ (∫ x, mode (j + 1) x ^ 2 ∂μ) = 1 :=
  (feature_constraints basis basis_rep mode_zero.eventuallyEq).2 _ j.succ_ne_zero

private theorem one_feature_test (g : ℝ → ℝ) (hg : g ∈ A)
    (hn : (∫ x, g x ^ 2 ∂μ) = 1) (hm : (∫ x, g x ∂μ) = 0) :
    B (mode 1) (mode 1) = 1 ∧ 1 ≤ B g g := by
  have hopt := optimal_features basis interval_green interval_psd basis_rep mode_mem
    (fun k ↦ .of_forall (mode_eigen k)) mode_zero rate_mono (fun _ hf ↦ interval_const_kernel hf)
  have hseq := hopt.2.2.2.2.2.1 1 g hg (interval_memLp hg.1.continuous) (image_memLp hg) hn
  refine ⟨by norm_num [mode_cost], ?_⟩
  apply (by simpa using hseq : _ → 1 ≤ B g g)
  simpa [mode_zero] using hm

private theorem two_feature_test (g : Fin 2 → ℝ → ℝ) (hg : ∀ i, g i ∈ A)
    (ho : ∀ i j, (∫ x, g i x * g j x ∂μ) = if i = j then 1 else 0)
    (hm : ∀ i, (∫ x, g i x ∂μ) = 0) :
    B (mode 1) (mode 1) + B (mode 2) (mode 2) = 5 ∧ 5 ≤ ∑ i, B (g i) (g i) := by
  have hopt := optimal_features basis interval_green interval_psd basis_rep mode_mem
    (fun k ↦ .of_forall (mode_eigen k)) mode_zero rate_mono (fun _ hf ↦ interval_const_kernel hf)
  refine ⟨by norm_num [mode_cost], ?_⟩
  have hbound := hopt.2.2.2.2.2.2.1 2 g hg (fun i ↦ interval_memLp (hg i).1.continuous)
    (fun i ↦ image_memLp (hg i)) ho hm
  norm_num [Finset.sum_range_succ] at hbound ⊢
  exact hbound

open scoped LinearPMap

private abbrev closedNeumann := spectralOperator basis (fun k ↦ (k : ℝ) ^ 2)
private abbrev smoothNeumann := differentialCore A ν axis p K

private theorem neumann_domain_test {x : H} : x ∈ closedNeumann.domain ↔
    Summable (fun k : ℕ ↦ (k : ℝ) ^ 4 * inner ℝ (basis k) x ^ 2) := by
  apply ((spectral_domain_action basis (fun k ↦ (k : ℝ) ^ 2)).1 x).trans
  apply iff_of_eq
  congr 1
  funext k
  ring

private theorem neumann_extension_test (g : ℝ → ℝ) (hg : g ∈ A) :
    (∃ hx : (interval_memLp hg.1.continuous).toLp g ∈ closedNeumann.domain,
      closedNeumann ⟨_, hx⟩ = (image_memLp hg).toLp (D g)) ∧
    IsSelfAdjoint closedNeumann ∧ closedNeumann.IsClosed ∧
    smoothNeumann.closure = closedNeumann ∧ smoothNeumann.adjoint = closedNeumann ∧
    ∀ U : H →ₗ.[ℝ] H, smoothNeumann ≤ U → IsSelfAdjoint U → U = closedNeumann := by
  have hspec := spectral_selfAdjoint basis (fun k ↦ (k : ℝ) ^ 2)
  have hess := differential_essentiallySelfAdjoint basis interval_green interval_psd basis_rep
    mode_mem (fun k ↦ .of_forall (mode_eigen k))
  exact ⟨hess.1 g hg _ _, hspec.1, hspec.2, hess.2⟩

private theorem neumann_adjoint_test {h w : H} :
    (∀ g ∈ A, ∀ v y : H, ⇑v =ᵐ[μ] g → ⇑y =ᵐ[μ] D g → inner ℝ y h = inner ℝ v w) ↔
      ∃ hh : h ∈ closedNeumann.domain, w = closedNeumann ⟨h, hh⟩ :=
  differential_adjoint_iff basis interval_green interval_psd basis_rep mode_mem
    (fun k ↦ .of_forall (mode_eigen k))

end DomainsTest.Biology.Neuroscience.SlowFeature
