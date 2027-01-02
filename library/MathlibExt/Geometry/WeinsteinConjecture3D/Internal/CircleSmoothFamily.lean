/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.WeinsteinConjecture3D.Internal.CircleIndexLower
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Tactic

/-!
# Equivariant approximation on circle-invariant compact sets

Extend the data homogeneously in the second variable and approximate the extension by a smooth
map. Evaluating at the vectors `conj (s j) • s` avoids normalizing individual coordinates, so
the resulting equivariant approximant is differentiable even at their zeros.
-/

open Metric Set Filter
open scoped Topology ComplexConjugate

namespace MathlibExt.Geometry.WeinsteinConjecture3D.Internal

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {K : ℕ} {P : Set (U × EuclideanSpace ℂ (Fin K))}

omit [FiniteDimensional ℝ U] [InnerProductSpace ℝ U] in
private lemma homogeneous_pair (hp : IsCompact P) (hu : ∀ q ∈ P, ‖q.2‖ = 1)
    (hi : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → phaseMul z q ∈ P)
    {θ : U × EuclideanSpace ℂ (Fin K) → V × W} (hc : ContinuousOn θ P)
    (he : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → θ (phaseMul z q) = phaseMul z (θ q)) :
    ∃ H : U × EuclideanSpace ℂ (Fin K) → V × W, Continuous H ∧
      ∀ q ∈ P, ∀ z : ℂ, H (phaseMul z q) = (‖z‖ ^ 2 • (θ q).1, z • (θ q).2) := by
  obtain ⟨M, hM⟩ := hp.exists_bound_of_continuousOn hc
  let R := |M| + 1
  have hR : 0 < R := by unfold R; positivity
  have := Metric.instTietzeExtensionClosedBall ℝ (0 : V × W) hR
  let g : C(P, closedBall (0 : V × W) R) :=
    ⟨fun q => ⟨θ q, mem_closedBall_zero_iff.mpr
      ((hM _ q.prop).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one)))⟩,
      hc.domRestrict.subtype_mk _⟩
  obtain ⟨G, hG⟩ := g.exists_restrict_eq hp.isClosed
  let E := fun q => (G q : V × W)
  have hE : Continuous E := continuous_subtype_val.comp G.continuous
  have hEq (q) (hq : q ∈ P) : E q = θ q :=
    congrArg Subtype.val (DFunLike.congr_fun hG ⟨q, hq⟩)
  let H := fun q : U × EuclideanSpace ℂ (Fin K) =>
    let y := E (q.1, ‖q.2‖⁻¹ • q.2)
    (‖q.2‖ ^ 2 • y.1, ‖q.2‖ • y.2)
  refine ⟨H, continuous_iff_continuousAt.mpr ?_, ?_⟩
  · intro q
    by_cases hz : q.2 = 0
    · have h0 : H q = 0 := by simp [H, hz]
      rw [ContinuousAt, h0, tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun p : U × EuclideanSpace ℂ (Fin K) =>
          max (‖p.2‖ ^ 2 * R) (‖p.2‖ * R)) (𝓝 q) (𝓝 0) := by
        have hh : Continuous fun p : U × EuclideanSpace ℂ (Fin K) =>
            max (‖p.2‖ ^ 2 * R) (‖p.2‖ * R) := by fun_prop
        simpa [hz] using hh.tendsto q
      refine squeeze_zero (fun _ => norm_nonneg _) ?_ hlim
      intro p
      let a := (p.1, ‖p.2‖⁻¹ • p.2)
      have hb : ‖E a‖ ≤ R := mem_closedBall_zero_iff.mp (G a).prop
      rw [sub_zero]
      unfold H
      simp only [Prod.norm_def, norm_smul, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (norm_nonneg _)]
      exact max_le_max (mul_le_mul_of_nonneg_left ((norm_fst_le (E a)).trans hb) (sq_nonneg _))
        (mul_le_mul_of_nonneg_left ((norm_snd_le (E a)).trans hb) (norm_nonneg _))
    · have h' : ContinuousAt (fun p : U × EuclideanSpace ℂ (Fin K) =>
          E (p.1, ‖p.2‖⁻¹ • p.2)) q := hE.continuousAt.comp
        (continuousAt_fst.prodMk ((continuousAt_snd.norm.inv₀
          (norm_ne_zero_iff.mpr hz)).smul continuousAt_snd))
      exact ((continuousAt_snd.norm.pow 2).smul h'.fst).prodMk (continuousAt_snd.norm.smul h'.snd)
  · intro q hq z
    by_cases hz : z = 0
    · simp [H, phaseMul, hz]
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    have hs : ‖(phaseMul z q).2‖ = ‖z‖ := by simp [phaseMul, norm_smul, hu q hq]
    have hphase : ‖‖z‖⁻¹ • z‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
    have hv : ((phaseMul z q).1, ‖z‖⁻¹ • (phaseMul z q).2) = phaseMul (‖z‖⁻¹ • z) q :=
      Prod.ext rfl (smul_assoc ‖z‖⁻¹ z q.2).symm
    unfold H
    dsimp only
    rw [hs, hv, hEq _ (hi _ hq _ hphase), he _ hq _ hphase]
    refine Prod.ext rfl ?_
    change ‖z‖ • ((‖z‖⁻¹ • z) • (θ q).2) = z • (θ q).2
    rw [← smul_assoc, smul_inv_smul₀ hn]

/- A continuous equivariant pair on a compact invariant parameter set has arbitrarily close
differentiable equivariant approximations, vanishing wherever the original pair vanishes. -/
private theorem exists_family_approximation (hp : IsCompact P) (hu : ∀ q ∈ P, ‖q.2‖ = 1)
    (hi : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → phaseMul z q ∈ P)
    {θ : U × EuclideanSpace ℂ (Fin K) → V × W} (hc : ContinuousOn θ P)
    (he : ∀ q ∈ P, ∀ z : ℂ, ‖z‖ = 1 → θ (phaseMul z q) = phaseMul z (θ q))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : U × EuclideanSpace ℂ (Fin K) → V × W, Differentiable ℝ ψ ∧
      (∀ q, ∀ z : ℂ, ‖z‖ = 1 → ψ (phaseMul z q) = phaseMul z (ψ q)) ∧
      (∀ q ∈ P, ‖ψ q - θ q‖ ≤ ε) ∧ ∀ q ∈ P, θ q = 0 → ψ q = 0 := by
  obtain ⟨H, hH, hEq⟩ := homogeneous_pair hp hu hi hc he
  let δ := ε / (K + 1 : ℝ)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨G, hG, hdist, hsupp⟩ := hH.exists_contDiff_approx 1 (ε := fun _ => δ)
    continuous_const (fun _ => hδ)
  let σ := fun (j : Fin K) (q : U × EuclideanSpace ℂ (Fin K)) => phaseMul (conj (q.2 j)) q
  let ψ := fun q : U × EuclideanSpace ℂ (Fin K) => ∑ j, phaseMul (q.2 j) (G (σ j q))
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · have hG' := hG.differentiable (by simp)
    have hcoord (j : Fin K) : Differentiable ℝ
        (fun q : U × EuclideanSpace ℂ (Fin K) => q.2 j) := by
      let A : EuclideanSpace ℂ (Fin K) →L[ℂ] ℂ := EuclideanSpace.proj j
      exact (A.restrictScalars ℝ).differentiable.comp
        (differentiable_snd (E := U) (F := EuclideanSpace ℂ (Fin K)))
    have hσ (j : Fin K) : Differentiable ℝ (σ j) := by
      unfold σ phaseMul
      fun_prop
    unfold ψ phaseMul
    fun_prop
  · intro q z hz
    unfold ψ
    have hsum (g : Fin K → V × W) : phaseMul z (∑ j, g j) = ∑ j, phaseMul z (g j) := by
      exact Prod.ext (by simp [phaseMul, Prod.fst_sum]) (by simp [phaseMul, Prod.snd_sum,
        Finset.smul_sum])
    rw [hsum]
    apply Finset.sum_congr rfl
    intro j _
    have hσ : σ j (phaseMul z q) = σ j q := by
      unfold σ
      rw [phaseMul_phaseMul]
      have h : (phaseMul z q).2 j = z * q.2 j := rfl
      rw [h, map_mul, mul_right_comm, conj_mul_self_of_norm hz, one_mul]
    rw [hσ, show (phaseMul z q).2 j = z * q.2 j from rfl, phaseMul_phaseMul]
  · intro q hq
    have hsum : (∑ j, phaseMul (q.2 j) (H (σ j q))) = θ q := by
      have h1 (j : Fin K) : phaseMul (q.2 j) (H (σ j q)) = ‖q.2 j‖ ^ 2 • θ q := by
        unfold σ
        rw [hEq _ hq, RCLike.norm_conj]
        refine Prod.ext rfl ?_
        change q.2 j • conj (q.2 j) • (θ q).2 = ‖q.2 j‖ ^ 2 • (θ q).2
        rw [smul_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.coe_smul]
      simp_rw [h1]
      rw [← Finset.sum_smul, ← EuclideanSpace.norm_sq_eq, hu _ hq, one_pow, one_smul]
    calc
      ‖ψ q - θ q‖ = ‖∑ j, (phaseMul (q.2 j) (G (σ j q)) - phaseMul (q.2 j) (H (σ j q)))‖ := by
        rw [Finset.sum_sub_distrib, hsum]
      _ ≤ ∑ _j : Fin K, δ := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        have hj : ‖q.2 j‖ ≤ 1 := (PiLp.norm_apply_le q.2 j).trans_eq (hu _ hq)
        have h := hdist (σ j q)
        rw [dist_eq_norm, Prod.norm_def] at h
        rw [Prod.norm_def]
        apply max_le (max_lt_iff.mp h).1.le
        simp only [phaseMul, Prod.snd_sub, ← smul_sub, norm_smul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hj).trans (max_lt_iff.mp h).2.le
      _ ≤ ε := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h : ((K : ℝ) + 1) * δ = ε := mul_div_cancel₀ ε (by positivity)
        linarith
  · intro q hq hz
    unfold ψ
    apply Finset.sum_eq_zero
    intro j _
    have hh : H (σ j q) = 0 := by unfold σ; rw [hEq _ hq, hz]; simp
    have hg : G (σ j q) = 0 := by
      by_contra hn
      exact hsupp (show σ j q ∈ Function.support G from hn) hh
    simp [hg, phaseMul]

variable [MeasurableSpace U] [BorelSpace U]

/- Replace a family by a differentiable one on the same parameter set, with the same boundary
values, up to an arbitrarily small excess in the height and an arbitrarily small displacement. -/
public theorem LevelFamily.smooth {f : U × W → ℝ} (hf : Continuous f) {H a : ℝ} {k : ℕ}
    (g : LevelFamily H k f a) {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) :
    ∃ h, IsFamily H g.P h ∧ Differentiable ℝ h ∧
      (∀ q ∈ g.P, f (h q) ≤ a + ε) ∧ ∀ q ∈ g.P, dist (h q) (g.g q) ≤ σ := by
  have hcompact := g.param.isCompact.image_of_continuousOn g.family.continuousOn
  obtain ⟨δ, hδ, hd⟩ := hcompact.exists_cthickening_subset_open
    (isOpen_lt hf (continuous_const (y := a + ε))) (by
      rintro _ ⟨q, hq, rfl⟩
      exact (g.bound q hq).trans_lt (lt_add_of_pos_right _ hε))
  let b := fun q : U × EuclideanSpace ℂ (Fin g.K) => (H • q.1, (0 : W))
  have hb : Differentiable ℝ b := by unfold b; fun_prop
  obtain ⟨h, hh, he, hd', h0⟩ := exists_family_approximation g.param.isCompact
    (fun _ hq => mem_sphere_zero_iff_norm.mp (g.param.subset hq).2) g.param.smul_mem
    (g.family.continuousOn.sub hb.continuous.continuousOn) (by
      intro q hq z hz
      change g.g (q.1,z • q.2) - (H • q.1,0) = phaseMul z (g.g q - b q)
      rw [g.family.equivariant _ hq _ hz]
      exact Prod.ext rfl (by simp [phaseMul, b])) (lt_min hσ hδ)
  have hclose (q) (hq : q ∈ g.P) : dist ((h + b) q) (g.g q) ≤ min σ δ := by
    rw [dist_eq_norm, Pi.add_apply, add_sub_assoc, ← neg_sub (g.g q), ← sub_eq_add_neg]
    exact hd' _ hq
  refine ⟨h + b, ⟨(hh.add hb).continuous.continuousOn, ?_, ?_⟩, hh.add hb,
    fun q hq => le_of_lt (show f ((h + b) q) < a + ε from hd (mem_cthickening_of_dist_le _ _ _ _
      (mem_image_of_mem _ hq) ((hclose q hq).trans (min_le_right _ _)))),
    fun q hq => (hclose q hq).trans (min_le_left _ _)⟩
  · intro q hq z hz
    change h (phaseMul z q) + b (phaseMul z q) = phaseMul z (h q + b q)
    rw [he _ _ hz]
    simp [b, phaseMul]
  · intro q hq hv
    have heq : (g.g - b) q = 0 := sub_eq_zero.mpr (g.family.boundary _ hq hv)
    rw [Pi.add_apply, h0 q hq heq, zero_add]

end MathlibExt.Geometry.WeinsteinConjecture3D.Internal
