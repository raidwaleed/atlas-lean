/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.EnsembleOptimalControl
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Contracting
import MathlibExt.Analysis.ODE.GronwallIntegral

/-!
# Ensemble optimal control of drug dosing: existence, Γ-convergence and optimality

The theorems of Scagliotti, Scagliotti, Locati and Sottotetti on the averaged ensemble cost
`𝒥(D) = ∫_Θ ∫₀ᵀ ℓ(N_D^θ(t)) dt dμ(θ)` of the multi-clone model of
`Domains.Biology.CancerGenomics.EnsembleOptimalControl`, for a continuous family of admissible
parameters over a compact metrizable space `Θ` and a nonnegative `C²` penalty `ℓ`:

* `exists_isMinOn_ensembleCost`: `𝒥` has a minimiser over the admissible doses (Theorem 2.2).
* `tendsto_ensembleCost_of_tendsto`: if `μₖ → μ` weakly-∗, the optimal values of the costs for
  `μₖ` converge to the optimal value for `μ`, and every weak `L²` limit point of their minimisers
  minimises the cost for `μ` (Theorem 2.2).
* `hasDerivAt_ensembleCost`: `𝒥` is Gateaux differentiable at every admissible dose, with
  gradient `∇𝒥(t) = ∫_Θ g^θ(t) F₁^θ(X^θ(t)) dμ(θ)` for the backward adjoints `g^θ`
  (Proposition 2.5 and Corollary 2.6).
* `ae_minimum_of_isMinOn_ensembleCost`: an optimal dose minimises `ψ(t) v` over
  `v ∈ [0, D_max]` for almost every `t`, where `ψ` is the switching function, so it vanishes
  where `ψ > 0` and equals `D_max` where `ψ < 0` (Remark 4).

## References

* A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control for
  managing drug resistance in cancer therapies", arXiv:2503.08927v3 (2026), Section 2:
  Theorem 2.2, Remark 4, Proposition 2.5 and Corollary 2.6,
  <https://doi.org/10.48550/arXiv.2503.08927>. Published as Bull. Math. Biol. 88 (2026), 92,
  <https://doi.org/10.1007/s11538-026-01661-z>.
-/

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
open Domains.Biology.CancerGenomics.EnsembleOptimalControl

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted

section AnalysisHelpers

/-! ### Diagonal extraction and Hilbert-space weak sequential compactness -/

/-- Diagonal extraction: given a countable family of bounded real sequences, there is a
strictly increasing subsequence along which every sequence converges. -/
private lemma exists_strictMono_tendsto_forall {f : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (hbdd : ∀ m k, |f m k| ≤ M m) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ m, Tendsto (fun k => f m (φ k)) atTop (𝓝 (L m)) := by
  have hstep : ∀ (m : ℕ) (ψ : ℕ → ℕ), StrictMono ψ →
      ∃ (χ : ℕ → ℕ) (l : ℝ), StrictMono χ ∧ Tendsto (fun k => f m (ψ (χ k))) atTop (𝓝 l) := by
    intro m ψ _
    have hmem : ∀ k, f m (ψ k) ∈ Icc (-M m) (M m) := fun k => abs_le.mp (hbdd m (ψ k))
    obtain ⟨l, _, χ, hχ_mono, hχ_tend⟩ := isCompact_Icc.tendsto_subseq hmem
    exact ⟨χ, l, hχ_mono, hχ_tend⟩
  choose nextSub nextLim hnextMono hnextTend using hstep
  let sub : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev =>
      ⟨prev.1 ∘ nextSub m prev.1 prev.2, prev.2.comp (hnextMono m prev.1 prev.2)⟩
  let φ : ℕ → ℕ := fun k => (sub (k + 1)).1 k
  have hsub_le : ∀ m k, (sub m).1 k ≤ (sub (m + 1)).1 k := by
    intro m k
    exact (sub m).2.monotone ((hnextMono m (sub m).1 (sub m).2).id_le k)
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    calc
      φ k = (sub (k + 1)).1 k := rfl
      _ < (sub (k + 1)).1 (k + 1) := (sub (k + 1)).2 (Nat.lt_succ_self k)
      _ ≤ (sub (k + 2)).1 (k + 1) := hsub_le (k + 1) (k + 1)
  have hfactor : ∀ m r, ∃ idx : ℕ → ℕ, StrictMono idx ∧
      ∀ k, (sub (m + 1 + r)).1 k = (sub (m + 1)).1 (idx k) := by
    intro m r
    induction r with
    | zero => exact ⟨id, strictMono_id, fun _ => rfl⟩
    | succ r ih =>
      obtain ⟨idx, hidx_mono, hidx_eq⟩ := ih
      let g := nextSub (m + 1 + r) (sub (m + 1 + r)).1 (sub (m + 1 + r)).2
      have hg_mono : StrictMono g := hnextMono _ _ _
      refine ⟨idx ∘ g, hidx_mono.comp hg_mono, fun k => hidx_eq (g k)⟩
  refine ⟨φ, fun m => nextLim m (sub m).1 (sub m).2, hφ_mono, fun m => ?_⟩
  have hbase : Tendsto (fun k => f m ((sub (m + 1)).1 k)) atTop
      (𝓝 (nextLim m (sub m).1 (sub m).2)) := hnextTend m (sub m).1 (sub m).2
  rw [Metric.tendsto_atTop] at hbase ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hbase ε hε
  refine ⟨max N m, fun k hk => ?_⟩
  have hkm : m ≤ k := le_of_max_le_right hk
  have hkN : N ≤ k := le_of_max_le_left hk
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkm
  obtain ⟨idx, hidx_mono, hidx_eq⟩ := hfactor m r
  have hφk : φ k = (sub (m + 1)).1 (idx k) := by
    change (sub (k + 1)).1 k = _
    have hk1 : k + 1 = m + 1 + r := by omega
    rw [hk1]
    exact hidx_eq k
  rw [hφk]
  exact hN (idx k) (hkN.trans (hidx_mono.id_le k))

/-- Weak sequential compactness of bounded sequences in any real Hilbert space. -/
private lemma exists_subseq_weak_tendsto_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {u : ℕ → H} {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ k, ‖u k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (u₀ : H), StrictMono φ ∧ ‖u₀‖ ≤ M ∧
      ∀ v : H, Tendsto (fun k => ⟪u (φ k), v⟫) atTop (𝓝 ⟪u₀, v⟫) := by
  have hinner_bdd : ∀ m k, |⟪u k, u m⟫| ≤ M * M := fun m k =>
    (abs_real_inner_le_norm (u k) (u m)).trans (mul_le_mul (hbdd k) (hbdd m) (norm_nonneg _) hM)
  obtain ⟨φ, L, hφ_mono, hL⟩ := exists_strictMono_tendsto_forall hinner_bdd
  let S : Submodule ℝ H := (Submodule.span ℝ (Set.range u)).topologicalClosure
  have : CompleteSpace S :=
    (Submodule.span ℝ (Set.range u)).isClosed_topologicalClosure.completeSpace_coe
  have hcauchy_span : ∀ v ∈ Submodule.span ℝ (Set.range u),
      CauchySeq fun k => ⟪u (φ k), v⟫ := by
    intro v hv
    refine Submodule.span_induction (p := fun w _ => CauchySeq fun k => ⟪u (φ k), w⟫)
      ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨m, rfl⟩
      exact (hL m).cauchySeq
    · simp only [inner_zero_right]
      exact tendsto_const_nhds.cauchySeq
    · intro x y _ _ hx hy
      simp_rw [inner_add_right]
      exact hx.add hy
    · intro a x _ hx
      simp_rw [inner_smul_right]
      obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete hx
      exact (hl.const_mul a).cauchySeq
  have hcauchy_S : ∀ v ∈ S, CauchySeq fun k => ⟪u (φ k), v⟫ := by
    intro v hv
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε3 : 0 < ε / 3 := by linarith
    have hpos : 0 < M + 1 := by linarith
    obtain ⟨w, hw_mem, hvw⟩ := Metric.mem_closure_iff.mp hv (ε / (3 * (M + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hcauchy_span w hw_mem) (ε / 3) hε3
    refine ⟨N, fun i hi j hj => ?_⟩
    have h1 : dist ⟪u (φ i), v⟫ ⟪u (φ i), w⟫ ≤ M * dist v w := by
      rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hbdd (φ i)) (norm_nonneg _))
    have h2 : dist ⟪u (φ j), v⟫ ⟪u (φ j), w⟫ ≤ M * dist v w := by
      rw [Real.dist_eq, ← inner_sub_right, dist_eq_norm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hbdd (φ j)) (norm_nonneg _))
    have h3 : M * dist v w < ε / 3 := by
      have hdist : dist v w < ε / (3 * (M + 1)) := hvw
      have hMlt : M * (ε / (3 * (M + 1))) ≤ ε / 3 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        nlinarith
      by_cases hM0 : M = 0
      · rw [hM0, zero_mul]; exact hε3
      · have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hdist hMpos) hMlt
    have h4 := hN i hi j hj
    calc
      dist ⟪u (φ i), v⟫ ⟪u (φ j), v⟫
          ≤ dist ⟪u (φ i), v⟫ ⟪u (φ i), w⟫ + dist ⟪u (φ i), w⟫ ⟪u (φ j), v⟫ :=
        dist_triangle _ _ _
      _ ≤ dist ⟪u (φ i), v⟫ ⟪u (φ i), w⟫ +
            (dist ⟪u (φ i), w⟫ ⟪u (φ j), w⟫ + dist ⟪u (φ j), w⟫ ⟪u (φ j), v⟫) :=
        add_le_add le_rfl (dist_triangle _ _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := by
        have h2' : dist ⟪u (φ j), w⟫ ⟪u (φ j), v⟫ ≤ M * dist v w := by
          rw [dist_comm]; exact h2
        linarith
      _ = ε := by ring
  have hcauchy_all : ∀ v : H, CauchySeq fun k => ⟪u (φ k), v⟫ := by
    intro v
    let w : H := S.starProjection v
    let z : H := v - w
    have hv : v = w + z := (add_sub_cancel w v).symm
    have hwS : w ∈ S := Submodule.starProjection_apply_mem S v
    have hzO : z ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have hzero : ∀ k, ⟪u (φ k), z⟫ = 0 := fun k => by
      have huS : u (φ k) ∈ S :=
        subset_closure (Submodule.subset_span ⟨φ k, rfl⟩)
      exact hzO (u (φ k)) huS
    rw [hv]
    simp_rw [inner_add_right, hzero, add_zero]
    exact hcauchy_S w hwS
  choose lim hlim using fun v : H => cauchySeq_tendsto_of_complete (hcauchy_all v)
  have hlim_add : ∀ x y : H, lim (x + y) = lim x + lim y := fun x y => by
    have h1 : Tendsto (fun k => ⟪u (φ k), x + y⟫) atTop (𝓝 (lim x + lim y)) := by
      simp_rw [inner_add_right]; exact (hlim x).add (hlim y)
    exact tendsto_nhds_unique (hlim (x + y)) h1
  have hlim_smul : ∀ (c : ℝ) (x : H), lim (c • x) = c * lim x := fun c x => by
    have h1 : Tendsto (fun k => ⟪u (φ k), c • x⟫) atTop (𝓝 (c * lim x)) := by
      simp_rw [inner_smul_right]; exact (hlim x).const_mul c
    exact tendsto_nhds_unique (hlim (c • x)) h1
  have hlim_bdd : ∀ x : H, ‖lim x‖ ≤ M * ‖x‖ := fun x =>
    le_of_tendsto (hlim x).norm (Eventually.of_forall fun k =>
      (abs_real_inner_le_norm (u (φ k)) x).trans
        (mul_le_mul_of_nonneg_right (hbdd (φ k)) (norm_nonneg x)))
  let Λ : StrongDual ℝ H :=
    LinearMap.mkContinuous ⟨⟨lim, hlim_add⟩, hlim_smul⟩ M hlim_bdd
  let u₀ : H := (InnerProductSpace.toDual ℝ H).symm Λ
  have hu₀_inner : ∀ v : H, ⟪u₀, v⟫ = lim v := fun v => by
    change InnerProductSpace.toDual ℝ H u₀ v = lim v
    simp [u₀, Λ]
  have hu₀_norm : ‖u₀‖ ≤ M := by
    rw [show ‖u₀‖ = ‖Λ‖ from (InnerProductSpace.toDual ℝ H).symm.norm_map Λ]
    exact LinearMap.mkContinuous_norm_le _ hM hlim_bdd
  exact ⟨φ, u₀, hφ_mono, hu₀_norm, fun v => by rw [hu₀_inner v]; exact hlim v⟩

/-- Weak `L²(0, T)` sequential compactness of `admissibleDoses T Dmax`. -/
private lemma exists_subseq_weakL2Tendsto {T Dmax : ℝ} (hT : 0 < T) (hDmax : 0 < Dmax)
    {Ds : ℕ → ℝ → ℝ} (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax) :
    ∃ (φ : ℕ → ℕ) (D : ℝ → ℝ), StrictMono φ ∧ D ∈ admissibleDoses T Dmax ∧
      WeakL2Tendsto T (fun k => Ds (φ k)) D := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  have : IsFiniteMeasure μ := by
    unfold μ
    exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  let u : ℕ → Lp ℝ 2 μ := fun k => (hDs k).1.toLp (Ds k)
  let M : ℝ := Dmax * Real.sqrt T
  have hM : 0 ≤ M := by positivity
  have hbdd : ∀ k, ‖u k‖ ≤ M := fun k => by
    have hnorm : ‖u k‖ = (eLpNorm (Ds k) 2 μ).toReal := by
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (hDs k).1)]
    rw [hnorm]
    have hle := eLpNorm_le_of_ae_bound (p := 2) (μ := μ) (C := Dmax) (f := Ds k)
      (hDs k).1.aestronglyMeasurable (by
        filter_upwards [(hDs k).2] with t ht
        rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
        exact ht.2)
    have hμuniv : μ univ = ENNReal.ofReal T := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    rw [hμuniv] at hle
    have htoReal : (ENNReal.ofReal Dmax * (ENNReal.ofReal T) ^ (2 : ENNReal).toReal⁻¹).toReal =
        M := by
      dsimp only [M]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hDmax.le, ENNReal.toReal_ofNat,
        ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hT.le, Real.sqrt_eq_rpow, one_div]
    rw [← htoReal]
    exact ENNReal.toReal_mono (by finiteness) (by simpa [mul_comm] using hle)
  obtain ⟨φ, u₀, hφ_mono, -, hu₀⟩ := exists_subseq_weak_tendsto_hilbert hM hbdd
  let D : ℝ → ℝ := u₀
  have hD_memLp : MemLp D 2 μ := Lp.memLp u₀
  have hweak : WeakL2Tendsto T (fun k => Ds (φ k)) D := by
    refine ⟨hD_memLp, fun ψ hψ => ?_⟩
    have h1 := hu₀ (hψ.toLp ψ)
    have hlhs : ∀ k, ⟪u (φ k), hψ.toLp ψ⟫ = ∫ t in Icc 0 T, Ds (φ k) t * ψ t := fun k => by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hDs (φ k)).1, MemLp.coeFn_toLp hψ] with t ht1 ht2
      simp [u, ht1, ht2, mul_comm]
    have hrhs : ⟪u₀, hψ.toLp ψ⟫ = ∫ t in Icc 0 T, D t * ψ t := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hψ] with t ht
      simp [D, ht, mul_comm]
    simpa only [hlhs, hrhs] using h1
  -- Show `D ∈ admissibleDoses T Dmax`, i.e., `0 ≤ D t ≤ Dmax` a.e. on `[0, T]`
  have hD_adm : D ∈ admissibleDoses T Dmax := by
    refine ⟨hD_memLp, ?_⟩
    have hInt_nonneg : ∀ s : Set ℝ, MeasurableSet s →
        0 ≤ ∫ t in Icc 0 T, D t * s.indicator 1 t := by
      intro s hs
      have hψ : MemLp (s.indicator (1 : ℝ → ℝ)) 2 μ :=
        MemLp.of_bound ((measurable_const.indicator hs).aestronglyMeasurable) 1
          (Eventually.of_forall fun t => by
            by_cases ht : t ∈ s <;> simp [ht])
      refine ge_of_tendsto (hweak.2 _ hψ) (Eventually.of_forall fun k => ?_)
      refine integral_nonneg_of_ae ?_
      filter_upwards [(hDs (φ k)).2] with t ht
      by_cases hts : t ∈ s <;> simp [hts, ht.1]
    have hInt_le : ∀ s : Set ℝ, MeasurableSet s →
        ∫ t in Icc 0 T, D t * s.indicator 1 t ≤ ∫ t in Icc 0 T, Dmax * s.indicator 1 t := by
      intro s hs
      have hψ : MemLp (s.indicator (1 : ℝ → ℝ)) 2 μ :=
        MemLp.of_bound ((measurable_const.indicator hs).aestronglyMeasurable) 1
          (Eventually.of_forall fun t => by
            by_cases ht : t ∈ s <;> simp [ht])
      refine le_of_tendsto (hweak.2 _ hψ) (Eventually.of_forall fun k => ?_)
      have hint1 : Integrable (fun t => Ds (φ k) t * s.indicator 1 t) μ :=
        (hDs (φ k)).1.integrable_mul hψ
      have hint2 : Integrable (fun t => Dmax * s.indicator 1 t) μ :=
        (memLp_const (p := 2) Dmax).integrable_mul hψ
      refine integral_mono_ae hint1 hint2 ?_
      filter_upwards [(hDs (φ k)).2] with t ht
      by_cases hts : t ∈ s <;> simp [hts, ht.2]
    have hD_m : AEStronglyMeasurable D μ := hD_memLp.aestronglyMeasurable
    let D' : ℝ → ℝ := hD_m.mk D
    have hD'_m : Measurable D' := hD_m.stronglyMeasurable_mk.measurable
    have hDD' : D =ᵐ[μ] D' := hD_m.ae_eq_mk
    have hge0 : ∀ᵐ t ∂μ, 0 ≤ D t := by
      let s := {t : ℝ | D' t < 0}
      have hs : MeasurableSet s := measurableSet_lt hD'_m measurable_const
      have h1 := hInt_nonneg s hs
      have h2 : ∫ t in Icc 0 T, D t * s.indicator 1 t = ∫ t in s, D' t ∂μ := by
        rw [← integral_indicator hs]
        refine integral_congr_ae ?_
        filter_upwards [hDD'] with t ht
        by_cases hts : t ∈ s <;> simp [hts, ht]
      rw [h2] at h1
      have hnonpos : (0 : ℝ → ℝ) ≤ᵐ[μ.restrict s] fun t => -D' t := by
        filter_upwards [ae_restrict_mem hs] with t ht
        exact le_of_lt (neg_pos.mpr ht)
      have hint : Integrable (fun t => -D' t) (μ.restrict s) :=
        ((hD_memLp.integrable one_le_two).congr hDD').neg.restrict
      have hneg0 : ∫ t in s, -D' t ∂μ = 0 := by
        have hpos_int : 0 ≤ ∫ t in s, -D' t ∂μ := integral_nonneg_of_ae hnonpos
        rw [integral_neg] at hpos_int ⊢
        linarith
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonpos hint).mp hneg0
      have hμs : μ s = 0 := by
        by_contra hne
        have hpos : ∀ᵐ t ∂(μ.restrict s), 0 < -D' t := by
          filter_upwards [ae_restrict_mem hs] with t ht
          exact neg_pos.mpr ht
        have hcontra : ∀ᵐ t ∂(μ.restrict s), False := by
          filter_upwards [hae0, hpos] with t h0 hp
          exact ne_of_gt hp h0
        rw [ae_iff] at hcontra
        have : μ.restrict s univ = 0 := by simpa using hcontra
        rw [Measure.restrict_apply_univ] at this
        exact hne this
      have hae_not : ∀ᵐ t ∂μ, t ∉ s := measure_eq_zero_iff_ae_notMem.mp hμs
      filter_upwards [hae_not, hDD'] with t ht hte
      rw [hte]
      exact not_lt.mp ht
    have hleM : ∀ᵐ t ∂μ, D t ≤ Dmax := by
      let s := {t : ℝ | Dmax < D' t}
      have hs : MeasurableSet s := measurableSet_lt measurable_const hD'_m
      have h1 := hInt_le s hs
      have h2 : ∫ t in Icc 0 T, (D t - Dmax) * s.indicator 1 t = ∫ t in s, (D' t - Dmax) ∂μ := by
        rw [← integral_indicator hs]
        refine integral_congr_ae ?_
        filter_upwards [hDD'] with t ht
        by_cases hts : t ∈ s <;> simp [hts, ht]
      have hψ : MemLp (s.indicator (1 : ℝ → ℝ)) 2 μ :=
        MemLp.of_bound ((measurable_const.indicator hs).aestronglyMeasurable) 1
          (Eventually.of_forall fun t => by by_cases ht : t ∈ s <;> simp [ht])
      have hsub : ∫ t in Icc 0 T, (D t - Dmax) * s.indicator 1 t ≤ 0 := by
        have heq : (fun t => (D t - Dmax) * s.indicator 1 t) =
            fun t => D t * s.indicator 1 t - Dmax * s.indicator 1 t := by
          funext t; ring
        have hsub_int : ∫ t in Icc 0 T, (D t * s.indicator 1 t - Dmax * s.indicator 1 t) =
            (∫ t in Icc 0 T, D t * s.indicator 1 t) -
              ∫ t in Icc 0 T, Dmax * s.indicator 1 t :=
          integral_sub (hD_memLp.integrable_mul hψ) ((memLp_const (p := 2) Dmax).integrable_mul hψ)
        rw [heq, hsub_int]
        linarith
      rw [h2] at hsub
      have hnonneg : (0 : ℝ → ℝ) ≤ᵐ[μ.restrict s] fun t => D' t - Dmax := by
        filter_upwards [ae_restrict_mem hs] with t ht
        exact sub_nonneg.mpr ht.le
      have hint : Integrable (fun t => D' t - Dmax) (μ.restrict s) :=
        (((hD_memLp.integrable one_le_two).congr hDD').sub (integrable_const Dmax)).restrict
      have hzero : ∫ t in s, (D' t - Dmax) ∂μ = 0 :=
        le_antisymm hsub (integral_nonneg_of_ae hnonneg)
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hzero
      have hμs : μ s = 0 := by
        by_contra hne
        have hpos : ∀ᵐ t ∂(μ.restrict s), 0 < D' t - Dmax := by
          filter_upwards [ae_restrict_mem hs] with t ht
          exact sub_pos.mpr ht
        have hcontra : ∀ᵐ t ∂(μ.restrict s), False := by
          filter_upwards [hae0, hpos] with t h0 hp
          exact ne_of_gt hp h0
        rw [ae_iff] at hcontra
        have : μ.restrict s univ = 0 := by simpa using hcontra
        rw [Measure.restrict_apply_univ] at this
        exact hne this
      have hae_not : ∀ᵐ t ∂μ, t ∉ s := measure_eq_zero_iff_ae_notMem.mp hμs
      filter_upwards [hae_not, hDD'] with t ht hte
      rw [hte]
      exact not_lt.mp ht
    filter_upwards [hge0, hleM] with t h1 h2
    exact ⟨h1, h2⟩
  exact ⟨φ, D, hφ_mono, hD_adm, hweak⟩

/-- A weak `L²(0, T)` limit of admissible doses is admissible. -/
private lemma mem_admissibleDoses_of_weakL2Tendsto {T Dmax : ℝ} (hT : 0 < T) (hDmax : 0 < Dmax)
    {Ds : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax)
    (hweak : WeakL2Tendsto T Ds D) : D ∈ admissibleDoses T Dmax := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  have : IsFiniteMeasure μ := by
    unfold μ
    exact ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨φ, D', hφ_mono, hD'_adm, hweak'⟩ := exists_subseq_weakL2Tendsto hT hDmax hDs
  have heq_int : ∀ ψ : ℝ → ℝ, MemLp ψ 2 μ →
      ∫ t in Icc 0 T, D t * ψ t = ∫ t in Icc 0 T, D' t * ψ t := fun ψ hψ =>
    tendsto_nhds_unique ((hweak.2 ψ hψ).comp hφ_mono.tendsto_atTop) (hweak'.2 ψ hψ)
  have hae : D =ᵐ[μ] D' := by
    have hdiff : ∫ t in Icc 0 T, (D t - D' t) * (D t - D' t) = 0 := by
      have hmem : MemLp (fun t => D t - D' t) 2 μ := hweak.1.sub hD'_adm.1
      have h1 := heq_int (fun t => D t - D' t) hmem
      have heq : (fun t => (D t - D' t) * (D t - D' t)) =
          fun t => D t * (D t - D' t) - D' t * (D t - D' t) := by funext t; ring
      have hsub_int : ∫ t in Icc 0 T, (D t * (D t - D' t) - D' t * (D t - D' t)) =
          (∫ t in Icc 0 T, D t * (D t - D' t)) - ∫ t in Icc 0 T, D' t * (D t - D' t) :=
        integral_sub (hweak.1.integrable_mul hmem) (hD'_adm.1.integrable_mul hmem)
      rw [heq, hsub_int, h1, sub_self]
    have hnn : (0 : ℝ → ℝ) ≤ᵐ[μ] fun t => (D t - D' t) * (D t - D' t) :=
      Eventually.of_forall fun t => mul_self_nonneg _
    have hint : Integrable (fun t => (D t - D' t) * (D t - D' t)) μ :=
      (hweak.1.sub hD'_adm.1).integrable_mul (hweak.1.sub hD'_adm.1)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hdiff
    filter_upwards [hz] with t ht
    exact sub_eq_zero.mp (mul_self_eq_zero.mp ht)
  refine ⟨hweak.1, ?_⟩
  filter_upwards [hae, hD'_adm.2] with t ht hmem
  rwa [ht]

/-! ### `L¹`-Gronwall and iterated integral identity -/

/-- `L¹`-Gronwall inequality: if `u` is continuous on `[0, T]`, `w ≥ 0` is integrable on `[0, T]`,
`a ≥ 0`, and `u t ≤ a + ∫₀ᵗ w s * u s ds` for all `t ∈ [0, T]`, then
`u t ≤ a * exp (∫₀ᵗ w s ds)` for all `t ∈ [0, T]`. -/
private lemma gronwall_L1 {T a : ℝ} (hT : 0 ≤ T) {u w : ℝ → ℝ}
    (hu : ContinuousOn u (Icc 0 T)) (hw_int : IntegrableOn w (Icc 0 T))
    (hw_nn : ∀ s ∈ Icc 0 T, 0 ≤ w s)
    (hle : ∀ t ∈ Icc 0 T, u t ≤ a + ∫ s in (0 : ℝ)..t, w s * u s) :
    ∀ t ∈ Icc 0 T, u t ≤ a * Real.exp (∫ s in (0 : ℝ)..t, w s) := by
  have h0T : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  have hwi : IntervalIntegrable w volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hw_int
  have hwu_int : IntegrableOn (fun s => w s * u s) (Icc 0 T) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
    refine (hw_int.norm.const_mul M).mono'
      (hw_int.aestronglyMeasurable.mul (hu.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [norm_mul, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM s hs) (norm_nonneg _)
  have hwui : IntervalIntegrable (fun s => w s * u s) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hwu_int
  let W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, w s
  let V : ℝ → ℝ := fun t => a + ∫ s in (0 : ℝ)..t, w s * u s
  have hWac : AbsolutelyContinuousOnInterval W 0 T :=
    hwi.absolutelyContinuousOnInterval_intervalIntegral h0T
  have hVac : AbsolutelyContinuousOnInterval V 0 T :=
    ((LipschitzWith.const a).comp_absolutelyContinuousOnInterval hWac).add
      (hwui.absolutelyContinuousOnInterval_intervalIntegral h0T)
  have hWbdd : ∃ M : ℝ, ∀ t ∈ uIcc 0 T, |W t| ≤ M :=
    isCompact_uIcc.exists_bound_of_continuousOn hWac.continuousOn
  obtain ⟨MW, hMW⟩ := hWbdd
  have hexp_ac : AbsolutelyContinuousOnInterval (fun t => Real.exp (-W t)) 0 T := by
    have hL : LipschitzOnWith (Real.exp MW).toNNReal (fun z => Real.exp (-z)) (Icc (-MW) MW) := by
      refine (convex_Icc (-MW) MW).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (f' := fun z => -Real.exp (-z))
        (fun z _ => by
          have h1 := (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z)
          have h2 : HasDerivAt (fun x => Real.exp (-x)) (-Real.exp (-z)) z := by
            convert h1 using 1
            · funext x; rfl
            · ring
          exact h2.hasDerivWithinAt)
        (fun z hz => by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_neg,
            abs_of_pos (Real.exp_pos _), Real.coe_toNNReal _ (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (by linarith [hz.1]))
    exact hL.comp_absolutelyContinuousOnInterval (fun t ht => abs_le.mp (hMW t ht)) hWac
  have hφac : AbsolutelyContinuousOnInterval (fun t => V t * Real.exp (-W t)) 0 T :=
    hVac.mul hexp_ac
  have hder : ∀ᵐ s, s ∈ Ioo 0 T → deriv (fun t => V t * Real.exp (-W t)) s ≤ 0 := by
    filter_upwards [hwi.ae_hasDerivAt_integral, hwui.ae_hasDerivAt_integral] with s hWs hVs hsT
    have hsI : s ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hsT
    have hW' : HasDerivAt W (w s) s := hWs hsI 0 h0T
    have hV' : HasDerivAt V (w s * u s) s := (hVs hsI 0 h0T).const_add a
    have hexp' : HasDerivAt (fun t => Real.exp (-W t)) (-w s * Real.exp (-W s)) s := by
      have h1 := (Real.hasDerivAt_exp (-W s)).comp s hW'.neg
      convert h1 using 1
      · funext x; rfl
      · ring
    have hφ' : HasDerivAt (fun t => V t * Real.exp (-W t))
        (w s * (u s - V s) * Real.exp (-W s)) s := by
      convert hV'.mul hexp' using 1
      ring
    rw [hφ'.deriv]
    have hws : 0 ≤ w s := hw_nn s (Ioo_subset_Icc_self hsT)
    have huv : u s - V s ≤ 0 := sub_nonpos.mpr (hle s (Ioo_subset_Icc_self hsT))
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hws huv)
      (Real.exp_pos _).le
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2
  have hac := hφac.mono hsub
  have hftc := hac.integral_deriv_eq_sub
  have hint_le : ∫ s in (0 : ℝ)..t, deriv (fun r => V r * Real.exp (-W r)) s ≤ 0 := by
    calc
      ∫ s in (0 : ℝ)..t, deriv (fun r => V r * Real.exp (-W r)) s
          ≤ ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
            refine intervalIntegral.integral_mono_ae_restrict ht.1 hac.intervalIntegrable_deriv
              intervalIntegrable_const ?_
            have h1 := ae_restrict_of_ae (μ := volume) (s := Icc 0 t) hder
            have hne0 : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), s ≠ 0 :=
              ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
            have hneT : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), s ≠ T :=
              ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
            filter_upwards [h1, hne0, hneT, ae_restrict_mem measurableSet_Icc] with
              s hs hs0 hsT hsI
            exact hs ⟨lt_of_le_of_ne hsI.1 (Ne.symm hs0), lt_of_le_of_ne (hsI.2.trans ht.2) hsT⟩
      _ = 0 := by simp
  have hV0 : V 0 * Real.exp (-W 0) = a := by simp [V, W]
  have hVt : V t * Real.exp (-W t) ≤ a := by linarith
  have hmul := mul_le_mul_of_nonneg_right hVt (Real.exp_pos (W t)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  exact (hle t ht).trans hmul

/-- Iterated integral identity for nonnegative integrable `w`:
`∫₀ᵗ w(s) (∫₀ˢ w)^k ds = (∫₀ᵗ w)^(k + 1) / (k + 1)`. -/
private lemma integral_mul_pow_integral {T : ℝ} (hT : 0 ≤ T) {w : ℝ → ℝ}
    (hw_int : IntegrableOn w (Icc 0 T)) (k : ℕ) :
    ∀ t ∈ Icc 0 T,
      ∫ s in (0 : ℝ)..t, w s * (∫ r in (0 : ℝ)..s, w r) ^ k =
        (∫ s in (0 : ℝ)..t, w s) ^ (k + 1) / (k + 1 : ℝ) := by
  have h0T : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  have hwi : IntervalIntegrable w volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hw_int
  let W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, w s
  have hWac : AbsolutelyContinuousOnInterval W 0 T :=
    hwi.absolutelyContinuousOnInterval_intervalIntegral h0T
  have hWpow : AbsolutelyContinuousOnInterval (fun t => W t ^ (k + 1) / (k + 1 : ℝ)) 0 T := by
    have hpow_ac : ∀ m : ℕ, AbsolutelyContinuousOnInterval (fun t => W t ^ m) 0 T := by
      intro m
      induction m with
      | zero =>
        have h1 := (LipschitzWith.const (1 : ℝ)).comp_absolutelyContinuousOnInterval hWac
        convert h1 using 1
        funext t; simp
      | succ m ih =>
        have hmul := ih.mul hWac
        convert hmul using 1
        funext t; simp [pow_succ]
    have hmul := (hpow_ac (k + 1)).const_mul ((k + 1 : ℝ)⁻¹)
    convert hmul using 1
    funext t; simp [div_eq_mul_inv, mul_comm]
  have hder : ∀ᵐ s, s ∈ Ioo 0 T →
      deriv (fun t => W t ^ (k + 1) / (k + 1 : ℝ)) s = w s * W s ^ k := by
    filter_upwards [hwi.ae_hasDerivAt_integral] with s hWs hsT
    have hsI : s ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact Ioo_subset_Icc_self hsT
    have hW' : HasDerivAt W (w s) s := hWs hsI 0 h0T
    have hpow' : HasDerivAt (fun t => W t ^ (k + 1) / (k + 1 : ℝ)) (w s * W s ^ k) s := by
      have h1 := (hW'.pow (k + 1)).div_const (k + 1 : ℝ)
      convert h1 using 1
      have hne : (k + 1 : ℝ) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      field_simp
    exact hpow'.deriv
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2
  have hac := hWpow.mono hsub
  have hftc := hac.integral_deriv_eq_sub
  have h0 : W 0 ^ (k + 1) / (k + 1 : ℝ) = 0 := by simp [W]
  rw [h0, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_congr_ae_restrict ?_
  have h1 := ae_restrict_of_ae (μ := volume) (s := uIoc 0 t) hder
  have hneT : ∀ᵐ s ∂(volume.restrict (uIoc 0 t)), s ≠ T :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  filter_upwards [h1, hneT, ae_restrict_mem measurableSet_uIoc] with s hs hsT hsI
  rw [uIoc_of_le ht.1] at hsI
  exact (hs ⟨hsI.1, lt_of_le_of_ne (hsI.2.trans ht.2) hsT⟩).symm

end AnalysisHelpers

section ODEAndContinuity

/-! ### Uniform parameter bounds and field estimates -/

private lemma exists_param_bound {n : ℕ} {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ}
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ θ,
      (∀ i, |(P θ).r i| ≤ B ∧ |(P θ).dI i| ≤ B ∧ |(P θ).dT i| ≤ B ∧ |(P θ).f i| ≤ B) ∧
      (∀ i j, |(P θ).A i j| ≤ B ∧ |(P θ).AI i j| ≤ B) ∧
      (P θ).K ∈ Icc Kmin Kmax ∧ |(P θ).N₀| ≤ B := by
  have hbdd : ∀ f : Θ → ℝ, Continuous f → ∃ M : ℝ, ∀ θ, |f θ| ≤ M := fun f hf =>
    isCompact_univ.exists_bound_of_continuousOn hf.continuousOn |>.imp fun M hM θ =>
      by simpa [Real.norm_eq_abs] using hM θ (mem_univ θ)
  choose Mr hMr using fun i : Fin n => hbdd (fun θ => (P θ).r i) ((continuous_apply i).comp hP.1)
  choose MdI hMdI using fun i : Fin n =>
    hbdd (fun θ => (P θ).dI i) ((continuous_apply i).comp hP.2.2.1)
  choose MdT hMdT using fun i : Fin n =>
    hbdd (fun θ => (P θ).dT i) ((continuous_apply i).comp hP.2.2.2.1)
  choose Mf hMf using fun i : Fin n =>
    hbdd (fun θ => (P θ).f i) ((continuous_apply i).comp hP.2.2.2.2.2.2.1)
  choose MA hMA using fun p : Fin n × Fin n =>
    hbdd (fun θ => (P θ).A p.1 p.2)
      ((continuous_apply p.2).comp ((continuous_apply p.1).comp hP.2.2.2.2.1))
  choose MAI hMAI using fun p : Fin n × Fin n =>
    hbdd (fun θ => (P θ).AI p.1 p.2)
      ((continuous_apply p.2).comp ((continuous_apply p.1).comp hP.2.2.2.2.2.1))
  obtain ⟨MN, hMN⟩ := hbdd (fun θ => (P θ).N₀) hP.2.2.2.2.2.2.2
  let B' : ℝ := 1 + |MN| + (∑ i : Fin n, (|Mr i| + |MdI i| + |MdT i| + |Mf i|)) +
    ∑ p : Fin n × Fin n, (|MA p| + |MAI p|)
  refine ⟨B', ?_, fun θ => ?_⟩
  · have h1 : 0 ≤ ∑ i : Fin n, (|Mr i| + |MdI i| + |MdT i| + |Mf i|) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ ∑ p : Fin n × Fin n, (|MA p| + |MAI p|) :=
      Finset.sum_nonneg fun p _ => by positivity
    linarith [abs_nonneg MN]
  · have hsum1 : ∀ i : Fin n, |Mr i| + |MdI i| + |MdT i| + |Mf i| ≤
        ∑ j : Fin n, (|Mr j| + |MdI j| + |MdT j| + |Mf j|) := fun i =>
      Finset.single_le_sum (f := fun j : Fin n => |Mr j| + |MdI j| + |MdT j| + |Mf j|)
        (fun j _ => by positivity) (Finset.mem_univ i)
    have hsum2 : ∀ p : Fin n × Fin n, |MA p| + |MAI p| ≤
        ∑ q : Fin n × Fin n, (|MA q| + |MAI q|) := fun p =>
      Finset.single_le_sum (f := fun q : Fin n × Fin n => |MA q| + |MAI q|)
        (fun q _ => by positivity) (Finset.mem_univ p)
    have hnn1 : 0 ≤ ∑ j : Fin n, (|Mr j| + |MdI j| + |MdT j| + |Mf j|) :=
      Finset.sum_nonneg fun j _ => by positivity
    have hnn2 : 0 ≤ ∑ q : Fin n × Fin n, (|MA q| + |MAI q|) :=
      Finset.sum_nonneg fun q _ => by positivity
    refine ⟨fun i => ?_, fun i j => ?_, (hadm θ).2.2.2.2.2.2.2.1, ?_⟩
    · have hi := hsum1 i
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        linarith [hMr i θ, hMdI i θ, hMdT i θ, hMf i θ, le_abs_self (Mr i), le_abs_self (MdI i),
          le_abs_self (MdT i), le_abs_self (Mf i), abs_nonneg MN, abs_nonneg (Mr i),
          abs_nonneg (MdI i), abs_nonneg (MdT i), abs_nonneg (Mf i)]
    · have hp := hsum2 (i, j)
      refine ⟨?_, ?_⟩ <;>
        linarith [hMA (i, j) θ, hMAI (i, j) θ, le_abs_self (MA (i, j)), le_abs_self (MAI (i, j)),
          abs_nonneg MN, abs_nonneg (MA (i, j)), abs_nonneg (MAI (i, j))]
    · linarith [hMN θ, le_abs_self MN]

private lemma abs_total_le {n : ℕ} (x : Fin n → ℝ) : |total x| ≤ (n : ℝ) * ‖x‖ := by
  calc
    |total x| = |∑ i : Fin n, x i| := rfl
    _ ≤ ∑ i : Fin n, |x i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, ‖x‖ := Finset.sum_le_sum fun i _ => by
        rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i
    _ = (n : ℝ) * ‖x‖ := by simp

private lemma total_sub {n : ℕ} (x y : Fin n → ℝ) : total x - total y = total (x - y) := by
  simp [total, Finset.sum_sub_distrib]

/-- Uniform bound and Lipschitz constant for `drift` and `controlField` on `{x | ‖x‖ ≤ R}`. -/
private lemma field_bound_lip {n : ℕ} {Dmax Kmin B R : ℝ} (hDmax : 0 < Dmax) (hKmin : 0 < Kmin)
    (hB : 1 ≤ B) (hR : 1 ≤ R) {p : Params n}
    (hp_r : ∀ i, |p.r i| ≤ B) (hp_dI : ∀ i, |p.dI i| ≤ B) (hp_dT : ∀ i, |p.dT i| ≤ B)
    (hp_A : ∀ i j, |p.A i j| ≤ B) (hp_AI : ∀ i j, |p.AI i j| ≤ B) (hp_K : Kmin ≤ p.K) :
    let M : ℝ := B * (1 + (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * R +
      B * R + (n : ℝ) * B * (1 + 1 / Dmax) * R
    let L : ℝ := B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) +
      B + (n : ℝ) * B * (1 + 1 / Dmax)
    (∀ x : Fin n → ℝ, ‖x‖ ≤ R →
      ‖drift p x‖ ≤ M ∧ ‖controlField Dmax p x‖ ≤ M) ∧
    (∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖drift p x - drift p y‖ ≤ L * ‖x - y‖ ∧
      ‖controlField Dmax p x - controlField Dmax p y‖ ≤ L * ‖x - y‖) := by
  intro M L
  have hKpos : 0 < p.K := lt_of_lt_of_le hKmin hp_K
  have hB0 : 0 ≤ B := by linarith
  have hR0 : 0 ≤ R := by linarith
  have h1K : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → |1 - total x / p.K| ≤ 1 + (n : ℝ) * R / Kmin := by
    intro x hx
    calc
      |1 - total x / p.K| ≤ |1| + |total x / p.K| := abs_sub _ _
      _ = 1 + |total x| / p.K := by rw [abs_one, abs_div, abs_of_pos hKpos]
      _ ≤ 1 + ((n : ℝ) * R) / Kmin := by
        gcongr
        exact (abs_total_le x).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg n))
  have hquad_lip : ∀ (x y : Fin n → ℝ) (i : Fin n), ‖x‖ ≤ R → ‖y‖ ≤ R →
      |(1 - total x / p.K) * x i - (1 - total y / p.K) * y i| ≤
        (1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖ := by
    intro x y i hx hy
    have hsplit : (1 - total x / p.K) * x i - (1 - total y / p.K) * y i =
        (1 - total x / p.K) * (x i - y i) - (total (x - y) / p.K) * y i := by
      rw [← total_sub]; ring
    rw [hsplit]
    have hxi : |x i - y i| ≤ ‖x - y‖ := by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - y) i
    have hyi : |y i| ≤ R :=
      (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y i : |y i| ≤ ‖y‖).trans hy
    have ht1 : |(1 - total x / p.K) * (x i - y i)| ≤ (1 + (n : ℝ) * R / Kmin) * ‖x - y‖ := by
      rw [abs_mul]
      exact mul_le_mul (h1K x hx) hxi (abs_nonneg _) (by positivity)
    have ht2 : |(total (x - y) / p.K) * y i| ≤ ((n : ℝ) * R / Kmin) * ‖x - y‖ := by
      rw [abs_mul, abs_div, abs_of_pos hKpos]
      calc
        |total (x - y)| / p.K * |y i|
            ≤ ((n : ℝ) * ‖x - y‖) / Kmin * R := by
              gcongr; exact abs_total_le (x - y)
        _ = ((n : ℝ) * R / Kmin) * ‖x - y‖ := by ring
    calc
      |(1 - total x / p.K) * (x i - y i) - (total (x - y) / p.K) * y i|
          ≤ |(1 - total x / p.K) * (x i - y i)| + |(total (x - y) / p.K) * y i| := abs_sub _ _
      _ ≤ (1 + (n : ℝ) * R / Kmin) * ‖x - y‖ + ((n : ℝ) * R / Kmin) * ‖x - y‖ :=
        add_le_add ht1 ht2
      _ = (1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖ := by ring
  constructor
  · intro x hx
    have hxi : ∀ i, |x i| ≤ R := fun i =>
      (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hx
    constructor
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs, drift]
      have h1 : |p.r i * (1 - total x / p.K) * x i| ≤ B * (1 + (n : ℝ) * R / Kmin) * R := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (mul_le_mul (hp_r i) (h1K x hx) (abs_nonneg _) hB0)
          (hxi i) (abs_nonneg _) (by positivity)
      have h2 : |p.dT i * x i| ≤ B * R := by
        rw [abs_mul]; exact mul_le_mul (hp_dT i) (hxi i) (abs_nonneg _) hB0
      have h3 : |∑ j, p.A i j * x j| ≤ (n : ℝ) * B * R := by
        calc
          |∑ j, p.A i j * x j| ≤ ∑ j, |p.A i j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, B * R := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_mul (hp_A i j) (hxi j) (abs_nonneg _) hB0
          _ = (n : ℝ) * B * R := by simp [mul_assoc]
      have h1' : B * (1 + (n : ℝ) * R / Kmin) * R ≤
          B * (1 + (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * R := by
        have hnn : 0 ≤ B * (1 + (n : ℝ) * R / Kmin) * R := by positivity
        have hfac : (0 : ℝ) ≤ 2 * B / Dmax := by positivity
        have : B * (1 + (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * R =
            B * (1 + (n : ℝ) * R / Kmin) * R +
              B * (1 + (n : ℝ) * R / Kmin) * R * (2 * B / Dmax) := by ring
        nlinarith
      have h3' : (n : ℝ) * B * R ≤ (n : ℝ) * B * (1 + 1 / Dmax) * R := by
        have hnn : 0 ≤ (n : ℝ) * B * R := by positivity
        have hfac : (0 : ℝ) ≤ 1 / Dmax := by positivity
        have : (n : ℝ) * B * (1 + 1 / Dmax) * R =
            (n : ℝ) * B * R + (n : ℝ) * B * R * (1 / Dmax) := by ring
        nlinarith
      calc
        |p.r i * (1 - total x / p.K) * x i - p.dT i * x i + ∑ j, p.A i j * x j|
            ≤ |p.r i * (1 - total x / p.K) * x i - p.dT i * x i| + |∑ j, p.A i j * x j| :=
          abs_add_le _ _
        _ ≤ |p.r i * (1 - total x / p.K) * x i| + |p.dT i * x i| + |∑ j, p.A i j * x j| :=
          add_le_add (abs_sub _ _) le_rfl
        _ ≤ M := by dsimp only [M]; linarith
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs, controlField]
      have h1 : |-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * x i)| ≤
          B * (1 + (n : ℝ) * R / Kmin) * (2 * B / Dmax) * R := by
        rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hDmax]
        have hdI : 2 * |p.dI i| / Dmax ≤ 2 * B / Dmax := by gcongr; exact hp_dI i
        exact mul_le_mul (mul_le_mul (mul_le_mul (hp_r i) (h1K x hx) (abs_nonneg _) hB0)
          hdI (by positivity) (by positivity)) (hxi i) (abs_nonneg _) (by positivity)
      have h2 : |∑ j, p.AI i j / Dmax * x j| ≤ (n : ℝ) * B * (1 / Dmax) * R := by
        calc
          |∑ j, p.AI i j / Dmax * x j| ≤ ∑ j, |p.AI i j / Dmax * x j| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, B * (1 / Dmax) * R := Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_div, abs_of_pos hDmax]
              calc
                |p.AI i j| / Dmax * |x j| ≤ B / Dmax * R := by
                  gcongr
                  · exact hp_AI i j
                  · exact hxi j
                _ = B * (1 / Dmax) * R := by ring
          _ = (n : ℝ) * B * (1 / Dmax) * R := by simp [mul_assoc]
      have h1' : B * (1 + (n : ℝ) * R / Kmin) * (2 * B / Dmax) * R ≤
          B * (1 + (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * R := by
        have hnn : 0 ≤ B * (1 + (n : ℝ) * R / Kmin) * R := by positivity
        nlinarith
      have h2' : (n : ℝ) * B * (1 / Dmax) * R ≤ (n : ℝ) * B * (1 + 1 / Dmax) * R := by
        have hnn : 0 ≤ (n : ℝ) * B * R := by positivity
        nlinarith
      calc
        |-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * x i) +
            ∑ j, p.AI i j / Dmax * x j|
            ≤ |-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * x i)| +
                |∑ j, p.AI i j / Dmax * x j| := abs_add_le _ _
        _ ≤ M := by linarith [mul_nonneg hB0 hR0]
  · intro x y hx hy
    have hxyi : ∀ i, |x i - y i| ≤ ‖x - y‖ := fun i => by
      rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - y) i
    constructor
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs, Pi.sub_apply, drift, drift]
      have hdiff :
          (p.r i * (1 - total x / p.K) * x i - p.dT i * x i + ∑ j, p.A i j * x j) -
          (p.r i * (1 - total y / p.K) * y i - p.dT i * y i + ∑ j, p.A i j * y j) =
          p.r i * ((1 - total x / p.K) * x i - (1 - total y / p.K) * y i) -
          p.dT i * (x i - y i) + ∑ j, p.A i j * (x j - y j) := by
        have hsum : (∑ j, p.A i j * x j) - (∑ j, p.A i j * y j) =
            ∑ j, p.A i j * (x j - y j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [hdiff]
      have h1 : |p.r i * ((1 - total x / p.K) * x i - (1 - total y / p.K) * y i)| ≤
          B * (1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖ := by
        rw [abs_mul, mul_assoc]
        exact mul_le_mul (hp_r i) (hquad_lip x y i hx hy) (abs_nonneg _) hB0
      have h2 : |p.dT i * (x i - y i)| ≤ B * ‖x - y‖ := by
        rw [abs_mul]; exact mul_le_mul (hp_dT i) (hxyi i) (abs_nonneg _) hB0
      have h3 : |∑ j, p.A i j * (x j - y j)| ≤ (n : ℝ) * B * ‖x - y‖ := by
        calc
          |∑ j, p.A i j * (x j - y j)| ≤ ∑ j, |p.A i j * (x j - y j)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, B * ‖x - y‖ := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_mul (hp_A i j) (hxyi j) (abs_nonneg _) hB0
          _ = (n : ℝ) * B * ‖x - y‖ := by simp [mul_assoc]
      have h1' : B * (1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖ ≤
          B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * ‖x - y‖ := by
        have hnn : 0 ≤ B * (1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖ := by positivity
        have : 0 ≤ 2 * B / Dmax := by positivity
        nlinarith
      have h3' : (n : ℝ) * B * ‖x - y‖ ≤ (n : ℝ) * B * (1 + 1 / Dmax) * ‖x - y‖ := by
        have hnn : 0 ≤ (n : ℝ) * B * ‖x - y‖ := by positivity
        have : 0 ≤ 1 / Dmax := by positivity
        nlinarith
      calc
        |p.r i * ((1 - total x / p.K) * x i - (1 - total y / p.K) * y i) -
            p.dT i * (x i - y i) + ∑ j, p.A i j * (x j - y j)|
            ≤ |p.r i * ((1 - total x / p.K) * x i - (1 - total y / p.K) * y i)| +
                |p.dT i * (x i - y i)| + |∑ j, p.A i j * (x j - y j)| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        _ ≤ L * ‖x - y‖ := by
          have : L * ‖x - y‖ = B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * ‖x - y‖ +
              B * ‖x - y‖ + (n : ℝ) * B * (1 + 1 / Dmax) * ‖x - y‖ := by ring
          linarith
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      rw [Real.norm_eq_abs, Pi.sub_apply, controlField, controlField]
      have hdiff :
          (-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * x i) +
            ∑ j, p.AI i j / Dmax * x j) -
          (-(p.r i * (1 - total y / p.K) * (2 * p.dI i / Dmax) * y i) +
            ∑ j, p.AI i j / Dmax * y j) =
          -(p.r i * (2 * p.dI i / Dmax) *
            ((1 - total x / p.K) * x i - (1 - total y / p.K) * y i)) +
          ∑ j, p.AI i j / Dmax * (x j - y j) := by
        have hsum : (∑ j, p.AI i j / Dmax * x j) - (∑ j, p.AI i j / Dmax * y j) =
            ∑ j, p.AI i j / Dmax * (x j - y j) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        linarith
      rw [hdiff]
      have h1 : |-(p.r i * (2 * p.dI i / Dmax) *
          ((1 - total x / p.K) * x i - (1 - total y / p.K) * y i))| ≤
          B * (2 * B / Dmax) * (1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖ := by
        rw [abs_neg, abs_mul, abs_mul, abs_div, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hDmax]
        have hdI : 2 * |p.dI i| / Dmax ≤ 2 * B / Dmax := by gcongr; exact hp_dI i
        have h12 : |p.r i| * (2 * |p.dI i| / Dmax) ≤ B * (2 * B / Dmax) :=
          mul_le_mul (hp_r i) hdI (by positivity) hB0
        calc
          |p.r i| * (2 * |p.dI i| / Dmax) *
              |(1 - total x / p.K) * x i - (1 - total y / p.K) * y i|
              ≤ B * (2 * B / Dmax) * ((1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖) :=
            mul_le_mul h12 (hquad_lip x y i hx hy) (abs_nonneg _) (by positivity)
          _ = B * (2 * B / Dmax) * (1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖ := by ring
      have h2 : |∑ j, p.AI i j / Dmax * (x j - y j)| ≤ (n : ℝ) * B * (1 / Dmax) * ‖x - y‖ := by
        calc
          |∑ j, p.AI i j / Dmax * (x j - y j)| ≤ ∑ j, |p.AI i j / Dmax * (x j - y j)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin n, B * (1 / Dmax) * ‖x - y‖ := Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_div, abs_of_pos hDmax]
              calc
                |p.AI i j| / Dmax * |x j - y j| ≤ B / Dmax * ‖x - y‖ := by
                  gcongr
                  · exact hp_AI i j
                  · exact hxyi j
                _ = B * (1 / Dmax) * ‖x - y‖ := by ring
          _ = (n : ℝ) * B * (1 / Dmax) * ‖x - y‖ := by simp [mul_assoc]
      have h1' : B * (2 * B / Dmax) * (1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖ ≤
          B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * ‖x - y‖ := by
        have hnn : 0 ≤ B * (1 + 2 * (n : ℝ) * R / Kmin) * ‖x - y‖ := by positivity
        nlinarith
      have h2' : (n : ℝ) * B * (1 / Dmax) * ‖x - y‖ ≤
          (n : ℝ) * B * (1 + 1 / Dmax) * ‖x - y‖ := by
        have hnn : 0 ≤ (n : ℝ) * B * ‖x - y‖ := by positivity
        nlinarith
      calc
        |-(p.r i * (2 * p.dI i / Dmax) *
            ((1 - total x / p.K) * x i - (1 - total y / p.K) * y i)) +
            ∑ j, p.AI i j / Dmax * (x j - y j)|
            ≤ |-(p.r i * (2 * p.dI i / Dmax) *
                ((1 - total x / p.K) * x i - (1 - total y / p.K) * y i))| +
                |∑ j, p.AI i j / Dmax * (x j - y j)| := abs_add_le _ _
        _ ≤ L * ‖x - y‖ := by
          have : L * ‖x - y‖ = B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * ‖x - y‖ +
              B * ‖x - y‖ + (n : ℝ) * B * (1 + 1 / Dmax) * ‖x - y‖ := by ring
          linarith [mul_nonneg hB0 (norm_nonneg (x - y))]

/-! ### Coordinatewise clamping and Carathéodory Picard existence/uniqueness -/

private def clampVec {n : ℕ} (R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => max (min (x i) R) (-R)

private lemma norm_clampVec_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) (x : Fin n → ℝ) :
    ‖clampVec R x‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hR]
  intro i
  rw [Real.norm_eq_abs, abs_le, clampVec]
  exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

private lemma clampVec_eq_self {n : ℕ} {R : ℝ} {x : Fin n → ℝ} (hx : ‖x‖ ≤ R) :
    clampVec R x = x := by
  funext i
  have hi : |x i| ≤ R :=
    (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x i : |x i| ≤ ‖x‖).trans hx
  rw [abs_le] at hi
  simp [clampVec, min_eq_left hi.2, max_eq_left hi.1]

private lemma norm_clampVec_sub_le {n : ℕ} (R : ℝ) (x y : Fin n → ℝ) :
    ‖clampVec R x - clampVec R y‖ ≤ ‖x - y‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, clampVec, clampVec]
  have h1 : |max (min (x i) R) (-R) - max (min (y i) R) (-R)| ≤ |min (x i) R - min (y i) R| :=
    abs_max_sub_max_le_abs _ _ _
  have h2 : |min (x i) R - min (y i) R| ≤ |x i - y i| := by
    rw [abs_le]
    rcases le_total (x i) R with hx | hx <;> rcases le_total (y i) R with hy | hy <;>
      simp only [min_eq_left, min_eq_right, hx, hy] <;>
      constructor <;> linarith [le_abs_self (x i - y i), neg_le_abs (x i - y i)]
  have h3 : |x i - y i| ≤ ‖x - y‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (x - y) i
  exact h1.trans (h2.trans h3)

private lemma continuous_clampVec {n : ℕ} (R : ℝ) : Continuous (clampVec (n := n) R) := by
  rw [continuous_pi_iff]
  intro i
  exact ((continuous_apply i).min continuous_const).max continuous_const

/-- Any `IsSolution` is continuous on `Icc 0 T`. -/
private lemma isSolution_continuousOn {n : ℕ} {Dmax T : ℝ} (hT : 0 ≤ T) {p : Params n}
    {D : ℝ → ℝ} {x₀ : Fin n → ℝ} {X : ℝ → Fin n → ℝ} (hX : IsSolution Dmax p T D x₀ X) :
    ContinuousOn X (Icc 0 T) := by
  rw [continuousOn_pi]
  intro i
  have hcont : ContinuousOn (fun t => x₀ i + ∫ s in (0 : ℝ)..t, field Dmax p (X s) (D s) i)
      (Icc 0 T) := by
    refine continuousOn_const.add ?_
    have hi : IntervalIntegrable (fun s => field Dmax p (X s) (D s) i) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hX i).1
    have h0T : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
    have hac := hi.absolutelyContinuousOnInterval_intervalIntegral h0T
    simpa [uIcc_of_le hT] using hac.continuousOn
  exact hcont.congr fun t ht => (hX i).2 t ht

/-- Uniqueness of Carathéodory solutions for any integrable dose `D` on `[0, T]`. -/
private lemma isSolution_eqOn {n : ℕ} {Dmax Kmin T : ℝ} (hDmax : 0 < Dmax) (hKmin : 0 < Kmin)
    (hT : 0 ≤ T) {p : Params n} (hp_K : Kmin ≤ p.K) {D : ℝ → ℝ}
    (hD : IntegrableOn D (Icc 0 T)) {x₀ : Fin n → ℝ} {X Y : ℝ → Fin n → ℝ}
    (hX : IsSolution Dmax p T D x₀ X) (hY : IsSolution Dmax p T D x₀ Y) :
    EqOn X Y (Icc 0 T) := by
  have hXcont : ContinuousOn X (Icc 0 T) := isSolution_continuousOn hT hX
  have hYcont : ContinuousOn Y (Icc 0 T) := isSolution_continuousOn hT hY
  obtain ⟨MX, hMX⟩ := isCompact_Icc.exists_bound_of_continuousOn hXcont
  obtain ⟨MY, hMY⟩ := isCompact_Icc.exists_bound_of_continuousOn hYcont
  let R : ℝ := max 1 (max MX MY)
  have hR : 1 ≤ R := le_max_left _ _
  let B : ℝ := 1 + |p.N₀| + (∑ i : Fin n, (|p.r i| + |p.dI i| + |p.dT i| + |p.f i|)) +
    ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|)
  have hB : 1 ≤ B := by
    have h1 : 0 ≤ ∑ i : Fin n, (|p.r i| + |p.dI i| + |p.dT i| + |p.f i|) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|) :=
      Finset.sum_nonneg fun q _ => by positivity
    linarith [abs_nonneg p.N₀]
  have hp_r : ∀ i, |p.r i| ≤ B := fun i => by
    have hi := Finset.single_le_sum (f := fun j => |p.r j| + |p.dI j| + |p.dT j| + |p.f j|)
      (fun j _ => by positivity) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|) :=
      Finset.sum_nonneg fun q _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.dI i), abs_nonneg (p.dT i), abs_nonneg (p.f i)]
  have hp_dI : ∀ i, |p.dI i| ≤ B := fun i => by
    have hi := Finset.single_le_sum (f := fun j => |p.r j| + |p.dI j| + |p.dT j| + |p.f j|)
      (fun j _ => by positivity) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|) :=
      Finset.sum_nonneg fun q _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.r i), abs_nonneg (p.dT i), abs_nonneg (p.f i)]
  have hp_dT : ∀ i, |p.dT i| ≤ B := fun i => by
    have hi := Finset.single_le_sum (f := fun j => |p.r j| + |p.dI j| + |p.dT j| + |p.f j|)
      (fun j _ => by positivity) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|) :=
      Finset.sum_nonneg fun q _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.r i), abs_nonneg (p.dI i), abs_nonneg (p.f i)]
  have hp_A : ∀ i j, |p.A i j| ≤ B := fun i j => by
    have hp := Finset.single_le_sum (f := fun q : Fin n × Fin n => |p.A q.1 q.2| + |p.AI q.1 q.2|)
      (fun q _ => by positivity) (Finset.mem_univ (i, j))
    have h1 : 0 ≤ ∑ k : Fin n, (|p.r k| + |p.dI k| + |p.dT k| + |p.f k|) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.AI i j)]
  have hp_AI : ∀ i j, |p.AI i j| ≤ B := fun i j => by
    have hp := Finset.single_le_sum (f := fun q : Fin n × Fin n => |p.A q.1 q.2| + |p.AI q.1 q.2|)
      (fun q _ => by positivity) (Finset.mem_univ (i, j))
    have h1 : 0 ≤ ∑ k : Fin n, (|p.r k| + |p.dI k| + |p.dT k| + |p.f k|) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.A i j)]
  have hlip := (field_bound_lip hDmax hKmin hB hR hp_r hp_dI hp_dT hp_A hp_AI hp_K).2
  let L : ℝ := B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) +
    B + (n : ℝ) * B * (1 + 1 / Dmax)
  have hL : 0 ≤ L := by positivity
  let w : ℝ → ℝ := fun s => L * (1 + |D s|)
  have hw_int : IntegrableOn w (Icc 0 T) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hD.abs).const_mul L
  have hw_nn : ∀ s ∈ Icc 0 T, 0 ≤ w s := fun s _ => mul_nonneg hL (by positivity)
  have hu_cont : ContinuousOn (fun t => ‖X t - Y t‖) (Icc 0 T) :=
    (hXcont.sub hYcont).norm
  have hu_le : ∀ t ∈ Icc 0 T, ‖X t - Y t‖ ≤ 0 + ∫ s in (0 : ℝ)..t, w s * ‖X s - Y s‖ := by
    intro t ht
    rw [zero_add, pi_norm_le_iff_of_nonneg (intervalIntegral.integral_nonneg ht.1 fun s hs =>
      mul_nonneg (hw_nn s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _))]
    intro i
    have hXi : IntervalIntegrable (fun s => field Dmax p (X s) (D s) i) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hX i).1).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
    have hYi : IntervalIntegrable (fun s => field Dmax p (Y s) (D s) i) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hY i).1).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
    rw [Real.norm_eq_abs, Pi.sub_apply, (hX i).2 t ht, (hY i).2 t ht, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub hXi hYi]
    have hnorm_le : |∫ s in (0 : ℝ)..t,
        (field Dmax p (X s) (D s) i - field Dmax p (Y s) (D s) i)| ≤
        ∫ s in (0 : ℝ)..t, |field Dmax p (X s) (D s) i - field Dmax p (Y s) (D s) i| :=
      intervalIntegral.abs_integral_le_integral_abs ht.1
    refine hnorm_le.trans ?_
    have hint1 : IntervalIntegrable
        (fun s => |field Dmax p (X s) (D s) i - field Dmax p (Y s) (D s) i|) volume 0 t :=
      (hXi.sub hYi).abs
    have hint2 : IntervalIntegrable (fun s => w s * ‖X s - Y s‖) volume 0 t := by
      obtain ⟨MXY, hMXY⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      refine ((hw_int.mono_set (Icc_subset_Icc le_rfl ht.2)).norm.const_mul MXY).mono'
        ((hw_int.mono_set (Icc_subset_Icc le_rfl ht.2)).aestronglyMeasurable.mul
          ((hu_cont.mono (Icc_subset_Icc le_rfl ht.2)).aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul, mul_comm MXY]
      exact mul_le_mul_of_nonneg_left (hMXY s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _)
    refine intervalIntegral.integral_mono_on ht.1 hint1 hint2 fun s hs => ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hXs : ‖X s‖ ≤ R := (hMX s hsT).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    have hYs : ‖Y s‖ ≤ R := (hMY s hsT).trans (le_trans (le_max_right _ _) (le_max_right _ _))
    have hpair := hlip (X s) (Y s) hXs hYs
    have hfield : ‖field Dmax p (X s) (D s) - field Dmax p (Y s) (D s)‖ ≤
        w s * ‖X s - Y s‖ := by
      have heq : field Dmax p (X s) (D s) - field Dmax p (Y s) (D s) =
          (drift p (X s) - drift p (Y s)) +
            D s • (controlField Dmax p (X s) - controlField Dmax p (Y s)) := by
        simp only [field, smul_sub]; abel
      rw [heq]
      calc
        ‖(drift p (X s) - drift p (Y s)) +
            D s • (controlField Dmax p (X s) - controlField Dmax p (Y s))‖
            ≤ ‖drift p (X s) - drift p (Y s)‖ +
              ‖D s • (controlField Dmax p (X s) - controlField Dmax p (Y s))‖ := norm_add_le _ _
        _ = ‖drift p (X s) - drift p (Y s)‖ +
              |D s| * ‖controlField Dmax p (X s) - controlField Dmax p (Y s)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ L * ‖X s - Y s‖ + |D s| * (L * ‖X s - Y s‖) :=
            add_le_add hpair.1 (mul_le_mul_of_nonneg_left hpair.2 (abs_nonneg _))
        _ = w s * ‖X s - Y s‖ := by simp only [w]; ring
    have hni : |field Dmax p (X s) (D s) i - field Dmax p (Y s) (D s) i| ≤
        ‖field Dmax p (X s) (D s) - field Dmax p (Y s) (D s)‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (field Dmax p (X s) (D s) - field Dmax p (Y s) (D s)) i
    exact hni.trans hfield
  intro t ht
  have h0 := gronwall_L1 hT hu_cont hw_int hw_nn hu_le t ht
  rw [zero_mul] at h0
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-! ### Carathéodory Picard existence for truncated and admissible ODEs -/

/-- Extend a continuous function on `Icc 0 T` to `ℝ` by clamping the argument to `[0, T]`. -/
private def extIcc {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (X : C(Icc (0 : ℝ) T, Fin n → ℝ)) (s : ℝ) :
    Fin n → ℝ :=
  X ⟨max (min s T) 0, le_max_right _ _, max_le (min_le_right _ _) hT⟩

private lemma extIcc_apply {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (X : C(Icc (0 : ℝ) T, Fin n → ℝ))
    {s : ℝ} (hs : s ∈ Icc 0 T) : extIcc hT X s = X ⟨s, hs⟩ := by
  simp [extIcc, min_eq_left hs.2, max_eq_left hs.1]

private lemma continuous_extIcc {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (X : C(Icc (0 : ℝ) T, Fin n → ℝ)) : Continuous (extIcc hT X) := by
  unfold extIcc
  exact X.continuous.comp
    (((continuous_id.min continuous_const).max continuous_const).subtype_mk _)

private lemma continuous_drift {n : ℕ} (p : Params n) : Continuous (drift p) := by
  rw [continuous_pi_iff]
  intro i
  unfold drift total
  fun_prop

private lemma continuous_controlField {n : ℕ} (Dmax : ℝ) (p : Params n) :
    Continuous (controlField Dmax p) := by
  rw [continuous_pi_iff]
  intro i
  unfold controlField total
  fun_prop

/-- Existence of a unique solution to the truncated Carathéodory ODE on `[0, T]` for any
integrable control `D`. -/
private lemma exists_truncated_solution {n : ℕ} {Dmax T R M L : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (_hM : 0 ≤ M) (hL : 0 ≤ L) (p : Params n) (x₀ : Fin n → ℝ) {D : ℝ → ℝ}
    (hD : IntegrableOn D (Icc 0 T))
    (hbdd : ∀ x : Fin n → ℝ, ‖x‖ ≤ R → ‖drift p x‖ ≤ M ∧ ‖controlField Dmax p x‖ ≤ M)
    (hlip : ∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖drift p x - drift p y‖ ≤ L * ‖x - y‖ ∧
      ‖controlField Dmax p x - controlField Dmax p y‖ ≤ L * ‖x - y‖) :
    ∃ X : ℝ → Fin n → ℝ, ContinuousOn X (Icc 0 T) ∧
      ∀ i, IntegrableOn (fun s => field Dmax p (clampVec R (X s)) (D s) i) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          X t i = x₀ i + ∫ s in (0 : ℝ)..t, field Dmax p (clampVec R (X s)) (D s) i := by
  let w : ℝ → ℝ := fun s => L * (1 + |D s|)
  have hw_int : IntegrableOn w (Icc 0 T) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hD.abs).const_mul L
  have hw_nn : ∀ s ∈ Icc 0 T, 0 ≤ w s := fun s _ => mul_nonneg hL (by positivity)
  have h0T : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  have hf_int : ∀ (X : C(Icc (0 : ℝ) T, Fin n → ℝ)) (i : Fin n),
      IntegrableOn (fun s => field Dmax p (clampVec R (extIcc hT X s)) (D s) i) (Icc 0 T) := by
    intro X i
    have h1 : Continuous fun s => drift p (clampVec R (extIcc hT X s)) i :=
      ((continuous_apply i).comp (continuous_drift p)).comp
        ((continuous_clampVec R).comp (continuous_extIcc hT X))
    have h2 : Continuous fun s => controlField Dmax p (clampVec R (extIcc hT X s)) i :=
      ((continuous_apply i).comp (continuous_controlField Dmax p)).comp
        ((continuous_clampVec R).comp (continuous_extIcc hT X))
    have hdom : IntegrableOn (fun s => M * (1 + |D s|)) (Icc 0 T) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hD.abs).const_mul M
    refine hdom.mono' ?_ ?_
    · have hm : AEStronglyMeasurable
          (fun s => drift p (clampVec R (extIcc hT X s)) i +
            D s * controlField Dmax p (clampVec R (extIcc hT X s)) i)
          (volume.restrict (Icc 0 T)) :=
        h1.aestronglyMeasurable.add (hD.aestronglyMeasurable.mul h2.aestronglyMeasurable)
      simpa [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hm
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
      have hc := hbdd (clampVec R (extIcc hT X s)) (norm_clampVec_le hR _)
      have hni1 : |drift p (clampVec R (extIcc hT X s)) i| ≤ M := by
        rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hc.1
      have hni2 : |controlField Dmax p (clampVec R (extIcc hT X s)) i| ≤ M := by
        rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hc.2
      rw [Real.norm_eq_abs, field, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc
        |drift p (clampVec R (extIcc hT X s)) i +
            D s * controlField Dmax p (clampVec R (extIcc hT X s)) i|
            ≤ |drift p (clampVec R (extIcc hT X s)) i| +
              |D s| * |controlField Dmax p (clampVec R (extIcc hT X s)) i| := by
          rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ M + |D s| * M := add_le_add hni1 (mul_le_mul_of_nonneg_left hni2 (abs_nonneg _))
        _ = M * (1 + |D s|) := by ring
  let Φ : C(Icc (0 : ℝ) T, Fin n → ℝ) → C(Icc (0 : ℝ) T, Fin n → ℝ) := fun X =>
    ⟨fun t i => x₀ i + ∫ s in (0 : ℝ)..t.1, field Dmax p (clampVec R (extIcc hT X s)) (D s) i, by
      rw [continuous_pi_iff]
      intro i
      have hi : IntervalIntegrable
          (fun s => field Dmax p (clampVec R (extIcc hT X s)) (D s) i) volume 0 T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hf_int X i)
      have hac := hi.absolutelyContinuousOnInterval_intervalIntegral h0T
      have hcont : ContinuousOn
          (fun t : ℝ => x₀ i + ∫ s in (0 : ℝ)..t,
            field Dmax p (clampVec R (extIcc hT X s)) (D s) i) (Icc 0 T) :=
        continuousOn_const.add (by simpa [uIcc_of_le hT] using hac.continuousOn)
      exact hcont.comp_continuous continuous_subtype_val fun t => t.2⟩
  let W : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, w s
  have hW_nn : ∀ t ∈ Icc 0 T, 0 ≤ W t := fun t ht =>
    intervalIntegral.integral_nonneg ht.1 fun s hs => hw_nn s ⟨hs.1, hs.2.trans ht.2⟩
  have hW_mono : ∀ {a b}, a ∈ Icc 0 T → b ∈ Icc 0 T → a ≤ b → W a ≤ W b := by
    intro a b ha hb hab
    have hwi : IntervalIntegrable w volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hw_int
    have hsub1 : IntervalIntegrable w volume 0 a := hwi.mono_set
      (by rw [uIcc_of_le ha.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ha.2)
    have hsub2 : IntervalIntegrable w volume a b := hwi.mono_set
      (by rw [uIcc_of_le hab, uIcc_of_le hT]; exact Icc_subset_Icc ha.1 hb.2)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2
    have hnn : 0 ≤ ∫ s in a..b, w s :=
      intervalIntegral.integral_nonneg hab fun s hs => hw_nn s ⟨ha.1.trans hs.1, hs.2.trans hb.2⟩
    dsimp only [W]; linarith
  have hiter : ∀ (m : ℕ) (X Y : C(Icc (0 : ℝ) T, Fin n → ℝ)) (t : Icc (0 : ℝ) T),
      ‖(Φ^[m] X) t - (Φ^[m] Y) t‖ ≤ (W t.1 ^ m / (m.factorial : ℝ)) * ‖X - Y‖ := by
    intro m
    induction m with
    | zero =>
      intro X Y t
      simp only [Function.iterate_zero, id_eq, pow_zero, Nat.factorial_zero, Nat.cast_one,
        div_one, one_mul]
      exact ContinuousMap.norm_coe_le_norm (X - Y) t
    | succ m ih =>
      intro X Y t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      set Xm := Φ^[m] X
      set Ym := Φ^[m] Y
      have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
      have hWt_nn : 0 ≤ W t.1 := hW_nn t.1 t.2
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hXi : IntervalIntegrable
          (fun s => field Dmax p (clampVec R (extIcc hT Xm s)) (D s) i) volume 0 t.1 :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hf_int Xm i)).mono_set
          (by rw [uIcc_of_le t.2.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl t.2.2)
      have hYi : IntervalIntegrable
          (fun s => field Dmax p (clampVec R (extIcc hT Ym s)) (D s) i) volume 0 t.1 :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hf_int Ym i)).mono_set
          (by rw [uIcc_of_le t.2.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl t.2.2)
      rw [Real.norm_eq_abs, Pi.sub_apply]
      change |(x₀ i + ∫ s in (0 : ℝ)..t.1, field Dmax p (clampVec R (extIcc hT Xm s)) (D s) i) -
        (x₀ i + ∫ s in (0 : ℝ)..t.1, field Dmax p (clampVec R (extIcc hT Ym s)) (D s) i)| ≤ _
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hXi hYi]
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun s => field Dmax p (clampVec R (extIcc hT Xm s)) (D s) i -
          field Dmax p (clampVec R (extIcc hT Ym s)) (D s) i) t.2.1
      have hWpow_int : IntervalIntegrable
          (fun s => w s * (W s ^ m / (m.factorial : ℝ) * ‖X - Y‖)) volume 0 t.1 := by
        have hWcont : ContinuousOn
            (fun s => W s ^ m / (m.factorial : ℝ) * ‖X - Y‖) (Icc 0 t.1) := by
          have hwi : IntervalIntegrable w volume 0 T :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hw_int
          have hWc : ContinuousOn W (Icc 0 T) := by
            simpa [uIcc_of_le hT] using
              (hwi.absolutelyContinuousOnInterval_intervalIntegral h0T).continuousOn
          exact (((hWc.mono (Icc_subset_Icc le_rfl t.2.2)).pow m).div_const _).mul
            continuousOn_const
        obtain ⟨MW, hMW⟩ := isCompact_Icc.exists_bound_of_continuousOn hWcont
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le t.2.1).mpr ?_
        refine ((hw_int.mono_set (Icc_subset_Icc le_rfl t.2.2)).norm.const_mul MW).mono'
          ((hw_int.mono_set (Icc_subset_Icc le_rfl t.2.2)).aestronglyMeasurable.mul
            (hWcont.aestronglyMeasurable measurableSet_Icc)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [norm_mul, mul_comm MW]
        exact mul_le_mul_of_nonneg_left (hMW s hs) (norm_nonneg _)
      have h2 : ∫ s in (0 : ℝ)..t.1,
          |field Dmax p (clampVec R (extIcc hT Xm s)) (D s) i -
            field Dmax p (clampVec R (extIcc hT Ym s)) (D s) i| ≤
          ∫ s in (0 : ℝ)..t.1, w s * (W s ^ m / (m.factorial : ℝ) * ‖X - Y‖) := by
        refine intervalIntegral.integral_mono_on t.2.1 (hXi.sub hYi).abs hWpow_int fun s hs => ?_
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans t.2.2⟩
        have hpair := hlip _ _ (norm_clampVec_le hR (extIcc hT Xm s))
          (norm_clampVec_le hR (extIcc hT Ym s))
        have hcl := norm_clampVec_sub_le R (extIcc hT Xm s) (extIcc hT Ym s)
        have hfield : ‖field Dmax p (clampVec R (extIcc hT Xm s)) (D s) -
            field Dmax p (clampVec R (extIcc hT Ym s)) (D s)‖ ≤
            w s * ‖extIcc hT Xm s - extIcc hT Ym s‖ := by
          have heq : field Dmax p (clampVec R (extIcc hT Xm s)) (D s) -
              field Dmax p (clampVec R (extIcc hT Ym s)) (D s) =
              (drift p (clampVec R (extIcc hT Xm s)) - drift p (clampVec R (extIcc hT Ym s))) +
              D s • (controlField Dmax p (clampVec R (extIcc hT Xm s)) -
                controlField Dmax p (clampVec R (extIcc hT Ym s))) := by
            simp only [field, smul_sub]; abel
          rw [heq]
          calc
            ‖_‖ ≤ ‖drift p (clampVec R (extIcc hT Xm s)) - drift p (clampVec R (extIcc hT Ym s))‖ +
                |D s| * ‖controlField Dmax p (clampVec R (extIcc hT Xm s)) -
                  controlField Dmax p (clampVec R (extIcc hT Ym s))‖ := by
              have := norm_add_le
                (drift p (clampVec R (extIcc hT Xm s)) - drift p (clampVec R (extIcc hT Ym s)))
                (D s • (controlField Dmax p (clampVec R (extIcc hT Xm s)) -
                  controlField Dmax p (clampVec R (extIcc hT Ym s))))
              rwa [norm_smul, Real.norm_eq_abs] at this
            _ ≤ L * ‖clampVec R (extIcc hT Xm s) - clampVec R (extIcc hT Ym s)‖ +
                |D s| * (L * ‖clampVec R (extIcc hT Xm s) - clampVec R (extIcc hT Ym s)‖) :=
              add_le_add hpair.1 (mul_le_mul_of_nonneg_left hpair.2 (abs_nonneg _))
            _ = w s * ‖clampVec R (extIcc hT Xm s) - clampVec R (extIcc hT Ym s)‖ := by
              simp only [w]; ring
            _ ≤ w s * ‖extIcc hT Xm s - extIcc hT Ym s‖ :=
              mul_le_mul_of_nonneg_left hcl (hw_nn s hsT)
        have hni : |field Dmax p (clampVec R (extIcc hT Xm s)) (D s) i -
            field Dmax p (clampVec R (extIcc hT Ym s)) (D s) i| ≤
            ‖field Dmax p (clampVec R (extIcc hT Xm s)) (D s) -
              field Dmax p (clampVec R (extIcc hT Ym s)) (D s)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (field Dmax p (clampVec R (extIcc hT Xm s)) (D s) -
            field Dmax p (clampVec R (extIcc hT Ym s)) (D s)) i
        have hih := ih X Y ⟨s, hsT⟩
        rw [extIcc_apply hT Xm hsT, extIcc_apply hT Ym hsT] at hni hfield ⊢
        exact (hni.trans hfield).trans (mul_le_mul_of_nonneg_left hih (hw_nn s hsT))
      have h3 : ∫ s in (0 : ℝ)..t.1, w s * (W s ^ m / (m.factorial : ℝ) * ‖X - Y‖) =
          (W t.1 ^ (m + 1) / ((m + 1).factorial : ℝ)) * ‖X - Y‖ := by
        have hre : (fun s => w s * (W s ^ m / (m.factorial : ℝ) * ‖X - Y‖)) =
            fun s => (‖X - Y‖ / (m.factorial : ℝ)) * (w s * W s ^ m) := by funext s; ring
        rw [hre, intervalIntegral.integral_const_mul, integral_mul_pow_integral hT hw_int m t.1 t.2]
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        dsimp only [W]
        field_simp
      exact (h1.trans h2).trans (le_of_eq h3)
  have htend0 : Tendsto (fun m : ℕ => W T ^ m / (m.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (W T)).tendsto_atTop_zero
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp htend0 (1 / 2) (by norm_num)
  have hWT_nn : 0 ≤ W T := hW_nn T ⟨hT, le_rfl⟩
  have hm_lt : W T ^ m / (m.factorial : ℝ) < 1 / 2 := by
    have := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : 0 ≤ W T ^ m / (m.factorial : ℝ))]
      at this
    exact this
  let K : NNReal := ⟨W T ^ m / (m.factorial : ℝ), by positivity⟩
  have hK_lt : K < 1 := by
    rw [← NNReal.coe_lt_coe]; exact lt_trans hm_lt (by norm_num)
  have hcontr : ContractingWith K (Φ^[m]) := by
    refine ⟨hK_lt, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
    intro t
    have h1 := hiter m X Y t
    have hWt : W t.1 ^ m ≤ W T ^ m :=
      pow_le_pow_left₀ (hW_nn t.1 t.2) (hW_mono t.2 ⟨hT, le_rfl⟩ t.2.2) m
    exact h1.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hWt (Nat.cast_nonneg _)) (norm_nonneg _))
  have hXstar := hcontr.fixedPoint_isFixedPt
  let Xstar : C(Icc (0 : ℝ) T, Fin n → ℝ) := hcontr.fixedPoint (Φ^[m])
  have hΦ_fix : Φ Xstar = Xstar := by
    have hcomm : Φ^[m] (Φ Xstar) = Φ Xstar := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hXstar]
    exact hcontr.fixedPoint_unique hcomm
  refine ⟨extIcc hT Xstar, (continuous_extIcc hT Xstar).continuousOn, fun i => ?_⟩
  refine ⟨hf_int Xstar i, fun t ht => ?_⟩
  have h1 : (Φ Xstar) ⟨t, ht⟩ i = Xstar ⟨t, ht⟩ i := by rw [hΦ_fix]
  rw [extIcc_apply hT Xstar ht, ← h1]
  rfl

/-- For any admissible dose `D ∈ admissibleDoses T Dmax` and admissible parameters `p`,
a genuine `IsSolution` exists on `[0, T]` and `trajectory` is that unique solution. -/
private lemma trajectory_isSolution_of_admissible {n : ℕ} {Dmax Kmin Kmax T : ℝ}
    (hDmax : 0 < Dmax) (hKmin : 0 < Kmin) (hT : 0 < T) {p : Params n}
    (hadm : p.IsAdmissible Kmin Kmax) {D : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax) :
    IsSolution Dmax p T D (initialState p) (trajectory Dmax p T D) := by
  have hD_int : IntegrableOn D (Icc 0 T) := hD.1.integrable one_le_two
  let B : ℝ := 1 + |p.N₀| + (∑ i : Fin n, (|p.r i| + |p.dI i| + |p.dT i| + |p.f i|)) +
    ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|)
  have hB : 1 ≤ B := by
    have h1 : 0 ≤ ∑ i : Fin n, (|p.r i| + |p.dI i| + |p.dT i| + |p.f i|) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h2 : 0 ≤ ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|) :=
      Finset.sum_nonneg fun q _ => by positivity
    linarith [abs_nonneg p.N₀]
  have hp_r : ∀ i, |p.r i| ≤ B := fun i => by
    have hi := Finset.single_le_sum (f := fun j => |p.r j| + |p.dI j| + |p.dT j| + |p.f j|)
      (fun j _ => by positivity) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|) :=
      Finset.sum_nonneg fun q _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.dI i), abs_nonneg (p.dT i), abs_nonneg (p.f i)]
  have hp_dI : ∀ i, |p.dI i| ≤ B := fun i => by
    have hi := Finset.single_le_sum (f := fun j => |p.r j| + |p.dI j| + |p.dT j| + |p.f j|)
      (fun j _ => by positivity) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|) :=
      Finset.sum_nonneg fun q _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.r i), abs_nonneg (p.dT i), abs_nonneg (p.f i)]
  have hp_dT : ∀ i, |p.dT i| ≤ B := fun i => by
    have hi := Finset.single_le_sum (f := fun j => |p.r j| + |p.dI j| + |p.dT j| + |p.f j|)
      (fun j _ => by positivity) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|) :=
      Finset.sum_nonneg fun q _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.r i), abs_nonneg (p.dI i), abs_nonneg (p.f i)]
  have hp_A : ∀ i j, |p.A i j| ≤ B := fun i j => by
    have hp := Finset.single_le_sum (f := fun q : Fin n × Fin n => |p.A q.1 q.2| + |p.AI q.1 q.2|)
      (fun q _ => by positivity) (Finset.mem_univ (i, j))
    have h1 : 0 ≤ ∑ k : Fin n, (|p.r k| + |p.dI k| + |p.dT k| + |p.f k|) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.AI i j)]
  have hp_AI : ∀ i j, |p.AI i j| ≤ B := fun i j => by
    have hp := Finset.single_le_sum (f := fun q : Fin n × Fin n => |p.A q.1 q.2| + |p.AI q.1 q.2|)
      (fun q _ => by positivity) (Finset.mem_univ (i, j))
    have h1 : 0 ≤ ∑ k : Fin n, (|p.r k| + |p.dI k| + |p.dT k| + |p.f k|) :=
      Finset.sum_nonneg fun k _ => by positivity
    linarith [abs_nonneg p.N₀, abs_nonneg (p.A i j)]
  have hp_K : Kmin ≤ p.K := hadm.2.2.2.2.2.2.2.1.1
  have hKmax : Kmin ≤ Kmax := hp_K.trans hadm.2.2.2.2.2.2.2.1.2
  let R : ℝ := Kmax + 1
  have hR : 1 ≤ R := by linarith
  have hbl := field_bound_lip hDmax hKmin hB hR hp_r hp_dI hp_dT hp_A hp_AI hp_K
  obtain ⟨X, hX_cont, hX_eq⟩ := exists_truncated_solution hT.le (by linarith) (by positivity)
    (by positivity) p (initialState p) hD_int hbl.1 hbl.2
  -- Show `∀ t ∈ Icc 0 T, ‖X t‖ ≤ Kmax + 1/2` by exit-time contradiction using `mapsTo_stateSet`
  have hX_stay : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ Kmax + 1 / 2 := by
    by_contra hnot
    push Not at hnot
    let S : Set ℝ := {t ∈ Icc 0 T | Kmax + 1 / 2 ≤ ‖X t‖}
    have hS_ne : S.Nonempty := by
      obtain ⟨t, ht, hgt⟩ := hnot
      exact ⟨t, ht, hgt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
    let t₀ := sInf S
    have ht₀_mem : t₀ ∈ Icc 0 T :=
      ⟨le_csInf hS_ne fun t ht => ht.1.1,
        (csInf_le hS_bdd hS_ne.some_mem).trans hS_ne.some_mem.1.2⟩
    have hS_closed : IsClosed S := by
      have h1 : IsClosed (Icc (0 : ℝ) T) := isClosed_Icc
      have h2 : ContinuousOn (fun t => ‖X t‖) (Icc 0 T) := hX_cont.norm
      have h3 := h2.preimage_isClosed_of_isClosed isClosed_Icc
        (isClosed_Ici (a := Kmax + 1 / 2))
      have hS_eq : S = Icc 0 T ∩ (fun t => ‖X t‖) ⁻¹' Ici (Kmax + 1 / 2) := rfl
      rw [hS_eq]; exact h3
    have ht₀_S : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hX_lt : ∀ s ∈ Ico 0 t₀, ‖X s‖ < Kmax + 1 / 2 := fun s hs => by
      by_contra hge
      push Not at hge
      have hsS : s ∈ S := ⟨⟨hs.1, hs.2.le.trans ht₀_mem.2⟩, hge⟩
      exact not_le_of_gt hs.2 (csInf_le hS_bdd hsS)
    have hX_le_R : ∀ s ∈ Icc 0 t₀, ‖X s‖ ≤ R := by
      intro s hs
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · -- By continuity at `t₀`, `‖X t₀‖ ≤ Kmax + 1/2` if `t₀ > 0`, else `‖X 0‖ ≤ Kmax`
        rcases eq_or_lt_of_le ht₀_mem.1 with ht0 | ht0
        · have hX0 : X 0 = initialState p := by
            funext i; have := (hX_eq i).2 0 ⟨le_rfl, hT.le⟩; simpa using this
          rw [← ht0, hX0]
          have hinit := initialState_mem_stateSet hadm
          have hleK : ‖initialState p‖ ≤ p.K := by
            rw [pi_norm_le_iff_of_nonneg (by linarith)]
            intro i
            rw [Real.norm_eq_abs, abs_of_nonneg (hinit.1 i)]
            exact (Finset.single_le_sum (fun j _ => hinit.1 j) (Finset.mem_univ i)).trans hinit.2
          linarith [hadm.2.2.2.2.2.2.2.1.2]
        · have htend : Tendsto (fun s => ‖X s‖) (𝓝[<] t₀) (𝓝 ‖X t₀‖) :=
            (hX_cont.norm t₀ ht₀_mem).mono_left
              (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT ht0)
                fun s hs => ⟨hs.1.le, hs.2.le.trans ht₀_mem.2⟩))
          have hev : ∀ᶠ s in 𝓝[<] t₀, ‖X s‖ ≤ Kmax + 1 / 2 := by
            filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
            exact (hX_lt s ⟨hs.1.le, hs.2⟩).le
          have hle := le_of_tendsto htend hev
          linarith
      · exact (hX_lt s ⟨hs.1, hlt⟩).le.trans (by linarith)
    -- So `X` is a genuine `IsSolution` on `[0, t₀]`!
    have hsol_t₀ : IsSolution Dmax p t₀ D (initialState p) X := by
      intro i
      have hsub : Icc 0 t₀ ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht₀_mem.2
      have hcongr : EqOn (fun s => field Dmax p (X s) (D s) i)
          (fun s => field Dmax p (clampVec R (X s)) (D s) i) (Icc 0 t₀) := fun s hs => by
        dsimp only; rw [clampVec_eq_self (hX_le_R s hs)]
      refine ⟨((hX_eq i).1.mono_set hsub).congr_fun hcongr.symm measurableSet_Icc,
        fun t ht => ?_⟩
      rw [(hX_eq i).2 t (hsub ht)]
      congr 1
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      exact (hcongr ⟨hs.1, hs.2.trans ht.2⟩).symm
    have hD_t₀ : D ∈ admissibleDoses t₀ Dmax :=
      ⟨hD.1.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl ht₀_mem.2) le_rfl),
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht₀_mem.2) hD.2⟩
    have hmaps := IsSolution.mapsTo_stateSet (lt_of_lt_of_le hKmin hp_K)
      hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2.1
      hD_t₀.2 (initialState_mem_stateSet hadm) hsol_t₀
    have ht₀_state : X t₀ ∈ stateSet p := hmaps t₀ ⟨ht₀_mem.1, le_rfl⟩
    have hnorm_t₀ : ‖X t₀‖ ≤ p.K := by
      rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (ht₀_state.1 i)]
      exact (Finset.single_le_sum (fun j _ => ht₀_state.1 j) (Finset.mem_univ i)).trans
        ht₀_state.2
    linarith [ht₀_S.2, hadm.2.2.2.2.2.2.2.1.2]
  have hX_sol : IsSolution Dmax p T D (initialState p) X := by
    intro i
    have hcongr : EqOn (fun s => field Dmax p (X s) (D s) i)
        (fun s => field Dmax p (clampVec R (X s)) (D s) i) (Icc 0 T) := fun s hs => by
      dsimp only; rw [clampVec_eq_self ((hX_stay s hs).trans (by linarith))]
    refine ⟨(hX_eq i).1.congr_fun hcongr.symm measurableSet_Icc, fun t ht => ?_⟩
    rw [(hX_eq i).2 t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    exact (hcongr ⟨hs.1, hs.2.trans ht.2⟩).symm
  exact Classical.epsilon_spec ⟨X, hX_sol⟩

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert b s hb ih =>
    have h1 : (fun x => ∑ i ∈ insert b s, f i x) = fun x => f b x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert hb
    rw [h1, Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self _ _)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Uniform parameter bound over a compact parameter space `Θ`. -/
private lemma exists_uniform_param_bound {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] {P : Θ → Params n} (hP : IsContinuousFamily P) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ θ : Θ,
        (∀ i, |(P θ).r i| ≤ B) ∧ (∀ i, |(P θ).dI i| ≤ B) ∧ (∀ i, |(P θ).dT i| ≤ B) ∧
        (∀ i j, |(P θ).A i j| ≤ B) ∧ (∀ i j, |(P θ).AI i j| ≤ B) ∧
        (∀ i, |(P θ).f i| ≤ B) ∧ |(P θ).N₀| ≤ B := by
  let g : Θ → ℝ := fun θ =>
    1 + |(P θ).N₀| +
      (∑ i : Fin n, (|(P θ).r i| + |(P θ).dI i| + |(P θ).dT i| + |(P θ).f i|)) +
      (∑ q : Fin n × Fin n, (|(P θ).A q.1 q.2| + |(P θ).AI q.1 q.2|))
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun θ => |(P θ).N₀|) := hP.2.2.2.2.2.2.2.abs
    have h2 : Continuous (fun θ =>
        ∑ i : Fin n, (|(P θ).r i| + |(P θ).dI i| + |(P θ).dT i| + |(P θ).f i|)) := by
      refine continuous_finset_sum' _ fun i _ => ?_
      exact (((((continuous_apply i).comp hP.1).abs.add
        ((continuous_apply i).comp hP.2.2.1).abs).add
        ((continuous_apply i).comp hP.2.2.2.1).abs).add
        ((continuous_apply i).comp hP.2.2.2.2.2.2.1).abs)
    have h3 : Continuous (fun θ =>
        ∑ q : Fin n × Fin n, (|(P θ).A q.1 q.2| + |(P θ).AI q.1 q.2|)) := by
      refine continuous_finset_sum' _ fun q _ => ?_
      have hA : Continuous (fun θ => (P θ).A q.1 q.2) :=
        (continuous_apply q.2).comp ((continuous_apply q.1).comp hP.2.2.2.2.1)
      have hAI : Continuous (fun θ => (P θ).AI q.1 q.2) :=
        (continuous_apply q.2).comp ((continuous_apply q.1).comp hP.2.2.2.2.2.1)
      exact hA.abs.add hAI.abs
    exact ((continuous_const.add h1).add h2).add h3
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
  refine ⟨max B₀ 1, le_max_right _ _, fun θ => ?_⟩
  have hg_le : g θ ≤ max B₀ 1 := by
    have h1 := hB₀ θ (Set.mem_univ θ)
    rw [Real.norm_eq_abs] at h1
    exact (le_abs_self (g θ)).trans (h1.trans (le_max_left _ _))
  have hsum1_nn : 0 ≤ ∑ i : Fin n, (|(P θ).r i| + |(P θ).dI i| + |(P θ).dT i| + |(P θ).f i|) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hsum2_nn : 0 ≤ ∑ q : Fin n × Fin n, (|(P θ).A q.1 q.2| + |(P θ).AI q.1 q.2|) :=
    Finset.sum_nonneg fun q _ => by positivity
  have hN0_nn : 0 ≤ |(P θ).N₀| := abs_nonneg _
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i j => ?_, fun i j => ?_, fun i => ?_, ?_⟩
  · have hle : |(P θ).r i| ≤
        ∑ k : Fin n, (|(P θ).r k| + |(P θ).dI k| + |(P θ).dT k| + |(P θ).f k|) :=
      (by linarith [abs_nonneg ((P θ).dI i), abs_nonneg ((P θ).dT i), abs_nonneg ((P θ).f i)] :
        |(P θ).r i| ≤ |(P θ).r i| + |(P θ).dI i| + |(P θ).dT i| + |(P θ).f i|).trans
        (Finset.single_le_sum
          (f := fun k => |(P θ).r k| + |(P θ).dI k| + |(P θ).dT k| + |(P θ).f k|)
          (fun k _ => by positivity) (Finset.mem_univ i))
    dsimp only [g] at hg_le; linarith
  · have hle : |(P θ).dI i| ≤
        ∑ k : Fin n, (|(P θ).r k| + |(P θ).dI k| + |(P θ).dT k| + |(P θ).f k|) :=
      (by linarith [abs_nonneg ((P θ).r i), abs_nonneg ((P θ).dT i), abs_nonneg ((P θ).f i)] :
        |(P θ).dI i| ≤ |(P θ).r i| + |(P θ).dI i| + |(P θ).dT i| + |(P θ).f i|).trans
        (Finset.single_le_sum
          (f := fun k => |(P θ).r k| + |(P θ).dI k| + |(P θ).dT k| + |(P θ).f k|)
          (fun k _ => by positivity) (Finset.mem_univ i))
    dsimp only [g] at hg_le; linarith
  · have hle : |(P θ).dT i| ≤
        ∑ k : Fin n, (|(P θ).r k| + |(P θ).dI k| + |(P θ).dT k| + |(P θ).f k|) :=
      (by linarith [abs_nonneg ((P θ).r i), abs_nonneg ((P θ).dI i), abs_nonneg ((P θ).f i)] :
        |(P θ).dT i| ≤ |(P θ).r i| + |(P θ).dI i| + |(P θ).dT i| + |(P θ).f i|).trans
        (Finset.single_le_sum
          (f := fun k => |(P θ).r k| + |(P θ).dI k| + |(P θ).dT k| + |(P θ).f k|)
          (fun k _ => by positivity) (Finset.mem_univ i))
    dsimp only [g] at hg_le; linarith
  · have hle : |(P θ).A i j| ≤
        ∑ q : Fin n × Fin n, (|(P θ).A q.1 q.2| + |(P θ).AI q.1 q.2|) :=
      (by linarith [abs_nonneg ((P θ).AI i j)] :
        |(P θ).A i j| ≤ |(P θ).A i j| + |(P θ).AI i j|).trans
        (Finset.single_le_sum
          (f := fun q : Fin n × Fin n => |(P θ).A q.1 q.2| + |(P θ).AI q.1 q.2|)
          (fun q _ => by positivity) (Finset.mem_univ (i, j)))
    dsimp only [g] at hg_le; linarith
  · have hle : |(P θ).AI i j| ≤
        ∑ q : Fin n × Fin n, (|(P θ).A q.1 q.2| + |(P θ).AI q.1 q.2|) :=
      (by linarith [abs_nonneg ((P θ).A i j)] :
        |(P θ).AI i j| ≤ |(P θ).A i j| + |(P θ).AI i j|).trans
        (Finset.single_le_sum
          (f := fun q : Fin n × Fin n => |(P θ).A q.1 q.2| + |(P θ).AI q.1 q.2|)
          (fun q _ => by positivity) (Finset.mem_univ (i, j)))
    dsimp only [g] at hg_le; linarith
  · have hle : |(P θ).f i| ≤
        ∑ k : Fin n, (|(P θ).r k| + |(P θ).dI k| + |(P θ).dT k| + |(P θ).f k|) :=
      (by linarith [abs_nonneg ((P θ).r i), abs_nonneg ((P θ).dI i), abs_nonneg ((P θ).dT i)] :
        |(P θ).f i| ≤ |(P θ).r i| + |(P θ).dI i| + |(P θ).dT i| + |(P θ).f i|).trans
        (Finset.single_le_sum
          (f := fun k => |(P θ).r k| + |(P θ).dI k| + |(P θ).dT k| + |(P θ).f k|)
          (fun k _ => by positivity) (Finset.mem_univ i))
    dsimp only [g] at hg_le; linarith
  · dsimp only [g] at hg_le; linarith

/-- Uniform convergence of `drift (P (θs k))` and `controlField Dmax (P (θs k))` on `{‖x‖ ≤ R}`
when `θs → θ`. -/
private lemma tendsto_field_uniform_of_tendsto {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax Dmax R : ℝ}
    (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hR : 0 ≤ R)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {θs : ℕ → Θ} {θ : Θ} (hθ : Tendsto θs atTop (𝓝 θ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x : Fin n → ℝ, ‖x‖ ≤ R →
      ‖drift (P (θs k)) x - drift (P θ) x‖ ≤ ε ∧
      ‖controlField Dmax (P (θs k)) x - controlField Dmax (P θ) x‖ ≤ ε := by
  intro ε hε
  -- For each coordinate `i`, the difference is a finite sum of `(param_k - param)` times a
  -- bounded expression in `x` (bounded by a constant independent of `x` on `{‖x‖ ≤ R}`).
  let p := P θ
  let B : ℝ := 1 + |p.N₀| + (∑ i : Fin n, (|p.r i| + |p.dI i| + |p.dT i| + |p.f i|)) +
    (∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|))
  have hB_pos : 0 < B := by
    have : 0 ≤ |p.N₀| := abs_nonneg _
    have : 0 ≤ ∑ i : Fin n, (|p.r i| + |p.dI i| + |p.dT i| + |p.f i|) :=
      Finset.sum_nonneg fun i _ => by positivity
    have : 0 ≤ ∑ q : Fin n × Fin n, (|p.A q.1 q.2| + |p.AI q.1 q.2|) :=
      Finset.sum_nonneg fun q _ => by positivity
    linarith
  -- Collect the parameter error function `err k` which tends to `0`.
  let err : ℕ → ℝ := fun k =>
    let q := P (θs k)
    |(1 / q.K) - (1 / p.K)| +
      (∑ i : Fin n, (|q.r i - p.r i| + |q.dI i - p.dI i| + |q.dT i - p.dT i|)) +
      (∑ ij : Fin n × Fin n, (|q.A ij.1 ij.2 - p.A ij.1 ij.2| +
        |q.AI ij.1 ij.2 - p.AI ij.1 ij.2|))
  have herr_tend : Tendsto err atTop (𝓝 0) := by
    have hK_ne : p.K ≠ 0 := ne_of_gt (lt_of_lt_of_le hKmin (hadm θ).2.2.2.2.2.2.2.1.1)
    have h1 : Tendsto (fun k => |(1 / (P (θs k)).K) - (1 / p.K)|) atTop (𝓝 0) := by
      have hK : Tendsto (fun k => (P (θs k)).K) atTop (𝓝 p.K) :=
        (hP.2.1.tendsto θ).comp hθ
      have hinv : Tendsto (fun k => 1 / (P (θs k)).K) atTop (𝓝 (1 / p.K)) :=
        tendsto_const_nhds.div hK hK_ne
      simpa using (hinv.sub (tendsto_const_nhds (x := 1 / p.K))).abs
    have h2 : Tendsto (fun k => ∑ i : Fin n, (|(P (θs k)).r i - p.r i| +
        |(P (θs k)).dI i - p.dI i| + |(P (θs k)).dT i - p.dT i|)) atTop (𝓝 0) := by
      have hsum : (0 : ℝ) = ∑ _i : Fin n, ((0 : ℝ) + 0 + 0) := by simp
      rw [hsum]
      refine tendsto_finset_sum' _ fun i _ => ?_
      have hr : Tendsto (fun k => |(P (θs k)).r i - p.r i|) atTop (𝓝 0) := by
        simpa [p] using ((((continuous_apply i).comp hP.1).tendsto θ).comp hθ |>.sub
          (tendsto_const_nhds (x := p.r i))).abs
      have hdI : Tendsto (fun k => |(P (θs k)).dI i - p.dI i|) atTop (𝓝 0) := by
        simpa [p] using ((((continuous_apply i).comp hP.2.2.1).tendsto θ).comp hθ |>.sub
          (tendsto_const_nhds (x := p.dI i))).abs
      have hdT : Tendsto (fun k => |(P (θs k)).dT i - p.dT i|) atTop (𝓝 0) := by
        simpa [p] using ((((continuous_apply i).comp hP.2.2.2.1).tendsto θ).comp hθ |>.sub
          (tendsto_const_nhds (x := p.dT i))).abs
      exact (hr.add hdI).add hdT
    have h3 : Tendsto (fun k => ∑ ij : Fin n × Fin n,
        (|(P (θs k)).A ij.1 ij.2 - p.A ij.1 ij.2| +
          |(P (θs k)).AI ij.1 ij.2 - p.AI ij.1 ij.2|)) atTop (𝓝 0) := by
      have hsum : (0 : ℝ) = ∑ _ij : Fin n × Fin n, ((0 : ℝ) + 0) := by simp
      rw [hsum]
      refine tendsto_finset_sum' _ fun ij _ => ?_
      have hA : Tendsto (fun k => |(P (θs k)).A ij.1 ij.2 - p.A ij.1 ij.2|) atTop (𝓝 0) := by
        have hc : Continuous (fun θ' => (P θ').A ij.1 ij.2) :=
          (continuous_apply ij.2).comp ((continuous_apply ij.1).comp hP.2.2.2.2.1)
        simpa [p] using
          ((hc.tendsto θ).comp hθ |>.sub (tendsto_const_nhds (x := p.A ij.1 ij.2))).abs
      have hAI : Tendsto (fun k => |(P (θs k)).AI ij.1 ij.2 - p.AI ij.1 ij.2|) atTop (𝓝 0) := by
        have hc : Continuous (fun θ' => (P θ').AI ij.1 ij.2) :=
          (continuous_apply ij.2).comp ((continuous_apply ij.1).comp hP.2.2.2.2.2.1)
        simpa [p] using
          ((hc.tendsto θ).comp hθ |>.sub (tendsto_const_nhds (x := p.AI ij.1 ij.2))).abs
      exact hA.add hAI
    simpa [err] using (h1.add h2).add h3
  -- Bound the Lipschitz factor `C` for `drift` and `controlField` when `err k ≤ 1`.
  -- when `err k ≤ 1`.
  let C : ℝ :=
    (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) * (1 + 2 * (B + 1) / Dmax) * R +
    (B + 1) * (1 + (n : ℝ) * R / Kmin) * (2 / Dmax) * R +
    (1 + 1 / Dmax) * R + 1
  have hC_pos : 0 < C := by positivity
  have hδ_pos : 0 < min 1 (ε / C) := lt_min one_pos (div_pos hε hC_pos)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp herr_tend (min 1 (ε / C)) hδ_pos
  refine ⟨N, fun k hk x hx => ?_⟩
  have herr_nn : 0 ≤ err k := by
    dsimp only [err]
    have h1 : 0 ≤ |(1 / (P (θs k)).K) - (1 / p.K)| := abs_nonneg _
    have h2 : 0 ≤ ∑ i : Fin n, (|(P (θs k)).r i - p.r i| +
        |(P (θs k)).dI i - p.dI i| + |(P (θs k)).dT i - p.dT i|) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h3 : 0 ≤ ∑ ij : Fin n × Fin n, (|(P (θs k)).A ij.1 ij.2 - p.A ij.1 ij.2| +
        |(P (θs k)).AI ij.1 ij.2 - p.AI ij.1 ij.2|) :=
      Finset.sum_nonneg fun ij _ => by positivity
    linarith
  have herr_lt : err k < min 1 (ε / C) := by
    have := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at this
  have herr_le1 : err k ≤ 1 := (lt_of_lt_of_le herr_lt (min_le_left _ _)).le
  have herr_le : err k ≤ ε / C := (lt_of_lt_of_le herr_lt (min_le_right _ _)).le
  set q := P (θs k)
  -- Extract individual parameter bounds from `err k` and `B`.
  have hinvK : |1 / q.K - 1 / p.K| ≤ err k := by
    dsimp only [err]
    have h2 : 0 ≤ ∑ i : Fin n, (|q.r i - p.r i| + |q.dI i - p.dI i| + |q.dT i - p.dT i|) :=
      Finset.sum_nonneg fun i _ => by positivity
    have h3 : 0 ≤ ∑ ij : Fin n × Fin n,
        (|q.A ij.1 ij.2 - p.A ij.1 ij.2| + |q.AI ij.1 ij.2 - p.AI ij.1 ij.2|) :=
      Finset.sum_nonneg fun ij _ => by positivity
    linarith
  have hsum_part1 : ∀ i, |q.r i - p.r i| + |q.dI i - p.dI i| + |q.dT i - p.dT i| ≤ err k := by
    intro i
    have h1 := Finset.single_le_sum (f := fun i => |q.r i - p.r i| + |q.dI i - p.dI i| +
      |q.dT i - p.dT i|) (fun _ _ => by positivity) (Finset.mem_univ i)
    have h0 : 0 ≤ |1 / q.K - 1 / p.K| := abs_nonneg _
    have h3 : 0 ≤ ∑ ij : Fin n × Fin n,
        (|q.A ij.1 ij.2 - p.A ij.1 ij.2| + |q.AI ij.1 ij.2 - p.AI ij.1 ij.2|) :=
      Finset.sum_nonneg fun ij _ => by positivity
    dsimp only [err]; linarith
  have hpr : ∀ i, |p.r i| ≤ B := by
    intro i
    have h1 : |p.r i| ≤ ∑ k : Fin n, (|p.r k| + |p.dI k| + |p.dT k| + |p.f k|) :=
      (by linarith [abs_nonneg (p.dI i), abs_nonneg (p.dT i), abs_nonneg (p.f i)] :
        |p.r i| ≤ |p.r i| + |p.dI i| + |p.dT i| + |p.f i|).trans
        (Finset.single_le_sum (f := fun k => |p.r k| + |p.dI k| + |p.dT k| + |p.f k|)
          (fun _ _ => by positivity) (Finset.mem_univ i))
    have h2 : 0 ≤ |p.N₀| := abs_nonneg _
    have h3 : 0 ≤ ∑ ij : Fin n × Fin n, (|p.A ij.1 ij.2| + |p.AI ij.1 ij.2|) :=
      Finset.sum_nonneg fun _ _ => by positivity
    dsimp only [B]; linarith
  have hpdI : ∀ i, |p.dI i| ≤ B := by
    intro i
    have h1 : |p.dI i| ≤ ∑ k : Fin n, (|p.r k| + |p.dI k| + |p.dT k| + |p.f k|) :=
      (by linarith [abs_nonneg (p.r i), abs_nonneg (p.dT i), abs_nonneg (p.f i)] :
        |p.dI i| ≤ |p.r i| + |p.dI i| + |p.dT i| + |p.f i|).trans
        (Finset.single_le_sum (f := fun k => |p.r k| + |p.dI k| + |p.dT k| + |p.f k|)
          (fun _ _ => by positivity) (Finset.mem_univ i))
    have h2 : 0 ≤ |p.N₀| := abs_nonneg _
    have h3 : 0 ≤ ∑ ij : Fin n × Fin n, (|p.A ij.1 ij.2| + |p.AI ij.1 ij.2|) :=
      Finset.sum_nonneg fun _ _ => by positivity
    dsimp only [B]; linarith
  have hqr : ∀ i, |q.r i| ≤ B + 1 := by
    intro i
    have hr := hsum_part1 i
    have : |q.r i - p.r i| ≤ 1 := by
      linarith [abs_nonneg (q.dI i - p.dI i), abs_nonneg (q.dT i - p.dT i)]
    calc |q.r i| = |(q.r i - p.r i) + p.r i| := by ring_nf
      _ ≤ |q.r i - p.r i| + |p.r i| := abs_add_le _ _
      _ ≤ 1 + B := add_le_add this (hpr i)
      _ = B + 1 := by ring
  have hqdI : ∀ i, |q.dI i| ≤ B + 1 := by
    intro i
    have hr := hsum_part1 i
    have : |q.dI i - p.dI i| ≤ 1 := by
      linarith [abs_nonneg (q.r i - p.r i), abs_nonneg (q.dT i - p.dT i)]
    calc |q.dI i| = |(q.dI i - p.dI i) + p.dI i| := by ring_nf
      _ ≤ |q.dI i - p.dI i| + |p.dI i| := abs_add_le _ _
      _ ≤ 1 + B := add_le_add this (hpdI i)
      _ = B + 1 := by ring
  have hxi : ∀ i, |x i| ≤ R := fun i => by
    rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x i).trans hx
  have htot : |total x| ≤ (n : ℝ) * R :=
    (abs_total_le x).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
  have hqK : Kmin ≤ q.K := (hadm (θs k)).2.2.2.2.2.2.2.1.1
  have hpK : Kmin ≤ p.K := (hadm θ).2.2.2.2.2.2.2.1.1
  have h1qK : |1 - total x / q.K| ≤ 1 + (n : ℝ) * R / Kmin := by
    calc |1 - total x / q.K| ≤ |1| + |total x / q.K| := abs_sub _ _
      _ = 1 + |total x| / q.K := by rw [abs_one, abs_div, abs_of_pos (lt_of_lt_of_le hKmin hqK)]
      _ ≤ 1 + (n : ℝ) * R / Kmin :=
        add_le_add le_rfl (div_le_div₀ (by positivity) htot hKmin hqK)
  have h1pK : |1 - total x / p.K| ≤ 1 + (n : ℝ) * R / Kmin := by
    calc |1 - total x / p.K| ≤ |1| + |total x / p.K| := abs_sub _ _
      _ = 1 + |total x| / p.K := by rw [abs_one, abs_div, abs_of_pos (lt_of_lt_of_le hKmin hpK)]
      _ ≤ 1 + (n : ℝ) * R / Kmin :=
        add_le_add le_rfl (div_le_div₀ (by positivity) htot hKmin hpK)
  have hlog_diff : ∀ i, |q.r i * (1 - total x / q.K) - p.r i * (1 - total x / p.K)| ≤
      (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * err k := by
    intro i
    have hrew : q.r i * (1 - total x / q.K) - p.r i * (1 - total x / p.K) =
        (q.r i - p.r i) * (1 - total x / q.K) - p.r i * total x * (1 / q.K - 1 / p.K) := by ring
    rw [hrew]
    have hr_le : |q.r i - p.r i| ≤ err k := by
      have := hsum_part1 i
      linarith [abs_nonneg (q.dI i - p.dI i), abs_nonneg (q.dT i - p.dT i)]
    calc |(q.r i - p.r i) * (1 - total x / q.K) - p.r i * total x * (1 / q.K - 1 / p.K)|
        ≤ |(q.r i - p.r i) * (1 - total x / q.K)| + |p.r i * total x * (1 / q.K - 1 / p.K)| :=
          abs_sub _ _
      _ = |q.r i - p.r i| * |1 - total x / q.K| +
            |p.r i| * |total x| * |1 / q.K - 1 / p.K| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ err k * (1 + (n : ℝ) * R / Kmin) + B * ((n : ℝ) * R) * err k :=
          add_le_add
            (mul_le_mul hr_le h1qK (abs_nonneg _) herr_nn)
            (mul_le_mul (mul_le_mul (hpr i) htot (abs_nonneg _) hB_pos.le) hinvK
              (abs_nonneg _) (by positivity))
      _ = (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * err k := by ring
  have hA_diff : ∀ i, |∑ j, (q.A i j - p.A i j) * x j| ≤ R * err k := by
    intro i
    have hsumA : ∑ j, |q.A i j - p.A i j| ≤ err k := by
      have hle : ∑ j, |q.A i j - p.A i j| ≤
          ∑ ij : Fin n × Fin n, (|q.A ij.1 ij.2 - p.A ij.1 ij.2| +
            |q.AI ij.1 ij.2 - p.AI ij.1 ij.2|) := by
        calc ∑ j, |q.A i j - p.A i j|
            ≤ ∑ j, (|q.A i j - p.A i j| + |q.AI i j - p.AI i j|) :=
              Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (abs_nonneg _)
          _ ≤ ∑ a : Fin n, ∑ j : Fin n, (|q.A a j - p.A a j| + |q.AI a j - p.AI a j|) :=
              Finset.single_le_sum
                (f := fun a => ∑ j : Fin n, (|q.A a j - p.A a j| + |q.AI a j - p.AI a j|))
                (fun a _ => Finset.sum_nonneg fun _ _ => by positivity)
                (Finset.mem_univ i)
          _ = ∑ ij : Fin n × Fin n, (|q.A ij.1 ij.2 - p.A ij.1 ij.2| +
                |q.AI ij.1 ij.2 - p.AI ij.1 ij.2|) :=
              (Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
                |q.A ij.1 ij.2 - p.A ij.1 ij.2| + |q.AI ij.1 ij.2 - p.AI ij.1 ij.2|)).symm
      have h0 : 0 ≤ |1 / q.K - 1 / p.K| := abs_nonneg _
      have h2 : 0 ≤ ∑ i : Fin n, (|q.r i - p.r i| + |q.dI i - p.dI i| + |q.dT i - p.dT i|) :=
        Finset.sum_nonneg fun _ _ => by positivity
      dsimp only [err]; linarith
    calc |∑ j, (q.A i j - p.A i j) * x j|
        ≤ ∑ j, |(q.A i j - p.A i j) * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |q.A i j - p.A i j| * |x j| := by simp_rw [abs_mul]
      _ ≤ ∑ j, |q.A i j - p.A i j| * R :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxi j) (abs_nonneg _)
      _ = (∑ j, |q.A i j - p.A i j|) * R := (Finset.sum_mul _ _ _).symm
      _ ≤ err k * R := mul_le_mul_of_nonneg_right hsumA hR
      _ = R * err k := mul_comm _ _
  have hAI_diff : ∀ i, |∑ j, (q.AI i j - p.AI i j) * x j| ≤ R * err k := by
    intro i
    have hsumAI : ∑ j, |q.AI i j - p.AI i j| ≤ err k := by
      have hle : ∑ j, |q.AI i j - p.AI i j| ≤
          ∑ ij : Fin n × Fin n, (|q.A ij.1 ij.2 - p.A ij.1 ij.2| +
            |q.AI ij.1 ij.2 - p.AI ij.1 ij.2|) := by
        calc ∑ j, |q.AI i j - p.AI i j|
            ≤ ∑ j, (|q.A i j - p.A i j| + |q.AI i j - p.AI i j|) :=
              Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (abs_nonneg _)
          _ ≤ ∑ a : Fin n, ∑ j : Fin n, (|q.A a j - p.A a j| + |q.AI a j - p.AI a j|) :=
              Finset.single_le_sum
                (f := fun a => ∑ j : Fin n, (|q.A a j - p.A a j| + |q.AI a j - p.AI a j|))
                (fun a _ => Finset.sum_nonneg fun _ _ => by positivity)
                (Finset.mem_univ i)
          _ = ∑ ij : Fin n × Fin n, (|q.A ij.1 ij.2 - p.A ij.1 ij.2| +
                |q.AI ij.1 ij.2 - p.AI ij.1 ij.2|) :=
              (Fintype.sum_prod_type (fun ij : Fin n × Fin n =>
                |q.A ij.1 ij.2 - p.A ij.1 ij.2| + |q.AI ij.1 ij.2 - p.AI ij.1 ij.2|)).symm
      have h0 : 0 ≤ |1 / q.K - 1 / p.K| := abs_nonneg _
      have h2 : 0 ≤ ∑ i : Fin n, (|q.r i - p.r i| + |q.dI i - p.dI i| + |q.dT i - p.dT i|) :=
        Finset.sum_nonneg fun _ _ => by positivity
      dsimp only [err]; linarith
    calc |∑ j, (q.AI i j - p.AI i j) * x j|
        ≤ ∑ j, |(q.AI i j - p.AI i j) * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |q.AI i j - p.AI i j| * |x j| := by simp_rw [abs_mul]
      _ ≤ ∑ j, |q.AI i j - p.AI i j| * R :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hxi j) (abs_nonneg _)
      _ = (∑ j, |q.AI i j - p.AI i j|) * R := (Finset.sum_mul _ _ _).symm
      _ ≤ err k * R := mul_le_mul_of_nonneg_right hsumAI hR
      _ = R * err k := mul_comm _ _
  have hCerr : C * err k ≤ ε := by
    calc C * err k ≤ C * (ε / C) := mul_le_mul_of_nonneg_left herr_le hC_pos.le
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hC_pos)
  constructor
  · rw [pi_norm_le_iff_of_nonneg hε.le]
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply, drift, drift]
    have hrew : (q.r i * (1 - total x / q.K) * x i - q.dT i * x i + ∑ j, q.A i j * x j) -
        (p.r i * (1 - total x / p.K) * x i - p.dT i * x i + ∑ j, p.A i j * x j) =
        (q.r i * (1 - total x / q.K) - p.r i * (1 - total x / p.K)) * x i -
        (q.dT i - p.dT i) * x i + ∑ j, (q.A i j - p.A i j) * x j := by
      have hsum : ∑ j, (q.A i j - p.A i j) * x j =
          (∑ j, q.A i j * x j) - ∑ j, p.A i j * x j := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      linarith
    rw [hrew]
    have hdT_le : |q.dT i - p.dT i| ≤ err k := by
      have := hsum_part1 i
      linarith [abs_nonneg (q.r i - p.r i), abs_nonneg (q.dI i - p.dI i)]
    have hbound : |(q.r i * (1 - total x / q.K) - p.r i * (1 - total x / p.K)) * x i -
        (q.dT i - p.dT i) * x i + ∑ j, (q.A i j - p.A i j) * x j| ≤ C * err k := by
      have hstep1 : |(q.r i * (1 - total x / q.K) - p.r i * (1 - total x / p.K)) * x i -
          (q.dT i - p.dT i) * x i + ∑ j, (q.A i j - p.A i j) * x j| ≤
          |(q.r i * (1 - total x / q.K) - p.r i * (1 - total x / p.K)) * x i| +
          |(q.dT i - p.dT i) * x i| + |∑ j, (q.A i j - p.A i j) * x j| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      rw [abs_mul, abs_mul] at hstep1
      have hterm1 : |q.r i * (1 - total x / q.K) - p.r i * (1 - total x / p.K)| * |x i| ≤
          (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * err k * R :=
        mul_le_mul (hlog_diff i) (hxi i) (abs_nonneg _) (by positivity)
      have hterm2 : |q.dT i - p.dT i| * |x i| ≤ err k * R :=
        mul_le_mul hdT_le (hxi i) (abs_nonneg _) herr_nn
      have hterm3 : |∑ j, (q.A i j - p.A i j) * x j| ≤ R * err k := hA_diff i
      have hleC : (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * R + R + R ≤ C := by
        dsimp only [C]
        have h1 : 0 ≤ (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) *
            (2 * (B + 1) / Dmax) * R := by positivity
        have h2 : 0 ≤ (B + 1) * (1 + (n : ℝ) * R / Kmin) * (2 / Dmax) * R := by positivity
        have h3 : 0 ≤ (1 + 1 / Dmax) * R := by positivity
        have h4 : (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) *
            (1 + 2 * (B + 1) / Dmax) * R =
            ((1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * R + R + R) +
            (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) * (2 * (B + 1) / Dmax) * R := by
          ring
        linarith
      calc |(q.r i * (1 - total x / q.K) - p.r i * (1 - total x / p.K)) * x i -
              (q.dT i - p.dT i) * x i + ∑ j, (q.A i j - p.A i j) * x j|
          ≤ ((1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * R + R + R) * err k := by
            linarith only [hstep1, hterm1, hterm2, hterm3]
        _ ≤ C * err k := mul_le_mul_of_nonneg_right hleC herr_nn
    exact hbound.trans hCerr
  · rw [pi_norm_le_iff_of_nonneg hε.le]
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply, controlField, controlField]
    have hrew :
        ((-(q.r i * (1 - total x / q.K) * (2 * q.dI i / Dmax) * x i) +
            ∑ j, q.AI i j / Dmax * x j) -
          (-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * x i) +
            ∑ j, p.AI i j / Dmax * x j)) =
        (-(2 * (q.dI i - p.dI i) / Dmax) * (q.r i * (1 - total x / q.K)) * x i -
          (2 * p.dI i / Dmax) * (q.r i * (1 - total x / q.K) -
            p.r i * (1 - total x / p.K)) * x i) +
        (1 / Dmax) * ∑ j, (q.AI i j - p.AI i j) * x j := by
      have hsum : (∑ j, q.AI i j / Dmax * x j) - (∑ j, p.AI i j / Dmax * x j) =
          (1 / Dmax) * ∑ j, (q.AI i j - p.AI i j) * x j := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hlhs : (-(q.r i * (1 - total x / q.K) * (2 * q.dI i / Dmax) * x i) +
            ∑ j, q.AI i j / Dmax * x j) -
          (-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * x i) +
            ∑ j, p.AI i j / Dmax * x j) =
          (-(q.r i * (1 - total x / q.K) * (2 * q.dI i / Dmax) * x i) +
            p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * x i) +
          ((∑ j, q.AI i j / Dmax * x j) - ∑ j, p.AI i j / Dmax * x j) := by ring
      rw [hlhs, hsum]; ring
    change |(-(q.r i * (1 - total x / q.K) * (2 * q.dI i / Dmax) * x i) +
        ∑ j, q.AI i j / Dmax * x j) -
      (-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * x i) +
        ∑ j, p.AI i j / Dmax * x j)| ≤ ε
    rw [hrew]
    have hdI_le : |q.dI i - p.dI i| ≤ err k := by
      have := hsum_part1 i
      linarith [abs_nonneg (q.r i - p.r i), abs_nonneg (q.dT i - p.dT i)]
    have hbound :
        |(-(2 * (q.dI i - p.dI i) / Dmax) * (q.r i * (1 - total x / q.K)) * x i -
          (2 * p.dI i / Dmax) * (q.r i * (1 - total x / q.K) -
            p.r i * (1 - total x / p.K)) * x i) +
          (1 / Dmax) * ∑ j, (q.AI i j - p.AI i j) * x j| ≤ C * err k := by
      have hstep1 : |(-(2 * (q.dI i - p.dI i) / Dmax) * (q.r i * (1 - total x / q.K)) * x i -
          (2 * p.dI i / Dmax) * (q.r i * (1 - total x / q.K) -
            p.r i * (1 - total x / p.K)) * x i) +
          (1 / Dmax) * ∑ j, (q.AI i j - p.AI i j) * x j| ≤
          |-(2 * (q.dI i - p.dI i) / Dmax) * (q.r i * (1 - total x / q.K)) * x i| +
          |(2 * p.dI i / Dmax) * (q.r i * (1 - total x / q.K) -
            p.r i * (1 - total x / p.K)) * x i| +
          |(1 / Dmax) * ∑ j, (q.AI i j - p.AI i j) * x j| :=
        (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      have hterm1 : |-(2 * (q.dI i - p.dI i) / Dmax) * (q.r i * (1 - total x / q.K)) * x i| ≤
          (B + 1) * (1 + (n : ℝ) * R / Kmin) * (2 / Dmax) * R * err k := by
        rw [abs_mul, abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hDmax, abs_mul]
        have h1 : 2 * |q.dI i - p.dI i| / Dmax ≤ 2 * err k / Dmax :=
          div_le_div_of_nonneg_right (by linarith) hDmax.le
        have h2 : |q.r i| * |1 - total x / q.K| ≤ (B + 1) * (1 + (n : ℝ) * R / Kmin) :=
          mul_le_mul (hqr i) h1qK (abs_nonneg _) (by positivity)
        have h3 := mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
          (hxi i) (abs_nonneg _) (by positivity)
        linarith [show 2 * err k / Dmax * ((B + 1) * (1 + (n : ℝ) * R / Kmin)) * R =
          (B + 1) * (1 + (n : ℝ) * R / Kmin) * (2 / Dmax) * R * err k by ring]
      have hterm2 :
          |(2 * p.dI i / Dmax) * (q.r i * (1 - total x / q.K) -
              p.r i * (1 - total x / p.K)) * x i| ≤
          (2 * B / Dmax) * (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * R * err k := by
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos hDmax]
        have h1 : 2 * |p.dI i| / Dmax ≤ 2 * B / Dmax :=
          div_le_div_of_nonneg_right (by linarith [hpdI i]) hDmax.le
        have h2 := mul_le_mul (mul_le_mul h1 (hlog_diff i) (abs_nonneg _) (by positivity))
          (hxi i) (abs_nonneg _) (by positivity)
        linarith [show 2 * B / Dmax * ((1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * err k) * R =
          (2 * B / Dmax) * (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * R * err k by ring]
      have hterm3 :
          |(1 / Dmax) * ∑ j, (q.AI i j - p.AI i j) * x j| ≤ (1 / Dmax) * R * err k := by
        rw [abs_mul, abs_of_pos (one_div_pos.mpr hDmax)]
        have := mul_le_mul_of_nonneg_left (hAI_diff i) (one_div_pos.mpr hDmax).le
        linarith [show 1 / Dmax * (R * err k) = (1 / Dmax) * R * err k by ring]
      have hleC : (B + 1) * (1 + (n : ℝ) * R / Kmin) * (2 / Dmax) * R +
          (2 * B / Dmax) * (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * R +
          (1 / Dmax) * R ≤ C := by
        dsimp only [C]
        have h1 : 0 ≤ (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) * R := by positivity
        have h2 : 0 ≤ 2 * (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) / Dmax * R := by
          positivity
        have h3 : (2 * B / Dmax) * (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * R ≤
            (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) * (2 * (B + 1) / Dmax) * R := by
          have h4 : 2 * B / Dmax ≤ 2 * (B + 1) / Dmax :=
            div_le_div_of_nonneg_right (by linarith) hDmax.le
          have h5 : 1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R ≤
              1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1 := by linarith
          have h6 := mul_le_mul h5 h4 (by positivity) (by positivity)
          have h7 := mul_le_mul_of_nonneg_right h6 hR
          linarith [show (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * (2 * B / Dmax) * R =
            (2 * B / Dmax) * (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * R by ring]
        have h8 : (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) *
            (1 + 2 * (B + 1) / Dmax) * R =
            (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) * R +
            (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R + 1 + 1) * (2 * (B + 1) / Dmax) * R := by
          ring
        linarith only [h1, h3, h8, hR]
      calc |(-(2 * (q.dI i - p.dI i) / Dmax) * (q.r i * (1 - total x / q.K)) * x i -
              (2 * p.dI i / Dmax) * (q.r i * (1 - total x / q.K) -
                p.r i * (1 - total x / p.K)) * x i) +
            (1 / Dmax) * ∑ j, (q.AI i j - p.AI i j) * x j|
          ≤ ((B + 1) * (1 + (n : ℝ) * R / Kmin) * (2 / Dmax) * R +
              (2 * B / Dmax) * (1 + (n : ℝ) * R / Kmin + B * (n : ℝ) * R) * R +
              (1 / Dmax) * R) * err k := by linarith only [hstep1, hterm1, hterm2, hterm3]
        _ ≤ C * err k := mul_le_mul_of_nonneg_right hleC herr_nn
    exact hbound.trans hCerr

/-- Uniform convergence of trajectories `X_{Dₖ}^{θₖ} → X_D^θ` on `[0, T]` when `θₖ → θ` and
`Dₖ ⇀ D` weakly in `L²(0, T)` with `Dₖ ∈ admissibleDoses T Dmax`. -/
private lemma tendsto_trajectory_of_weakL2Tendsto {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {θs : ℕ → Θ} {θ : Θ} (hθ : Tendsto θs atTop (𝓝 θ))
    {Ds : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax)
    (hweak : WeakL2Tendsto T Ds D) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc 0 T,
      ‖trajectory Dmax (P (θs k)) T (Ds k) t - trajectory Dmax (P θ) T D t‖ ≤ ε := by
  intro ε hε
  have hD : D ∈ admissibleDoses T Dmax :=
    mem_admissibleDoses_of_weakL2Tendsto hT hDmax hDs hweak
  obtain ⟨B, hB, hB_all⟩ := exists_uniform_param_bound hP
  have hKmax : Kmin ≤ Kmax := (hadm θ).2.2.2.2.2.2.2.1.1.trans (hadm θ).2.2.2.2.2.2.2.1.2
  let R : ℝ := max Kmax 1
  have hR : 1 ≤ R := le_max_right _ _
  have hKmax_R : Kmax ≤ R := le_max_left _ _
  let M : ℝ := B * (1 + (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * R +
    B * R + (n : ℝ) * B * (1 + 1 / Dmax) * R
  let L : ℝ := B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) +
    B + (n : ℝ) * B * (1 + 1 / Dmax)
  have hM_nn : 0 ≤ M := by positivity
  have hL_nn : 0 ≤ L := by positivity
  have hbl : ∀ θ' : Θ,
      (∀ x : Fin n → ℝ, ‖x‖ ≤ R → ‖drift (P θ') x‖ ≤ M ∧ ‖controlField Dmax (P θ') x‖ ≤ M) ∧
      (∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
        ‖drift (P θ') x - drift (P θ') y‖ ≤ L * ‖x - y‖ ∧
        ‖controlField Dmax (P θ') x - controlField Dmax (P θ') y‖ ≤ L * ‖x - y‖) := fun θ' => by
    have h := hB_all θ'
    exact field_bound_lip hDmax hKmin hB hR h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      (hadm θ').2.2.2.2.2.2.2.1.1
  let X := trajectory Dmax (P θ) T D
  let Xk := fun k => trajectory Dmax (P (θs k)) T (Ds k)
  have hX_sol : IsSolution Dmax (P θ) T D (initialState (P θ)) X :=
    trajectory_isSolution_of_admissible hDmax hKmin hT (hadm θ) hD
  have hXk_sol : ∀ k, IsSolution Dmax (P (θs k)) T (Ds k) (initialState (P (θs k))) (Xk k) :=
    fun k => trajectory_isSolution_of_admissible hDmax hKmin hT (hadm (θs k)) (hDs k)
  have hX_cont : ContinuousOn X (Icc 0 T) := isSolution_continuousOn hT.le hX_sol
  have hXk_cont : ∀ k, ContinuousOn (Xk k) (Icc 0 T) :=
    fun k => isSolution_continuousOn hT.le (hXk_sol k)
  have hX_le_R : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ R := fun t ht => by
    have hs := IsSolution.mapsTo_stateSet
      (lt_of_lt_of_le hKmin (hadm θ).2.2.2.2.2.2.2.1.1)
      (hadm θ).2.2.1 (hadm θ).2.2.2.1 (hadm θ).2.2.2.2.1
      hD.2 (initialState_mem_stateSet (hadm θ)) hX_sol t ht
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hs.1 i)]
    exact ((Finset.single_le_sum (fun j _ => hs.1 j) (Finset.mem_univ i)).trans hs.2).trans
      ((hadm θ).2.2.2.2.2.2.2.1.2.trans hKmax_R)
  have hXk_le_R : ∀ k, ∀ t ∈ Icc 0 T, ‖Xk k t‖ ≤ R := fun k t ht => by
    have hs := IsSolution.mapsTo_stateSet
      (lt_of_lt_of_le hKmin (hadm (θs k)).2.2.2.2.2.2.2.1.1)
      (hadm (θs k)).2.2.1 (hadm (θs k)).2.2.2.1 (hadm (θs k)).2.2.2.2.1
      (hDs k).2 (initialState_mem_stateSet (hadm (θs k))) (hXk_sol k) t ht
    rw [pi_norm_le_iff_of_nonneg (by linarith)]
    intro i
    rw [Real.norm_eq_abs, abs_of_nonneg (hs.1 i)]
    exact ((Finset.single_le_sum (fun j _ => hs.1 j) (Finset.mem_univ i)).trans hs.2).trans
      ((hadm (θs k)).2.2.2.2.2.2.2.1.2.trans hKmax_R)
  -- Choose `η > 0` so that `η * exp (L * (1 + Dmax) * T) ≤ ε`.
  let Kexp : ℝ := Real.exp (L * (1 + Dmax) * T)
  have hKexp_pos : 0 < Kexp := Real.exp_pos _
  let η : ℝ := ε / Kexp
  have hη_pos : 0 < η := div_pos hε hKexp_pos
  -- Piece 1: `‖initialState (P (θs k)) - initialState (P θ)‖ ≤ η / 4` for `k ≥ N₁`.
  have hinit_tend : Tendsto (fun k => initialState (P (θs k))) atTop (𝓝 (initialState (P θ))) := by
    have hcont : Continuous (fun θ' => initialState (P θ')) := by
      rw [continuous_pi_iff]
      intro i
      exact Continuous.mul (f := fun θ' => (P θ').f i) (g := fun θ' => (P θ').N₀)
        ((continuous_apply i).comp hP.2.2.2.2.2.2.1) hP.2.2.2.2.2.2.2
    exact (hcont.tendsto θ).comp hθ
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hinit_tend (η / 4) (by linarith)
  -- Piece 2: uniform convergence of `drift` and `controlField` on `{‖x‖ ≤ R}`.
  have hδ2_pos : 0 < η / (4 * T * (1 + Dmax)) := by positivity
  obtain ⟨N₂, hN₂⟩ := tendsto_field_uniform_of_tendsto (R := R) hP hKmin hDmax (by linarith) hadm hθ
    (η / (4 * T * (1 + Dmax))) hδ2_pos
  -- Piece 3: uniform convergence of `r_k(t, i) = ∫₀ᵗ (Ds k s - D s) * controlField (P θ) (X s) i`.
  let φ : Fin n → ℝ → ℝ := fun i s => controlField Dmax (P θ) (X s) i
  have hφ_cont : ∀ i, ContinuousOn (φ i) (Icc 0 T) := fun i =>
    ((continuous_apply i).comp (continuous_controlField Dmax (P θ))).comp_continuousOn hX_cont
  have hφ_bdd : ∀ i, ∀ s ∈ Icc 0 T, |φ i s| ≤ M := fun i s hs => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((hbl θ).1 (X s) (hX_le_R s hs)).2
  -- Choose grid size `m` so `2 * Dmax * M * (T / (m + 1)) ≤ η / 8`.
  obtain ⟨m, hm⟩ := exists_nat_gt (16 * Dmax * M * T / η)
  let grid : Fin (m + 2) → ℝ := fun j => (j : ℝ) * T / ((m : ℝ) + 1)
  have hgrid_mem : ∀ j : Fin (m + 2), grid j ∈ Icc 0 T := fun j => by
    have h1 : (j : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.le_of_lt_succ j.2
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hgrid_tend : ∀ j : Fin (m + 2), ∀ i : Fin n,
      Tendsto (fun k => ∫ s in (0 : ℝ)..grid j, (Ds k s - D s) * φ i s) atTop (𝓝 0) := by
    intro j i
    let ψ : ℝ → ℝ := (Icc 0 (grid j)).indicator (φ i)
    have hψ_memLp : MemLp ψ 2 (volume.restrict (Icc 0 T)) := by
      have hm_ψ : AEStronglyMeasurable ψ (volume.restrict (Icc 0 T)) :=
        ((hφ_cont i).aestronglyMeasurable measurableSet_Icc).indicator measurableSet_Icc
      refine MemLp.of_bound hm_ψ M ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      by_cases hsg : s ∈ Icc 0 (grid j)
      · simp [ψ, hsg, Real.norm_eq_abs, hφ_bdd i s hs]
      · simp [ψ, hsg, hM_nn]
    have hsub_tend := (hweak.2 ψ hψ_memLp).sub (tendsto_const_nhds (x := ∫ t in Icc 0 T, D t * ψ t))
    rw [sub_self] at hsub_tend
    refine hsub_tend.congr fun k => ?_
    have hsub_int : (∫ s in Icc 0 T, Ds k s * ψ s) - ∫ s in Icc 0 T, D s * ψ s =
        ∫ s in Icc 0 T, (Ds k s - D s) * ψ s := by
      have h1 := integral_sub ((hDs k).1.integrable_mul hψ_memLp) (hD.1.integrable_mul hψ_memLp)
      dsimp only [Pi.mul_apply, Pi.sub_apply] at h1
      rw [← h1]; congr 1; funext s; ring
    rw [hsub_int]
    have hind : (fun s => (Ds k s - D s) * ψ s) =
        (Icc 0 (grid j)).indicator (fun s => (Ds k s - D s) * φ i s) := by
      funext s; by_cases hsg : s ∈ Icc 0 (grid j) <;> simp [ψ, hsg]
    rw [hind, setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_self_of_subset_right (Icc_subset_Icc le_rfl (hgrid_mem j).2),
      intervalIntegral.integral_of_le (hgrid_mem j).1,
      setIntegral_congr_set Ioc_ae_eq_Icc]
  have hgrid_all : ∀ q : Fin (m + 2) × Fin n,
      ∃ Nq : ℕ, ∀ k ≥ Nq, |∫ s in (0 : ℝ)..grid q.1, (Ds k s - D s) * φ q.2 s| < η / 8 := by
    intro q
    obtain ⟨Nq, hNq⟩ := Metric.tendsto_atTop.mp (hgrid_tend q.1 q.2) (η / 8) (by linarith)
    exact ⟨Nq, fun k hk => by simpa [Real.dist_eq] using hNq k hk⟩
  choose Nq hNq using hgrid_all
  let N₃ : ℕ := Finset.univ.sup Nq
  refine ⟨max (max N₁ N₂) N₃, fun k hk => ?_⟩
  have hk₁ : N₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
  have hk₂ : N₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
  have hk₃ : N₃ ≤ k := (le_max_right _ _).trans hk
  -- Apply `gronwall_L1` to `V t = ‖Xk k t - X t‖`.
  have hV_cont : ContinuousOn (fun t => ‖Xk k t - X t‖) (Icc 0 T) :=
    ((hXk_cont k).sub hX_cont).norm
  have hGron : ∀ t ∈ Icc 0 T, ‖Xk k t - X t‖ ≤
      η + ∫ s in (0 : ℝ)..t, (L * (1 + Dmax)) * ‖Xk k s - X s‖ := by
    intro t ht
    have hpi_nn : 0 ≤ η + ∫ s in (0 : ℝ)..t, (L * (1 + Dmax)) * ‖Xk k s - X s‖ := by
      have : 0 ≤ ∫ s in (0 : ℝ)..t, (L * (1 + Dmax)) * ‖Xk k s - X s‖ :=
        intervalIntegral.integral_nonneg ht.1 fun s _ => by positivity
      linarith
    rw [pi_norm_le_iff_of_nonneg hpi_nn]
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply]
    have hXk_eq := (hXk_sol k i).2 t ht
    have hX_eq := (hX_sol i).2 t ht
    rw [hXk_eq, hX_eq]
    have hf1_int : IntervalIntegrable (fun s => field Dmax (P (θs k)) (Xk k s) (Ds k s) i)
        volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hXk_sol k i).1).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
    have hf2_int : IntervalIntegrable (fun s => field Dmax (P θ) (X s) (D s) i) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hX_sol i).1).mono_set
        (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
    -- Separate the weak-L² remainder `∫₀ᵗ (Ds k s - D s) * φ i s ds`.
    have hrem_int : IntervalIntegrable (fun s => (Ds k s - D s) * φ i s) volume 0 t := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
      have hD_sub : IntegrableOn (fun s => Ds k s - D s) (Icc 0 t) :=
        IntegrableOn.mono_set (((hDs k).1.integrable one_le_two).sub (hD.1.integrable one_le_two))
          (Icc_subset_Icc le_rfl ht.2)
      refine (hD_sub.norm.const_mul M).mono' ?_ ?_
      · exact hD_sub.aestronglyMeasurable.mul
          (((hφ_cont i).mono (Icc_subset_Icc le_rfl ht.2)).aestronglyMeasurable measurableSet_Icc)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_mul, mul_comm M]
        exact mul_le_mul_of_nonneg_left (hφ_bdd i s ⟨hs.1, hs.2.trans ht.2⟩) (abs_nonneg _)
    have hsplit : (initialState (P (θs k)) i +
          ∫ s in (0 : ℝ)..t, field Dmax (P (θs k)) (Xk k s) (Ds k s) i) -
        (initialState (P θ) i + ∫ s in (0 : ℝ)..t, field Dmax (P θ) (X s) (D s) i) =
        (initialState (P (θs k)) i - initialState (P θ) i) +
        (∫ s in (0 : ℝ)..t, (field Dmax (P (θs k)) (Xk k s) (Ds k s) i -
            field Dmax (P θ) (X s) (D s) i - (Ds k s - D s) * φ i s)) +
        (∫ s in (0 : ℝ)..t, (Ds k s - D s) * φ i s) := by
      have hsub1 := intervalIntegral.integral_sub hf1_int hf2_int
      have hsub2 := intervalIntegral.integral_sub (hf1_int.sub hf2_int) hrem_int
      linarith
    rw [hsplit]
    -- Bound each of the 3 terms:
    -- Term A: initial state diff ≤ η / 4
    have hA : |initialState (P (θs k)) i - initialState (P θ) i| ≤ η / 4 := by
      have h1 := hN₁ k hk₁
      rw [dist_eq_norm] at h1
      have h2 : |initialState (P (θs k)) i - initialState (P θ) i| ≤
          ‖initialState (P (θs k)) - initialState (P θ)‖ := by
        rw [← Real.norm_eq_abs]
        exact norm_le_pi_norm (initialState (P (θs k)) - initialState (P θ)) i
      exact h2.trans h1.le
    -- Term C: weak-L² remainder ≤ η / 4
    have hC : |∫ s in (0 : ℝ)..t, (Ds k s - D s) * φ i s| ≤ η / 4 := by
      -- Pick grid index `j = Nat.floor (t * (m + 1) / T)`.
      let jNat : ℕ := min (m + 1) (Nat.floor (t * ((m : ℝ) + 1) / T))
      let j : Fin (m + 2) := ⟨jNat, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
      have htj_dist : |t - grid j| ≤ T / ((m : ℝ) + 1) := by
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
        have ht0 : 0 ≤ t := ht.1
        by_cases hcase : Nat.floor (t * ((m : ℝ) + 1) / T) ≤ m + 1
        · have hj_eq : (j : ℝ) = (Nat.floor (t * ((m : ℝ) + 1) / T) : ℝ) := by
            simp [j, jNat, Nat.min_eq_right hcase]
          have hlo : (j : ℝ) ≤ t * ((m : ℝ) + 1) / T := by
            rw [hj_eq]; exact Nat.floor_le (by positivity)
          have hhi : t * ((m : ℝ) + 1) / T < (j : ℝ) + 1 := by
            rw [hj_eq]; exact Nat.lt_floor_add_one _
          have h1 : grid j ≤ t := by
            dsimp only [grid]
            rw [div_le_iff₀ hm1_pos]
            have := (le_div_iff₀ hT).mp hlo
            linarith
          have h2 : t - grid j ≤ T / ((m : ℝ) + 1) := by
            dsimp only [grid]
            have := (div_lt_iff₀ hT).mp hhi
            rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hm1_pos]
            linarith
          rw [abs_of_nonneg (sub_nonneg.mpr h1)]
          exact h2
        · push Not at hcase
          have hj_eq : (j : ℝ) = (m : ℝ) + 1 := by
            simp [j, jNat, Nat.min_eq_left hcase.le]
          have hgrid_T : grid j = T := by
            dsimp only [grid]; rw [hj_eq, mul_comm, mul_div_cancel_right₀ T (by positivity)]
          have hge : (m + 1 : ℝ) ≤ t * ((m : ℝ) + 1) / T := by
            have h1 : (m + 1 : ℕ) ≤ Nat.floor (t * ((m : ℝ) + 1) / T) := hcase.le
            exact_mod_cast (Nat.cast_le (α := ℝ).mpr h1).trans (Nat.floor_le (by positivity))
          have ht_ge_T : T ≤ t := by
            have := (le_div_iff₀ hT).mp hge
            nlinarith [hm1_pos]
          have ht_eq_T : t = T := le_antisymm ht.2 ht_ge_T
          rw [ht_eq_T, hgrid_T, sub_self, abs_zero]
          positivity
      have hrem_full : IntervalIntegrable (fun s => (Ds k s - D s) * φ i s) volume 0 T := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
        have hD_sub : IntegrableOn (fun s => Ds k s - D s) (Icc 0 T) :=
          ((hDs k).1.integrable one_le_two).sub (hD.1.integrable one_le_two)
        refine (hD_sub.norm.const_mul M).mono' ?_ ?_
        · exact hD_sub.aestronglyMeasurable.mul
            ((hφ_cont i).aestronglyMeasurable measurableSet_Icc)
        · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_mul, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hφ_bdd i s hs) (abs_nonneg _)
      have hdiff_eq : (∫ s in (0 : ℝ)..t, (Ds k s - D s) * φ i s) -
          (∫ s in (0 : ℝ)..grid j, (Ds k s - D s) * φ i s) =
          ∫ s in grid j..t, (Ds k s - D s) * φ i s := by
        have h1 : IntervalIntegrable (fun s => (Ds k s - D s) * φ i s) volume 0 (grid j) :=
          hrem_full.mono_set
            (by rw [uIcc_of_le (hgrid_mem j).1, uIcc_of_le hT.le]
                exact Icc_subset_Icc le_rfl (hgrid_mem j).2)
        have h2 : IntervalIntegrable (fun s => (Ds k s - D s) * φ i s) volume (grid j) t :=
          hrem_full.mono_set
            (by rw [uIcc_of_le hT.le]; exact uIcc_subset_Icc (hgrid_mem j) ht)
        linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
      have hlip_rem : |∫ s in grid j..t, (Ds k s - D s) * φ i s| ≤ η / 8 := by
        have hae : ∀ᵐ s ∂volume, s ∈ uIoc (grid j) t → |(Ds k s - D s) * φ i s| ≤ 2 * Dmax * M := by
          have hae_sub : ∀ᵐ s ∂(volume.restrict (Icc 0 T)),
              Ds k s ∈ Icc 0 Dmax ∧ D s ∈ Icc 0 Dmax := (hDs k).2.and hD.2
          rw [ae_restrict_iff' measurableSet_Icc] at hae_sub
          filter_upwards [hae_sub] with s hs hsu
          have hs_mem : s ∈ Icc 0 T :=
            uIcc_subset_Icc (hgrid_mem j) ht (uIoc_subset_uIcc hsu)
          have ⟨h1, h2⟩ := hs hs_mem
          rw [abs_mul]
          have hsub_le : |Ds k s - D s| ≤ 2 * Dmax := by
            rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
          exact (mul_le_mul hsub_le (hφ_bdd i s hs_mem) (abs_nonneg _) (by positivity))
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const_ae
          (f := fun s => (Ds k s - D s) * φ i s) (C := 2 * Dmax * M)
          (by simpa only [Real.norm_eq_abs] using hae)
        rw [Real.norm_eq_abs] at hbound
        have hstep : 2 * Dmax * M * |t - grid j| ≤ 2 * Dmax * M * (T / ((m : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left htj_dist (by positivity)
        have hstep2 : 2 * Dmax * M * (T / ((m : ℝ) + 1)) ≤ η / 8 := by
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_le_iff₀ hm1_pos]
          have hlt : 16 * Dmax * M * T < (m : ℝ) * η := (div_lt_iff₀ hη_pos).mp hm
          nlinarith
        exact hbound.trans (hstep.trans hstep2)
      have hgrid_j : |∫ s in (0 : ℝ)..grid j, (Ds k s - D s) * φ i s| < η / 8 :=
        hNq (j, i) k ((Finset.le_sup (f := Nq) (Finset.mem_univ (j, i))).trans hk₃)
      calc |∫ s in (0 : ℝ)..t, (Ds k s - D s) * φ i s|
          = |(∫ s in grid j..t, (Ds k s - D s) * φ i s) +
              (∫ s in (0 : ℝ)..grid j, (Ds k s - D s) * φ i s)| := by
            congr 1; linarith
        _ ≤ |∫ s in grid j..t, (Ds k s - D s) * φ i s| +
              |∫ s in (0 : ℝ)..grid j, (Ds k s - D s) * φ i s| := abs_add_le _ _
        _ ≤ η / 8 + η / 8 := add_le_add hlip_rem hgrid_j.le
        _ = η / 4 := by ring
    -- Term B: Gronwall + parameter-diff integral
    have hB_term : |∫ s in (0 : ℝ)..t, (field Dmax (P (θs k)) (Xk k s) (Ds k s) i -
          field Dmax (P θ) (X s) (D s) i - (Ds k s - D s) * φ i s)| ≤
        η / 2 + ∫ s in (0 : ℝ)..t, (L * (1 + Dmax)) * ‖Xk k s - X s‖ := by
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun s => field Dmax (P (θs k)) (Xk k s) (Ds k s) i -
          field Dmax (P θ) (X s) (D s) i - (Ds k s - D s) * φ i s) ht.1
      have hrhs_int : IntervalIntegrable
          (fun s => η / (2 * T) + (L * (1 + Dmax)) * ‖Xk k s - X s‖) volume 0 t := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
        exact (continuousOn_const.add (continuousOn_const.mul
          (hV_cont.mono (Icc_subset_Icc le_rfl ht.2)))).integrableOn_Icc
      have h2 : ∫ s in (0 : ℝ)..t, |field Dmax (P (θs k)) (Xk k s) (Ds k s) i -
            field Dmax (P θ) (X s) (D s) i - (Ds k s - D s) * φ i s| ≤
          ∫ s in (0 : ℝ)..t, (η / (2 * T) + (L * (1 + Dmax)) * ‖Xk k s - X s‖) := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1
          ((hf1_int.sub hf2_int).sub hrem_int).abs hrhs_int ?_
        have haeD : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), Ds k s ∈ Icc 0 Dmax :=
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) (hDs k).2
        filter_upwards [ae_restrict_mem measurableSet_Icc, haeD] with s hs hDs_s
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hrew : field Dmax (P (θs k)) (Xk k s) (Ds k s) i -
            field Dmax (P θ) (X s) (D s) i - (Ds k s - D s) * φ i s =
            (drift (P (θs k)) (Xk k s) i - drift (P (θs k)) (X s) i) +
            Ds k s * (controlField Dmax (P (θs k)) (Xk k s) i -
              controlField Dmax (P (θs k)) (X s) i) +
            (drift (P (θs k)) (X s) i - drift (P θ) (X s) i) +
            Ds k s * (controlField Dmax (P (θs k)) (X s) i -
              controlField Dmax (P θ) (X s) i) := by
          simp only [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul, φ]; ring
        rw [hrew]
        have hlip_s := (hbl (θs k)).2 (Xk k s) (X s) (hXk_le_R k s hsT) (hX_le_R s hsT)
        have hpar_s := hN₂ k hk₂ (X s) (hX_le_R s hsT)
        have hd1 : |drift (P (θs k)) (Xk k s) i - drift (P (θs k)) (X s) i| ≤
            L * ‖Xk k s - X s‖ := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hlip_s.1
        have hd2 : |controlField Dmax (P (θs k)) (Xk k s) i -
            controlField Dmax (P (θs k)) (X s) i| ≤ L * ‖Xk k s - X s‖ := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hlip_s.2
        have hp1 : |drift (P (θs k)) (X s) i - drift (P θ) (X s) i| ≤
            η / (4 * T * (1 + Dmax)) := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hpar_s.1
        have hp2 : |controlField Dmax (P (θs k)) (X s) i -
            controlField Dmax (P θ) (X s) i| ≤ η / (4 * T * (1 + Dmax)) := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hpar_s.2
        have hDs_abs : |Ds k s| ≤ Dmax := by
          rw [abs_of_nonneg hDs_s.1]; exact hDs_s.2
        have hstep1 : |(drift (P (θs k)) (Xk k s) i - drift (P (θs k)) (X s) i) +
            Ds k s * (controlField Dmax (P (θs k)) (Xk k s) i -
              controlField Dmax (P (θs k)) (X s) i) +
            (drift (P (θs k)) (X s) i - drift (P θ) (X s) i) +
            Ds k s * (controlField Dmax (P (θs k)) (X s) i -
              controlField Dmax (P θ) (X s) i)| ≤
            |drift (P (θs k)) (Xk k s) i - drift (P (θs k)) (X s) i| +
            |Ds k s| * |controlField Dmax (P (θs k)) (Xk k s) i -
              controlField Dmax (P (θs k)) (X s) i| +
            |drift (P (θs k)) (X s) i - drift (P θ) (X s) i| +
            |Ds k s| * |controlField Dmax (P (θs k)) (X s) i -
              controlField Dmax (P θ) (X s) i| := by
          have h1 := abs_add_le
            ((drift (P (θs k)) (Xk k s) i - drift (P (θs k)) (X s) i) +
              Ds k s * (controlField Dmax (P (θs k)) (Xk k s) i -
                controlField Dmax (P (θs k)) (X s) i) +
              (drift (P (θs k)) (X s) i - drift (P θ) (X s) i))
            (Ds k s * (controlField Dmax (P (θs k)) (X s) i -
              controlField Dmax (P θ) (X s) i))
          have h2 := abs_add_le
            ((drift (P (θs k)) (Xk k s) i - drift (P (θs k)) (X s) i) +
              Ds k s * (controlField Dmax (P (θs k)) (Xk k s) i -
                controlField Dmax (P (θs k)) (X s) i))
            (drift (P (θs k)) (X s) i - drift (P θ) (X s) i)
          have h3 := abs_add_le
            (drift (P (θs k)) (Xk k s) i - drift (P (θs k)) (X s) i)
            (Ds k s * (controlField Dmax (P (θs k)) (Xk k s) i -
              controlField Dmax (P (θs k)) (X s) i))
          rw [abs_mul] at h1 h3
          linarith only [h1, h2, h3]
        have hmul1 : |Ds k s| * |controlField Dmax (P (θs k)) (Xk k s) i -
            controlField Dmax (P (θs k)) (X s) i| ≤ Dmax * (L * ‖Xk k s - X s‖) :=
          mul_le_mul hDs_abs hd2 (abs_nonneg _) hDmax.le
        have hmul2 : |Ds k s| * |controlField Dmax (P (θs k)) (X s) i -
            controlField Dmax (P θ) (X s) i| ≤ Dmax * (η / (4 * T * (1 + Dmax))) :=
          mul_le_mul hDs_abs hp2 (abs_nonneg _) hDmax.le
        have hsum_par : η / (4 * T * (1 + Dmax)) + Dmax * (η / (4 * T * (1 + Dmax))) =
            η / (4 * T) := by field_simp
        have hlt_half : η / (4 * T) ≤ η / (2 * T) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hηT : 0 ≤ η * T := by positivity
          linarith only [hηT]
        have hL_eq : L * ‖Xk k s - X s‖ + Dmax * (L * ‖Xk k s - X s‖) =
            L * (1 + Dmax) * ‖Xk k s - X s‖ := by ring
        linarith only [hstep1, hd1, hmul1, hp1, hmul2, hsum_par, hlt_half, hL_eq]
      have h3 : ∫ s in (0 : ℝ)..t, (η / (2 * T) + (L * (1 + Dmax)) * ‖Xk k s - X s‖) =
          t * (η / (2 * T)) + ∫ s in (0 : ℝ)..t, (L * (1 + Dmax)) * ‖Xk k s - X s‖ := by
        rw [intervalIntegral.integral_add (f := fun _ => η / (2 * T))
          (g := fun s => (L * (1 + Dmax)) * ‖Xk k s - X s‖)
          intervalIntegrable_const
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((continuousOn_const.mul
              (hV_cont.mono (Icc_subset_Icc le_rfl ht.2))).integrableOn_Icc))]
        simp [intervalIntegral.integral_const]; ring
      have ht_le : t * (η / (2 * T)) ≤ η / 2 := by
        calc t * (η / (2 * T)) ≤ T * (η / (2 * T)) :=
              mul_le_mul_of_nonneg_right ht.2 (by positivity)
          _ = η / 2 := by field_simp
      linarith [h1.trans h2]
    calc |(initialState (P (θs k)) i - initialState (P θ) i) +
            (∫ s in (0 : ℝ)..t, (field Dmax (P (θs k)) (Xk k s) (Ds k s) i -
              field Dmax (P θ) (X s) (D s) i - (Ds k s - D s) * φ i s)) +
            (∫ s in (0 : ℝ)..t, (Ds k s - D s) * φ i s)|
        ≤ |initialState (P (θs k)) i - initialState (P θ) i| +
          |∫ s in (0 : ℝ)..t, (field Dmax (P (θs k)) (Xk k s) (Ds k s) i -
            field Dmax (P θ) (X s) (D s) i - (Ds k s - D s) * φ i s)| +
          |∫ s in (0 : ℝ)..t, (Ds k s - D s) * φ i s| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ η + ∫ s in (0 : ℝ)..t, (L * (1 + Dmax)) * ‖Xk k s - X s‖ := by linarith
  -- Apply `gronwall_L1` with constant weight `w s = L * (1 + Dmax)`.
  intro t ht
  have hgl := gronwall_L1 hT.le hV_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ => by positivity)
    hGron t ht
  have hW_eq : ∫ s in (0 : ℝ)..t, L * (1 + Dmax) = L * (1 + Dmax) * t := by
    simp [intervalIntegral.integral_const]; ring
  rw [hW_eq] at hgl
  have hexp_le : Real.exp (L * (1 + Dmax) * t) ≤ Kexp :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by positivity))
  calc ‖Xk k t - X t‖ ≤ η * Real.exp (L * (1 + Dmax) * t) := hgl
    _ ≤ η * Kexp := mul_le_mul_of_nonneg_left hexp_le hη_pos.le
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hKexp_pos)

/-- Single-parameter cost `θ ↦ ∫₀ᵀ ℓ(total (trajectory Dmax (P θ) T D t)) dt`. -/
private noncomputable def costParam {n : ℕ} {Θ : Type*} (P : Θ → Params n)
    (Dmax T : ℝ) (ℓ : ℝ → ℝ) (θ : Θ) (D : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ℓ (total (trajectory Dmax (P θ) T D t))

/-- Sequential joint continuity of `costParam` in `(θ, D)` with weak `L²` topology on `D`. -/
private lemma tendsto_costParam_of_weakL2Tendsto {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {θs : ℕ → Θ} {θ : Θ} (hθ : Tendsto θs atTop (𝓝 θ))
    {Ds : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax)
    (hweak : WeakL2Tendsto T Ds D) :
    Tendsto (fun k => costParam P Dmax T ℓ (θs k) (Ds k)) atTop
      (𝓝 (costParam P Dmax T ℓ θ D)) := by
  have hD : D ∈ admissibleDoses T Dmax :=
    mem_admissibleDoses_of_weakL2Tendsto hT hDmax hDs hweak
  have hKmax : 0 ≤ Kmax :=
    (hKmin.trans_le (hadm θ).2.2.2.2.2.2.2.1.1).le.trans (hadm θ).2.2.2.2.2.2.2.1.2
  have huc : UniformContinuousOn ℓ (Icc (-1) (Kmax + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hℓ.continuous.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * T)) (by positivity)
  have hδ' : 0 < δ / ((n : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := tendsto_trajectory_of_weakL2Tendsto hP hKmin hDmax hT hadm hθ hDs hweak
    (δ / ((n : ℝ) + 1)) hδ'
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq]
  have hX_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm θ) hD
  have hXk_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm (θs k)) (hDs k)
  have hX_cont : ContinuousOn (fun t => ℓ (total (trajectory Dmax (P θ) T D t))) (Icc 0 T) :=
    hℓ.continuous.comp_continuousOn
      ((continuous_finset_sum' _ fun i _ => continuous_apply i).comp_continuousOn
        (isSolution_continuousOn hT.le hX_sol))
  have hXk_cont : ContinuousOn
      (fun t => ℓ (total (trajectory Dmax (P (θs k)) T (Ds k) t))) (Icc 0 T) :=
    hℓ.continuous.comp_continuousOn
      ((continuous_finset_sum' _ fun i _ => continuous_apply i).comp_continuousOn
        (isSolution_continuousOn hT.le hXk_sol))
  have hsub : costParam P Dmax T ℓ (θs k) (Ds k) - costParam P Dmax T ℓ θ D =
      ∫ t in (0 : ℝ)..T, (ℓ (total (trajectory Dmax (P (θs k)) T (Ds k) t)) -
        ℓ (total (trajectory Dmax (P θ) T D t))) :=
    (intervalIntegral.integral_sub
      (hXk_cont.intervalIntegrable_of_Icc hT.le)
      (hX_cont.intervalIntegrable_of_Icc hT.le)).symm
  rw [hsub]
  have hpt : ∀ t ∈ Icc 0 T,
      |ℓ (total (trajectory Dmax (P (θs k)) T (Ds k) t)) -
        ℓ (total (trajectory Dmax (P θ) T D t))| ≤ ε / (2 * T) := by
    intro t ht
    have hX_st := IsSolution.mapsTo_stateSet
      (lt_of_lt_of_le hKmin (hadm θ).2.2.2.2.2.2.2.1.1)
      (hadm θ).2.2.1 (hadm θ).2.2.2.1 (hadm θ).2.2.2.2.1
      hD.2 (initialState_mem_stateSet (hadm θ)) hX_sol t ht
    have hXk_st := IsSolution.mapsTo_stateSet
      (lt_of_lt_of_le hKmin (hadm (θs k)).2.2.2.2.2.2.2.1.1)
      (hadm (θs k)).2.2.1 (hadm (θs k)).2.2.2.1 (hadm (θs k)).2.2.2.2.1
      (hDs k).2 (initialState_mem_stateSet (hadm (θs k))) hXk_sol t ht
    have hmem1 : total (trajectory Dmax (P (θs k)) T (Ds k) t) ∈ Icc (-1) (Kmax + 1) :=
      ⟨by have hnn : 0 ≤ total (trajectory Dmax (P (θs k)) T (Ds k) t) :=
            Finset.sum_nonneg fun i _ => hXk_st.1 i
          linarith,
        by linarith [hXk_st.2, (hadm (θs k)).2.2.2.2.2.2.2.1.2]⟩
    have hmem2 : total (trajectory Dmax (P θ) T D t) ∈ Icc (-1) (Kmax + 1) :=
      ⟨by have hnn : 0 ≤ total (trajectory Dmax (P θ) T D t) :=
            Finset.sum_nonneg fun i _ => hX_st.1 i
          linarith,
        by linarith [hX_st.2, (hadm θ).2.2.2.2.2.2.2.1.2]⟩
    have hdist : dist (total (trajectory Dmax (P (θs k)) T (Ds k) t))
        (total (trajectory Dmax (P θ) T D t)) < δ := by
      rw [Real.dist_eq, total_sub]
      have h1 : |total (trajectory Dmax (P (θs k)) T (Ds k) t - trajectory Dmax (P θ) T D t)| ≤
          (n : ℝ) * (δ / ((n : ℝ) + 1)) :=
        (abs_total_le _).trans (mul_le_mul_of_nonneg_left (hN k hk t ht) (Nat.cast_nonneg _))
      have h2 : (n : ℝ) * (δ / ((n : ℝ) + 1)) < δ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
      exact h1.trans_lt h2
    have hdist_lt : |ℓ (total (trajectory Dmax (P (θs k)) T (Ds k) t)) -
        ℓ (total (trajectory Dmax (P θ) T D t))| < ε / (2 * T) := by
      simpa [Real.dist_eq] using hδ_uc _ hmem1 _ hmem2 hdist
    exact hdist_lt.le
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * T))
    (fun t ht => by
      rw [Real.norm_eq_abs]
      exact hpt t (by rw [uIoc_of_le hT.le] at ht; exact ⟨ht.1.le, ht.2⟩))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hbound
  have hlt : ε / (2 * T) * T < ε := by
    have : ε / (2 * T) * T = ε / 2 := by field_simp
    linarith
  exact hbound.trans_lt hlt

/-- For fixed admissible `D`, `θ ↦ costParam P Dmax T ℓ θ D` is continuous on `Θ`. -/
private lemma continuous_costParam {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {D : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax) :
    Continuous (fun θ => costParam P Dmax T ℓ θ D) := by
  let _ := TopologicalSpace.metrizableSpaceMetric Θ
  rw [continuous_iff_seqContinuous]
  intro θs θ hθ
  have hweak : WeakL2Tendsto T (fun _ => D) D := ⟨hD.1, fun _ _ => tendsto_const_nhds⟩
  exact tendsto_costParam_of_weakL2Tendsto hP hKmin hDmax hT hadm hℓ hθ (fun _ => hD) hweak

/-- Uniform convergence of `θ ↦ costParam P Dmax T ℓ θ (Ds k)` to `costParam P Dmax T ℓ θ D`
over compact metrizable `Θ` when `Ds k ⇀ D` weakly in `L²(0, T)`. -/
private lemma uniform_tendsto_costParam_of_weakL2Tendsto {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {Ds : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax)
    (hweak : WeakL2Tendsto T Ds D) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ θ : Θ,
      |costParam P Dmax T ℓ θ (Ds k) - costParam P Dmax T ℓ θ D| ≤ ε := by
  intro ε hε
  by_contra hnot
  push Not at hnot
  -- Extract a strictly increasing subsequence `φ` and points `θs` violating the `ε` bound.
  have hstep : ∀ N : ℕ, ∃ k ≥ N, ∃ θ : Θ,
      ε < |costParam P Dmax T ℓ θ (Ds k) - costParam P Dmax T ℓ θ D| := hnot
  let φθ : ℕ → ℕ × Θ := Nat.rec
    (let h0 := hstep 0; (h0.choose, h0.choose_spec.2.choose))
    (fun _ prev =>
      let h := hstep (prev.1 + 1); (h.choose, h.choose_spec.2.choose))
  have hφ_strict : StrictMono (fun k => (φθ k).1) :=
    strictMono_nat_of_lt_succ fun k => by
      dsimp only [φθ]
      exact Nat.lt_of_succ_le (hstep ((φθ k).1 + 1)).choose_spec.1
  have hφ_bad : ∀ k, ε <
      |costParam P Dmax T ℓ (φθ k).2 (Ds (φθ k).1) -
        costParam P Dmax T ℓ (φθ k).2 D| := fun k => by
    cases k with
    | zero => exact (hstep 0).choose_spec.2.choose_spec
    | succ k => exact (hstep ((φθ k).1 + 1)).choose_spec.2.choose_spec
  let _ := TopologicalSpace.metrizableSpaceMetric Θ
  obtain ⟨θ, _, ψ, hψ_strict, hψ_tend⟩ :=
    isCompact_univ.isSeqCompact (fun k => Set.mem_univ (φθ k).2)
  have hweak_sub : WeakL2Tendsto T (fun k => Ds (φθ (ψ k)).1) D :=
    ⟨hweak.1, fun φ hφ => (hweak.2 φ hφ).comp (hφ_strict.comp hψ_strict).tendsto_atTop⟩
  have ht1 := tendsto_costParam_of_weakL2Tendsto hP hKmin hDmax hT hadm hℓ hψ_tend
    (fun k => hDs (φθ (ψ k)).1) hweak_sub
  have hD : D ∈ admissibleDoses T Dmax :=
    mem_admissibleDoses_of_weakL2Tendsto hT hDmax hDs hweak
  have ht2 := tendsto_costParam_of_weakL2Tendsto hP hKmin hDmax hT hadm hℓ hψ_tend
    (fun _ => hD) ⟨hD.1, fun _ _ => tendsto_const_nhds⟩
  have hdiff : Tendsto (fun k =>
      |costParam P Dmax T ℓ (φθ (ψ k)).2 (Ds (φθ (ψ k)).1) -
        costParam P Dmax T ℓ (φθ (ψ k)).2 D|) atTop (𝓝 0) := by
    simpa using (ht1.sub ht2).abs
  have hge := ge_of_tendsto hdiff (Eventually.of_forall fun k => (hφ_bad (ψ k)).le)
  linarith

/-- Continuity of `ensembleCost` under joint weak-∗ convergence `μₖ → μ` in `ProbabilityMeasure Θ`
and weak `L²(0, T)` convergence `Dₖ ⇀ D` of admissible doses. -/
private lemma tendsto_ensembleCost_of_weakL2Tendsto {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {μ : ProbabilityMeasure Θ} {μs : ℕ → ProbabilityMeasure Θ}
    (hμ : Tendsto μs atTop (𝓝 μ))
    {Ds : ℕ → ℝ → ℝ} {D : ℝ → ℝ} (hDs : ∀ k, Ds k ∈ admissibleDoses T Dmax)
    (hweak : WeakL2Tendsto T Ds D) :
    Tendsto (fun k => ensembleCost (μs k : Measure Θ) P Dmax T ℓ (Ds k)) atTop
      (𝓝 (ensembleCost (μ : Measure Θ) P Dmax T ℓ D)) := by
  have hD : D ∈ admissibleDoses T Dmax :=
    mem_admissibleDoses_of_weakL2Tendsto hT hDmax hDs hweak
  let fD : BoundedContinuousFunction Θ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun θ => costParam P Dmax T ℓ θ D,
      continuous_costParam hP hKmin hDmax hT hadm hℓ hD⟩
  have hμ_tend : Tendsto (fun k => ∫ θ, costParam P Dmax T ℓ θ D ∂(μs k : Measure Θ)) atTop
      (𝓝 (∫ θ, costParam P Dmax T ℓ θ D ∂(μ : Measure Θ))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ fD
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := uniform_tendsto_costParam_of_weakL2Tendsto hP hKmin hDmax hT hadm hℓ
    hDs hweak (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hμ_tend (ε / 3) (by linarith)
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  have hk₁ : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : N₂ ≤ k := (le_max_right _ _).trans hk
  have hint_k : Integrable (fun θ => costParam P Dmax T ℓ θ (Ds k)) (μs k : Measure Θ) :=
    (BoundedContinuousFunction.mkOfCompact ⟨fun θ => costParam P Dmax T ℓ θ (Ds k),
      continuous_costParam hP hKmin hDmax hT hadm hℓ (hDs k)⟩).integrable (μ := (μs k : Measure Θ))
  have hint_D : Integrable (fun θ => costParam P Dmax T ℓ θ D) (μs k : Measure Θ) :=
    fD.integrable (μ := (μs k : Measure Θ))
  have hterm1 : |∫ θ, costParam P Dmax T ℓ θ (Ds k) ∂(μs k : Measure Θ) -
      ∫ θ, costParam P Dmax T ℓ θ D ∂(μs k : Measure Θ)| ≤ ε / 3 := by
    rw [← integral_sub hint_k hint_D]
    calc |∫ θ, (costParam P Dmax T ℓ θ (Ds k) - costParam P Dmax T ℓ θ D) ∂(μs k : Measure Θ)|
        ≤ ∫ θ, |costParam P Dmax T ℓ θ (Ds k) - costParam P Dmax T ℓ θ D| ∂(μs k : Measure Θ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _θ, (ε / 3) ∂(μs k : Measure Θ) :=
          integral_mono (hint_k.sub hint_D).abs (integrable_const _) fun θ => hN₁ k hk₁ θ
      _ = ε / 3 := by simp
  have hterm2 : |∫ θ, costParam P Dmax T ℓ θ D ∂(μs k : Measure Θ) -
      ∫ θ, costParam P Dmax T ℓ θ D ∂(μ : Measure Θ)| < ε / 3 := by
    simpa [Real.dist_eq] using hN₂ k hk₂
  rw [Real.dist_eq]
  change |∫ θ, costParam P Dmax T ℓ θ (Ds k) ∂(μs k : Measure Θ) -
    ∫ θ, costParam P Dmax T ℓ θ D ∂(μ : Measure Θ)| < ε
  calc |∫ θ, costParam P Dmax T ℓ θ (Ds k) ∂(μs k : Measure Θ) -
        ∫ θ, costParam P Dmax T ℓ θ D ∂(μ : Measure Θ)|
      = |(∫ θ, costParam P Dmax T ℓ θ (Ds k) ∂(μs k : Measure Θ) -
            ∫ θ, costParam P Dmax T ℓ θ D ∂(μs k : Measure Θ)) +
          (∫ θ, costParam P Dmax T ℓ θ D ∂(μs k : Measure Θ) -
            ∫ θ, costParam P Dmax T ℓ θ D ∂(μ : Measure Θ))| := by ring_nf
    _ ≤ |∫ θ, costParam P Dmax T ℓ θ (Ds k) ∂(μs k : Measure Θ) -
          ∫ θ, costParam P Dmax T ℓ θ D ∂(μs k : Measure Θ)| +
        |∫ θ, costParam P Dmax T ℓ θ D ∂(μs k : Measure Θ) -
          ∫ θ, costParam P Dmax T ℓ θ D ∂(μ : Measure Θ)| := abs_add_le _ _
    _ < ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hterm1 hterm2
    _ < ε := by linarith

private lemma ensembleCost_nonneg {n : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) (P : Θ → Params n) (Dmax T : ℝ) (hT : 0 ≤ T)
    {ℓ : ℝ → ℝ} (hℓ0 : ∀ x, 0 ≤ ℓ x) (D : ℝ → ℝ) :
    0 ≤ ensembleCost μ P Dmax T ℓ D := by
  refine integral_nonneg fun θ => ?_
  exact intervalIntegral.integral_nonneg hT fun t _ => hℓ0 _

end ODEAndContinuity

@[expose] public section

/-- **Existence of an ensemble-optimal dose** (Scagliotti et al., Theorem 2.2, first part). Let
`Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a probability measure on `Θ`.
Let `P : Θ → Params n` be a continuous family (`IsContinuousFamily`) of parameter vectors that are
admissible (`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let
`D_max > 0`, `T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Then the averaged ensemble cost
`𝒥` (`ensembleCost`) has a minimiser on the admissible doses `𝒰` (`admissibleDoses`).

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Theorem 2.2. -/
theorem exists_isMinOn_ensembleCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ) :
    ∃ D ∈ admissibleDoses T Dmax,
      IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) D := by
  let J := ensembleCost (μ : Measure Θ) P Dmax T ℓ
  have h0_adm : (fun _ : ℝ => (0 : ℝ)) ∈ admissibleDoses T Dmax :=
    ⟨memLp_const 0, Eventually.of_forall fun _ => ⟨le_rfl, hDmax.le⟩⟩
  have hS_ne : (J '' admissibleDoses T Dmax).Nonempty := ⟨J 0, 0, h0_adm, rfl⟩
  have hS_bdd : BddBelow (J '' admissibleDoses T Dmax) :=
    ⟨0, fun _ ⟨D, _, hD⟩ => hD ▸ ensembleCost_nonneg _ P Dmax T hT.le hℓ0 D⟩
  let m := sInf (J '' admissibleDoses T Dmax)
  -- Pick a minimizing sequence `Ds k ∈ admissibleDoses T Dmax` with `J (Ds k) < m + 1 / (k + 1)`.
  have hex : ∀ k : ℕ, ∃ D ∈ admissibleDoses T Dmax, J D < m + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : m < m + 1 / ((k : ℝ) + 1) := lt_add_of_pos_right m (by positivity)
    obtain ⟨y, ⟨D, hD, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact ⟨D, hD, hy⟩
  choose Ds hDs_adm hDs_lt using hex
  have hDs_tend : Tendsto (fun k => J (Ds k)) atTop (𝓝 m) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun k => csInf_le hS_bdd ⟨Ds k, hDs_adm k, rfl⟩)
      (fun k => (hDs_lt k).le)
  obtain ⟨φ, D, hφ, hD_adm, hweak⟩ :=
    exists_subseq_weakL2Tendsto hT hDmax hDs_adm
  have hJ_tend := tendsto_ensembleCost_of_weakL2Tendsto hP hKmin hDmax hT hadm hℓ
    (μ := μ) (μs := fun _ => μ) tendsto_const_nhds (fun k => hDs_adm (φ k)) hweak
  have hJD : J D = m :=
    tendsto_nhds_unique hJ_tend (hDs_tend.comp hφ.tendsto_atTop)
  refine ⟨D, hD_adm, fun D' hD' => ?_⟩
  change J D ≤ J D'
  rw [hJD]
  exact csInf_le hS_bdd ⟨D', hD', rfl⟩

/-- **Γ-convergence of ensemble costs** (Scagliotti et al., Theorem 2.2, second part). Let `Θ`
be a compact metrizable space with its Borel σ-algebra, and let `P : Θ → Params n` be a
continuous family (`IsContinuousFamily`) of parameter vectors that are admissible
(`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let `D_max > 0`,
`T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Let probability measures `μₖ` converge
weakly-∗ to `μ` (convergence in `ProbabilityMeasure Θ`), and let each `D⋆ₖ` be an admissible dose
(`admissibleDoses`) that minimises the cost `𝒥ₖ` for `μₖ` (`ensembleCost`) over the admissible
doses. Then `𝒥ₖ(D⋆ₖ)` converges to the infimum of the cost `𝒥` for `μ` over the admissible doses,
and every weak `L²(0, T)` limit `D` of a subsequence of `(D⋆ₖ)` (`WeakL2Tendsto`) is an
admissible dose that minimises `𝒥`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Theorem 2.2. -/
theorem tendsto_ensembleCost_of_tendsto {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ)
    (μs : ℕ → ProbabilityMeasure Θ) (hμ : Tendsto μs atTop (𝓝 μ)) (Dstar : ℕ → ℝ → ℝ)
    (hDstar : ∀ k, Dstar k ∈ admissibleDoses T Dmax)
    (hmin : ∀ k, IsMinOn (ensembleCost (μs k : Measure Θ) P Dmax T ℓ)
      (admissibleDoses T Dmax) (Dstar k)) :
    Tendsto (fun k => ensembleCost (μs k : Measure Θ) P Dmax T ℓ (Dstar k)) atTop
        (𝓝 (sInf (ensembleCost (μ : Measure Θ) P Dmax T ℓ '' admissibleDoses T Dmax))) ∧
      ∀ (φ : ℕ → ℕ) (D : ℝ → ℝ), StrictMono φ → WeakL2Tendsto T (fun k => Dstar (φ k)) D →
        D ∈ admissibleDoses T Dmax ∧
          IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) D := by
  let J := ensembleCost (μ : Measure Θ) P Dmax T ℓ
  let Jk := fun k => ensembleCost (μs k : Measure Θ) P Dmax T ℓ
  have hpart2 : ∀ (φ : ℕ → ℕ) (D : ℝ → ℝ), StrictMono φ →
      WeakL2Tendsto T (fun k => Dstar (φ k)) D →
      D ∈ admissibleDoses T Dmax ∧ IsMinOn J (admissibleDoses T Dmax) D := by
    intro φ D hφ hweak
    have hD_adm : D ∈ admissibleDoses T Dmax :=
      mem_admissibleDoses_of_weakL2Tendsto hT hDmax (fun k => hDstar (φ k)) hweak
    refine ⟨hD_adm, fun D' hD' => ?_⟩
    have htL := tendsto_ensembleCost_of_weakL2Tendsto hP hKmin hDmax hT hadm hℓ
      (hμ.comp hφ.tendsto_atTop) (fun k => hDstar (φ k)) hweak
    have htR := tendsto_ensembleCost_of_weakL2Tendsto hP hKmin hDmax hT hadm hℓ
      (hμ.comp hφ.tendsto_atTop) (fun _ => hD') ⟨hD'.1, fun _ _ => tendsto_const_nhds⟩
    exact le_of_tendsto_of_tendsto htL htR (Eventually.of_forall fun k => hmin (φ k) hD')
  refine ⟨?_, hpart2⟩
  -- Prove convergence of optimal values by contradiction via subsequence extraction.
  let m := sInf (J '' admissibleDoses T Dmax)
  have hS_bdd : BddBelow (J '' admissibleDoses T Dmax) :=
    ⟨0, fun _ ⟨D, _, hD⟩ => hD ▸ ensembleCost_nonneg _ P Dmax T hT.le hℓ0 D⟩
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hbad⟩ := hnot
  let φ : ℕ → ℕ := Nat.rec (hbad 0).choose (fun _ prev => (hbad (prev + 1)).choose)
  have hφ_strict : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k => Nat.lt_of_succ_le (hbad (φ k + 1)).choose_spec.1
  have hφ_bad : ∀ k, ε ≤ dist (Jk (φ k) (Dstar (φ k))) m := fun k => by
    cases k with
    | zero => exact (hbad 0).choose_spec.2
    | succ k => exact (hbad (φ k + 1)).choose_spec.2
  obtain ⟨ψ, D, hψ, _, hweak⟩ :=
    exists_subseq_weakL2Tendsto hT hDmax (fun k => hDstar (φ k))
  have ⟨hD_adm, hD_min⟩ := hpart2 (φ ∘ ψ) D (hφ_strict.comp hψ) hweak
  have hJD_eq_m : J D = m := by
    apply le_antisymm
    · exact le_csInf ⟨J D, D, hD_adm, rfl⟩ fun y ⟨D', hD', hy⟩ => hy ▸ hD_min hD'
    · exact csInf_le hS_bdd ⟨D, hD_adm, rfl⟩
  have htend := tendsto_ensembleCost_of_weakL2Tendsto hP hKmin hDmax hT hadm hℓ
    (hμ.comp (hφ_strict.comp hψ).tendsto_atTop) (fun k => hDstar (φ (ψ k))) hweak
  change Tendsto _ atTop (𝓝 (J D)) at htend
  rw [hJD_eq_m] at htend
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htend ε hε
  exact not_lt_of_ge (hφ_bad (ψ K)) (hK K le_rfl)

end

section AdjointAndDifferentiability

/-- Explicit Fréchet derivative of `y ↦ field Dmax p y d` at `x`. -/
private noncomputable def fieldDeriv {n : ℕ} (Dmax : ℝ) (p : Params n)
    (x : Fin n → ℝ) (d : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h i =>
        p.r i * (1 - total x / p.K) * h i - (p.r i / p.K) * x i * total h -
          p.dT i * h i + (∑ j, p.A i j * h j) +
        d * (-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * h i) +
          p.r i * (total h / p.K) * (2 * p.dI i / Dmax) * x i +
          ∑ j, p.AI i j / Dmax * h j)
      map_add' := fun h₁ h₂ => by
        funext i
        have htot : total (h₁ + h₂) = total h₁ + total h₂ := by
          simp [total, Finset.sum_add_distrib]
        have hsA : ∑ j, p.A i j * (h₁ + h₂) j =
            (∑ j, p.A i j * h₁ j) + ∑ j, p.A i j * h₂ j := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by
            simp only [Pi.add_apply]; ring
        have hsAI : ∑ j, p.AI i j / Dmax * (h₁ + h₂) j =
            (∑ j, p.AI i j / Dmax * h₁ j) + ∑ j, p.AI i j / Dmax * h₂ j := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by
            simp only [Pi.add_apply]; ring
        rw [htot, hsA, hsAI]; simp only [Pi.add_apply]; ring
      map_smul' := fun c h => by
        funext i
        have htot : total (c • h) = c * total h := by
          simp [total, Finset.mul_sum]
        have hsA : ∑ j, p.A i j * (c • h) j = c * ∑ j, p.A i j * h j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
            simp only [Pi.smul_apply, smul_eq_mul]; ring
        have hsAI : ∑ j, p.AI i j / Dmax * (c • h) j = c * ∑ j, p.AI i j / Dmax * h j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by
            simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [htot, hsA, hsAI]; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }

/-- Exact algebraic remainder for `field Dmax p (x + h) d - field Dmax p x d - fieldDeriv ... h`. -/
private lemma field_sub_fieldDeriv {n : ℕ} (Dmax : ℝ) (p : Params n)
    (x h : Fin n → ℝ) (d : ℝ) (i : Fin n) :
    field Dmax p (x + h) d i - field Dmax p x d i - fieldDeriv Dmax p x d h i =
      (-(p.r i / p.K) + d * (p.r i / p.K) * (2 * p.dI i / Dmax)) * total h * h i := by
  have htot : total (x + h) = total x + total h := by
    simp [total, Finset.sum_add_distrib]
  have hsA : ∑ j, p.A i j * (x + h) j = (∑ j, p.A i j * x j) + ∑ j, p.A i j * h j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply]; ring
  have hsAI : ∑ j, p.AI i j / Dmax * (x + h) j =
      (∑ j, p.AI i j / Dmax * x j) + ∑ j, p.AI i j / Dmax * h j := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => by
      simp only [Pi.add_apply]; ring
  simp only [field, drift, controlField, fieldDeriv, LinearMap.coe_toContinuousLinearMap',
    LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsA' : ∑ j, p.A i j * (x j + h j) = (∑ j, p.A i j * x j) + ∑ j, p.A i j * h j := by
    simpa only [Pi.add_apply] using hsA
  have hsAI' : ∑ j, p.AI i j / Dmax * (x j + h j) =
      (∑ j, p.AI i j / Dmax * x j) + ∑ j, p.AI i j / Dmax * h j := by
    simpa only [Pi.add_apply] using hsAI
  have htot' : total (fun j => x j + h j) = total x + total h := by
    simp [total, Finset.sum_add_distrib]
  rw [htot, hsA', hsAI']; ring

/-- `fieldDeriv Dmax p x d` is the exact Fréchet derivative of `y ↦ field Dmax p y d` at `x`. -/
private lemma hasFDerivAt_field {n : ℕ} (Dmax : ℝ) (p : Params n)
    (x : Fin n → ℝ) (d : ℝ) :
    HasFDerivAt (fun y => field Dmax p y d) (fieldDeriv Dmax p x d) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  let C : ℝ := ∑ i : Fin n,
    (|-(p.r i / p.K) + d * (p.r i / p.K) * (2 * p.dI i / Dmax)| * (n : ℝ))
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ => by positivity
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (C + 1), by positivity, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hbound : ‖field Dmax p (x + h) d - field Dmax p x d - fieldDeriv Dmax p x d h‖ ≤
      C * ‖h‖ * ‖h‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, field_sub_fieldDeriv, abs_mul, abs_mul]
    have hcoeff : |-(p.r i / p.K) + d * (p.r i / p.K) * (2 * p.dI i / Dmax)| * (n : ℝ) ≤ C :=
      Finset.single_le_sum
        (f := fun k => |-(p.r k / p.K) + d * (p.r k / p.K) * (2 * p.dI k / Dmax)| * (n : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ i)
    have htot := abs_total_le h
    have hhi : |h i| ≤ ‖h‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm h i
    calc |-(p.r i / p.K) + d * (p.r i / p.K) * (2 * p.dI i / Dmax)| * |total h| * |h i|
        ≤ |-(p.r i / p.K) + d * (p.r i / p.K) * (2 * p.dI i / Dmax)| * ((n : ℝ) * ‖h‖) * ‖h‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left htot (abs_nonneg _)) hhi (abs_nonneg _)
            (by positivity)
      _ = (|-(p.r i / p.K) + d * (p.r i / p.K) * (2 * p.dI i / Dmax)| * (n : ℝ)) * ‖h‖ * ‖h‖ := by
          ring
      _ ≤ C * ‖h‖ * ‖h‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
            (norm_nonneg _)
  have hC_lt : C * ‖h‖ ≤ c := by
    calc C * ‖h‖ ≤ C * (c / (C + 1)) := mul_le_mul_of_nonneg_left hh.le hC_nn
      _ ≤ (C + 1) * (c / (C + 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = c := mul_div_cancel₀ c (by positivity)
  exact hbound.trans (mul_le_mul_of_nonneg_right hC_lt (norm_nonneg _))

private lemma fderiv_field_eq {n : ℕ} (Dmax : ℝ) (p : Params n)
    (x : Fin n → ℝ) (d : ℝ) :
    fderiv ℝ (fun y => field Dmax p y d) x = fieldDeriv Dmax p x d :=
  (hasFDerivAt_field Dmax p x d).fderiv

/-- Uniform quadratic Taylor remainder bound for `field Dmax p`. -/
private lemma norm_field_taylor_rem {n : ℕ} {Dmax Kmin B : ℝ}
    (hDmax : 0 < Dmax) (hKmin : 0 < Kmin) (hB : 1 ≤ B) {p : Params n}
    (hr : ∀ i, |p.r i| ≤ B) (hdI : ∀ i, |p.dI i| ≤ B) (hK : Kmin ≤ p.K)
    (x h : Fin n → ℝ) (d : ℝ) :
    ‖field Dmax p (x + h) d - field Dmax p x d - fieldDeriv Dmax p x d h‖ ≤
      ((n : ℝ) * (B / Kmin) * (1 + 2 * B / Dmax)) * (1 + |d|) * ‖h‖ ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, field_sub_fieldDeriv, abs_mul, abs_mul]
  have hK_pos : 0 < p.K := lt_of_lt_of_le hKmin hK
  have hrK : |p.r i / p.K| ≤ B / Kmin := by
    rw [abs_div, abs_of_pos hK_pos]
    exact div_le_div₀ (by positivity) (hr i) hKmin hK
  have hdI_le : |2 * p.dI i / Dmax| ≤ 2 * B / Dmax := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hDmax]
    exact div_le_div_of_nonneg_right (by linarith [hdI i]) hDmax.le
  have hcoeff : |-(p.r i / p.K) + d * (p.r i / p.K) * (2 * p.dI i / Dmax)| ≤
      (B / Kmin) * (1 + 2 * B / Dmax) * (1 + |d|) := by
    calc |-(p.r i / p.K) + d * (p.r i / p.K) * (2 * p.dI i / Dmax)|
        ≤ |-(p.r i / p.K)| + |d * (p.r i / p.K) * (2 * p.dI i / Dmax)| := abs_add_le _ _
      _ = |p.r i / p.K| + |d| * |p.r i / p.K| * |2 * p.dI i / Dmax| := by
          rw [abs_neg, abs_mul, abs_mul]
      _ ≤ (B / Kmin) + |d| * (B / Kmin) * (2 * B / Dmax) :=
          add_le_add hrK (mul_le_mul (mul_le_mul_of_nonneg_left hrK (abs_nonneg _)) hdI_le
            (abs_nonneg _) (by positivity))
      _ ≤ (B / Kmin) * (1 + 2 * B / Dmax) * (1 + |d|) := by
          have h1 : 0 ≤ B / Kmin := by positivity
          have h2 : 0 ≤ 2 * B / Dmax := by positivity
          nlinarith [abs_nonneg d]
  have htot := abs_total_le h
  have hhi : |h i| ≤ ‖h‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm h i
  calc |-(p.r i / p.K) + d * (p.r i / p.K) * (2 * p.dI i / Dmax)| * |total h| * |h i|
      ≤ ((B / Kmin) * (1 + 2 * B / Dmax) * (1 + |d|)) * ((n : ℝ) * ‖h‖) * ‖h‖ :=
        mul_le_mul (mul_le_mul hcoeff htot (abs_nonneg _) (by positivity)) hhi (abs_nonneg _)
          (by positivity)
    _ = ((n : ℝ) * (B / Kmin) * (1 + 2 * B / Dmax)) * (1 + |d|) * ‖h‖ ^ 2 := by ring

/-- Uniform operator-norm bound for `fieldDeriv Dmax p x d` on `{‖x‖ ≤ R}`. -/
private lemma norm_fieldDeriv_le {n : ℕ} {Dmax Kmin B R : ℝ}
    (hDmax : 0 < Dmax) (hKmin : 0 < Kmin) (hB : 1 ≤ B) (hR : 1 ≤ R) {p : Params n}
    (hr : ∀ i, |p.r i| ≤ B) (hdI : ∀ i, |p.dI i| ≤ B) (hdT : ∀ i, |p.dT i| ≤ B)
    (hA : ∀ i j, |p.A i j| ≤ B) (hAI : ∀ i j, |p.AI i j| ≤ B) (hK : Kmin ≤ p.K)
    {x : Fin n → ℝ} (hx : ‖x‖ ≤ R) (d : ℝ) (h : Fin n → ℝ) :
    ‖fieldDeriv Dmax p x d h‖ ≤
      (B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) + B +
        (n : ℝ) * B * (1 + 1 / Dmax)) * (1 + |d|) * ‖h‖ := by
  let L : ℝ := B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) + B +
    (n : ℝ) * B * (1 + 1 / Dmax)
  have hL_nn : 0 ≤ L := by positivity
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  simp only [fieldDeriv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  have hK_pos : 0 < p.K := lt_of_lt_of_le hKmin hK
  have h1K : |1 - total x / p.K| ≤ 1 + (n : ℝ) * R / Kmin := by
    have htot : |total x| ≤ (n : ℝ) * R :=
      (abs_total_le x).trans (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _))
    calc |1 - total x / p.K| ≤ |1| + |total x / p.K| := abs_sub _ _
      _ = 1 + |total x| / p.K := by rw [abs_one, abs_div, abs_of_pos hK_pos]
      _ ≤ 1 + (n : ℝ) * R / Kmin := add_le_add le_rfl (div_le_div₀ (by positivity) htot hKmin hK)
  have hrK : |p.r i / p.K| ≤ B / Kmin := by
    rw [abs_div, abs_of_pos hK_pos]; exact div_le_div₀ (by positivity) (hr i) hKmin hK
  have hdI_le : |2 * p.dI i / Dmax| ≤ 2 * B / Dmax := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hDmax]
    exact div_le_div_of_nonneg_right (by linarith [hdI i]) hDmax.le
  have hxi : |x i| ≤ R := by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm x i).trans hx
  have hhi : |h i| ≤ ‖h‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm h i
  have htot_h : |total h| ≤ (n : ℝ) * ‖h‖ := abs_total_le h
  have hsumA : |∑ j, p.A i j * h j| ≤ (n : ℝ) * B * ‖h‖ := by
    calc |∑ j, p.A i j * h j| ≤ ∑ j, |p.A i j * h j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |p.A i j| * |h j| := by simp_rw [abs_mul]
      _ ≤ ∑ _j : Fin n, B * ‖h‖ := Finset.sum_le_sum fun j _ =>
          mul_le_mul (hA i j) (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm h j)
            (abs_nonneg _) (by positivity)
      _ = (n : ℝ) * B * ‖h‖ := by simp [mul_assoc]
  have hsumAI : |∑ j, p.AI i j / Dmax * h j| ≤ (n : ℝ) * B * (1 / Dmax) * ‖h‖ := by
    calc |∑ j, p.AI i j / Dmax * h j|
        ≤ ∑ j, |p.AI i j / Dmax * h j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |p.AI i j| / Dmax * |h j| := by
          simp_rw [abs_mul, abs_div, abs_of_pos hDmax]
      _ ≤ ∑ _j : Fin n, (B / Dmax) * ‖h‖ := Finset.sum_le_sum fun j _ =>
          mul_le_mul (div_le_div_of_nonneg_right (hAI i j) hDmax.le)
            (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm h j) (abs_nonneg _) (by positivity)
      _ = (n : ℝ) * B * (1 / Dmax) * ‖h‖ := by simp; ring
  have hpart0 : |p.r i * (1 - total x / p.K) * h i - (p.r i / p.K) * x i * total h -
      p.dT i * h i + ∑ j, p.A i j * h j| ≤ L * ‖h‖ := by
    have h1 : |p.r i * (1 - total x / p.K) * h i| ≤ B * (1 + (n : ℝ) * R / Kmin) * ‖h‖ := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (hr i) h1K (abs_nonneg _) (by positivity)) hhi
        (abs_nonneg _) (by positivity)
    have h2 : |(p.r i / p.K) * x i * total h| ≤ B * ((n : ℝ) * R / Kmin) * ‖h‖ := by
      rw [abs_mul, abs_mul]
      have := mul_le_mul (mul_le_mul hrK hxi (abs_nonneg _) (by positivity)) htot_h
        (abs_nonneg _) (by positivity)
      linarith [show B / Kmin * R * ((n : ℝ) * ‖h‖) = B * ((n : ℝ) * R / Kmin) * ‖h‖ by ring]
    have h3 : |p.dT i * h i| ≤ B * ‖h‖ := by
      rw [abs_mul]; exact mul_le_mul (hdT i) hhi (abs_nonneg _) (by positivity)
    have htri : |p.r i * (1 - total x / p.K) * h i - (p.r i / p.K) * x i * total h -
        p.dT i * h i + ∑ j, p.A i j * h j| ≤
        |p.r i * (1 - total x / p.K) * h i| + |(p.r i / p.K) * x i * total h| +
        |p.dT i * h i| + |∑ j, p.A i j * h j| :=
      (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))
        le_rfl)
    have hleL : B * (1 + (n : ℝ) * R / Kmin) + B * ((n : ℝ) * R / Kmin) + B + (n : ℝ) * B ≤ L := by
      dsimp only [L]
      have h1 : 0 ≤ B * (1 + 2 * (n : ℝ) * R / Kmin) * (2 * B / Dmax) := by positivity
      have h2 : 0 ≤ (n : ℝ) * B * (1 / Dmax) := by positivity
      have h3 : B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) + B +
          (n : ℝ) * B * (1 + 1 / Dmax) =
          (B * (1 + (n : ℝ) * R / Kmin) + B * ((n : ℝ) * R / Kmin) + B + (n : ℝ) * B) +
          B * (1 + 2 * (n : ℝ) * R / Kmin) * (2 * B / Dmax) + (n : ℝ) * B * (1 / Dmax) := by ring
      linarith
    calc |p.r i * (1 - total x / p.K) * h i - (p.r i / p.K) * x i * total h -
            p.dT i * h i + ∑ j, p.A i j * h j|
        ≤ (B * (1 + (n : ℝ) * R / Kmin) + B * ((n : ℝ) * R / Kmin) + B + (n : ℝ) * B) * ‖h‖ := by
          linarith
      _ ≤ L * ‖h‖ := mul_le_mul_of_nonneg_right hleL (norm_nonneg _)
  have hpart1 : |-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * h i) +
      p.r i * (total h / p.K) * (2 * p.dI i / Dmax) * x i +
      ∑ j, p.AI i j / Dmax * h j| ≤ L * ‖h‖ := by
    have h1 : |-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * h i)| ≤
        B * (1 + (n : ℝ) * R / Kmin) * (2 * B / Dmax) * ‖h‖ := by
      rw [abs_neg, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (mul_le_mul (hr i) h1K (abs_nonneg _) (by positivity))
        hdI_le (abs_nonneg _) (by positivity)) hhi (abs_nonneg _) (by positivity)
    have h2 : |p.r i * (total h / p.K) * (2 * p.dI i / Dmax) * x i| ≤
        B * ((n : ℝ) * R / Kmin) * (2 * B / Dmax) * ‖h‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hK_pos]
      have htk : |total h| / p.K ≤ (n : ℝ) * ‖h‖ / Kmin :=
        div_le_div₀ (by positivity) htot_h hKmin hK
      have := mul_le_mul (mul_le_mul (mul_le_mul (hr i) htk (by positivity) (by positivity))
        hdI_le (abs_nonneg _) (by positivity)) hxi (abs_nonneg _) (by positivity)
      linarith [show B * ((n : ℝ) * ‖h‖ / Kmin) * (2 * B / Dmax) * R =
        B * ((n : ℝ) * R / Kmin) * (2 * B / Dmax) * ‖h‖ by ring]
    have htri : |-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * h i) +
        p.r i * (total h / p.K) * (2 * p.dI i / Dmax) * x i +
        ∑ j, p.AI i j / Dmax * h j| ≤
        |-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * h i)| +
        |p.r i * (total h / p.K) * (2 * p.dI i / Dmax) * x i| +
        |∑ j, p.AI i j / Dmax * h j| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hleL : B * (1 + (n : ℝ) * R / Kmin) * (2 * B / Dmax) +
        B * ((n : ℝ) * R / Kmin) * (2 * B / Dmax) + (n : ℝ) * B * (1 / Dmax) ≤ L := by
      dsimp only [L]
      have h1 : 0 ≤ B * (1 + 2 * (n : ℝ) * R / Kmin) := by positivity
      have h2 : 0 ≤ (n : ℝ) * B := by positivity
      have h3 : B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) + B +
          (n : ℝ) * B * (1 + 1 / Dmax) =
          (B * (1 + (n : ℝ) * R / Kmin) * (2 * B / Dmax) +
            B * ((n : ℝ) * R / Kmin) * (2 * B / Dmax) + (n : ℝ) * B * (1 / Dmax)) +
          B * (1 + 2 * (n : ℝ) * R / Kmin) + B + (n : ℝ) * B := by ring
      linarith
    calc |-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * h i) +
            p.r i * (total h / p.K) * (2 * p.dI i / Dmax) * x i +
            ∑ j, p.AI i j / Dmax * h j|
        ≤ (B * (1 + (n : ℝ) * R / Kmin) * (2 * B / Dmax) +
            B * ((n : ℝ) * R / Kmin) * (2 * B / Dmax) + (n : ℝ) * B * (1 / Dmax)) * ‖h‖ := by
          linarith
      _ ≤ L * ‖h‖ := mul_le_mul_of_nonneg_right hleL (norm_nonneg _)
  calc |p.r i * (1 - total x / p.K) * h i - (p.r i / p.K) * x i * total h -
          p.dT i * h i + (∑ j, p.A i j * h j) +
          d * (-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * h i) +
            p.r i * (total h / p.K) * (2 * p.dI i / Dmax) * x i +
            ∑ j, p.AI i j / Dmax * h j)|
      ≤ |p.r i * (1 - total x / p.K) * h i - (p.r i / p.K) * x i * total h -
            p.dT i * h i + ∑ j, p.A i j * h j| +
        |d| * |-(p.r i * (1 - total x / p.K) * (2 * p.dI i / Dmax) * h i) +
            p.r i * (total h / p.K) * (2 * p.dI i / Dmax) * x i +
            ∑ j, p.AI i j / Dmax * h j| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ L * ‖h‖ + |d| * (L * ‖h‖) :=
        add_le_add hpart0 (mul_le_mul_of_nonneg_left hpart1 (abs_nonneg _))
    _ = L * (1 + |d|) * ‖h‖ := by ring

/-- Triangular Fubini integration-by-parts identity on `[0, T]`:
`∫₀ᵀ f(t) (∫₀ᵗ h(s) ds) dt = ∫₀ᵀ (∫ₛᵀ f(t) dt) h(s) ds`. -/
private lemma integral_fubini_triangle {T : ℝ} (hT : 0 ≤ T) {f h : ℝ → ℝ}
    (hf : IntegrableOn f (Icc 0 T)) (hh : IntegrableOn h (Icc 0 T)) :
    ∫ t in (0 : ℝ)..T, f t * (∫ s in (0 : ℝ)..t, h s) =
      ∫ s in (0 : ℝ)..T, (∫ t in s..T, f t) * h s := by
  let μ := volume.restrict (Icc (0 : ℝ) T)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  let K : ℝ × ℝ → ℝ := S.indicator (fun p => f p.1 * h p.2)
  have hprod : Integrable (fun p : ℝ × ℝ => f p.1 * h p.2) (μ.prod μ) :=
    hf.mul_prod hh
  have hK : Integrable K (μ.prod μ) := hprod.indicator hS
  have hswap := integral_integral_swap (f := fun t s => K (t, s)) hK
  have hlhs : ∫ t, ∫ s, K (t, s) ∂μ ∂μ =
      ∫ t in (0 : ℝ)..T, f t * (∫ s in (0 : ℝ)..t, h s) := by
    rw [intervalIntegral.integral_of_le hT, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    have hinner : ∫ s in Icc 0 T, K (t, s) = ∫ s in Icc 0 t, f t * h s := by
      have hcongr : EqOn (fun s => K (t, s)) ((Icc 0 t).indicator (fun s => f t * h s)) (Icc 0 T) :=
        fun s hs => by
          by_cases hst : s ≤ t
          · simp [K, S, hst, hs.1]
          · simp [K, S, hst]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr,
        setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_self_of_subset_right (Icc_subset_Icc le_rfl ht.2)]
    rw [show ∫ s, K (t, s) ∂μ = ∫ s in Icc 0 T, K (t, s) from rfl, hinner,
      integral_const_mul, intervalIntegral.integral_of_le ht.1, setIntegral_congr_set Ioc_ae_eq_Icc]
  have hrhs : ∫ s, ∫ t, K (t, s) ∂μ ∂μ =
      ∫ s in (0 : ℝ)..T, (∫ t in s..T, f t) * h s := by
    rw [intervalIntegral.integral_of_le hT, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
    have hinner : ∫ t in Icc 0 T, K (t, s) = ∫ t in Icc s T, f t * h s := by
      have hcongr : EqOn (fun t => K (t, s)) ((Icc s T).indicator (fun t => f t * h s)) (Icc 0 T) :=
        fun t ht => by
          by_cases hst : s ≤ t
          · simp [K, S, hst, ht.2]
          · simp [K, S, hst]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr,
        setIntegral_indicator measurableSet_Icc,
        Set.inter_eq_self_of_subset_right (Icc_subset_Icc hs.1 le_rfl)]
    rw [show ∫ t, K (t, s) ∂μ = ∫ t in Icc 0 T, K (t, s) from rfl, hinner,
      integral_mul_const, intervalIntegral.integral_of_le hs.2, setIntegral_congr_set Ioc_ae_eq_Icc]
  linarith [hswap]

/-- Quadratic Taylor bound for a `C²` function `ℓ : ℝ → ℝ` on a compact interval `Icc A B`. -/
private lemma taylor_C2_bound {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (A B : ℝ) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ x ∈ Icc A B, ∀ y ∈ Icc A B,
      |ℓ y - ℓ x - deriv ℓ x * (y - x)| ≤ M₂ * (y - x) ^ 2 := by
  have hℓ_diff : Differentiable ℝ ℓ := hℓ.differentiable (by norm_num)
  have hℓ'_diff : Differentiable ℝ (deriv ℓ) := by
    have := hℓ.differentiable_iteratedDeriv 1 (by norm_num)
    simpa [iteratedDeriv_one] using this
  have hℓ''_cont : Continuous (deriv (deriv ℓ)) := by
    have := hℓ.continuous_iteratedDeriv 2 (by norm_num)
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using this
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hℓ''_cont.continuousOn (s := Icc A B))
  let M₂ : ℝ := max M₀ 0
  refine ⟨M₂, le_max_right _ _, fun x hx y hy => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  -- Apply MVT to `g(t) = ℓ t - ℓ x - deriv ℓ x * (t - x)` between `x` and `y`.
  let g : ℝ → ℝ := fun t => ℓ t - ℓ x - deriv ℓ x * (t - x)
  have hg_deriv : ∀ t, HasDerivAt g (deriv ℓ t - deriv ℓ x) t := fun t => by
    have h1 : HasDerivAt ℓ (deriv ℓ t) t := (hℓ_diff t).hasDerivAt
    have h2 : HasDerivAt (fun t => deriv ℓ x * (t - x)) (deriv ℓ x) t := by
      simpa using ((hasDerivAt_id t).sub_const x).const_mul (deriv ℓ x)
    exact (h1.sub_const (ℓ x)).sub h2
  have hlip : ∀ c ∈ Icc A B, |deriv ℓ c - deriv ℓ x| ≤ M₂ * |c - x| := fun c hc => by
    have hbound := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv ℓ) (C := M₂)
      (fun z _ => hℓ'_diff z) (fun z hz => (hM₀ z hz).trans (le_max_left _ _))
      (convex_Icc A B) hx hc
    simpa [Real.norm_eq_abs] using hbound
  have hsub_Icc : Icc (min x y) (max x y) ⊆ Icc A B := fun z hz =>
    ⟨(le_min hx.1 hy.1).trans hz.1, hz.2.trans (max_le hx.2 hy.2)⟩
  have hbound_g := Convex.norm_image_sub_le_of_norm_deriv_le (f := g) (C := M₂ * |y - x|)
    (fun z _ => (hg_deriv z).differentiableAt)
    (fun z hz => by
      rw [(hg_deriv z).deriv, Real.norm_eq_abs]
      have hzx : |z - x| ≤ |y - x| := by
        rcases le_total x y with hxy' | hxy'
        · rw [min_eq_left hxy', max_eq_right hxy'] at hz
          rw [abs_of_nonneg (sub_nonneg.mpr hz.1), abs_of_nonneg (sub_nonneg.mpr hxy')]
          linarith [hz.2]
        · rw [min_eq_right hxy', max_eq_left hxy'] at hz
          rw [abs_of_nonpos (sub_nonpos.mpr hz.2), abs_of_nonpos (sub_nonpos.mpr hxy')]
          linarith [hz.1]
      exact (hlip z (hsub_Icc hz)).trans (mul_le_mul_of_nonneg_left hzx (le_max_right _ _)))
    (convex_Icc (min x y) (max x y))
    ⟨min_le_left x y, le_max_left x y⟩ ⟨min_le_right x y, le_max_right x y⟩
  have hgx : g x = 0 := by simp [g]
  rw [hgx, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hbound_g
  calc |ℓ y - ℓ x - deriv ℓ x * (y - x)| = |g y| := rfl
    _ ≤ M₂ * |y - x| * |y - x| := hbound_g
    _ = M₂ * (y - x) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Any solution `g` of `IsAdjoint` is continuous on `[0, T]`. -/
private lemma isAdjoint_continuousOn {n : ℕ} {Dmax T : ℝ} (hT : 0 ≤ T) {p : Params n}
    {ℓ D : ℝ → ℝ} {X g : ℝ → Fin n → ℝ} (hg : IsAdjoint Dmax p T ℓ D X g) :
    ContinuousOn g (Icc 0 T) := by
  rw [continuousOn_pi]
  intro j
  have hi : IntervalIntegrable (fun s => adjointRHS Dmax p ℓ (X s) (D s) (g s) j) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hg j).1
  have h0T : (0 : ℝ) ∈ uIcc 0 T := by rw [uIcc_of_le hT]; exact ⟨le_rfl, hT⟩
  have hcont_int : ContinuousOn
      (fun t => ∫ s in (0 : ℝ)..t, adjointRHS Dmax p ℓ (X s) (D s) (g s) j) (Icc 0 T) := by
    simpa [uIcc_of_le hT] using
      (hi.absolutelyContinuousOnInterval_intervalIntegral h0T).continuousOn
  refine ((continuousOn_const
    (c := ∫ s in (0 : ℝ)..T, adjointRHS Dmax p ℓ (X s) (D s) (g s) j)).sub hcont_int).congr
    fun t ht => ?_
  rw [(hg j).2 t ht]
  have h1 : IntervalIntegrable (fun s => adjointRHS Dmax p ℓ (X s) (D s) (g s) j) volume 0 t :=
    hi.mono_set (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc le_rfl ht.2)
  have h2 : IntervalIntegrable (fun s => adjointRHS Dmax p ℓ (X s) (D s) (g s) j) volume t T :=
    hi.mono_set (by rw [uIcc_of_le ht.2, uIcc_of_le hT]; exact Icc_subset_Icc ht.1 le_rfl)
  dsimp only [Pi.sub_apply]
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

/-- Uniform bound on backward adjoint solutions `g θ t` across all `θ ∈ Θ` and `t ∈ [0, T]`. -/
private lemma adjoint_uniform_bound {n : ℕ} {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {D : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax)
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ D (trajectory Dmax (P θ) T D) (g θ)) :
    ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ θ : Θ, ∀ t ∈ Icc 0 T, ‖g θ t‖ ≤ Mg := by
  by_cases hne : Nonempty Θ
  · obtain ⟨θ₀⟩ := hne
    obtain ⟨B, hB, hB_all⟩ := exists_uniform_param_bound hP
    have hKmax : Kmin ≤ Kmax := (hadm θ₀).2.2.2.2.2.2.2.1.1.trans (hadm θ₀).2.2.2.2.2.2.2.1.2
    let R : ℝ := max Kmax 1
    have hR : 1 ≤ R := le_max_right _ _
    have hKmax_R : Kmax ≤ R := le_max_left _ _
    let L : ℝ := B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) + B +
      (n : ℝ) * B * (1 + 1 / Dmax)
    have hL_nn : 0 ≤ L := by positivity
    have hℓ'_cont : Continuous (deriv ℓ) := hℓ.continuous_deriv (by norm_num)
    obtain ⟨M₁₀, hM₁₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hℓ'_cont.continuousOn (s := Icc (-1) (Kmax + 1)))
    let M₁ : ℝ := max M₁₀ 0
    have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
    let Cg : ℝ := (n : ℝ) * L * (1 + Dmax)
    let Mg : ℝ := T * M₁ * Real.exp (Cg * T)
    refine ⟨Mg, by positivity, fun θ => ?_⟩
    -- Apply `gronwall_L1` to `V u = ‖g θ (T - u)‖`.
    have hg_cont : ContinuousOn (g θ) (Icc 0 T) := isAdjoint_continuousOn hT.le (hg θ)
    have hV_cont : ContinuousOn (fun u => ‖g θ (T - u)‖) (Icc 0 T) :=
      (hg_cont.comp (continuousOn_const.sub continuousOn_id)
        (fun u hu => by
          dsimp only [Pi.sub_apply, id_eq]
          exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)).norm
    have hX_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm θ) hD
    have hGron : ∀ u ∈ Icc 0 T, ‖g θ (T - u)‖ ≤
        T * M₁ + ∫ r in (0 : ℝ)..u, Cg * ‖g θ (T - r)‖ := by
      intro u hu
      have hpi_nn : 0 ≤ T * M₁ + ∫ r in (0 : ℝ)..u, Cg * ‖g θ (T - r)‖ := by
        have : 0 ≤ ∫ r in (0 : ℝ)..u, Cg * ‖g θ (T - r)‖ :=
          intervalIntegral.integral_nonneg hu.1 fun r _ => by positivity
        linarith [mul_nonneg hT.le hM₁_nn]
      rw [pi_norm_le_iff_of_nonneg hpi_nn]
      intro j
      rw [Real.norm_eq_abs, (hg θ j).2 (T - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun s => adjointRHS Dmax (P θ) ℓ (trajectory Dmax (P θ) T D s) (D s) (g θ s) j)
        (by linarith [hu.1] : T - u ≤ T)
      have hfull : IntervalIntegrable
          (fun s => adjointRHS Dmax (P θ) ℓ (trajectory Dmax (P θ) T D s) (D s) (g θ s) j)
          volume (T - u) T :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hg θ j).1).mono_set
          (by rw [uIcc_of_le (by linarith [hu.1] : T - u ≤ T), uIcc_of_le hT.le]
              exact Icc_subset_Icc (by linarith [hu.2]) le_rfl)
      have hrhs_s : IntervalIntegrable (fun s => M₁ + Cg * ‖g θ s‖) volume (T - u) T :=
        intervalIntegrable_const.add
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hu.1] : T - u ≤ T)).mpr
            ((continuousOn_const.mul
              (hg_cont.norm.mono (Icc_subset_Icc (by linarith [hu.2]) le_rfl))).integrableOn_Icc))
      have h2 : ∫ s in (T - u)..T,
            |adjointRHS Dmax (P θ) ℓ (trajectory Dmax (P θ) T D s) (D s) (g θ s) j| ≤
          ∫ s in (T - u)..T, (M₁ + Cg * ‖g θ s‖) := by
        refine intervalIntegral.integral_mono_ae_restrict (by linarith [hu.1] : T - u ≤ T)
          hfull.abs hrhs_s ?_
        have haeD : ∀ᵐ s ∂(volume.restrict (Icc (T - u) T)), D s ∈ Icc 0 Dmax :=
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (by linarith [hu.2]) le_rfl) hD.2
        filter_upwards [ae_restrict_mem measurableSet_Icc, haeD] with s hs hDs
        have hsT : s ∈ Icc 0 T := ⟨by linarith [hs.1, hu.2], hs.2⟩
        have hst := IsSolution.mapsTo_stateSet
          (lt_of_lt_of_le hKmin (hadm θ).2.2.2.2.2.2.2.1.1)
          (hadm θ).2.2.1 (hadm θ).2.2.2.1 (hadm θ).2.2.2.2.1
          hD.2 (initialState_mem_stateSet (hadm θ)) hX_sol s hsT
        have hX_le_R : ‖trajectory Dmax (P θ) T D s‖ ≤ R := by
          rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro i
          rw [Real.norm_eq_abs, abs_of_nonneg (hst.1 i)]
          exact ((Finset.single_le_sum (fun k _ => hst.1 k) (Finset.mem_univ i)).trans hst.2).trans
            ((hadm θ).2.2.2.2.2.2.2.1.2.trans hKmax_R)
        have htot_mem : total (trajectory Dmax (P θ) T D s) ∈ Icc (-1) (Kmax + 1) :=
          ⟨by have : 0 ≤ total (trajectory Dmax (P θ) T D s) :=
                Finset.sum_nonneg fun i _ => hst.1 i
              linarith,
            by linarith [hst.2, (hadm θ).2.2.2.2.2.2.2.1.2]⟩
        have hℓ'_le : |deriv ℓ (total (trajectory Dmax (P θ) T D s))| ≤ M₁ := by
          rw [← Real.norm_eq_abs]; exact (hM₁₀ _ htot_mem).trans (le_max_left _ _)
        have hBθ := hB_all θ
        have hdf_le : ∀ i,
            |fderiv ℝ (fun y => field Dmax (P θ) y (D s))
              (trajectory Dmax (P θ) T D s) (Pi.single j 1) i| ≤ L * (1 + Dmax) := by
          intro i
          rw [fderiv_field_eq, ← Real.norm_eq_abs]
          have h1 := (norm_le_pi_norm _ i).trans
            (norm_fieldDeriv_le hDmax hKmin hB hR hBθ.1 hBθ.2.1 hBθ.2.2.1 hBθ.2.2.2.1
              hBθ.2.2.2.2.1 (hadm θ).2.2.2.2.2.2.2.1.1 hX_le_R (D s) (Pi.single j 1))
          have hsing : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
            rw [pi_norm_le_iff_of_nonneg zero_le_one]
            intro k; by_cases hk : k = j <;> simp [hk]
          have hDabs : |D s| ≤ Dmax := by rw [abs_of_nonneg hDs.1]; exact hDs.2
          calc ‖fieldDeriv Dmax (P θ) (trajectory Dmax (P θ) T D s) (D s) (Pi.single j 1) i‖
              ≤ L * (1 + |D s|) * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ := h1
            _ ≤ L * (1 + Dmax) * 1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hL_nn) hsing
                  (norm_nonneg _) (by positivity)
            _ = L * (1 + Dmax) := mul_one _
        rw [adjointRHS]
        calc |deriv ℓ (total (trajectory Dmax (P θ) T D s)) +
                ∑ i, g θ s i *
                  fderiv ℝ (fun y => field Dmax (P θ) y (D s))
                    (trajectory Dmax (P θ) T D s) (Pi.single j 1) i|
            ≤ |deriv ℓ (total (trajectory Dmax (P θ) T D s))| +
              ∑ i, |g θ s i| *
                |fderiv ℝ (fun y => field Dmax (P θ) y (D s))
                  (trajectory Dmax (P θ) T D s) (Pi.single j 1) i| := by
              refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
              exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; exact le_rfl)
          _ ≤ M₁ + ∑ _i : Fin n, ‖g θ s‖ * (L * (1 + Dmax)) :=
              add_le_add hℓ'_le (Finset.sum_le_sum fun i _ =>
                mul_le_mul (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (g θ s) i)
                  (hdf_le i) (abs_nonneg _) (norm_nonneg _))
          _ = M₁ + Cg * ‖g θ s‖ := by simp [Cg]; ring
      have hcv : ∫ s in (T - u)..T, (M₁ + Cg * ‖g θ s‖) =
          ∫ r in (0 : ℝ)..u, (M₁ + Cg * ‖g θ (T - r)‖) := by
        have := intervalIntegral.integral_comp_sub_left (fun s => M₁ + Cg * ‖g θ s‖) T
          (a := 0) (b := u)
        simpa [sub_zero] using this.symm
      have h3 : ∫ r in (0 : ℝ)..u, (M₁ + Cg * ‖g θ (T - r)‖) =
          u * M₁ + ∫ r in (0 : ℝ)..u, Cg * ‖g θ (T - r)‖ := by
        rw [intervalIntegral.integral_add (f := fun _ => M₁) (g := fun r => Cg * ‖g θ (T - r)‖)
          intervalIntegrable_const
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
            ((continuousOn_const.mul
              (hV_cont.mono (Icc_subset_Icc le_rfl hu.2))).integrableOn_Icc))]
        simp [intervalIntegral.integral_const]
      have hu_le : u * M₁ ≤ T * M₁ := mul_le_mul_of_nonneg_right hu.2 hM₁_nn
      linarith [h1.trans h2]
    intro t ht
    have hu : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hgl := gronwall_L1 hT.le hV_cont
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ => by positivity) hGron (T - t) hu
    have hsub_eq : T - (T - t) = t := by ring
    have hW_eq : ∫ r in (0 : ℝ)..(T - t), Cg = Cg * (T - t) := by
      simp [intervalIntegral.integral_const]; ring
    rw [hsub_eq, hW_eq] at hgl
    exact hgl.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by positivity))) (by positivity))
  · refine ⟨0, le_rfl, fun θ => (hne ⟨θ⟩).elim⟩

/-- Uniform convergence of `fieldDeriv (P (θs k)) (Xk s) d` to `fieldDeriv (P θ) (X s) d`
when `θs → θ` and `Xk → X` uniformly on `[0, T]`. -/
private lemma tendsto_fieldDeriv_basis_uniform {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax R : ℝ} (hKmin : 0 < Kmin) (_hDmax : 0 < Dmax) (_hR : 1 ≤ R)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {θs : ℕ → Θ} {θ : Θ} (hθ : Tendsto θs atTop (𝓝 θ)) :
    ∀ ε > 0, ∃ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ x y : Fin n → ℝ,
      ‖x‖ ≤ R → ‖y‖ ≤ R → ‖x - y‖ ≤ δ → ∀ d : ℝ, ∀ i j : Fin n,
      |fieldDeriv Dmax (P (θs k)) x d (Pi.single j 1) i -
        fieldDeriv Dmax (P θ) y d (Pi.single j 1) i| ≤ ε * (1 + |d|) := by
  intro ε hε
  -- For fixed `i, j`, `fieldDeriv Dmax p x d (Pi.single j 1) i` is affine in `d` with
  -- coefficients continuous in `(p, x)`. Since `Θ` may not be compact here, we simply use
  -- `Tendsto` of `(P (θs k))` to `P θ` and compactness of `{‖x‖ ≤ R}`!
  -- Actually, direct continuity on the compact metric space `{x : Fin n → ℝ | ‖x‖ ≤ R}` is even
  -- simpler: for each `(i, j)`, `c₀(p, x)` and `c₁(p, x)` are continuous in `(θ', x)`.
  let c₀ : Θ → (Fin n → ℝ) → Fin n → Fin n → ℝ := fun θ' x i j =>
    (P θ').r i * (1 - total x / (P θ').K) * ((Pi.single j (1 : ℝ) : Fin n → ℝ) i) -
    ((P θ').r i / (P θ').K) * x i * total (Pi.single j (1 : ℝ)) -
    (P θ').dT i * ((Pi.single j (1 : ℝ) : Fin n → ℝ) i) +
      ∑ l, (P θ').A i l * ((Pi.single j (1 : ℝ) : Fin n → ℝ) l)
  let c₁ : Θ → (Fin n → ℝ) → Fin n → Fin n → ℝ := fun θ' x i j =>
    -((P θ').r i * (1 - total x / (P θ').K) * (2 * (P θ').dI i / Dmax) *
        ((Pi.single j (1 : ℝ) : Fin n → ℝ) i)) +
    (P θ').r i * (total (Pi.single j (1 : ℝ)) / (P θ').K) * (2 * (P θ').dI i / Dmax) * x i +
    ∑ l, (P θ').AI i l / Dmax * ((Pi.single j (1 : ℝ) : Fin n → ℝ) l)
  have hdecomp : ∀ θ' x d i j,
      fieldDeriv Dmax (P θ') x d (Pi.single j 1) i = c₀ θ' x i j + d * c₁ θ' x i j := by
    intro θ' x d i j
    simp [fieldDeriv, c₀, c₁]
  have hc₀_cont : ∀ i j, Continuous (fun q : Θ × (Fin n → ℝ) => c₀ q.1 q.2 i j) := by
    intro i j
    have hK_ne : ∀ q : Θ × (Fin n → ℝ), (P q.1).K ≠ 0 := fun q =>
      ne_of_gt (lt_of_lt_of_le hKmin (hadm q.1).2.2.2.2.2.2.2.1.1)
    have hr : Continuous (fun q : Θ × (Fin n → ℝ) => (P q.1).r i) :=
      ((continuous_apply i).comp hP.1).comp continuous_fst
    have hK : Continuous (fun q : Θ × (Fin n → ℝ) => (P q.1).K) := hP.2.1.comp continuous_fst
    have htot : Continuous (fun q : Θ × (Fin n → ℝ) => total q.2) :=
      (continuous_finset_sum' _ fun l _ => continuous_apply l).comp continuous_snd
    have hxi : Continuous (fun q : Θ × (Fin n → ℝ) => q.2 i) :=
      (continuous_apply i).comp continuous_snd
    have hdT : Continuous (fun q : Θ × (Fin n → ℝ) => (P q.1).dT i) :=
      ((continuous_apply i).comp hP.2.2.2.1).comp continuous_fst
    have hsumA : Continuous (fun q : Θ × (Fin n → ℝ) =>
        ∑ l, (P q.1).A i l * ((Pi.single j (1 : ℝ) : Fin n → ℝ) l)) := by
      refine continuous_finset_sum' _ fun l _ => ?_
      have hA : Continuous (fun q : Θ × (Fin n → ℝ) => (P q.1).A i l) :=
        ((continuous_apply l).comp ((continuous_apply i).comp hP.2.2.2.2.1)).comp continuous_fst
      exact hA.mul continuous_const
    exact (((hr.mul (continuous_const.sub (htot.div hK hK_ne))).mul continuous_const).sub
      (((hr.div hK hK_ne).mul hxi).mul continuous_const)).sub
      (hdT.mul continuous_const) |>.add hsumA
  have hc₁_cont : ∀ i j, Continuous (fun q : Θ × (Fin n → ℝ) => c₁ q.1 q.2 i j) := by
    intro i j
    have hK_ne : ∀ q : Θ × (Fin n → ℝ), (P q.1).K ≠ 0 := fun q =>
      ne_of_gt (lt_of_lt_of_le hKmin (hadm q.1).2.2.2.2.2.2.2.1.1)
    have hr : Continuous (fun q : Θ × (Fin n → ℝ) => (P q.1).r i) :=
      ((continuous_apply i).comp hP.1).comp continuous_fst
    have hK : Continuous (fun q : Θ × (Fin n → ℝ) => (P q.1).K) := hP.2.1.comp continuous_fst
    have hdI : Continuous (fun q : Θ × (Fin n → ℝ) => (P q.1).dI i) :=
      ((continuous_apply i).comp hP.2.2.1).comp continuous_fst
    have htot : Continuous (fun q : Θ × (Fin n → ℝ) => total q.2) :=
      (continuous_finset_sum' _ fun l _ => continuous_apply l).comp continuous_snd
    have hxi : Continuous (fun q : Θ × (Fin n → ℝ) => q.2 i) :=
      (continuous_apply i).comp continuous_snd
    have hsumAI : Continuous (fun q : Θ × (Fin n → ℝ) =>
        ∑ l, (P q.1).AI i l / Dmax * ((Pi.single j (1 : ℝ) : Fin n → ℝ) l)) := by
      refine continuous_finset_sum' _ fun l _ => ?_
      have hAI : Continuous (fun q : Θ × (Fin n → ℝ) => (P q.1).AI i l) :=
        ((continuous_apply l).comp ((continuous_apply i).comp hP.2.2.2.2.2.1)).comp continuous_fst
      exact (hAI.div_const Dmax).mul continuous_const
    exact (((hr.mul (continuous_const.sub (htot.div hK hK_ne))).mul
      ((continuous_const.mul hdI).div_const Dmax)).mul continuous_const).neg.add
      (((hr.mul (continuous_const.div hK hK_ne)).mul
        ((continuous_const.mul hdI).div_const Dmax)).mul hxi) |>.add hsumAI
  -- By contradiction using compactness of the closed ball `{x | ‖x‖ ≤ R}`!
  by_contra hnot
  push Not at hnot
  have hbad : ∀ m : ℕ, ∃ k ≥ m, ∃ x y : Fin n → ℝ, ‖x‖ ≤ R ∧ ‖y‖ ≤ R ∧
      ‖x - y‖ ≤ 1 / ((m : ℝ) + 1) ∧ ∃ d : ℝ, ∃ i j : Fin n,
      ε * (1 + |d|) < |fieldDeriv Dmax (P (θs k)) x d (Pi.single j 1) i -
        fieldDeriv Dmax (P θ) y d (Pi.single j 1) i| := by
    intro m
    obtain ⟨k, hk, x, y, hx, hy, hxy, d, i, j, hlt⟩ := hnot (1 / ((m : ℝ) + 1)) (by positivity) m
    exact ⟨k, hk, x, y, hx, hy, hxy, d, i, j, hlt⟩
  choose ks hks xs ys hxs hys hxy ds is js hlt using hbad
  have hball_compact : IsCompact (Metric.closedBall (0 : Fin n → ℝ) R) :=
    isCompact_closedBall 0 R
  have hxs_mem : ∀ m, xs m ∈ Metric.closedBall (0 : Fin n → ℝ) R := fun m => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hxs m
  obtain ⟨x₀, _, φ, hφ_strict, hφ_x⟩ := hball_compact.isSeqCompact hxs_mem
  have hφ_y : Tendsto (fun m => ys (φ m)) atTop (𝓝 x₀) := by
    have hdiff : Tendsto (fun m => xs (φ m) - ys (φ m)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun m => hxy (φ m)) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_strict.tendsto_atTop
    simpa using hφ_x.sub hdiff
  have hφ_k : Tendsto (fun m => ks (φ m)) atTop atTop :=
    tendsto_atTop_mono (fun m => hks (φ m)) hφ_strict.tendsto_atTop
  have hφ_θ : Tendsto (fun m => θs (ks (φ m))) atTop (𝓝 θ) := hθ.comp hφ_k
  -- Pigeonhole on finite `(Fin n × Fin n)` to get constant `(i₀, j₀)` on a subsequence!
  have hinf : ∃ q : Fin n × Fin n, ∀ N : ℕ, ∃ m ≥ N, (is (φ m), js (φ m)) = q := by
    by_contra hall
    push Not at hall
    choose M hM using hall
    let Mmax := Finset.univ.sup M
    have hcontr := hM (is (φ Mmax), js (φ Mmax)) Mmax
      (Finset.le_sup (f := M) (Finset.mem_univ _))
    exact hcontr rfl
  obtain ⟨⟨i₀, j₀⟩, hfreq⟩ := hinf
  let ψ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ prev => (hfreq (prev + 1)).choose)
  have hψ_strict : StrictMono ψ :=
    strictMono_nat_of_lt_succ fun m => Nat.lt_of_succ_le (hfreq (ψ m + 1)).choose_spec.1
  have hψ_eq : ∀ m, is (φ (ψ m)) = i₀ ∧ js (φ (ψ m)) = j₀ := fun m => by
    have h : (is (φ (ψ m)), js (φ (ψ m))) = (i₀, j₀) := by
      cases m with
      | zero => exact (hfreq 0).choose_spec.2
      | succ m => exact (hfreq (ψ m + 1)).choose_spec.2
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have ht0 : Tendsto (fun m => |c₀ (θs (ks (φ (ψ m)))) (xs (φ (ψ m))) i₀ j₀ -
      c₀ θ (ys (φ (ψ m))) i₀ j₀|) atTop (𝓝 0) := by
    have h1 := ((hc₀_cont i₀ j₀).tendsto (θ, x₀)).comp
      ((hφ_θ.comp hψ_strict.tendsto_atTop).prodMk_nhds (hφ_x.comp hψ_strict.tendsto_atTop))
    have h2 := ((hc₀_cont i₀ j₀).tendsto (θ, x₀)).comp
      (tendsto_const_nhds.prodMk_nhds (hφ_y.comp hψ_strict.tendsto_atTop))
    simpa using (h1.sub h2).abs
  have ht1 : Tendsto (fun m => |c₁ (θs (ks (φ (ψ m)))) (xs (φ (ψ m))) i₀ j₀ -
      c₁ θ (ys (φ (ψ m))) i₀ j₀|) atTop (𝓝 0) := by
    have h1 := ((hc₁_cont i₀ j₀).tendsto (θ, x₀)).comp
      ((hφ_θ.comp hψ_strict.tendsto_atTop).prodMk_nhds (hφ_x.comp hψ_strict.tendsto_atTop))
    have h2 := ((hc₁_cont i₀ j₀).tendsto (θ, x₀)).comp
      (tendsto_const_nhds.prodMk_nhds (hφ_y.comp hψ_strict.tendsto_atTop))
    simpa using (h1.sub h2).abs
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp ht0 ε hε
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp ht1 ε hε
  let M := max M₀ M₁
  have h0_lt : |c₀ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀ -
      c₀ θ (ys (φ (ψ M))) i₀ j₀| < ε := by
    simpa [Real.dist_eq] using hM₀ M (le_max_left _ _)
  have h1_lt : |c₁ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀ -
      c₁ θ (ys (φ (ψ M))) i₀ j₀| < ε := by
    simpa [Real.dist_eq] using hM₁ M (le_max_right _ _)
  have hbadM := hlt (φ (ψ M))
  rw [(hψ_eq M).1, (hψ_eq M).2, hdecomp, hdecomp] at hbadM
  have htri : |(c₀ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀ +
        ds (φ (ψ M)) * c₁ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀) -
      (c₀ θ (ys (φ (ψ M))) i₀ j₀ +
        ds (φ (ψ M)) * c₁ θ (ys (φ (ψ M))) i₀ j₀)| ≤
      |c₀ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀ - c₀ θ (ys (φ (ψ M))) i₀ j₀| +
      |ds (φ (ψ M))| * |c₁ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀ -
        c₁ θ (ys (φ (ψ M))) i₀ j₀| := by
    have hrew : (c₀ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀ +
          ds (φ (ψ M)) * c₁ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀) -
        (c₀ θ (ys (φ (ψ M))) i₀ j₀ +
          ds (φ (ψ M)) * c₁ θ (ys (φ (ψ M))) i₀ j₀) =
        (c₀ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀ - c₀ θ (ys (φ (ψ M))) i₀ j₀) +
        ds (φ (ψ M)) * (c₁ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀ -
          c₁ θ (ys (φ (ψ M))) i₀ j₀) := by ring
    rw [hrew, ← abs_mul]; exact abs_add_le _ _
  have hmul : |ds (φ (ψ M))| * |c₁ (θs (ks (φ (ψ M)))) (xs (φ (ψ M))) i₀ j₀ -
      c₁ θ (ys (φ (ψ M))) i₀ j₀| ≤ |ds (φ (ψ M))| * ε :=
    mul_le_mul_of_nonneg_left h1_lt.le (abs_nonneg _)
  linarith

/-- Uniform convergence of backward adjoints `g (θs k) → g θ` on `[0, T]` when `θs → θ`. -/
private lemma tendsto_adjoint_of_tendsto {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {D : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax)
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ D (trajectory Dmax (P θ) T D) (g θ))
    {θs : ℕ → Θ} {θ : Θ} (hθ : Tendsto θs atTop (𝓝 θ)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ t ∈ Icc 0 T, ‖g (θs k) t - g θ t‖ ≤ ε := by
  intro ε hε
  obtain ⟨B, hB, hB_all⟩ := exists_uniform_param_bound hP
  obtain ⟨Mg, hMg_nn, hMg⟩ := adjoint_uniform_bound hP hKmin hDmax hT hadm hℓ hD hg
  have hKmax : Kmin ≤ Kmax := (hadm θ).2.2.2.2.2.2.2.1.1.trans (hadm θ).2.2.2.2.2.2.2.1.2
  let R : ℝ := max Kmax 1
  have hR : 1 ≤ R := le_max_right _ _
  have hKmax_R : Kmax ≤ R := le_max_left _ _
  let L : ℝ := B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) + B +
    (n : ℝ) * B * (1 + 1 / Dmax)
  have hL_nn : 0 ≤ L := by positivity
  let Cg : ℝ := (n : ℝ) * L * (1 + Dmax)
  let Kexp : ℝ := Real.exp (Cg * T)
  have hKexp_pos : 0 < Kexp := Real.exp_pos _
  let η : ℝ := ε / Kexp
  have hη_pos : 0 < η := div_pos hε hKexp_pos
  have hℓ'_uc : UniformContinuousOn (deriv ℓ) (Icc (-1) (Kmax + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hℓ.continuous_deriv (by norm_num)).continuousOn
  obtain ⟨δ₁, hδ₁, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp hℓ'_uc (η / (2 * T)) (by positivity)
  have hε₂_pos : 0 < η / (2 * T * ((n : ℝ) * Mg + 1) * (1 + Dmax)) := by positivity
  obtain ⟨δ₂, hδ₂, N₁, hN₁⟩ := tendsto_fieldDeriv_basis_uniform hP hKmin hDmax hR hadm hθ
    (η / (2 * T * ((n : ℝ) * Mg + 1) * (1 + Dmax))) hε₂_pos
  have hδ_pos : 0 < min (δ₁ / ((n : ℝ) + 1)) δ₂ := lt_min (by positivity) hδ₂
  have hweak_const : WeakL2Tendsto T (fun _ => D) D := ⟨hD.1, fun _ _ => tendsto_const_nhds⟩
  obtain ⟨N₂, hN₂⟩ := tendsto_trajectory_of_weakL2Tendsto hP hKmin hDmax hT hadm hθ (fun _ => hD)
    hweak_const (min (δ₁ / ((n : ℝ) + 1)) δ₂) hδ_pos
  refine ⟨max N₁ N₂, fun k hk => ?_⟩
  have hk₁ : N₁ ≤ k := (le_max_left _ _).trans hk
  have hk₂ : N₂ ≤ k := (le_max_right _ _).trans hk
  have hX_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm θ) hD
  have hXk_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm (θs k)) hD
  have hg_cont : ContinuousOn (g θ) (Icc 0 T) := isAdjoint_continuousOn hT.le (hg θ)
  have hgk_cont : ContinuousOn (g (θs k)) (Icc 0 T) := isAdjoint_continuousOn hT.le (hg (θs k))
  have hV_cont : ContinuousOn (fun u => ‖g (θs k) (T - u) - g θ (T - u)‖) (Icc 0 T) :=
    ((hgk_cont.sub hg_cont).comp (continuousOn_const.sub continuousOn_id)
      (fun u hu => by
        dsimp only [Pi.sub_apply, id_eq]
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩)).norm
  have hGron : ∀ u ∈ Icc 0 T, ‖g (θs k) (T - u) - g θ (T - u)‖ ≤
      η + ∫ r in (0 : ℝ)..u, Cg * ‖g (θs k) (T - r) - g θ (T - r)‖ := by
    intro u hu
    have hpi_nn : 0 ≤ η + ∫ r in (0 : ℝ)..u, Cg * ‖g (θs k) (T - r) - g θ (T - r)‖ := by
      have : 0 ≤ ∫ r in (0 : ℝ)..u, Cg * ‖g (θs k) (T - r) - g θ (T - r)‖ :=
        intervalIntegral.integral_nonneg hu.1 fun r _ => by positivity
      linarith
    rw [pi_norm_le_iff_of_nonneg hpi_nn]
    intro j
    rw [Real.norm_eq_abs, Pi.sub_apply,
      (hg (θs k) j).2 (T - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩,
      (hg θ j).2 (T - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
    have hint_k : IntervalIntegrable
        (fun s => adjointRHS Dmax (P (θs k)) ℓ (trajectory Dmax (P (θs k)) T D s) (D s)
          (g (θs k) s) j) volume (T - u) T :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hg (θs k) j).1).mono_set
        (by rw [uIcc_of_le (by linarith [hu.1] : T - u ≤ T), uIcc_of_le hT.le]
            exact Icc_subset_Icc (by linarith [hu.2]) le_rfl)
    have hint_0 : IntervalIntegrable
        (fun s => adjointRHS Dmax (P θ) ℓ (trajectory Dmax (P θ) T D s) (D s)
          (g θ s) j) volume (T - u) T :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hg θ j).1).mono_set
        (by rw [uIcc_of_le (by linarith [hu.1] : T - u ≤ T), uIcc_of_le hT.le]
            exact Icc_subset_Icc (by linarith [hu.2]) le_rfl)
    rw [← intervalIntegral.integral_sub hint_k hint_0]
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun s => adjointRHS Dmax (P (θs k)) ℓ (trajectory Dmax (P (θs k)) T D s) (D s)
          (g (θs k) s) j -
        adjointRHS Dmax (P θ) ℓ (trajectory Dmax (P θ) T D s) (D s) (g θ s) j)
      (by linarith [hu.1] : T - u ≤ T)
    have hrhs_s : IntervalIntegrable
        (fun s => η / T + Cg * ‖g (θs k) s - g θ s‖) volume (T - u) T :=
      intervalIntegrable_const.add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hu.1] : T - u ≤ T)).mpr
          ((continuousOn_const.mul ((hgk_cont.sub hg_cont).norm.mono
            (Icc_subset_Icc (by linarith [hu.2]) le_rfl))).integrableOn_Icc))
    have h2 : ∫ s in (T - u)..T,
          |adjointRHS Dmax (P (θs k)) ℓ (trajectory Dmax (P (θs k)) T D s) (D s) (g (θs k) s) j -
            adjointRHS Dmax (P θ) ℓ (trajectory Dmax (P θ) T D s) (D s) (g θ s) j| ≤
        ∫ s in (T - u)..T, (η / T + Cg * ‖g (θs k) s - g θ s‖) := by
      refine intervalIntegral.integral_mono_ae_restrict (by linarith [hu.1] : T - u ≤ T)
        (hint_k.sub hint_0).abs hrhs_s ?_
      have haeD : ∀ᵐ s ∂(volume.restrict (Icc (T - u) T)), D s ∈ Icc 0 Dmax :=
        ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc (by linarith [hu.2]) le_rfl) hD.2
      filter_upwards [ae_restrict_mem measurableSet_Icc, haeD] with s hs hDs
      have hsT : s ∈ Icc 0 T := ⟨by linarith [hs.1, hu.2], hs.2⟩
      have hst := IsSolution.mapsTo_stateSet
        (lt_of_lt_of_le hKmin (hadm θ).2.2.2.2.2.2.2.1.1)
        (hadm θ).2.2.1 (hadm θ).2.2.2.1 (hadm θ).2.2.2.2.1
        hD.2 (initialState_mem_stateSet (hadm θ)) hX_sol s hsT
      have hstk := IsSolution.mapsTo_stateSet
        (lt_of_lt_of_le hKmin (hadm (θs k)).2.2.2.2.2.2.2.1.1)
        (hadm (θs k)).2.2.1 (hadm (θs k)).2.2.2.1 (hadm (θs k)).2.2.2.2.1
        hD.2 (initialState_mem_stateSet (hadm (θs k))) hXk_sol s hsT
      have hX_le_R : ‖trajectory Dmax (P θ) T D s‖ ≤ R := by
        rw [pi_norm_le_iff_of_nonneg (by linarith)]
        intro i; rw [Real.norm_eq_abs, abs_of_nonneg (hst.1 i)]
        exact ((Finset.single_le_sum (fun l _ => hst.1 l) (Finset.mem_univ i)).trans hst.2).trans
          ((hadm θ).2.2.2.2.2.2.2.1.2.trans hKmax_R)
      have hXk_le_R : ‖trajectory Dmax (P (θs k)) T D s‖ ≤ R := by
        rw [pi_norm_le_iff_of_nonneg (by linarith)]
        intro i; rw [Real.norm_eq_abs, abs_of_nonneg (hstk.1 i)]
        exact ((Finset.single_le_sum (fun l _ => hstk.1 l) (Finset.mem_univ i)).trans hstk.2).trans
          ((hadm (θs k)).2.2.2.2.2.2.2.1.2.trans hKmax_R)
      have hX_diff := hN₂ k hk₂ s hsT
      have hℓ'_diff : |deriv ℓ (total (trajectory Dmax (P (θs k)) T D s)) -
          deriv ℓ (total (trajectory Dmax (P θ) T D s))| ≤ η / (2 * T) := by
        have hmem1 : total (trajectory Dmax (P (θs k)) T D s) ∈ Icc (-1) (Kmax + 1) :=
          ⟨by have : 0 ≤ total (trajectory Dmax (P (θs k)) T D s) :=
                Finset.sum_nonneg fun i _ => hstk.1 i
              linarith,
            by linarith [hstk.2, (hadm (θs k)).2.2.2.2.2.2.2.1.2]⟩
        have hmem2 : total (trajectory Dmax (P θ) T D s) ∈ Icc (-1) (Kmax + 1) :=
          ⟨by have : 0 ≤ total (trajectory Dmax (P θ) T D s) :=
                Finset.sum_nonneg fun i _ => hst.1 i
              linarith,
            by linarith [hst.2, (hadm θ).2.2.2.2.2.2.2.1.2]⟩
        have hdist : dist (total (trajectory Dmax (P (θs k)) T D s))
            (total (trajectory Dmax (P θ) T D s)) < δ₁ := by
          rw [Real.dist_eq, total_sub]
          have h1 : |total (trajectory Dmax (P (θs k)) T D s -
              trajectory Dmax (P θ) T D s)| ≤ (n : ℝ) * (δ₁ / ((n : ℝ) + 1)) :=
            (abs_total_le _).trans (mul_le_mul_of_nonneg_left
              (hX_diff.trans (min_le_left _ _)) (Nat.cast_nonneg _))
          have h2 : (n : ℝ) * (δ₁ / ((n : ℝ) + 1)) < δ₁ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
          exact h1.trans_lt h2
        have hlt : |deriv ℓ (total (trajectory Dmax (P (θs k)) T D s)) -
            deriv ℓ (total (trajectory Dmax (P θ) T D s))| < η / (2 * T) := by
          simpa [Real.dist_eq] using hδ₁_uc _ hmem1 _ hmem2 hdist
        exact hlt.le
      have hDabs : |D s| ≤ Dmax := by rw [abs_of_nonneg hDs.1]; exact hDs.2
      have hBθ := hB_all (θs k)
      have hsum_diff : |∑ i, g (θs k) s i *
            fderiv ℝ (fun y => field Dmax (P (θs k)) y (D s))
              (trajectory Dmax (P (θs k)) T D s) (Pi.single j 1) i -
          ∑ i, g θ s i *
            fderiv ℝ (fun y => field Dmax (P θ) y (D s))
              (trajectory Dmax (P θ) T D s) (Pi.single j 1) i| ≤
          η / (2 * T) + Cg * ‖g (θs k) s - g θ s‖ := by
        rw [← Finset.sum_sub_distrib]
        calc |∑ i, (g (θs k) s i *
                fderiv ℝ (fun y => field Dmax (P (θs k)) y (D s))
                  (trajectory Dmax (P (θs k)) T D s) (Pi.single j 1) i -
              g θ s i *
                fderiv ℝ (fun y => field Dmax (P θ) y (D s))
                  (trajectory Dmax (P θ) T D s) (Pi.single j 1) i)|
            ≤ ∑ i, |(g (θs k) s i - g θ s i) *
                  fieldDeriv Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) (D s)
                    (Pi.single j 1) i +
                g θ s i *
                  (fieldDeriv Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) (D s)
                      (Pi.single j 1) i -
                    fieldDeriv Dmax (P θ) (trajectory Dmax (P θ) T D s) (D s)
                      (Pi.single j 1) i)| := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [fderiv_field_eq, fderiv_field_eq]; congr 1; ring
          _ ≤ ∑ _i : Fin n, (‖g (θs k) s - g θ s‖ * (L * (1 + Dmax)) +
                Mg * (η / (2 * T * ((n : ℝ) * Mg + 1) * (1 + Dmax)) * (1 + Dmax))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
              · rw [abs_mul]
                have hgi : |g (θs k) s i - g θ s i| ≤ ‖g (θs k) s - g θ s‖ := by
                  rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (g (θs k) s - g θ s) i
                have hsing : ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ ≤ 1 := by
                  rw [pi_norm_le_iff_of_nonneg zero_le_one]
                  intro l; by_cases hl : l = j <;> simp [hl]
                have hdf : |fieldDeriv Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s)
                    (D s) (Pi.single j 1) i| ≤ L * (1 + Dmax) := by
                  rw [← Real.norm_eq_abs]
                  have h1 := (norm_le_pi_norm _ i).trans
                    (norm_fieldDeriv_le hDmax hKmin hB hR hBθ.1 hBθ.2.1 hBθ.2.2.1 hBθ.2.2.2.1
                      hBθ.2.2.2.2.1 (hadm (θs k)).2.2.2.2.2.2.2.1.1 hXk_le_R (D s)
                      (Pi.single j 1))
                  calc ‖fieldDeriv Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s)
                          (D s) (Pi.single j 1) i‖
                      ≤ L * (1 + |D s|) * ‖(Pi.single j (1 : ℝ) : Fin n → ℝ)‖ := h1
                    _ ≤ L * (1 + Dmax) * 1 :=
                        mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hL_nn) hsing
                          (norm_nonneg _) (by positivity)
                    _ = L * (1 + Dmax) := mul_one _
                exact mul_le_mul hgi hdf (abs_nonneg _) (norm_nonneg _)
              · rw [abs_mul]
                have hgi : |g θ s i| ≤ Mg := by
                  rw [← Real.norm_eq_abs]
                  exact (norm_le_pi_norm (g θ s) i).trans (hMg θ s hsT)
                have hdf_diff := hN₁ k hk₁ (trajectory Dmax (P (θs k)) T D s)
                  (trajectory Dmax (P θ) T D s) hXk_le_R hX_le_R
                  (hX_diff.trans (min_le_right _ _)) (D s) i j
                have hdf_le : |fieldDeriv Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s)
                      (D s) (Pi.single j 1) i -
                    fieldDeriv Dmax (P θ) (trajectory Dmax (P θ) T D s) (D s)
                      (Pi.single j 1) i| ≤
                    η / (2 * T * ((n : ℝ) * Mg + 1) * (1 + Dmax)) * (1 + Dmax) :=
                  hdf_diff.trans (mul_le_mul_of_nonneg_left (by linarith) hε₂_pos.le)
                exact mul_le_mul hgi hdf_le (abs_nonneg _) hMg_nn
          _ ≤ η / (2 * T) + Cg * ‖g (θs k) s - g θ s‖ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hterm : (n : ℝ) * (Mg *
                  (η / (2 * T * ((n : ℝ) * Mg + 1) * (1 + Dmax)) * (1 + Dmax))) ≤
                  η / (2 * T) := by
                have h1 : (n : ℝ) * (Mg *
                    (η / (2 * T * ((n : ℝ) * Mg + 1) * (1 + Dmax)) * (1 + Dmax))) =
                    ((n : ℝ) * Mg / ((n : ℝ) * Mg + 1)) * (η / (2 * T)) := by
                  field_simp
                rw [h1]
                have hle1 : (n : ℝ) * Mg / ((n : ℝ) * Mg + 1) ≤ 1 :=
                  (div_le_one (by positivity)).mpr (by linarith)
                nlinarith [show 0 ≤ η / (2 * T) by positivity]
              have hcg : (n : ℝ) * (‖g (θs k) s - g θ s‖ * (L * (1 + Dmax))) =
                  Cg * ‖g (θs k) s - g θ s‖ := by dsimp only [Cg]; ring
              linarith
      simp only [adjointRHS]
      have hrew : (deriv ℓ (total (trajectory Dmax (P (θs k)) T D s)) +
            ∑ i, g (θs k) s i *
              fderiv ℝ (fun y => field Dmax (P (θs k)) y (D s))
                (trajectory Dmax (P (θs k)) T D s) (Pi.single j 1) i) -
          (deriv ℓ (total (trajectory Dmax (P θ) T D s)) +
            ∑ i, g θ s i *
              fderiv ℝ (fun y => field Dmax (P θ) y (D s))
                (trajectory Dmax (P θ) T D s) (Pi.single j 1) i) =
          (deriv ℓ (total (trajectory Dmax (P (θs k)) T D s)) -
            deriv ℓ (total (trajectory Dmax (P θ) T D s))) +
          ((∑ i, g (θs k) s i *
              fderiv ℝ (fun y => field Dmax (P (θs k)) y (D s))
                (trajectory Dmax (P (θs k)) T D s) (Pi.single j 1) i) -
            (∑ i, g θ s i *
              fderiv ℝ (fun y => field Dmax (P θ) y (D s))
                (trajectory Dmax (P θ) T D s) (Pi.single j 1) i)) := by ring
      rw [hrew]
      have htri := abs_add_le
        (deriv ℓ (total (trajectory Dmax (P (θs k)) T D s)) -
          deriv ℓ (total (trajectory Dmax (P θ) T D s)))
        ((∑ i, g (θs k) s i *
            fderiv ℝ (fun y => field Dmax (P (θs k)) y (D s))
              (trajectory Dmax (P (θs k)) T D s) (Pi.single j 1) i) -
          (∑ i, g θ s i *
            fderiv ℝ (fun y => field Dmax (P θ) y (D s))
              (trajectory Dmax (P θ) T D s) (Pi.single j 1) i))
      have hhalf : η / (2 * T) + η / (2 * T) = η / T := by ring
      linarith
    have hcv : ∫ s in (T - u)..T, (η / T + Cg * ‖g (θs k) s - g θ s‖) =
        ∫ r in (0 : ℝ)..u, (η / T + Cg * ‖g (θs k) (T - r) - g θ (T - r)‖) := by
      have := intervalIntegral.integral_comp_sub_left
        (fun s => η / T + Cg * ‖g (θs k) s - g θ s‖) T (a := 0) (b := u)
      simpa [sub_zero] using this.symm
    have h3 : ∫ r in (0 : ℝ)..u, (η / T + Cg * ‖g (θs k) (T - r) - g θ (T - r)‖) =
        u * (η / T) + ∫ r in (0 : ℝ)..u, Cg * ‖g (θs k) (T - r) - g θ (T - r)‖ := by
      rw [intervalIntegral.integral_add (f := fun _ => η / T)
        (g := fun r => Cg * ‖g (θs k) (T - r) - g θ (T - r)‖)
        intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
          ((continuousOn_const.mul (hV_cont.mono (Icc_subset_Icc le_rfl hu.2))).integrableOn_Icc))]
      simp [intervalIntegral.integral_const]; ring
    have hu_le : u * (η / T) ≤ η := by
      calc u * (η / T) ≤ T * (η / T) := mul_le_mul_of_nonneg_right hu.2 (by positivity)
        _ = η := mul_div_cancel₀ η hT.ne'
    linarith [h1.trans h2]
  intro t ht
  have hu : T - t ∈ Icc 0 T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hgl := gronwall_L1 hT.le hV_cont
    (integrableOn_const (hs := measure_Icc_lt_top.ne)) (fun _ _ => by positivity) hGron (T - t) hu
  have hsub_eq : T - (T - t) = t := by ring
  have hW_eq : ∫ r in (0 : ℝ)..(T - t), Cg = Cg * (T - t) := by
    simp [intervalIntegral.integral_const]; ring
  rw [hsub_eq, hW_eq] at hgl
  calc ‖g (θs k) t - g θ t‖ ≤ η * Real.exp (Cg * (T - t)) := hgl
    _ ≤ η * Kexp := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu.2 (by positivity))) hη_pos.le
    _ = ε := div_mul_cancel₀ ε (ne_of_gt hKexp_pos)

/-- Joint continuity on `Θ × Icc 0 T` of `(θ, t) ↦ ∑ i, g θ t i * controlField (P θ) (X^θ t) i`,
giving both `IntegrableOn (switchingFunction ...) (Icc 0 T)` and the Fubini swap with `δ`. -/
private lemma switchingFunction_integrable_and_fubini {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (μ : ProbabilityMeasure Θ)
    {D δ : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax)
    (hδ : MemLp δ 2 (volume.restrict (Icc 0 T)))
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ D (trajectory Dmax (P θ) T D) (g θ)) :
    IntegrableOn (switchingFunction (μ : Measure Θ) P Dmax T D g) (Icc 0 T) ∧
      ∫ θ, (∫ t in (0 : ℝ)..T,
        (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t)
          ∂(μ : Measure Θ) =
      ∫ t in (0 : ℝ)..T, switchingFunction (μ : Measure Θ) P Dmax T D g t * δ t := by
  let _ := TopologicalSpace.metrizableSpaceMetric Θ
  let K : Θ × ℝ → ℝ := fun q =>
    ∑ i, g q.1 q.2 i * controlField Dmax (P q.1) (trajectory Dmax (P q.1) T D q.2) i
  -- Prove `ContinuousOn K (univ ×ˢ Icc 0 T)` via sequential continuity.
  have hK_cont : ContinuousOn K (Set.univ ×ˢ Icc 0 T) := by
    -- Equivalently, `Continuous` on the subtype `Θ × Icc 0 T`.
    have hsub : Continuous (fun q : Θ × Icc (0 : ℝ) T => K (q.1, q.2.1)) := by
      rw [continuous_iff_seqContinuous]
      intro qs q hq
      have hθ : Tendsto (fun k => (qs k).1) atTop (𝓝 q.1) :=
        (continuous_fst.tendsto q).comp hq
      have ht : Tendsto (fun k => (qs k).2.1) atTop (𝓝 q.2.1) :=
        (continuous_subtype_val.comp continuous_snd |>.tendsto q).comp hq
      have hg_unif := tendsto_adjoint_of_tendsto hP hKmin hDmax hT hadm hℓ hD hg hθ
      have hX_unif := tendsto_trajectory_of_weakL2Tendsto hP hKmin hDmax hT hadm hθ (fun _ => hD)
        ⟨hD.1, fun _ _ => tendsto_const_nhds⟩
      have hg_pt : Tendsto (fun k => g (qs k).1 (qs k).2.1) atTop (𝓝 (g q.1 q.2.1)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := hg_unif (ε / 2) (by linarith)
        have hg_c : Tendsto (fun k => g q.1 (qs k).2.1) atTop (𝓝 (g q.1 q.2.1)) :=
          ((isAdjoint_continuousOn hT.le (hg q.1) q.2.1 q.2.2).tendsto).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
              (Eventually.of_forall fun k => (qs k).2.2))
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hg_c (ε / 2) (by linarith)
        refine ⟨max N₁ N₂, fun k hk => ?_⟩
        calc dist (g (qs k).1 (qs k).2.1) (g q.1 q.2.1)
            ≤ dist (g (qs k).1 (qs k).2.1) (g q.1 (qs k).2.1) +
              dist (g q.1 (qs k).2.1) (g q.1 q.2.1) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt
              (by rw [dist_eq_norm]; exact hN₁ k ((le_max_left _ _).trans hk) _ (qs k).2.2)
              (hN₂ k ((le_max_right _ _).trans hk))
          _ = ε := by ring
      have hX_pt : Tendsto (fun k => trajectory Dmax (P (qs k).1) T D (qs k).2.1) atTop
          (𝓝 (trajectory Dmax (P q.1) T D q.2.1)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := hX_unif (ε / 2) (by linarith)
        have hX_c : Tendsto (fun k => trajectory Dmax (P q.1) T D (qs k).2.1) atTop
            (𝓝 (trajectory Dmax (P q.1) T D q.2.1)) :=
          ((isSolution_continuousOn hT.le
            (trajectory_isSolution_of_admissible hDmax hKmin hT (hadm q.1) hD) q.2.1
            q.2.2).tendsto).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
              (Eventually.of_forall fun k => (qs k).2.2))
        obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hX_c (ε / 2) (by linarith)
        refine ⟨max N₁ N₂, fun k hk => ?_⟩
        calc dist (trajectory Dmax (P (qs k).1) T D (qs k).2.1)
                (trajectory Dmax (P q.1) T D q.2.1)
            ≤ dist (trajectory Dmax (P (qs k).1) T D (qs k).2.1)
                (trajectory Dmax (P q.1) T D (qs k).2.1) +
              dist (trajectory Dmax (P q.1) T D (qs k).2.1)
                (trajectory Dmax (P q.1) T D q.2.1) := dist_triangle _ _ _
          _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt
              (by rw [dist_eq_norm]; exact hN₁ k ((le_max_left _ _).trans hk) _ (qs k).2.2)
              (hN₂ k ((le_max_right _ _).trans hk))
          _ = ε := by ring
      -- Now `controlField Dmax (P ·) · i` is jointly continuous in `(θ, x)`!
      have hcf_cont : ∀ i : Fin n, Continuous (fun p : Θ × (Fin n → ℝ) =>
          controlField Dmax (P p.1) p.2 i) := by
        intro i
        have hK_ne : ∀ p : Θ × (Fin n → ℝ), (P p.1).K ≠ 0 := fun p =>
          ne_of_gt (lt_of_lt_of_le hKmin (hadm p.1).2.2.2.2.2.2.2.1.1)
        have hr : Continuous (fun p : Θ × (Fin n → ℝ) => (P p.1).r i) :=
          ((continuous_apply i).comp hP.1).comp continuous_fst
        have hK : Continuous (fun p : Θ × (Fin n → ℝ) => (P p.1).K) := hP.2.1.comp continuous_fst
        have hdI : Continuous (fun p : Θ × (Fin n → ℝ) => (P p.1).dI i) :=
          ((continuous_apply i).comp hP.2.2.1).comp continuous_fst
        have htot : Continuous (fun p : Θ × (Fin n → ℝ) => total p.2) :=
          (continuous_finset_sum' _ fun l _ => continuous_apply l).comp continuous_snd
        have hxi : Continuous (fun p : Θ × (Fin n → ℝ) => p.2 i) :=
          (continuous_apply i).comp continuous_snd
        have hsumAI : Continuous (fun p : Θ × (Fin n → ℝ) =>
            ∑ j, (P p.1).AI i j / Dmax * p.2 j) := by
          refine continuous_finset_sum' _ fun j _ => ?_
          have hAI : Continuous (fun p : Θ × (Fin n → ℝ) => (P p.1).AI i j) :=
            ((continuous_apply j).comp ((continuous_apply i).comp hP.2.2.2.2.2.1)).comp
              continuous_fst
          exact (hAI.div_const Dmax).mul ((continuous_apply j).comp continuous_snd)
        exact (((hr.mul (continuous_const.sub (htot.div hK hK_ne))).mul
          ((continuous_const.mul hdI).div_const Dmax)).mul hxi).neg.add hsumAI
      refine tendsto_finset_sum' _ fun i _ => ?_
      exact ((continuous_apply i).tendsto _ |>.comp hg_pt).mul
        (((hcf_cont i).tendsto _).comp (hθ.prodMk_nhds hX_pt))
    intro q hq
    have hq_sub : ContinuousAt (fun p : Θ × Icc (0 : ℝ) T => K (p.1, p.2.1))
        (q.1, ⟨q.2, hq.2⟩) := hsub.continuousAt
    -- Transfer `ContinuousAt` on `Θ × Icc 0 T` to `ContinuousWithinAt` on `univ ×ˢ Icc 0 T`.
    rw [ContinuousWithinAt]
    rw [ContinuousAt] at hq_sub
    have heq : Filter.map (fun p : Θ × Icc (0 : ℝ) T => (p.1, p.2.1))
        (𝓝 (q.1, ⟨q.2, hq.2⟩)) = 𝓝[Set.univ ×ˢ Icc 0 T] q := by
      rw [nhds_prod_eq, nhdsWithin_prod_eq, nhdsWithin_univ, nhds_subtype_eq_comap]
      have hpm := Filter.prod_map_map_eq (m₁ := (id : Θ → Θ))
        (m₂ := (Subtype.val : Icc (0 : ℝ) T → ℝ))
        (f₁ := 𝓝 q.1) (f₂ := Filter.comap Subtype.val (𝓝 q.2))
      rw [Filter.map_id, Filter.map_comap, Subtype.range_coe] at hpm
      exact hpm.symm
    rw [← heq, Filter.tendsto_map'_iff]
    exact hq_sub
  -- Compactness of `univ ×ˢ Icc 0 T` gives a uniform bound `MK` on `|K|`.
  obtain ⟨MK, hMK⟩ :=
    (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn
      hK_cont
  let ν := volume.restrict (Icc (0 : ℝ) T)
  have hprod_eq : (μ : Measure Θ).prod ν =
      ((μ : Measure Θ).prod volume).restrict (Set.univ ×ˢ Icc (0 : ℝ) T) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hK_aesm' : AEStronglyMeasurable K ((μ : Measure Θ).prod ν) := by
    rw [hprod_eq]
    exact hK_cont.aestronglyMeasurable (MeasurableSet.univ.prod measurableSet_Icc)
  have hK_int : Integrable K ((μ : Measure Θ).prod ν) := by
    refine Integrable.of_bound hK_aesm' (max MK 0) ?_
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with q hq
    exact (hMK q hq).trans (le_max_left _ _)
  have hKδ_int : Integrable (fun q : Θ × ℝ => K q * δ q.2) ((μ : Measure Θ).prod ν) := by
    have hδ_int : Integrable δ ν := hδ.integrable one_le_two
    have hdom : Integrable (fun q : Θ × ℝ => max MK 0 * ‖δ q.2‖) ((μ : Measure Θ).prod ν) :=
      (integrable_const (max MK 0)).mul_prod hδ_int.norm
    refine hdom.mono' (hK_aesm'.mul hδ_int.aestronglyMeasurable.comp_snd) ?_
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with q hq
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hMK q hq).trans (le_max_left _ _)) (norm_nonneg _)
  constructor
  · -- `IntegrableOn (switchingFunction ...) (Icc 0 T)` from `hK_int.integral_prod_right`!
    exact hK_int.integral_prod_right
  · -- Fubini swap for `K (θ, t) * δ t`!
    have hswap := integral_integral_swap (f := fun t s => K (t, s) * δ s) hKδ_int
    have hlhs : ∫ θ, (∫ t in (0 : ℝ)..T,
          (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t)
            ∂(μ : Measure Θ) =
        ∫ θ, ∫ t, K (θ, t) * δ t ∂ν ∂(μ : Measure Θ) := by
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      dsimp only [K, ν]
      rw [intervalIntegral.integral_of_le hT.le, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hrhs : ∫ t in (0 : ℝ)..T, switchingFunction (μ : Measure Θ) P Dmax T D g t * δ t =
        ∫ t, ∫ θ, K (θ, t) * δ t ∂(μ : Measure Θ) ∂ν := by
      rw [intervalIntegral.integral_of_le hT.le, setIntegral_congr_set Ioc_ae_eq_Icc]
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [switchingFunction, ← integral_mul_const]
    rw [hlhs, hrhs]
    exact hswap

/-- For sufficiently small `|ε| ≤ ε₀`, the perturbed control `D + ε • δ` admits a genuine
solution `trajectory Dmax (P θ) T (D + ε • δ)` uniformly within `O(|ε|)` of `trajectory ... D`,
and `θ ↦ costParam P Dmax T ℓ θ (D + ε • δ)` is continuous on `Θ`. -/
private lemma perturbed_trajectory_bound_and_continuous {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {D δ : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax)
    (hδ : MemLp δ 2 (volume.restrict (Icc 0 T))) :
    ∃ (ε₀ C₁ : ℝ), 0 < ε₀ ∧ 0 ≤ C₁ ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        (∀ θ : Θ,
          IsSolution Dmax (P θ) T (D + ε • δ) (initialState (P θ))
            (trajectory Dmax (P θ) T (D + ε • δ)) ∧
          (∀ t ∈ Icc 0 T,
            ‖trajectory Dmax (P θ) T (D + ε • δ) t - trajectory Dmax (P θ) T D t‖ ≤
              C₁ * |ε|) ∧
          (∀ t ∈ Icc 0 T, ‖trajectory Dmax (P θ) T (D + ε • δ) t‖ ≤ max Kmax 1 + 1)) ∧
        Continuous (fun θ => costParam P Dmax T ℓ θ (D + ε • δ)) := by
  by_cases hne : Nonempty Θ
  · obtain ⟨θ₀⟩ := hne
    obtain ⟨B, hB, hB_all⟩ := exists_uniform_param_bound hP
    have hKmax : Kmin ≤ Kmax := (hadm θ₀).2.2.2.2.2.2.2.1.1.trans (hadm θ₀).2.2.2.2.2.2.2.1.2
    let R : ℝ := max Kmax 1 + 1
    have hR : 1 ≤ R := by linarith [le_max_right Kmax 1]
    have hKmax_lt_R : Kmax + 1 / 2 < R := by linarith [le_max_left Kmax 1]
    let M : ℝ := B * (1 + (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * R +
      B * R + (n : ℝ) * B * (1 + 1 / Dmax) * R
    let L : ℝ := B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) +
      B + (n : ℝ) * B * (1 + 1 / Dmax)
    have hM_nn : 0 ≤ M := by positivity
    have hL_nn : 0 ≤ L := by positivity
    have hbl : ∀ θ : Θ,
        (∀ x : Fin n → ℝ, ‖x‖ ≤ R → ‖drift (P θ) x‖ ≤ M ∧ ‖controlField Dmax (P θ) x‖ ≤ M) ∧
        (∀ x y : Fin n → ℝ, ‖x‖ ≤ R → ‖y‖ ≤ R →
          ‖drift (P θ) x - drift (P θ) y‖ ≤ L * ‖x - y‖ ∧
          ‖controlField Dmax (P θ) x - controlField Dmax (P θ) y‖ ≤ L * ‖x - y‖) := fun θ => by
      have h := hB_all θ
      exact field_bound_lip hDmax hKmin hB hR h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        (hadm θ).2.2.2.2.2.2.2.1.1
    have hδ_int : IntegrableOn δ (Icc 0 T) := hδ.integrable one_le_two
    have hD_int : IntegrableOn D (Icc 0 T) := hD.1.integrable one_le_two
    let Iδ : ℝ := ∫ s in (0 : ℝ)..T, |δ s|
    have hIδ_nn : 0 ≤ Iδ := intervalIntegral.integral_nonneg hT.le fun _ _ => abs_nonneg _
    let w : ℝ → ℝ := fun s => L * (1 + Dmax + |δ s|)
    have hw_int : IntegrableOn w (Icc 0 T) :=
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hδ_int.norm).const_mul L
    have hw_nn : ∀ s ∈ Icc 0 T, 0 ≤ w s := fun s _ => by positivity
    let W_T : ℝ := ∫ s in (0 : ℝ)..T, w s
    have hWT_nn : 0 ≤ W_T := intervalIntegral.integral_nonneg hT.le fun s hs => hw_nn s hs
    let C₁ : ℝ := M * Iδ * Real.exp W_T
    have hC₁_nn : 0 ≤ C₁ := by positivity
    let ε₀ : ℝ := min 1 (1 / (2 * (C₁ + 1)))
    have hε₀_pos : 0 < ε₀ := lt_min one_pos (by positivity)
    refine ⟨ε₀, C₁, hε₀_pos, hC₁_nn, fun ε hε => ?_⟩
    have hε_le1 : |ε| ≤ 1 := hε.trans (min_le_left _ _)
    have hε_C₁ : C₁ * |ε| ≤ 1 / 2 := by
      have h1 : |ε| ≤ 1 / (2 * (C₁ + 1)) := hε.trans (min_le_right _ _)
      have h2 : C₁ * |ε| ≤ C₁ / (2 * (C₁ + 1)) := by
        calc C₁ * |ε| ≤ C₁ * (1 / (2 * (C₁ + 1))) := mul_le_mul_of_nonneg_left h1 hC₁_nn
          _ = C₁ / (2 * (C₁ + 1)) := by ring
      have h3 : C₁ / (2 * (C₁ + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact h2.trans h3
    have hDε_int : IntegrableOn (D + ε • δ) (Icc 0 T) :=
      hD_int.add (hδ_int.const_mul ε)
    have hpart1 : ∀ θ : Θ,
        IsSolution Dmax (P θ) T (D + ε • δ) (initialState (P θ))
          (trajectory Dmax (P θ) T (D + ε • δ)) ∧
        (∀ t ∈ Icc 0 T,
          ‖trajectory Dmax (P θ) T (D + ε • δ) t - trajectory Dmax (P θ) T D t‖ ≤ C₁ * |ε|) ∧
        (∀ t ∈ Icc 0 T, ‖trajectory Dmax (P θ) T (D + ε • δ) t‖ ≤ R) := by
      intro θ
      let X := trajectory Dmax (P θ) T D
      have hX_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm θ) hD
      have hX_cont : ContinuousOn X (Icc 0 T) := isSolution_continuousOn hT.le hX_sol
      have hX_le_K : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ Kmax := fun t ht => by
        have hs := IsSolution.mapsTo_stateSet
          (lt_of_lt_of_le hKmin (hadm θ).2.2.2.2.2.2.2.1.1)
          (hadm θ).2.2.1 (hadm θ).2.2.2.1 (hadm θ).2.2.2.2.1
          hD.2 (initialState_mem_stateSet (hadm θ)) hX_sol t ht
        rw [pi_norm_le_iff_of_nonneg (by linarith)]
        intro i; rw [Real.norm_eq_abs, abs_of_nonneg (hs.1 i)]
        exact ((Finset.single_le_sum (fun j _ => hs.1 j) (Finset.mem_univ i)).trans hs.2).trans
          (hadm θ).2.2.2.2.2.2.2.1.2
      obtain ⟨Xt, hXt_cont, hXt_eq⟩ := exists_truncated_solution hT.le (by linarith) hM_nn hL_nn
        (P θ) (initialState (P θ)) hDε_int (hbl θ).1 (hbl θ).2
      have hV_cont : ContinuousOn (fun t => ‖Xt t - X t‖) (Icc 0 T) :=
        (hXt_cont.sub hX_cont).norm
      have hGron : ∀ t ∈ Icc 0 T, ‖Xt t - X t‖ ≤
          M * Iδ * |ε| + ∫ s in (0 : ℝ)..t, w s * ‖Xt s - X s‖ := by
        intro t ht
        have hpi_nn : 0 ≤ M * Iδ * |ε| + ∫ s in (0 : ℝ)..t, w s * ‖Xt s - X s‖ := by
          have : 0 ≤ ∫ s in (0 : ℝ)..t, w s * ‖Xt s - X s‖ :=
            intervalIntegral.integral_nonneg ht.1 fun s hs =>
              mul_nonneg (hw_nn s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _)
          linarith [show 0 ≤ M * Iδ * |ε| by positivity]
        rw [pi_norm_le_iff_of_nonneg hpi_nn]
        intro i
        rw [Real.norm_eq_abs, Pi.sub_apply, (hXt_eq i).2 t ht]
        dsimp only [X]; rw [(hX_sol i).2 t ht, add_sub_add_left_eq_sub]
        have hf1 : IntervalIntegrable
            (fun s => field Dmax (P θ) (clampVec R (Xt s)) ((D + ε • δ) s) i) volume 0 t :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hXt_eq i).1).mono_set
            (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
        have hf2 : IntervalIntegrable (fun s => field Dmax (P θ) (X s) (D s) i) volume 0 t :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hX_sol i).1).mono_set
            (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
        rw [← intervalIntegral.integral_sub hf1 hf2]
        have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
          (f := fun s => field Dmax (P θ) (clampVec R (Xt s)) ((D + ε • δ) s) i -
            field Dmax (P θ) (X s) (D s) i) ht.1
        have hrhs_int : IntervalIntegrable
            (fun s => M * |ε| * |δ s| + w s * ‖Xt s - X s‖) volume 0 t := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
          have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
          have hterm1 : IntegrableOn (fun s => M * |ε| * |δ s|) (Icc 0 t) :=
            (IntegrableOn.mono_set hδ_int.norm hsub).const_mul (M * |ε|)
          obtain ⟨MV, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV_cont.mono hsub)
          have hterm2 : IntegrableOn (fun s => w s * ‖Xt s - X s‖) (Icc 0 t) := by
            refine ((hw_int.mono_set hsub).norm.const_mul (max MV 0)).mono'
              ((hw_int.mono_set hsub).aestronglyMeasurable.mul
                ((hV_cont.mono hsub).aestronglyMeasurable measurableSet_Icc)) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max MV 0)]
            have hVs : ‖Xt s - X s‖ ≤ MV := by
              have := hMV s hs; rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
            exact mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg (norm_nonneg _)]; exact hVs.trans (le_max_left _ _))
              (abs_nonneg _)
          exact hterm1.add hterm2
        have h2 : ∫ s in (0 : ℝ)..t, |field Dmax (P θ) (clampVec R (Xt s)) ((D + ε • δ) s) i -
              field Dmax (P θ) (X s) (D s) i| ≤
            ∫ s in (0 : ℝ)..t, (M * |ε| * |δ s| + w s * ‖Xt s - X s‖) := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1 (hf1.sub hf2).abs hrhs_int ?_
          have haeD : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), D s ∈ Icc 0 Dmax :=
            ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hD.2
          filter_upwards [ae_restrict_mem measurableSet_Icc, haeD] with s hs hDs
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have hXs_le_R : ‖X s‖ ≤ R := (hX_le_K s hsT).trans (by linarith)
          have hXts_le_R : ‖clampVec R (Xt s)‖ ≤ R := norm_clampVec_le (by linarith) (Xt s)
          have hclip_lip : ‖clampVec R (Xt s) - X s‖ ≤ ‖Xt s - X s‖ := by
            have h1 := norm_clampVec_sub_le R (Xt s) (X s)
            rwa [clampVec_eq_self hXs_le_R] at h1
          have hlip_s := (hbl θ).2 (clampVec R (Xt s)) (X s) hXts_le_R hXs_le_R
          have hbdd_s := (hbl θ).1 (X s) hXs_le_R
          have hrew : field Dmax (P θ) (clampVec R (Xt s)) ((D + ε • δ) s) i -
              field Dmax (P θ) (X s) (D s) i =
              (drift (P θ) (clampVec R (Xt s)) i - drift (P θ) (X s) i) +
              (D s + ε * δ s) * (controlField Dmax (P θ) (clampVec R (Xt s)) i -
                controlField Dmax (P θ) (X s) i) +
              ε * δ s * controlField Dmax (P θ) (X s) i := by
            simp only [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [hrew]
          have hd1 : |drift (P θ) (clampVec R (Xt s)) i - drift (P θ) (X s) i| ≤
              L * ‖Xt s - X s‖ := by
            rw [← Real.norm_eq_abs]
            exact ((norm_le_pi_norm _ i).trans hlip_s.1).trans
              (mul_le_mul_of_nonneg_left hclip_lip hL_nn)
          have hd2 : |controlField Dmax (P θ) (clampVec R (Xt s)) i -
              controlField Dmax (P θ) (X s) i| ≤ L * ‖Xt s - X s‖ := by
            rw [← Real.norm_eq_abs]
            exact ((norm_le_pi_norm _ i).trans hlip_s.2).trans
              (mul_le_mul_of_nonneg_left hclip_lip hL_nn)
          have hcf : |controlField Dmax (P θ) (X s) i| ≤ M := by
            rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hbdd_s.2
          have hDε_abs : |D s + ε * δ s| ≤ Dmax + |δ s| := by
            calc |D s + ε * δ s| ≤ |D s| + |ε * δ s| := abs_add_le _ _
              _ = D s + |ε| * |δ s| := by rw [abs_of_nonneg hDs.1, abs_mul]
              _ ≤ Dmax + 1 * |δ s| :=
                  add_le_add hDs.2 (mul_le_mul_of_nonneg_right hε_le1 (abs_nonneg _))
              _ = Dmax + |δ s| := by ring
          have htri : |(drift (P θ) (clampVec R (Xt s)) i - drift (P θ) (X s) i) +
                (D s + ε * δ s) * (controlField Dmax (P θ) (clampVec R (Xt s)) i -
                  controlField Dmax (P θ) (X s) i) +
                ε * δ s * controlField Dmax (P θ) (X s) i| ≤
              |drift (P θ) (clampVec R (Xt s)) i - drift (P θ) (X s) i| +
              |D s + ε * δ s| * |controlField Dmax (P θ) (clampVec R (Xt s)) i -
                controlField Dmax (P θ) (X s) i| +
              |ε| * |δ s| * |controlField Dmax (P θ) (X s) i| := by
            have h1 := abs_add_le
              ((drift (P θ) (clampVec R (Xt s)) i - drift (P θ) (X s) i) +
                (D s + ε * δ s) * (controlField Dmax (P θ) (clampVec R (Xt s)) i -
                  controlField Dmax (P θ) (X s) i))
              (ε * δ s * controlField Dmax (P θ) (X s) i)
            have h2 := abs_add_le
              (drift (P θ) (clampVec R (Xt s)) i - drift (P θ) (X s) i)
              ((D s + ε * δ s) * (controlField Dmax (P θ) (clampVec R (Xt s)) i -
                controlField Dmax (P θ) (X s) i))
            rw [abs_mul, abs_mul] at h1
            rw [abs_mul] at h2
            linarith only [h1, h2]
          have hm1 : |D s + ε * δ s| * |controlField Dmax (P θ) (clampVec R (Xt s)) i -
              controlField Dmax (P θ) (X s) i| ≤ (Dmax + |δ s|) * (L * ‖Xt s - X s‖) :=
            mul_le_mul hDε_abs hd2 (abs_nonneg _) (by positivity)
          have hm2 : |ε| * |δ s| * |controlField Dmax (P θ) (X s) i| ≤ M * |ε| * |δ s| := by
            have := mul_le_mul_of_nonneg_left hcf (mul_nonneg (abs_nonneg ε) (abs_nonneg (δ s)))
            linarith
          have hw_eq : L * ‖Xt s - X s‖ + (Dmax + |δ s|) * (L * ‖Xt s - X s‖) =
              w s * ‖Xt s - X s‖ := by dsimp only [w]; ring
          linarith
        have h3 : ∫ s in (0 : ℝ)..t, (M * |ε| * |δ s| + w s * ‖Xt s - X s‖) ≤
            M * Iδ * |ε| + ∫ s in (0 : ℝ)..t, w s * ‖Xt s - X s‖ := by
          have hint1 : IntervalIntegrable (fun s => M * |ε| * |δ s|) volume 0 t :=
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
              (hδ_int.norm.const_mul (M * |ε|))).mono_set
              (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
          have hint2 : IntervalIntegrable (fun s => w s * ‖Xt s - X s‖) volume 0 t := by
            have hsub := hrhs_int.sub hint1
            simpa only [add_sub_cancel_left] using hsub
          rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
          have hleI : ∫ s in (0 : ℝ)..t, |δ s| ≤ Iδ := by
            dsimp only [Iδ]
            have hfull : IntervalIntegrable (fun s => |δ s|) volume 0 T :=
              (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hδ_int.norm
            have hsub1 := hfull.mono_set
              (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
            have hsub2 := hfull.mono_set
              (by rw [uIcc_of_le ht.2, uIcc_of_le hT.le]; exact Icc_subset_Icc ht.1 le_rfl)
            have hnn : 0 ≤ ∫ s in t..T, |δ s| :=
              intervalIntegral.integral_nonneg ht.2 fun _ _ => abs_nonneg _
            linarith [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
          have := mul_le_mul_of_nonneg_left hleI (show 0 ≤ M * |ε| by positivity)
          linarith [show M * |ε| * Iδ = M * Iδ * |ε| by ring]
        exact (h1.trans h2).trans h3
      have hXt_bound : ∀ t ∈ Icc 0 T, ‖Xt t - X t‖ ≤ C₁ * |ε| := by
        intro t ht
        have hgl := gronwall_L1 hT.le hV_cont hw_int hw_nn hGron t ht
        have hW_le : ∫ s in (0 : ℝ)..t, w s ≤ W_T := by
          dsimp only [W_T]
          have hfull : IntervalIntegrable w volume 0 T :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hw_int
          have hsub1 := hfull.mono_set
            (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
          have hsub2 := hfull.mono_set
            (by rw [uIcc_of_le ht.2, uIcc_of_le hT.le]; exact Icc_subset_Icc ht.1 le_rfl)
          have hnn : 0 ≤ ∫ s in t..T, w s :=
            intervalIntegral.integral_nonneg ht.2 fun s hs => hw_nn s ⟨ht.1.trans hs.1, hs.2⟩
          linarith [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
        calc ‖Xt t - X t‖ ≤ (M * Iδ * |ε|) * Real.exp (∫ s in (0 : ℝ)..t, w s) := hgl
          _ ≤ (M * Iδ * |ε|) * Real.exp W_T :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hW_le) (by positivity)
          _ = C₁ * |ε| := by dsimp only [C₁]; ring
      have hXt_le_R : ∀ t ∈ Icc 0 T, ‖Xt t‖ ≤ R := fun t ht => by
        calc ‖Xt t‖ = ‖(Xt t - X t) + X t‖ := by abel_nf
          _ ≤ ‖Xt t - X t‖ + ‖X t‖ := norm_add_le _ _
          _ ≤ C₁ * |ε| + Kmax := add_le_add (hXt_bound t ht) (hX_le_K t ht)
          _ ≤ R := by linarith
      have hXt_sol : IsSolution Dmax (P θ) T (D + ε • δ) (initialState (P θ)) Xt := by
        intro i
        have hcongr : EqOn (fun s => field Dmax (P θ) (Xt s) ((D + ε • δ) s) i)
            (fun s => field Dmax (P θ) (clampVec R (Xt s)) ((D + ε • δ) s) i) (Icc 0 T) :=
          fun s hs => by dsimp only; rw [clampVec_eq_self (hXt_le_R s hs)]
        refine ⟨(hXt_eq i).1.congr_fun hcongr.symm measurableSet_Icc, fun t ht => ?_⟩
        rw [(hXt_eq i).2 t ht]
        congr 1
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le ht.1] at hs
        exact (hcongr ⟨hs.1, hs.2.trans ht.2⟩).symm
      have htraj_sol : IsSolution Dmax (P θ) T (D + ε • δ) (initialState (P θ))
          (trajectory Dmax (P θ) T (D + ε • δ)) :=
        Classical.epsilon_spec ⟨Xt, hXt_sol⟩
      have htraj_eq : EqOn (trajectory Dmax (P θ) T (D + ε • δ)) Xt (Icc 0 T) :=
        isSolution_eqOn hDmax hKmin hT.le (hadm θ).2.2.2.2.2.2.2.1.1 hDε_int htraj_sol hXt_sol
      exact ⟨htraj_sol,
        fun t ht => by rw [htraj_eq ht]; exact hXt_bound t ht,
        fun t ht => by rw [htraj_eq ht]; exact hXt_le_R t ht⟩
    refine ⟨hpart1, ?_⟩
    -- Prove `Continuous (fun θ => costParam P Dmax T ℓ θ (D + ε • δ))` sequentially.
    let _ := TopologicalSpace.metrizableSpaceMetric Θ
    rw [continuous_iff_seqContinuous]
    intro θs θ hθ
    have huc : UniformContinuousOn ℓ (Icc (-((n : ℝ) * R + 1)) ((n : ℝ) * R + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hℓ.continuous.continuousOn
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨δu, hδu, hδu_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (η / (2 * T)) (by positivity)
    -- Show `trajectory ... (P (θs k)) ... (D + ε • δ) → trajectory ... (P θ) ...` uniformly.
    let Kexp : ℝ := Real.exp W_T
    have hKexp_pos : 0 < Kexp := Real.exp_pos _
    let γ : ℝ := (δu / ((n : ℝ) + 1)) / Kexp
    have hγ_pos : 0 < γ := div_pos (by positivity) hKexp_pos
    have hinit_tend :
        Tendsto (fun k => initialState (P (θs k))) atTop (𝓝 (initialState (P θ))) := by
      have hcont : Continuous (fun θ' => initialState (P θ')) := by
        rw [continuous_pi_iff]
        intro i
        exact Continuous.mul (f := fun θ' => (P θ').f i) (g := fun θ' => (P θ').N₀)
          ((continuous_apply i).comp hP.2.2.2.2.2.2.1) hP.2.2.2.2.2.2.2
      exact (hcont.tendsto θ).comp hθ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hinit_tend (γ / 2) (by linarith)
    let J_D : ℝ := T * (1 + Dmax) + Iδ
    have hJD_pos : 0 < J_D := by positivity
    obtain ⟨N₂, hN₂⟩ := tendsto_field_uniform_of_tendsto (R := R) hP hKmin hDmax (by linarith)
      hadm hθ (γ / (2 * J_D)) (by positivity)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have hk₁ : N₁ ≤ k := (le_max_left _ _).trans hk
    have hk₂ : N₂ ≤ k := (le_max_right _ _).trans hk
    let X := trajectory Dmax (P θ) T (D + ε • δ)
    let Xk := trajectory Dmax (P (θs k)) T (D + ε • δ)
    have hX_sol := (hpart1 θ).1
    have hXk_sol := (hpart1 (θs k)).1
    have hX_cont : ContinuousOn X (Icc 0 T) := isSolution_continuousOn hT.le hX_sol
    have hXk_cont : ContinuousOn Xk (Icc 0 T) := isSolution_continuousOn hT.le hXk_sol
    have hV_cont : ContinuousOn (fun t => ‖Xk t - X t‖) (Icc 0 T) := (hXk_cont.sub hX_cont).norm
    have hGron_k : ∀ t ∈ Icc 0 T, ‖Xk t - X t‖ ≤ γ + ∫ s in (0 : ℝ)..t, w s * ‖Xk s - X s‖ := by
      intro t ht
      have hpi_nn : 0 ≤ γ + ∫ s in (0 : ℝ)..t, w s * ‖Xk s - X s‖ := by
        have : 0 ≤ ∫ s in (0 : ℝ)..t, w s * ‖Xk s - X s‖ :=
          intervalIntegral.integral_nonneg ht.1 fun s hs =>
            mul_nonneg (hw_nn s ⟨hs.1, hs.2.trans ht.2⟩) (norm_nonneg _)
        linarith
      rw [pi_norm_le_iff_of_nonneg hpi_nn]
      intro i
      dsimp only [Xk, X]
      rw [Real.norm_eq_abs, Pi.sub_apply, (hXk_sol i).2 t ht, (hX_sol i).2 t ht]
      have hf1 : IntervalIntegrable (fun s => field Dmax (P (θs k)) (Xk s) ((D + ε • δ) s) i)
          volume 0 t :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hXk_sol i).1).mono_set
          (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
      have hf2 : IntervalIntegrable (fun s => field Dmax (P θ) (X s) ((D + ε • δ) s) i)
          volume 0 t :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hX_sol i).1).mono_set
          (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
      have hrew_sub : (initialState (P (θs k)) i +
            ∫ s in (0 : ℝ)..t, field Dmax (P (θs k)) (Xk s) ((D + ε • δ) s) i) -
          (initialState (P θ) i + ∫ s in (0 : ℝ)..t, field Dmax (P θ) (X s) ((D + ε • δ) s) i) =
          (initialState (P (θs k)) i - initialState (P θ) i) +
          ∫ s in (0 : ℝ)..t, (field Dmax (P (θs k)) (Xk s) ((D + ε • δ) s) i -
            field Dmax (P θ) (X s) ((D + ε • δ) s) i) := by
        rw [intervalIntegral.integral_sub hf1 hf2]; ring
      rw [hrew_sub]
      have hA : |initialState (P (θs k)) i - initialState (P θ) i| ≤ γ / 2 := by
        have h1 := hN₁ k hk₁
        rw [dist_eq_norm] at h1
        have h2 : |initialState (P (θs k)) i - initialState (P θ) i| ≤
            ‖initialState (P (θs k)) - initialState (P θ)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (initialState (P (θs k)) - initialState (P θ)) i
        exact h2.trans h1.le
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun s => field Dmax (P (θs k)) (Xk s) ((D + ε • δ) s) i -
          field Dmax (P θ) (X s) ((D + ε • δ) s) i) ht.1
      have hrhs_int : IntervalIntegrable
          (fun s => (γ / (2 * J_D)) * (1 + Dmax + |δ s|) + w s * ‖Xk s - X s‖) volume 0 t := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
        have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
        have hterm1 : IntegrableOn (fun s => (γ / (2 * J_D)) * (1 + Dmax + |δ s|)) (Icc 0 t) :=
          ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
            (IntegrableOn.mono_set hδ_int.norm hsub)).const_mul (γ / (2 * J_D))
        obtain ⟨MV, hMV⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV_cont.mono hsub)
        have hterm2 : IntegrableOn (fun s => w s * ‖Xk s - X s‖) (Icc 0 t) := by
          refine ((hw_int.mono_set hsub).norm.const_mul (max MV 0)).mono'
            ((hw_int.mono_set hsub).aestronglyMeasurable.mul
              ((hV_cont.mono hsub).aestronglyMeasurable measurableSet_Icc)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (max MV 0)]
          have hVs : ‖Xk s - X s‖ ≤ MV := by
            have := hMV s hs; rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
          exact mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg (norm_nonneg _)]; exact hVs.trans (le_max_left _ _))
            (abs_nonneg _)
        exact hterm1.add hterm2
      have h2 : ∫ s in (0 : ℝ)..t, |field Dmax (P (θs k)) (Xk s) ((D + ε • δ) s) i -
            field Dmax (P θ) (X s) ((D + ε • δ) s) i| ≤
          ∫ s in (0 : ℝ)..t, ((γ / (2 * J_D)) * (1 + Dmax + |δ s|) + w s * ‖Xk s - X s‖) := by
        refine intervalIntegral.integral_mono_ae_restrict ht.1 (hf1.sub hf2).abs hrhs_int ?_
        have haeD : ∀ᵐ s ∂(volume.restrict (Icc 0 t)), D s ∈ Icc 0 Dmax :=
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc le_rfl ht.2) hD.2
        filter_upwards [ae_restrict_mem measurableSet_Icc, haeD] with s hs hDs
        have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
        have hlip_s := (hbl (θs k)).2 (Xk s) (X s)
          ((hpart1 (θs k)).2.2 s hsT) ((hpart1 θ).2.2 s hsT)
        have hpar_s := hN₂ k hk₂ (X s) ((hpart1 θ).2.2 s hsT)
        have hDε_abs : |D s + ε * δ s| ≤ Dmax + |δ s| := by
          calc |D s + ε * δ s| ≤ |D s| + |ε * δ s| := abs_add_le _ _
            _ = D s + |ε| * |δ s| := by rw [abs_of_nonneg hDs.1, abs_mul]
            _ ≤ Dmax + 1 * |δ s| :=
                add_le_add hDs.2 (mul_le_mul_of_nonneg_right hε_le1 (abs_nonneg _))
            _ = Dmax + |δ s| := by ring
        have hrew : field Dmax (P (θs k)) (Xk s) ((D + ε • δ) s) i -
            field Dmax (P θ) (X s) ((D + ε • δ) s) i =
            (drift (P (θs k)) (Xk s) i - drift (P (θs k)) (X s) i) +
            (D s + ε * δ s) * (controlField Dmax (P (θs k)) (Xk s) i -
              controlField Dmax (P (θs k)) (X s) i) +
            (drift (P (θs k)) (X s) i - drift (P θ) (X s) i) +
            (D s + ε * δ s) * (controlField Dmax (P (θs k)) (X s) i -
              controlField Dmax (P θ) (X s) i) := by
          simp only [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hrew]
        have hd1 : |drift (P (θs k)) (Xk s) i - drift (P (θs k)) (X s) i| ≤ L * ‖Xk s - X s‖ := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hlip_s.1
        have hd2 : |controlField Dmax (P (θs k)) (Xk s) i -
            controlField Dmax (P (θs k)) (X s) i| ≤ L * ‖Xk s - X s‖ := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hlip_s.2
        have hp1 : |drift (P (θs k)) (X s) i - drift (P θ) (X s) i| ≤ γ / (2 * J_D) := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hpar_s.1
        have hp2 : |controlField Dmax (P (θs k)) (X s) i -
            controlField Dmax (P θ) (X s) i| ≤ γ / (2 * J_D) := by
          rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hpar_s.2
        have htri : |(drift (P (θs k)) (Xk s) i - drift (P (θs k)) (X s) i) +
            (D s + ε * δ s) * (controlField Dmax (P (θs k)) (Xk s) i -
              controlField Dmax (P (θs k)) (X s) i) +
            (drift (P (θs k)) (X s) i - drift (P θ) (X s) i) +
            (D s + ε * δ s) * (controlField Dmax (P (θs k)) (X s) i -
              controlField Dmax (P θ) (X s) i)| ≤
            |drift (P (θs k)) (Xk s) i - drift (P (θs k)) (X s) i| +
            |D s + ε * δ s| * |controlField Dmax (P (θs k)) (Xk s) i -
              controlField Dmax (P (θs k)) (X s) i| +
            |drift (P (θs k)) (X s) i - drift (P θ) (X s) i| +
            |D s + ε * δ s| * |controlField Dmax (P (θs k)) (X s) i -
              controlField Dmax (P θ) (X s) i| := by
          have h1 := abs_add_le
            ((drift (P (θs k)) (Xk s) i - drift (P (θs k)) (X s) i) +
              (D s + ε * δ s) * (controlField Dmax (P (θs k)) (Xk s) i -
                controlField Dmax (P (θs k)) (X s) i) +
              (drift (P (θs k)) (X s) i - drift (P θ) (X s) i))
            ((D s + ε * δ s) * (controlField Dmax (P (θs k)) (X s) i -
              controlField Dmax (P θ) (X s) i))
          have h2 := abs_add_le
            ((drift (P (θs k)) (Xk s) i - drift (P (θs k)) (X s) i) +
              (D s + ε * δ s) * (controlField Dmax (P (θs k)) (Xk s) i -
                controlField Dmax (P (θs k)) (X s) i))
            (drift (P (θs k)) (X s) i - drift (P θ) (X s) i)
          have h3 := abs_add_le
            (drift (P (θs k)) (Xk s) i - drift (P (θs k)) (X s) i)
            ((D s + ε * δ s) * (controlField Dmax (P (θs k)) (Xk s) i -
              controlField Dmax (P (θs k)) (X s) i))
          rw [abs_mul] at h1 h3
          linarith only [h1, h2, h3]
        have hm1 : |D s + ε * δ s| * |controlField Dmax (P (θs k)) (Xk s) i -
            controlField Dmax (P (θs k)) (X s) i| ≤ (Dmax + |δ s|) * (L * ‖Xk s - X s‖) :=
          mul_le_mul hDε_abs hd2 (abs_nonneg _) (by positivity)
        have hm2 : |D s + ε * δ s| * |controlField Dmax (P (θs k)) (X s) i -
            controlField Dmax (P θ) (X s) i| ≤ (Dmax + |δ s|) * (γ / (2 * J_D)) :=
          mul_le_mul hDε_abs hp2 (abs_nonneg _) (by positivity)
        have hw_eq : L * ‖Xk s - X s‖ + (Dmax + |δ s|) * (L * ‖Xk s - X s‖) =
            w s * ‖Xk s - X s‖ := by dsimp only [w]; ring
        have hp_eq : γ / (2 * J_D) + (Dmax + |δ s|) * (γ / (2 * J_D)) =
            (γ / (2 * J_D)) * (1 + Dmax + |δ s|) := by ring
        linarith
      have h3 : ∫ s in (0 : ℝ)..t, ((γ / (2 * J_D)) * (1 + Dmax + |δ s|) + w s * ‖Xk s - X s‖) ≤
          γ / 2 + ∫ s in (0 : ℝ)..t, w s * ‖Xk s - X s‖ := by
        have hint1 :
            IntervalIntegrable (fun s => (γ / (2 * J_D)) * (1 + Dmax + |δ s|)) volume 0 t :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
            (((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hδ_int.norm).const_mul
              (γ / (2 * J_D)))).mono_set
            (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
        have hint2 : IntervalIntegrable (fun s => w s * ‖Xk s - X s‖) volume 0 t := by
          simpa only [add_sub_cancel_left] using hrhs_int.sub hint1
        rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
        have hleJ : ∫ s in (0 : ℝ)..t, (1 + Dmax + |δ s|) ≤ J_D := by
          have hfull : IntervalIntegrable (fun s => 1 + Dmax + |δ s|) volume 0 T :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
              ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add hδ_int.norm)
          have hsub1 := hfull.mono_set
            (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
          have hsub2 := hfull.mono_set
            (by rw [uIcc_of_le ht.2, uIcc_of_le hT.le]; exact Icc_subset_Icc ht.1 le_rfl)
          have hnn : 0 ≤ ∫ s in t..T, (1 + Dmax + |δ s|) :=
            intervalIntegral.integral_nonneg ht.2 fun _ _ => by positivity
          have heqJ : ∫ s in (0 : ℝ)..T, (1 + Dmax + |δ s|) = J_D := by
            rw [intervalIntegral.integral_add (f := fun _ => 1 + Dmax) (g := fun s => |δ s|)
              intervalIntegrable_const
              ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hδ_int.norm)]
            simp [intervalIntegral.integral_const, J_D, Iδ]; ring
          linarith [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
        have hmul : (γ / (2 * J_D)) * (∫ s in (0 : ℝ)..t, (1 + Dmax + |δ s|)) ≤ γ / 2 := by
          calc (γ / (2 * J_D)) * (∫ s in (0 : ℝ)..t, (1 + Dmax + |δ s|))
              ≤ (γ / (2 * J_D)) * J_D := mul_le_mul_of_nonneg_left hleJ (by positivity)
            _ = γ / 2 := by field_simp
        linarith
      exact (abs_add_le _ _).trans (by linarith [h1.trans h2])
    have hXk_diff : ∀ t ∈ Icc 0 T, ‖Xk t - X t‖ ≤ δu / ((n : ℝ) + 1) := by
      intro t ht
      have hgl := gronwall_L1 hT.le hV_cont hw_int hw_nn hGron_k t ht
      have hW_le : ∫ s in (0 : ℝ)..t, w s ≤ W_T := by
        dsimp only [W_T]
        have hfull : IntervalIntegrable w volume 0 T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hw_int
        have hsub1 := hfull.mono_set
          (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
        have hsub2 := hfull.mono_set
          (by rw [uIcc_of_le ht.2, uIcc_of_le hT.le]; exact Icc_subset_Icc ht.1 le_rfl)
        have hnn : 0 ≤ ∫ s in t..T, w s :=
          intervalIntegral.integral_nonneg ht.2 fun s hs => hw_nn s ⟨ht.1.trans hs.1, hs.2⟩
        linarith [intervalIntegral.integral_add_adjacent_intervals hsub1 hsub2]
      calc ‖Xk t - X t‖ ≤ γ * Real.exp (∫ s in (0 : ℝ)..t, w s) := hgl
        _ ≤ γ * Kexp := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hW_le) hγ_pos.le
        _ = δu / ((n : ℝ) + 1) := div_mul_cancel₀ _ (ne_of_gt hKexp_pos)
    rw [Real.dist_eq]
    have hX_c : ContinuousOn (fun t => ℓ (total (X t))) (Icc 0 T) :=
      hℓ.continuous.comp_continuousOn
        ((continuous_finset_sum' _ fun i _ => continuous_apply i).comp_continuousOn hX_cont)
    have hXk_c : ContinuousOn (fun t => ℓ (total (Xk t))) (Icc 0 T) :=
      hℓ.continuous.comp_continuousOn
        ((continuous_finset_sum' _ fun i _ => continuous_apply i).comp_continuousOn hXk_cont)
    have hsub : costParam P Dmax T ℓ (θs k) (D + ε • δ) - costParam P Dmax T ℓ θ (D + ε • δ) =
        ∫ t in (0 : ℝ)..T, (ℓ (total (Xk t)) - ℓ (total (X t))) :=
      (intervalIntegral.integral_sub (hXk_c.intervalIntegrable_of_Icc hT.le)
        (hX_c.intervalIntegrable_of_Icc hT.le)).symm
    dsimp only [Function.comp_apply]
    rw [hsub]
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (C := η / (2 * T))
      (f := fun t => ℓ (total (Xk t)) - ℓ (total (X t))) fun t ht => by
        rw [uIoc_of_le hT.le] at ht
        have ht_mem : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
        have hmem1 : total (Xk t) ∈ Icc (-((n : ℝ) * R + 1)) ((n : ℝ) * R + 1) := by
          have habs := (abs_total_le (Xk t)).trans
            (mul_le_mul_of_nonneg_left ((hpart1 (θs k)).2.2 t ht_mem) (Nat.cast_nonneg _))
          rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
        have hmem2 : total (X t) ∈ Icc (-((n : ℝ) * R + 1)) ((n : ℝ) * R + 1) := by
          have habs := (abs_total_le (X t)).trans
            (mul_le_mul_of_nonneg_left ((hpart1 θ).2.2 t ht_mem) (Nat.cast_nonneg _))
          rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
        have hdist : dist (total (Xk t)) (total (X t)) < δu := by
          rw [Real.dist_eq, total_sub]
          have h1 : |total (Xk t - X t)| ≤ (n : ℝ) * (δu / ((n : ℝ) + 1)) :=
            (abs_total_le _).trans
              (mul_le_mul_of_nonneg_left (hXk_diff t ht_mem) (Nat.cast_nonneg _))
          have h2 : (n : ℝ) * (δu / ((n : ℝ) + 1)) < δu := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
          exact h1.trans_lt h2
        have hlt : |ℓ (total (Xk t)) - ℓ (total (X t))| < η / (2 * T) := by
          simpa [Real.dist_eq] using hδu_uc _ hmem1 _ hmem2 hdist
        rw [Real.norm_eq_abs]; exact hlt.le
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hbound
    have hlt : η / (2 * T) * T < η := by
      have : η / (2 * T) * T = η / 2 := by field_simp
      linarith
    exact hbound.trans_lt hlt
  · refine ⟨1, 0, one_pos, le_rfl, fun _ _ => ⟨fun θ => (hne ⟨θ⟩).elim,
      continuous_iff_continuousAt.mpr fun θ => (hne ⟨θ⟩).elim⟩⟩

/-- Uniform `O(ε²)` adjoint Taylor expansion for `costParam P Dmax T ℓ θ (D + ε • δ)` across
all `θ ∈ Θ` and `|ε| ≤ ε₀`. -/
private lemma single_param_costParam_taylor {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P)
    {Kmin Kmax Dmax T : ℝ} (hKmin : 0 < Kmin) (hDmax : 0 < Dmax) (hT : 0 < T)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ)
    {D δ : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax)
    (hδ : MemLp δ 2 (volume.restrict (Icc 0 T)))
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ D (trajectory Dmax (P θ) T D) (g θ)) :
    ∃ (ε₀ Ctot : ℝ), 0 < ε₀ ∧ 0 ≤ Ctot ∧
      ∀ ε : ℝ, |ε| ≤ ε₀ →
        Continuous (fun θ => costParam P Dmax T ℓ θ (D + ε • δ)) ∧
        ∀ θ : Θ,
          |costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
            ε * ∫ s in (0 : ℝ)..T,
              (∑ i, g θ s i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i) * δ s| ≤
            Ctot * ε ^ 2 := by
  by_cases hne : Nonempty Θ
  · obtain ⟨θ₀⟩ := hne
    obtain ⟨B, hB, hB_all⟩ := exists_uniform_param_bound hP
    obtain ⟨Mg, hMg_nn, hMg⟩ := adjoint_uniform_bound hP hKmin hDmax hT hadm hℓ hD hg
    obtain ⟨ε₀, C₁, hε₀_pos, hC₁_nn, hpert⟩ :=
      perturbed_trajectory_bound_and_continuous hP hKmin hDmax hT hadm hℓ hD hδ
    have hKmax : Kmin ≤ Kmax := (hadm θ₀).2.2.2.2.2.2.2.1.1.trans (hadm θ₀).2.2.2.2.2.2.2.1.2
    let R : ℝ := max Kmax 1 + 1
    have hR : 1 ≤ R := by linarith [le_max_right Kmax 1]
    obtain ⟨M₂, hM₂_nn, hM₂⟩ := taylor_C2_bound hℓ (-((n : ℝ) * R + 1)) ((n : ℝ) * R + 1)
    let L : ℝ := B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) +
      B + (n : ℝ) * B * (1 + 1 / Dmax)
    have hL_nn : 0 ≤ L := by positivity
    let C₂ : ℝ := (n : ℝ) * (B / Kmin) * (1 + 2 * B / Dmax)
    have hδ_int : IntegrableOn δ (Icc 0 T) := hδ.integrable one_le_two
    let Iδ : ℝ := ∫ s in (0 : ℝ)..T, |δ s|
    have hIδ_nn : 0 ≤ Iδ := intervalIntegral.integral_nonneg hT.le fun _ _ => abs_nonneg _
    let Ctot : ℝ := T * M₂ * ((n : ℝ) * C₁) ^ 2 +
      (n : ℝ) * Mg * (T * C₂ * (1 + Dmax) * C₁ ^ 2 + L * C₁ * Iδ)
    refine ⟨ε₀, Ctot, hε₀_pos, by positivity, fun ε hε => ⟨(hpert ε hε).2, fun θ => ?_⟩⟩
    let X := trajectory Dmax (P θ) T D
    let Xε := trajectory Dmax (P θ) T (D + ε • δ)
    let Δ : ℝ → Fin n → ℝ := fun t => Xε t - X t
    have hX_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm θ) hD
    have hXε_sol := ((hpert ε hε).1 θ).1
    have hΔ_bound : ∀ t ∈ Icc 0 T, ‖Δ t‖ ≤ C₁ * |ε| := ((hpert ε hε).1 θ).2.1
    have hXε_le_R : ∀ t ∈ Icc 0 T, ‖Xε t‖ ≤ R := ((hpert ε hε).1 θ).2.2
    have hX_le_R : ∀ t ∈ Icc 0 T, ‖X t‖ ≤ R := fun t ht => by
      have hs := IsSolution.mapsTo_stateSet
        (lt_of_lt_of_le hKmin (hadm θ).2.2.2.2.2.2.2.1.1)
        (hadm θ).2.2.1 (hadm θ).2.2.2.1 (hadm θ).2.2.2.2.1
        hD.2 (initialState_mem_stateSet (hadm θ)) hX_sol t ht
      rw [pi_norm_le_iff_of_nonneg (by linarith)]
      intro i; rw [Real.norm_eq_abs, abs_of_nonneg (hs.1 i)]
      exact ((Finset.single_le_sum (fun j _ => hs.1 j) (Finset.mem_univ i)).trans hs.2).trans
        ((hadm θ).2.2.2.2.2.2.2.1.2.trans (by linarith [le_max_left Kmax 1]))
    have hX_cont : ContinuousOn X (Icc 0 T) := isSolution_continuousOn hT.le hX_sol
    have hXε_cont : ContinuousOn Xε (Icc 0 T) := isSolution_continuousOn hT.le hXε_sol
    have hΔ_cont : ContinuousOn Δ (Icc 0 T) := hXε_cont.sub hX_cont
    have hg_cont : ContinuousOn (g θ) (Icc 0 T) := isAdjoint_continuousOn hT.le (hg θ)
    -- Step 1: Quadratic Taylor remainder on `ℓ`.
    have hℓ_c1 : ContinuousOn (fun t => ℓ (total (Xε t))) (Icc 0 T) :=
      hℓ.continuous.comp_continuousOn
        ((continuous_finset_sum' _ fun i _ => continuous_apply i).comp_continuousOn hXε_cont)
    have hℓ_c0 : ContinuousOn (fun t => ℓ (total (X t))) (Icc 0 T) :=
      hℓ.continuous.comp_continuousOn
        ((continuous_finset_sum' _ fun i _ => continuous_apply i).comp_continuousOn hX_cont)
    have hℓ'_c : ContinuousOn (fun t => deriv ℓ (total (X t)) * total (Δ t)) (Icc 0 T) :=
      ((hℓ.continuous_deriv (by norm_num)).comp_continuousOn
        ((continuous_finset_sum' _ fun i _ => continuous_apply i).comp_continuousOn hX_cont)).mul
        ((continuous_finset_sum' _ fun i _ => continuous_apply i).comp_continuousOn hΔ_cont)
    have hstep1 : |costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
        ∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)| ≤
        T * M₂ * ((n : ℝ) * C₁) ^ 2 * ε ^ 2 := by
      have heq : costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
            ∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t) =
          ∫ t in (0 : ℝ)..T, (ℓ (total (Xε t)) - ℓ (total (X t)) -
            deriv ℓ (total (X t)) * total (Δ t)) := by
        dsimp only [costParam]
        have hsub1 := intervalIntegral.integral_sub
          (hℓ_c1.intervalIntegrable_of_Icc (μ := volume) hT.le)
          (hℓ_c0.intervalIntegrable_of_Icc (μ := volume) hT.le)
        have hsub2 := intervalIntegral.integral_sub
          ((hℓ_c1.intervalIntegrable_of_Icc (μ := volume) hT.le).sub
            (hℓ_c0.intervalIntegrable_of_Icc (μ := volume) hT.le))
          (hℓ'_c.intervalIntegrable_of_Icc (μ := volume) hT.le)
        linarith
      rw [heq]
      have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M₂ * ((n : ℝ) * C₁) ^ 2 * ε ^ 2)
        (f := fun t => ℓ (total (Xε t)) - ℓ (total (X t)) -
          deriv ℓ (total (X t)) * total (Δ t)) fun t ht => by
          rw [uIoc_of_le hT.le] at ht
          have ht_mem : t ∈ Icc 0 T := ⟨ht.1.le, ht.2⟩
          have hmem1 : total (Xε t) ∈ Icc (-((n : ℝ) * R + 1)) ((n : ℝ) * R + 1) := by
            have habs := (abs_total_le (Xε t)).trans
              (mul_le_mul_of_nonneg_left (hXε_le_R t ht_mem) (Nat.cast_nonneg _))
            rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
          have hmem2 : total (X t) ∈ Icc (-((n : ℝ) * R + 1)) ((n : ℝ) * R + 1) := by
            have habs := (abs_total_le (X t)).trans
              (mul_le_mul_of_nonneg_left (hX_le_R t ht_mem) (Nat.cast_nonneg _))
            rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩
          have htay := hM₂ (total (X t)) hmem2 (total (Xε t)) hmem1
          rw [total_sub] at htay
          have htot_le : |total (Δ t)| ≤ (n : ℝ) * C₁ * |ε| := by
            calc |total (Δ t)| ≤ (n : ℝ) * ‖Δ t‖ := abs_total_le (Δ t)
              _ ≤ (n : ℝ) * (C₁ * |ε|) :=
                  mul_le_mul_of_nonneg_left (hΔ_bound t ht_mem) (Nat.cast_nonneg _)
              _ = (n : ℝ) * C₁ * |ε| := by ring
          have hsq : total (Δ t) ^ 2 ≤ ((n : ℝ) * C₁) ^ 2 * ε ^ 2 := by
            calc total (Δ t) ^ 2 = |total (Δ t)| ^ 2 := (sq_abs _).symm
              _ ≤ ((n : ℝ) * C₁ * |ε|) ^ 2 :=
                  pow_le_pow_left₀ (abs_nonneg _) htot_le 2
              _ = ((n : ℝ) * C₁) ^ 2 * |ε| ^ 2 := by ring
              _ = ((n : ℝ) * C₁) ^ 2 * ε ^ 2 := by rw [sq_abs]
          rw [Real.norm_eq_abs]
          exact htay.trans (by nlinarith [hM₂_nn])
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hbound
      linarith [show M₂ * ((n : ℝ) * C₁) ^ 2 * ε ^ 2 * T =
        T * M₂ * ((n : ℝ) * C₁) ^ 2 * ε ^ 2 by ring]
    -- Step 2: Adjoint pairing via triangular Fubini on `[0, T]`.
    have hfub_j : ∀ j : Fin n,
        ∫ t in (0 : ℝ)..T, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j * Δ t j =
        ∫ s in (0 : ℝ)..T, g θ s j *
          (field Dmax (P θ) (Xε s) ((D + ε • δ) s) j - field Dmax (P θ) (X s) (D s) j) := by
      intro j
      have hΔ_int : ∀ t ∈ Icc 0 T, Δ t j = ∫ s in (0 : ℝ)..t,
          (field Dmax (P θ) (Xε s) ((D + ε • δ) s) j - field Dmax (P θ) (X s) (D s) j) := by
        intro t ht
        dsimp only [Δ, Xε, X]; rw [Pi.sub_apply, (hXε_sol j).2 t ht, (hX_sol j).2 t ht,
          add_sub_add_left_eq_sub]
        have hf1 : IntervalIntegrable (fun s => field Dmax (P θ) (Xε s) ((D + ε • δ) s) j)
            volume 0 t :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hXε_sol j).1).mono_set
            (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
        have hf2 : IntervalIntegrable (fun s => field Dmax (P θ) (X s) (D s) j) volume 0 t :=
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr (hX_sol j).1).mono_set
            (by rw [uIcc_of_le ht.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl ht.2)
        exact (intervalIntegral.integral_sub hf1 hf2).symm
      have hlhs : ∫ t in (0 : ℝ)..T, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j * Δ t j =
          ∫ t in (0 : ℝ)..T, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j *
            ∫ s in (0 : ℝ)..t,
              (field Dmax (P θ) (Xε s) ((D + ε • δ) s) j - field Dmax (P θ) (X s) (D s) j) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hT.le] at ht; rw [hΔ_int t ht]
      have hrhs : ∫ s in (0 : ℝ)..T, g θ s j *
            (field Dmax (P θ) (Xε s) ((D + ε • δ) s) j - field Dmax (P θ) (X s) (D s) j) =
          ∫ s in (0 : ℝ)..T, (∫ t in s..T, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j) *
            (field Dmax (P θ) (Xε s) ((D + ε • δ) s) j - field Dmax (P θ) (X s) (D s) j) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [uIcc_of_le hT.le] at hs; rw [(hg θ j).2 s hs]
      rw [hlhs, hrhs]
      exact integral_fubini_triangle hT.le (hg θ j).1 ((hXε_sol j).1.sub (hX_sol j).1)
    -- Sum `hfub_j` over `j : Fin n`, cancel the linear `g • fieldDeriv (Δ)` term!
    have hsum_fub :
        ∑ j : Fin n, ∫ t in (0 : ℝ)..T, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j * Δ t j =
        ∑ j : Fin n, ∫ s in (0 : ℝ)..T, g θ s j *
          (field Dmax (P θ) (Xε s) ((D + ε • δ) s) j - field Dmax (P θ) (X s) (D s) j) :=
      Finset.sum_congr rfl fun j _ => hfub_j j
    -- Integrability of each summand on `[0, T]` to pull `∑` inside `∫`:
    have hint_L : ∀ j : Fin n, IntervalIntegrable
        (fun t => adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j * Δ t j) volume 0 T := by
      intro j
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
      refine ((hg θ j).1.norm.const_mul (C₁ * |ε|)).mono'
        ((hg θ j).1.aestronglyMeasurable.mul
          (((continuous_apply j).comp_continuousOn hΔ_cont).aestronglyMeasurable
            measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (C₁ * |ε|)]
      have hΔj : |Δ t j| ≤ C₁ * |ε| := by
        rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (Δ t) j).trans (hΔ_bound t ht)
      exact mul_le_mul_of_nonneg_left hΔj (abs_nonneg _)
    have hint_R : ∀ j : Fin n, IntervalIntegrable
        (fun s => g θ s j *
          (field Dmax (P θ) (Xε s) ((D + ε • δ) s) j - field Dmax (P θ) (X s) (D s) j))
        volume 0 T := by
      intro j
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
      refine (((hXε_sol j).1.sub (hX_sol j).1).norm.const_mul Mg).mono'
        ((((continuous_apply j).comp_continuousOn hg_cont).aestronglyMeasurable
          measurableSet_Icc).mul ((hXε_sol j).1.sub (hX_sol j).1).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      have hgj : |g θ s j| ≤ Mg := by
        rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (g θ s) j).trans (hMg θ s hs)
      exact mul_le_mul_of_nonneg_right hgj (abs_nonneg _)
    rw [← intervalIntegral.integral_finsetSum fun j _ => hint_L j,
      ← intervalIntegral.integral_finsetSum fun j _ => hint_R j] at hsum_fub
    -- Integrability of the linear term `g • controlField * δ`:
    have hint_lin : IntervalIntegrable (fun s =>
        ε * ((∑ i, g θ s i * controlField Dmax (P θ) (X s) i) * δ s)) volume 0 T := by
      refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
      have hcf_c : ContinuousOn (fun s => ∑ i, g θ s i * controlField Dmax (P θ) (X s) i)
          (Icc 0 T) := by
        have hsum_c : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
            ∑ i, q.1 i * controlField Dmax (P θ) q.2 i) :=
          continuous_finset_sum' _ fun i _ =>
            ((continuous_apply i).comp continuous_fst).mul
              (((continuous_apply i).comp (continuous_controlField Dmax (P θ))).comp continuous_snd)
        exact hsum_c.comp_continuousOn (hg_cont.prodMk hX_cont)
      obtain ⟨Mcf, hMcf⟩ := isCompact_Icc.exists_bound_of_continuousOn hcf_c
      refine ((hδ_int.norm.const_mul (|ε| * max Mcf 0))).mono'
        ((hcf_c.aestronglyMeasurable measurableSet_Icc |>.mul
          hδ_int.aestronglyMeasurable).const_mul ε) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
      have hcf_le : |∑ i, g θ s i * controlField Dmax (P θ) (X s) i| ≤ max Mcf 0 := by
        have h := hMcf s hs; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
      calc |ε| * (|∑ i, g θ s i * controlField Dmax (P θ) (X s) i| * |δ s|)
          ≤ |ε| * (max Mcf 0 * |δ s|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcf_le (abs_nonneg _))
              (abs_nonneg _)
        _ = |ε| * max Mcf 0 * |δ s| := by ring
    -- Subtract the `∑_j g_j * fieldDeriv (Δ)_j` term (which cancels identically!) to get the exact
    -- remainder identity.
    have hrem_eq : (∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)) -
          ε * (∫ s in (0 : ℝ)..T,
            (∑ i, g θ s i * controlField Dmax (P θ) (X s) i) * δ s) =
        ∫ s in (0 : ℝ)..T, ∑ i, g θ s i *
          ((field Dmax (P θ) (Xε s) (D s) i - field Dmax (P θ) (X s) (D s) i -
              fieldDeriv Dmax (P θ) (X s) (D s) (Δ s) i) +
            ε * δ s * (controlField Dmax (P θ) (Xε s) i - controlField Dmax (P θ) (X s) i)) := by
      -- First rewrite LHS of `hsum_fub` algebraically:
      have hlhs_alg : ∀ t,
          (∑ j : Fin n, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j * Δ t j) =
          deriv ℓ (total (X t)) * total (Δ t) +
          ∑ i : Fin n, g θ t i * fieldDeriv Dmax (P θ) (X t) (D t) (Δ t) i := by
        intro t
        have hdecomp_Δ : Δ t = ∑ j : Fin n, Δ t j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
          funext l; simp [Finset.sum_apply, Pi.single_apply]
        have hlin_f : ∀ i, fieldDeriv Dmax (P θ) (X t) (D t) (Δ t) i =
            ∑ j : Fin n, Δ t j * fieldDeriv Dmax (P θ) (X t) (D t) (Pi.single j 1) i := by
          intro i
          conv_lhs => rw [hdecomp_Δ]
          rw [map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ => by
            rw [map_smul, Pi.smul_apply, smul_eq_mul]
        simp_rw [adjointRHS, fderiv_field_eq, add_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, total]
        congr 1
        simp_rw [Finset.sum_mul, hlin_f, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      have hint_L_sum : IntervalIntegrable
          (fun t => ∑ j, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j * Δ t j) volume 0 T :=
        (IntervalIntegrable.sum Finset.univ fun j _ => hint_L j).congr fun t _ =>
          Finset.sum_apply t _ _
      have hint_R_sum : IntervalIntegrable
          (fun s => ∑ i, g θ s i *
            (field Dmax (P θ) (Xε s) ((D + ε • δ) s) i - field Dmax (P θ) (X s) (D s) i))
          volume 0 T :=
        (IntervalIntegrable.sum Finset.univ fun j _ => hint_R j).congr fun s _ =>
          Finset.sum_apply s _ _
      have hlin_int : IntervalIntegrable
          (fun t => ∑ i : Fin n, g θ t i * fieldDeriv Dmax (P θ) (X t) (D t) (Δ t) i)
          volume 0 T := by
        have h1 := hint_L_sum.sub (hℓ'_c.intervalIntegrable_of_Icc (μ := volume) hT.le)
        refine h1.congr fun t _ => by rw [hlhs_alg t]; ring
      have h_eq1 : ∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t) =
          (∫ s in (0 : ℝ)..T, ∑ i, g θ s i *
            (field Dmax (P θ) (Xε s) ((D + ε • δ) s) i - field Dmax (P θ) (X s) (D s) i)) -
          ∫ s in (0 : ℝ)..T, ∑ i, g θ s i * fieldDeriv Dmax (P θ) (X s) (D s) (Δ s) i := by
        have hsum_l : (∫ t in (0 : ℝ)..T,
              ∑ j, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j * Δ t j) =
            (∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)) +
            ∫ t in (0 : ℝ)..T, ∑ i, g θ t i * fieldDeriv Dmax (P θ) (X t) (D t) (Δ t) i := by
          rw [← intervalIntegral.integral_add
            (hℓ'_c.intervalIntegrable_of_Icc (μ := volume) hT.le) hlin_int]
          exact intervalIntegral.integral_congr fun t _ => hlhs_alg t
        linarith
      rw [h_eq1, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub hint_R_sum hlin_int,
        ← intervalIntegral.integral_sub (hint_R_sum.sub hlin_int) hint_lin]
      refine intervalIntegral.integral_congr fun s _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    -- Step 3: Bound the remainder integral by `O(ε²)`.
    have hstep2 : |(∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)) -
        ε * (∫ s in (0 : ℝ)..T,
          (∑ i, g θ s i * controlField Dmax (P θ) (X s) i) * δ s)| ≤
        ((n : ℝ) * Mg * (T * C₂ * (1 + Dmax) * C₁ ^ 2 + L * C₁ * Iδ)) * ε ^ 2 := by
      rw [hrem_eq]
      let rem : ℝ → ℝ := fun s => ∑ i, g θ s i *
        ((field Dmax (P θ) (Xε s) (D s) i - field Dmax (P θ) (X s) (D s) i -
            fieldDeriv Dmax (P θ) (X s) (D s) (Δ s) i) +
          ε * δ s * (controlField Dmax (P θ) (Xε s) i - controlField Dmax (P θ) (X s) i))
      have hrem_int : IntervalIntegrable rem volume 0 T := by
        have hint_L_sum : IntervalIntegrable
            (fun t => ∑ j, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j * Δ t j) volume 0 T :=
          (IntervalIntegrable.sum Finset.univ fun j _ => hint_L j).congr fun t _ =>
            Finset.sum_apply t _ _
        have hint_R_sum : IntervalIntegrable
            (fun s => ∑ i, g θ s i *
              (field Dmax (P θ) (Xε s) ((D + ε • δ) s) i - field Dmax (P θ) (X s) (D s) i))
            volume 0 T :=
          (IntervalIntegrable.sum Finset.univ fun j _ => hint_R j).congr fun s _ =>
            Finset.sum_apply s _ _
        have hlin_int : IntervalIntegrable
            (fun t => ∑ i : Fin n, g θ t i * fieldDeriv Dmax (P θ) (X t) (D t) (Δ t) i)
            volume 0 T := by
          have hlhs_alg : ∀ t,
              (∑ j : Fin n, adjointRHS Dmax (P θ) ℓ (X t) (D t) (g θ t) j * Δ t j) =
              deriv ℓ (total (X t)) * total (Δ t) +
              ∑ i : Fin n, g θ t i * fieldDeriv Dmax (P θ) (X t) (D t) (Δ t) i := by
            intro t
            have hdecomp_Δ : Δ t = ∑ j : Fin n, Δ t j • (Pi.single j (1 : ℝ) : Fin n → ℝ) := by
              funext l; simp [Finset.sum_apply, Pi.single_apply]
            have hlin_f : ∀ i, fieldDeriv Dmax (P θ) (X t) (D t) (Δ t) i =
                ∑ j : Fin n, Δ t j * fieldDeriv Dmax (P θ) (X t) (D t) (Pi.single j 1) i := by
              intro i; conv_lhs => rw [hdecomp_Δ]
              rw [map_sum, Finset.sum_apply]
              refine Finset.sum_congr rfl fun j _ => by
                rw [map_smul, Pi.smul_apply, smul_eq_mul]
            simp_rw [adjointRHS, fderiv_field_eq, add_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, total]
            congr 1; simp_rw [Finset.sum_mul, hlin_f, Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
          exact (hint_L_sum.sub
            (hℓ'_c.intervalIntegrable_of_Icc (μ := volume) hT.le)).congr fun t _ => by
              rw [hlhs_alg t]; ring
        refine ((hint_R_sum.sub hlin_int).sub hint_lin).congr fun s _ => ?_
        dsimp only [rem]
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [field, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := rem) hT.le
      have hrhs_int : IntervalIntegrable
          (fun s => (n : ℝ) * Mg * (C₂ * (1 + Dmax) * C₁ ^ 2 + L * C₁ * |δ s|) * ε ^ 2)
          volume 0 T := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
        have h1 : IntegrableOn (fun s => C₂ * (1 + Dmax) * C₁ ^ 2 + L * C₁ * |δ s|) (Icc 0 T) :=
          (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hδ_int.norm.const_mul (L * C₁))
        exact (h1.const_mul ((n : ℝ) * Mg)).mul_const (ε ^ 2)
      have h2 : ∫ s in (0 : ℝ)..T, |rem s| ≤
          ∫ s in (0 : ℝ)..T,
            (n : ℝ) * Mg * (C₂ * (1 + Dmax) * C₁ ^ 2 + L * C₁ * |δ s|) * ε ^ 2 := by
        refine intervalIntegral.integral_mono_ae_restrict hT.le hrem_int.abs hrhs_int ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, hD.2] with s hs hDs
        have hBθ := hB_all θ
        have hDabs : |D s| ≤ Dmax := by rw [abs_of_nonneg hDs.1]; exact hDs.2
        have hbl_s := field_bound_lip hDmax hKmin hB hR hBθ.1 hBθ.2.1 hBθ.2.2.1 hBθ.2.2.2.1
          hBθ.2.2.2.2.1 (hadm θ).2.2.2.2.2.2.2.1.1
        have htay_s := norm_field_taylor_rem hDmax hKmin hB hBθ.1 hBθ.2.1
          (hadm θ).2.2.2.2.2.2.2.1.1 (X s) (Δ s) (D s)
        have hXε_eq : X s + Δ s = Xε s := by dsimp only [Δ]; abel
        rw [hXε_eq] at htay_s
        have hΔ_sq : ‖Δ s‖ ^ 2 ≤ C₁ ^ 2 * ε ^ 2 := by
          calc ‖Δ s‖ ^ 2 ≤ (C₁ * |ε|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hΔ_bound s hs) 2
            _ = C₁ ^ 2 * |ε| ^ 2 := by ring
            _ = C₁ ^ 2 * ε ^ 2 := by rw [sq_abs]
        have hterm1 : ∀ i, |field Dmax (P θ) (Xε s) (D s) i - field Dmax (P θ) (X s) (D s) i -
            fieldDeriv Dmax (P θ) (X s) (D s) (Δ s) i| ≤ C₂ * (1 + Dmax) * C₁ ^ 2 * ε ^ 2 := by
          intro i
          rw [← Real.norm_eq_abs]
          have hni : ‖field Dmax (P θ) (Xε s) (D s) i - field Dmax (P θ) (X s) (D s) i -
              fieldDeriv Dmax (P θ) (X s) (D s) (Δ s) i‖ ≤
              C₂ * (1 + |D s|) * ‖Δ s‖ ^ 2 :=
            (norm_le_pi_norm (field Dmax (P θ) (Xε s) (D s) - field Dmax (P θ) (X s) (D s) -
              fieldDeriv Dmax (P θ) (X s) (D s) (Δ s)) i).trans htay_s
          calc ‖field Dmax (P θ) (Xε s) (D s) i - field Dmax (P θ) (X s) (D s) i -
                  fieldDeriv Dmax (P θ) (X s) (D s) (Δ s) i‖
              ≤ C₂ * (1 + |D s|) * ‖Δ s‖ ^ 2 := hni
            _ ≤ C₂ * (1 + Dmax) * (C₁ ^ 2 * ε ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hΔ_sq
                  (sq_nonneg _) (by positivity)
            _ = C₂ * (1 + Dmax) * C₁ ^ 2 * ε ^ 2 := by ring
        have hterm2 : ∀ i, |ε * δ s * (controlField Dmax (P θ) (Xε s) i -
            controlField Dmax (P θ) (X s) i)| ≤ L * C₁ * |δ s| * ε ^ 2 := by
          intro i
          rw [abs_mul, abs_mul]
          have hcf_lip : |controlField Dmax (P θ) (Xε s) i - controlField Dmax (P θ) (X s) i| ≤
              L * (C₁ * |ε|) := by
            rw [← Real.norm_eq_abs]
            exact ((norm_le_pi_norm _ i).trans
              (hbl_s.2 (Xε s) (X s) (hXε_le_R s hs) (hX_le_R s hs)).2).trans
              (mul_le_mul_of_nonneg_left (hΔ_bound s hs) hL_nn)
          calc |ε| * |δ s| * |controlField Dmax (P θ) (Xε s) i -
                  controlField Dmax (P θ) (X s) i|
              ≤ |ε| * |δ s| * (L * (C₁ * |ε|)) :=
                mul_le_mul_of_nonneg_left hcf_lip (mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ = L * C₁ * |δ s| * |ε| ^ 2 := by ring
            _ = L * C₁ * |δ s| * ε ^ 2 := by rw [sq_abs]
        dsimp only [rem]
        calc |∑ i, g θ s i * ((field Dmax (P θ) (Xε s) (D s) i - field Dmax (P θ) (X s) (D s) i -
                fieldDeriv Dmax (P θ) (X s) (D s) (Δ s) i) +
              ε * δ s * (controlField Dmax (P θ) (Xε s) i - controlField Dmax (P θ) (X s) i))|
            ≤ ∑ i, |g θ s i| * (|field Dmax (P θ) (Xε s) (D s) i - field Dmax (P θ) (X s) (D s) i -
                fieldDeriv Dmax (P θ) (X s) (D s) (Δ s) i| +
              |ε * δ s * (controlField Dmax (P θ) (Xε s) i -
                controlField Dmax (P θ) (X s) i)|) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
          _ ≤ ∑ _i : Fin n, Mg * (C₂ * (1 + Dmax) * C₁ ^ 2 * ε ^ 2 + L * C₁ * |δ s| * ε ^ 2) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hgi : |g θ s i| ≤ Mg := by
                rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm (g θ s) i).trans (hMg θ s hs)
              exact mul_le_mul hgi (add_le_add (hterm1 i) (hterm2 i)) (by positivity) hMg_nn
          _ = (n : ℝ) * Mg * (C₂ * (1 + Dmax) * C₁ ^ 2 + L * C₁ * |δ s|) * ε ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have h3 : ∫ s in (0 : ℝ)..T,
            (n : ℝ) * Mg * (C₂ * (1 + Dmax) * C₁ ^ 2 + L * C₁ * |δ s|) * ε ^ 2 =
          ((n : ℝ) * Mg * (T * C₂ * (1 + Dmax) * C₁ ^ 2 + L * C₁ * Iδ)) * ε ^ 2 := by
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add (f := fun _ => C₂ * (1 + Dmax) * C₁ ^ 2)
            (g := fun s => L * C₁ * |δ s|) intervalIntegrable_const
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
              (hδ_int.norm.const_mul (L * C₁))),
          intervalIntegral.integral_const_mul (r := L * C₁)]
        dsimp only [Iδ]
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      exact (h1.trans h2).trans (le_of_eq h3)
    -- Combine Step 1 and Step 2!
    have hsplit : costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
          ε * ∫ s in (0 : ℝ)..T,
            (∑ i, g θ s i * controlField Dmax (P θ) (X s) i) * δ s =
        (costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
          ∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)) +
        ((∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)) -
          ε * ∫ s in (0 : ℝ)..T,
            (∑ i, g θ s i * controlField Dmax (P θ) (X s) i) * δ s) := by ring
    rw [hsplit]
    calc |(costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
            ∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)) +
          ((∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)) -
            ε * ∫ s in (0 : ℝ)..T,
              (∑ i, g θ s i * controlField Dmax (P θ) (X s) i) * δ s)|
        ≤ |costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
            ∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)| +
          |(∫ t in (0 : ℝ)..T, deriv ℓ (total (X t)) * total (Δ t)) -
            ε * ∫ s in (0 : ℝ)..T,
              (∑ i, g θ s i * controlField Dmax (P θ) (X s) i) * δ s| := abs_add_le _ _
      _ ≤ T * M₂ * ((n : ℝ) * C₁) ^ 2 * ε ^ 2 +
          ((n : ℝ) * Mg * (T * C₂ * (1 + Dmax) * C₁ ^ 2 + L * C₁ * Iδ)) * ε ^ 2 :=
          add_le_add hstep1 hstep2
      _ = Ctot * ε ^ 2 := by dsimp only [Ctot]; ring
  · refine ⟨1, 0, one_pos, le_rfl, fun _ _ =>
      ⟨continuous_iff_continuousAt.mpr fun θ => (hne ⟨θ⟩).elim,
        fun θ => (hne ⟨θ⟩).elim⟩⟩

end AdjointAndDifferentiability

@[expose] public section

/-- **Gradient of the ensemble cost** (Scagliotti et al., Proposition 2.5 and Corollary 2.6). Let
`Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a probability measure on `Θ`.
Let `P : Θ → Params n` be a continuous family (`IsContinuousFamily`) of parameter vectors that are
admissible (`Params.IsAdmissible`) for bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let
`D_max > 0`, `T > 0`, and let `ℓ` be a nonnegative `C²` penalty. Let `D` be an admissible dose
(`admissibleDoses`), let `δ` be square integrable on `[0, T]`, and for every `θ` let `g^θ` solve
the backward adjoint equation `ġ = -ℓ'(N) 𝟏ᵀ - g ∂ₓF(X, D)`, `g(T) = 0` along the trajectory
`X_D^θ` (`IsAdjoint`, `trajectory`). Then `ε ↦ 𝒥(D + ε δ)` (`ensembleCost`) is differentiable at
`ε = 0` with derivative `∫₀ᵀ ψ(t) δ(t) dt`, where
`ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_D^θ(t)) dμ(θ)` (`switchingFunction`), so that `∇_D 𝒥 = ψ`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Proposition 2.5,
Corollary 2.6 and equation (2.23). -/
theorem hasDerivAt_ensembleCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ)
    {D δ : ℝ → ℝ} (hD : D ∈ admissibleDoses T Dmax)
    (hδ : MemLp δ 2 (volume.restrict (Icc 0 T))) {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ D (trajectory Dmax (P θ) T D) (g θ)) :
    HasDerivAt (fun ε : ℝ => ensembleCost (μ : Measure Θ) P Dmax T ℓ (D + ε • δ))
      (∫ t in (0 : ℝ)..T, switchingFunction (μ : Measure Θ) P Dmax T D g t * δ t) 0 := by
  have _ := hℓ0
  obtain ⟨ε₀, Ctot, hε₀_pos, hCtot_nn, htay⟩ :=
    single_param_costParam_taylor hP hKmin hDmax hT hadm hℓ hD hδ hg
  have hfub := (switchingFunction_integrable_and_fubini hP hKmin hDmax hT hadm hℓ μ hD hδ hg).2
  have hint0 : Integrable (fun θ => costParam P Dmax T ℓ θ D) (μ : Measure Θ) :=
    (BoundedContinuousFunction.mkOfCompact ⟨fun θ => costParam P Dmax T ℓ θ D,
      continuous_costParam hP hKmin hDmax hT hadm hℓ hD⟩).integrable (μ := (μ : Measure Θ))
  -- Also `θ ↦ ∫₀ᵀ (∑ i, g θ s i * controlField (P θ) (X^θ s) i) * δ s ds` is integrable w.r.t. `μ`
  -- (by `single_param_costParam_taylor` at `ε = ε₀`!).
  have hint_lin : Integrable (fun θ => ∫ s in (0 : ℝ)..T,
      (∑ i, g θ s i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i) * δ s)
      (μ : Measure Θ) := by
    have hε0_int : Integrable (fun θ => costParam P Dmax T ℓ θ (D + ε₀ • δ)) (μ : Measure Θ) :=
      (BoundedContinuousFunction.mkOfCompact ⟨fun θ => costParam P Dmax T ℓ θ (D + ε₀ • δ),
        (htay ε₀ (by rw [abs_of_pos hε₀_pos])).1⟩).integrable (μ := (μ : Measure Θ))
    -- Wait: we already proved `Kδ` is integrable on `μ.prod ν`, so `integral_prod_left` gives this!
    -- Even simpler: use `htay ε₀`? No, we need `AEStronglyMeasurable` too!
    -- Let's get it directly from `switchingFunction_integrable_and_fubini`'s bound:
    -- Wait: `hrem_int` is integrable on `μ`, wait: we can just prove `Integrable` via Fubini or
    -- note that `|costParam θ (D + ε • δ) - costParam θ D - ε * lin θ| ≤ Ctot * ε^2` is
    -- continuous? Let's get `hint_lin` cleanly by checking `lin` is continuous in `θ`!
    have hlin_cont : Continuous (fun θ => ∫ s in (0 : ℝ)..T,
        (∑ i, g θ s i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i) * δ s) := by
      let _ := TopologicalSpace.metrizableSpaceMetric Θ
      rw [continuous_iff_seqContinuous]
      intro θs θ hθ
      -- Since `g (θs k) → g θ` and `X (θs k) → X θ` uniformly on `[0, T]` and `δ ∈ L¹`,
      -- `∫₀ᵀ (K (θs k, s) - K (θ, s)) * δ s ds → 0`!
      have hδ_int : IntegrableOn δ (Icc 0 T) := hδ.integrable one_le_two
      let Iδ : ℝ := ∫ s in (0 : ℝ)..T, |δ s|
      have hIδ_nn : 0 ≤ Iδ := intervalIntegral.integral_nonneg hT.le fun _ _ => abs_nonneg _
      obtain ⟨B, hB, hB_all⟩ := exists_uniform_param_bound hP
      obtain ⟨Mg, hMg_nn, hMg⟩ := adjoint_uniform_bound hP hKmin hDmax hT hadm hℓ hD hg
      have hKmax : Kmin ≤ Kmax := (hadm θ).2.2.2.2.2.2.2.1.1.trans (hadm θ).2.2.2.2.2.2.2.1.2
      let R : ℝ := max Kmax 1
      have hR : 1 ≤ R := le_max_right _ _
      let M : ℝ := B * (1 + (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) * R +
        B * R + (n : ℝ) * B * (1 + 1 / Dmax) * R
      let L : ℝ := B * (1 + 2 * (n : ℝ) * R / Kmin) * (1 + 2 * B / Dmax) +
        B + (n : ℝ) * B * (1 + 1 / Dmax)
      rw [Metric.tendsto_atTop]
      intro η hη
      let denom : ℝ := ((n : ℝ) + 1) * (M + Mg * (L + 1) + 1) * (Iδ + 1)
      have hden_pos : 0 < denom := by positivity
      obtain ⟨N₁, hN₁⟩ := tendsto_adjoint_of_tendsto hP hKmin hDmax hT hadm hℓ hD hg hθ
        (η / (3 * denom)) (by positivity)
      obtain ⟨N₂, hN₂⟩ := tendsto_trajectory_of_weakL2Tendsto hP hKmin hDmax hT hadm hθ
        (fun _ => hD) ⟨hD.1, fun _ _ => tendsto_const_nhds⟩ (η / (3 * denom)) (by positivity)
      obtain ⟨N₃, hN₃⟩ := tendsto_field_uniform_of_tendsto (R := R) hP hKmin hDmax (by linarith)
        hadm hθ (η / (3 * denom)) (by positivity)
      refine ⟨max (max N₁ N₂) N₃, fun k hk => ?_⟩
      have hk₁ : N₁ ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
      have hk₂ : N₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
      have hk₃ : N₃ ≤ k := (le_max_right _ _).trans hk
      have hdiff_pt : ∀ s ∈ Icc 0 T,
          |(∑ i, g (θs k) s i * controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i) -
            (∑ i, g θ s i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i)| ≤
          η / (2 * (Iδ + 1)) := by
        intro s hs
        have hX_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm θ) hD
        have hXk_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm (θs k)) hD
        have hX_le_R : ‖trajectory Dmax (P θ) T D s‖ ≤ R := by
          have hst := IsSolution.mapsTo_stateSet
            (lt_of_lt_of_le hKmin (hadm θ).2.2.2.2.2.2.2.1.1)
            (hadm θ).2.2.1 (hadm θ).2.2.2.1 (hadm θ).2.2.2.2.1
            hD.2 (initialState_mem_stateSet (hadm θ)) hX_sol s hs
          rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro i; rw [Real.norm_eq_abs, abs_of_nonneg (hst.1 i)]
          exact ((Finset.single_le_sum (fun j _ => hst.1 j) (Finset.mem_univ i)).trans hst.2).trans
            ((hadm θ).2.2.2.2.2.2.2.1.2.trans (le_max_left _ _))
        have hXk_le_R : ‖trajectory Dmax (P (θs k)) T D s‖ ≤ R := by
          have hst := IsSolution.mapsTo_stateSet
            (lt_of_lt_of_le hKmin (hadm (θs k)).2.2.2.2.2.2.2.1.1)
            (hadm (θs k)).2.2.1 (hadm (θs k)).2.2.2.1 (hadm (θs k)).2.2.2.2.1
            hD.2 (initialState_mem_stateSet (hadm (θs k))) hXk_sol s hs
          rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro i; rw [Real.norm_eq_abs, abs_of_nonneg (hst.1 i)]
          exact ((Finset.single_le_sum (fun j _ => hst.1 j) (Finset.mem_univ i)).trans hst.2).trans
            ((hadm (θs k)).2.2.2.2.2.2.2.1.2.trans (le_max_left _ _))
        have hBθk := hB_all (θs k)
        have hbl_k := field_bound_lip hDmax hKmin hB hR hBθk.1 hBθk.2.1 hBθk.2.2.1 hBθk.2.2.2.1
          hBθk.2.2.2.2.1 (hadm (θs k)).2.2.2.2.2.2.2.1.1
        rw [← Finset.sum_sub_distrib]
        calc |∑ i, (g (θs k) s i *
                controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i -
              g θ s i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i)|
            ≤ ∑ i, (|g (θs k) s i - g θ s i| *
                  |controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i| +
                |g θ s i| * (|controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i -
                    controlField Dmax (P (θs k)) (trajectory Dmax (P θ) T D s) i| +
                  |controlField Dmax (P (θs k)) (trajectory Dmax (P θ) T D s) i -
                    controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i|)) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
              have hrew : g (θs k) s i *
                    controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i -
                  g θ s i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i =
                  (g (θs k) s i - g θ s i) *
                    controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i +
                  g θ s i * ((controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i -
                      controlField Dmax (P (θs k)) (trajectory Dmax (P θ) T D s) i) +
                    (controlField Dmax (P (θs k)) (trajectory Dmax (P θ) T D s) i -
                      controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i)) := by ring
              rw [hrew]
              refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
          _ ≤ ∑ _i : Fin n, ((η / (3 * denom)) * M +
                Mg * (L * (η / (3 * denom)) + η / (3 * denom))) := by
              refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
              · have h1 : |g (θs k) s i - g θ s i| ≤ η / (3 * denom) := by
                  rw [← Real.norm_eq_abs]
                  exact (norm_le_pi_norm (g (θs k) s - g θ s) i).trans (hN₁ k hk₁ s hs)
                have h2 : |controlField Dmax (P (θs k))
                    (trajectory Dmax (P (θs k)) T D s) i| ≤ M := by
                  rw [← Real.norm_eq_abs]
                  exact (norm_le_pi_norm _ i).trans (hbl_k.1 _ hXk_le_R).2
                exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
              · have h1 : |g θ s i| ≤ Mg := by
                  rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans (hMg θ s hs)
                have h2 : |controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i -
                    controlField Dmax (P (θs k)) (trajectory Dmax (P θ) T D s) i| ≤
                    L * (η / (3 * denom)) := by
                  rw [← Real.norm_eq_abs]
                  exact ((norm_le_pi_norm _ i).trans (hbl_k.2 _ _ hXk_le_R hX_le_R).2).trans
                    (mul_le_mul_of_nonneg_left (hN₂ k hk₂ s hs) (by positivity))
                have h3 : |controlField Dmax (P (θs k)) (trajectory Dmax (P θ) T D s) i -
                    controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i| ≤
                    η / (3 * denom) := by
                  rw [← Real.norm_eq_abs]
                  exact (norm_le_pi_norm _ i).trans (hN₃ k hk₃ _ hX_le_R).2
                exact mul_le_mul h1 (add_le_add h2 h3) (by positivity) hMg_nn
          _ ≤ η / (2 * (Iδ + 1)) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hfact : (n : ℝ) * ((η / (3 * denom)) * M +
                  Mg * (L * (η / (3 * denom)) + η / (3 * denom))) =
                  ((n : ℝ) * (M + Mg * (L + 1)) / denom) * (η / 3) := by ring
              rw [hfact]
              have hle1 : (n : ℝ) * (M + Mg * (L + 1)) / denom ≤ 1 / (Iδ + 1) := by
                rw [div_le_div_iff₀ hden_pos (by positivity)]
                dsimp only [denom]
                have hM_nn : 0 ≤ M := by positivity
                have hL_nn : 0 ≤ L := by positivity
                have hmul1 : (n : ℝ) * (M + Mg * (L + 1)) ≤
                    ((n : ℝ) + 1) * (M + Mg * (L + 1) + 1) :=
                  mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
                have hmul2 := mul_le_mul_of_nonneg_right hmul1 (show 0 ≤ Iδ + 1 by positivity)
                linarith
              have h1 : ((n : ℝ) * (M + Mg * (L + 1)) / denom) * (η / 3) ≤
                  (1 / (Iδ + 1)) * (η / 3) :=
                mul_le_mul_of_nonneg_right hle1 (by positivity)
              have h2 : (1 / (Iδ + 1)) * (η / 3) ≤ η / (2 * (Iδ + 1)) := by
                rw [one_div_mul_eq_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              exact h1.trans h2
      have hint_each : ∀ θ' : Θ, IntervalIntegrable (fun s =>
          (∑ i, g θ' s i * controlField Dmax (P θ') (trajectory Dmax (P θ') T D s) i) * δ s)
          volume 0 T := by
        intro θ'
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr ?_
        have hX'_sol := trajectory_isSolution_of_admissible hDmax hKmin hT (hadm θ') hD
        have hcf_c : ContinuousOn (fun s =>
            ∑ i, g θ' s i * controlField Dmax (P θ') (trajectory Dmax (P θ') T D s) i)
            (Icc 0 T) := by
          have hsum_c : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) =>
              ∑ i, q.1 i * controlField Dmax (P θ') q.2 i) :=
            continuous_finset_sum' _ fun i _ =>
              ((continuous_apply i).comp continuous_fst).mul
                (((continuous_apply i).comp (continuous_controlField Dmax (P θ'))).comp
                  continuous_snd)
          exact hsum_c.comp_continuousOn
            ((isAdjoint_continuousOn hT.le (hg θ')).prodMk (isSolution_continuousOn hT.le hX'_sol))
        obtain ⟨Mcf, hMcf⟩ := isCompact_Icc.exists_bound_of_continuousOn hcf_c
        refine (hδ_int.norm.const_mul (max Mcf 0)).mono'
          ((hcf_c.aestronglyMeasurable measurableSet_Icc).mul hδ_int.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have hcf_le : |∑ i, g θ' s i * controlField Dmax (P θ') (trajectory Dmax (P θ') T D s) i| ≤
            max Mcf 0 := by
          have h := hMcf s hs; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
        exact mul_le_mul_of_nonneg_right hcf_le (abs_nonneg _)
      dsimp only [Function.comp_apply]
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint_each (θs k)) (hint_each θ)]
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun s =>
          (∑ i, g (θs k) s i *
              controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i) * δ s -
          (∑ i, g θ s i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i) * δ s) hT.le
      have h2 : ∫ s in (0 : ℝ)..T,
            |(∑ i, g (θs k) s i *
                controlField Dmax (P (θs k)) (trajectory Dmax (P (θs k)) T D s) i) * δ s -
              (∑ i, g θ s i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D s) i) * δ s| ≤
          ∫ s in (0 : ℝ)..T, (η / (2 * (Iδ + 1))) * |δ s| := by
        refine intervalIntegral.integral_mono_ae_restrict hT.le
          ((hint_each (θs k)).sub (hint_each θ)).abs
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
            (hδ_int.norm.const_mul (η / (2 * (Iδ + 1))))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        rw [← sub_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (hdiff_pt s hs) (abs_nonneg _)
      have h3 : ∫ s in (0 : ℝ)..T, (η / (2 * (Iδ + 1))) * |δ s| < η := by
        rw [intervalIntegral.integral_const_mul]
        have hle : (η / (2 * (Iδ + 1))) * Iδ ≤ η / 2 := by
          have : Iδ / (Iδ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          have hrew : (η / (2 * (Iδ + 1))) * Iδ = (Iδ / (Iδ + 1)) * (η / 2) := by
            field_simp
          rw [hrew]; nlinarith
        linarith
      exact (h1.trans h2).trans_lt h3
    exact (BoundedContinuousFunction.mkOfCompact ⟨_, hlin_cont⟩).integrable (μ := (μ : Measure Θ))
  -- Now prove `HasDerivAt` at `ε = 0` from the `O(ε²)` bound!
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨min ε₀ (c / (Ctot + 1)), lt_min hε₀_pos (by positivity), fun ε hε => ?_⟩
  rw [dist_zero_right, Real.norm_eq_abs] at hε
  have hε_le0 : |ε| ≤ ε₀ := (lt_of_lt_of_le hε (min_le_left _ _)).le
  have hε_lec : |ε| ≤ c / (Ctot + 1) := (lt_of_lt_of_le hε (min_le_right _ _)).le
  have hint_ε : Integrable (fun θ => costParam P Dmax T ℓ θ (D + ε • δ)) (μ : Measure Θ) :=
    (BoundedContinuousFunction.mkOfCompact ⟨fun θ => costParam P Dmax T ℓ θ (D + ε • δ),
      (htay ε hε_le0).1⟩).integrable (μ := (μ : Measure Θ))
  have h0_add : D + (0 : ℝ) • δ = D := by simp
  rw [zero_add, h0_add, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, ← hfub]
  have hrew : ensembleCost (μ : Measure Θ) P Dmax T ℓ (D + ε • δ) -
        ensembleCost (μ : Measure Θ) P Dmax T ℓ D -
        ε * ∫ θ, (∫ t in (0 : ℝ)..T,
          (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t)
            ∂(μ : Measure Θ) =
      ∫ θ, (costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
        ε * ∫ t in (0 : ℝ)..T,
          (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t)
            ∂(μ : Measure Θ) := by
    change (∫ θ, costParam P Dmax T ℓ θ (D + ε • δ) ∂(μ : Measure Θ)) -
        (∫ θ, costParam P Dmax T ℓ θ D ∂(μ : Measure Θ)) -
        ε * ∫ θ, (∫ t in (0 : ℝ)..T,
          (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t)
            ∂(μ : Measure Θ) = _
    have h1 := integral_sub hint_ε hint0
    have h2 := integral_sub (hint_ε.sub hint0) (hint_lin.const_mul ε)
    have h3 := integral_const_mul ε (fun θ => ∫ t in (0 : ℝ)..T,
      (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t)
      (μ := (μ : Measure Θ))
    dsimp only [Pi.sub_apply] at h2
    linarith
  rw [hrew]
  have hbound : |∫ θ, (costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
        ε * ∫ t in (0 : ℝ)..T,
          (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t)
            ∂(μ : Measure Θ)| ≤ Ctot * ε ^ 2 := by
    calc |∫ θ, (costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
            ε * ∫ t in (0 : ℝ)..T,
              (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t)
                ∂(μ : Measure Θ)|
        ≤ ∫ θ, |costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
            ε * ∫ t in (0 : ℝ)..T,
              (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t|
                ∂(μ : Measure Θ) := abs_integral_le_integral_abs
      _ ≤ ∫ _θ, (Ctot * ε ^ 2) ∂(μ : Measure Θ) :=
          integral_mono ((hint_ε.sub hint0).sub (hint_lin.const_mul ε)).abs
            (integrable_const _) fun θ => (htay ε hε_le0).2 θ
      _ = Ctot * ε ^ 2 := by simp
  have hC_lt : Ctot * |ε| ≤ c := by
    calc Ctot * |ε| ≤ Ctot * (c / (Ctot + 1)) := mul_le_mul_of_nonneg_left hε_lec hCtot_nn
      _ ≤ (Ctot + 1) * (c / (Ctot + 1)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = c := mul_div_cancel₀ c (by positivity)
  calc |∫ θ, (costParam P Dmax T ℓ θ (D + ε • δ) - costParam P Dmax T ℓ θ D -
          ε * ∫ t in (0 : ℝ)..T,
            (∑ i, g θ t i * controlField Dmax (P θ) (trajectory Dmax (P θ) T D t) i) * δ t)
              ∂(μ : Measure Θ)|
      ≤ Ctot * ε ^ 2 := hbound
    _ = Ctot * |ε| * |ε| := by rw [← sq_abs, sq, mul_assoc]
    _ ≤ c * |ε| := mul_le_mul_of_nonneg_right hC_lt (abs_nonneg _)

/-- **Bang-bang structure of optimal doses** (Scagliotti et al., Remark 4, with `ψ = ∇𝒥` as in
Proposition 2.5). Let `Θ` be a compact metrizable space with its Borel σ-algebra and `μ` a
probability measure on `Θ`. Let `P : Θ → Params n` be a continuous family
(`IsContinuousFamily`) of parameter vectors that are admissible (`Params.IsAdmissible`) for
bounds `K_min ≤ K ≤ K_max` with `K_min > 0`. Let `D_max > 0`, `T > 0`, and let `ℓ` be a
nonnegative `C²` penalty. Let `D⋆` be an admissible dose (`admissibleDoses`) minimising the
averaged ensemble cost `𝒥` (`ensembleCost`) over the admissible doses, and for every `θ` let
`g^θ` solve the backward adjoint equation along `X_{D⋆}^θ` (`IsAdjoint`, `trajectory`). Write
`ψ(t) = ∫_Θ g^θ(t) F₁^θ(X_{D⋆}^θ(t)) dμ(θ)` (`switchingFunction`). Then for almost every
`t ∈ [0, T]`, `D⋆(t)` minimises `ψ(t) v` over `v ∈ [0, D_max]`; in particular `D⋆(t) = 0` if
`ψ(t) > 0` and `D⋆(t) = D_max` if `ψ(t) < 0`.

Source: A. Scagliotti, F. Scagliotti, L. D. Locati and F. Sottotetti, "Ensemble optimal control
for managing drug resistance in cancer therapies", arXiv:2503.08927v3, Remark 4,
Proposition 2.5 and Corollary 2.6. -/
theorem ae_minimum_of_isMinOn_ensembleCost {n : ℕ} {Θ : Type*} [TopologicalSpace Θ]
    [CompactSpace Θ] [TopologicalSpace.MetrizableSpace Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {P : Θ → Params n} (hP : IsContinuousFamily P) {Kmin Kmax : ℝ} (hKmin : 0 < Kmin)
    (hadm : ∀ θ, (P θ).IsAdmissible Kmin Kmax) {Dmax T : ℝ} (hDmax : 0 < Dmax) (hT : 0 < T)
    {ℓ : ℝ → ℝ} (hℓ : ContDiff ℝ 2 ℓ) (hℓ0 : ∀ x, 0 ≤ ℓ x) (μ : ProbabilityMeasure Θ)
    {Dstar : ℝ → ℝ} (hDstar : Dstar ∈ admissibleDoses T Dmax)
    (hmin : IsMinOn (ensembleCost (μ : Measure Θ) P Dmax T ℓ) (admissibleDoses T Dmax) Dstar)
    {g : Θ → ℝ → Fin n → ℝ}
    (hg : ∀ θ, IsAdjoint Dmax (P θ) T ℓ Dstar (trajectory Dmax (P θ) T Dstar) (g θ)) :
    ∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      (∀ v ∈ Icc 0 Dmax, switchingFunction (μ : Measure Θ) P Dmax T Dstar g t * Dstar t ≤
        switchingFunction (μ : Measure Θ) P Dmax T Dstar g t * v) ∧
      (0 < switchingFunction (μ : Measure Θ) P Dmax T Dstar g t → Dstar t = 0) ∧
      (switchingFunction (μ : Measure Θ) P Dmax T Dstar g t < 0 → Dstar t = Dmax) := by
  have hψ_int : IntegrableOn (switchingFunction (μ : Measure Θ) P Dmax T Dstar g) (Icc 0 T) :=
    (switchingFunction_integrable_and_fubini hP hKmin hDmax hT hadm hℓ μ hDstar
      (memLp_const (p := 2) (0 : ℝ)) hg).1
  exact ae_minimum_of_isMinOn hT.le hψ_int hDstar hmin fun D' hD' =>
    (hasDerivAt_ensembleCost hP hKmin hadm hDmax hT hℓ hℓ0 μ hDstar (hD'.1.sub hDstar.1)
      hg).hasDerivWithinAt

end

end WantedExt.Biology.CancerGenomics.EnsembleOptimalControlWanted
