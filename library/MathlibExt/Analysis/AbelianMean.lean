/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LeftInvariantMean
import MathlibExt.Analysis.FunctionalAnalysis.BanachLimit
import Mathlib.Order.Filter.AtTopBot.Finset
import Mathlib.Topology.Compactness.Compact

/-!
# Left-invariant means on abelian groups

A Banach limit imposes invariance under one translation without losing invariance under
translations that commute with it. An ultrafilter on the finite subsets of the group then
imposes all translations at once.
-/

open BoundedContinuousFunction WithTopology Filter Topology

namespace MetaMathlibExt

private lemma norm_mean_le {X : Type*} [TopologicalSpace X] (m : (X →ᵇ ℝ) →ₚ[ℝ] ℝ)
    (hm : m 1 = 1) (f : X →ᵇ ℝ) : ‖m f‖ ≤ ‖f‖ := by
  have h (x : X) : -‖f‖ ≤ f x ∧ f x ≤ ‖f‖ :=
    abs_le.mp (by simpa only [Real.norm_eq_abs] using norm_coe_le_norm f x)
  have h₁ : (-‖f‖) • (1 : X →ᵇ ℝ) ≤ f := fun x => by simpa using (h x).1
  have h₂ : f ≤ ‖f‖ • (1 : X →ᵇ ℝ) := fun x => by simpa using (h x).2
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · simpa only [map_smul, hm, smul_eq_mul, mul_one] using OrderHomClass.mono m h₁
  · simpa only [map_smul, hm, smul_eq_mul, mul_one] using OrderHomClass.mono m h₂

private noncomputable def translate {G : Type*} [Mul G] (a : G) :
    (WithDiscreteTopology G →ᵇ ℝ) →L[ℝ] WithDiscreteTopology G →ᵇ ℝ :=
  compContinuousCLM ℝ ℝ ⟨fun x => toTopology _ (a * ofTopology x), continuous_of_discreteTopology⟩

private lemma finite_means {G : Type*} [CommMonoid G] (s : Finset G) :
    ∃ m : (WithDiscreteTopology G →ᵇ ℝ) →ₚ[ℝ] ℝ, m 1 = 1 ∧
      ∀ a ∈ s, ∀ f, m (translate a f) = m f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let x : WithDiscreteTopology G := toTopology _ 1
    exact ⟨PositiveLinearMap.mk₀ (evalCLM ℝ x).toLinearMap (fun _ h => h x), rfl, by simp⟩
  | insert b s _ ih =>
    obtain ⟨m, hm, hinv⟩ := ih
    obtain ⟨L, hpos, hone, hshift, -⟩ :=
      MathlibExt.Analysis.FunctionalAnalysis.BanachLimit.banach_limit
    let seq : (WithDiscreteTopology G →ᵇ ℝ) →ₗ[ℝ] ℕ →ᵇ ℝ :=
      { toFun := fun f => ofNormedAddCommGroupDiscrete (fun n => m (translate (b ^ n) f)) ‖f‖
          fun n => (norm_mean_le m hm _).trans (norm_compContinuous_le f _)
        map_add' := fun f g => by
          ext n
          change m (translate (b ^ n) (f + g)) = m (translate (b ^ n) f) + m (translate (b ^ n) g)
          rw [map_add, map_add]
        map_smul' := fun c f => by
          ext n
          change m (translate (b ^ n) (c • f)) = c • m (translate (b ^ n) f)
          rw [map_smul, map_smul] }
    have hs (f : WithDiscreteTopology G →ᵇ ℝ) (n : ℕ) : seq f n = m (translate (b ^ n) f) := rfl
    refine ⟨PositiveLinearMap.mk₀ (L.toLinearMap.comp seq) ?_, ?_, ?_⟩
    · intro f hf
      exact hpos (seq f) fun n => m.map_nonneg (fun x => hf (toTopology _ (b ^ n * ofTopology x)))
    · change L (seq 1) = 1
      have h : seq 1 = const ℕ (1 : ℝ) := by
        ext n
        rw [hs, translate, compContinuousCLM_apply, one_compContinuous, hm]
        rfl
      rwa [h]
    · intro a ha f
      change L (seq (translate a f)) = L (seq f)
      rcases Finset.mem_insert.mp ha with rfl | ha
      · refine (hshift _ _ fun n => ?_).symm
        rw [hs, hs]
        apply congrArg m
        ext x
        simp [translate, pow_succ', mul_assoc]
      · apply congrArg L
        ext n
        rw [hs, hs, ← hinv a ha (translate (b ^ n) f)]
        apply congrArg m
        ext x
        simp [translate, mul_left_comm]

/-- **Abelian groups admit left-invariant means.** On the bounded real functions on any
abelian group $G$ there is a positive real-linear functional $m$ with $m(1)=1$ and
$m(x\mapsto f(g^{-1}x))=m(f)$ for every $g\in G$ and every bounded $f$. No countability
or finite generation assumption is needed.

Source: [Clara Löh, *Group Cohomology* (Example 2.1.13, p. 72)][loeh2019groupcohomology]
(not read; unverified). -/
public theorem nonempty_leftInvariantMean_of_commGroup (G : Type*) [CommGroup G] :
    Nonempty (LeftInvariantMean G) := by
  classical
  choose m hm hinv using finite_means (G := G)
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (atTop : Filter (Finset G))
  have hlim (f : WithDiscreteTopology G →ᵇ ℝ) :
      ∃ z : ℝ, Tendsto (fun s => m s f) (U : Filter (Finset G)) (𝓝 z) := by
    have hmem : Set.Icc (-‖f‖) ‖f‖ ∈ U.map (fun s => m s f) := by
      apply Ultrafilter.mem_map.mpr
      exact Eventually.of_forall fun s => abs_le.mp (by
        simpa only [Real.norm_eq_abs] using norm_mean_le (m s) (hm s) f)
    obtain ⟨z, _, hz⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
    exact ⟨z, hz⟩
  choose l hl using hlim
  let L : (WithDiscreteTopology G →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := l
      map_add' := fun f g => tendsto_nhds_unique_of_eventuallyEq (hl (f + g))
        ((hl f).add (hl g)) (Eventually.of_forall fun s => map_add (m s) f g)
      map_smul' := fun c f => tendsto_nhds_unique_of_eventuallyEq (hl (c • f))
        ((hl f).const_smul c) (Eventually.of_forall fun s => map_smul (m s) c f) }
  refine ⟨LeftInvariantMean.mk (PositiveLinearMap.mk₀ L ?_) ?_ ?_⟩
  · intro f hf
    exact ge_of_tendsto (hl f) (Eventually.of_forall fun s => (m s).map_nonneg hf)
  · exact tendsto_nhds_unique_of_eventuallyEq (hl 1) tendsto_const_nhds (Eventually.of_forall hm)
  · intro g f
    refine tendsto_nhds_unique_of_eventuallyEq (hl (translate g⁻¹ f)) (hl f) ?_
    filter_upwards [(eventually_finset_mem_atTop g⁻¹).filter_mono hU] with s hs
    exact hinv s g⁻¹ hs f

end MetaMathlibExt
