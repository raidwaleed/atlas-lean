/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.JointMinimum

/-!
# Shortening with different marked subgroups for different actions
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)
open Group.Generators (minDisp)

universe u v

open Set Filter Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal

variable {Γ : Type u} [Group Γ] {ι : Type*} {κ : Type v} [Finite ι] [Finite κ]
  {P : Group.Generators Γ ι} {δ : ℝ} {K : Subgroup (FreeGroup κ)}
  {ω : Ultrafilter ℕ} {φ : ℕ → FreeGroup κ →* Γ}

private theorem PresentationAlternative.minimal [K.Normal] {B : Set (Subgroup (FreeGroup κ))}
    (h : PresentationAlternative K B)
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hm : Maximal (Critical Γ) K) :
    ∃ (B' : Set (Subgroup (FreeGroup κ))) (ω : Ultrafilter ℕ) (φ : ℕ → FreeGroup κ →* Γ),
      images K B' = images K B ∧ stableKernel ω φ = K ∧
      (∀ᶠ k in ω, Large K ∨ ¬ K ≤ (φ k).ker) ∧ MinimalFor K B' (minDisp P FreeGroup.of) ω φ := by
  have : Countable (FreeGroup κ) := countable_of_fg inferInstance
  by_cases hl : Large K
  · obtain ⟨⟨D⟩, A, ha, hA⟩ := h.2 hl
    obtain ⟨ω, φ, he⟩ := realized_of_maximal hm
    have hi := D.internalClass hP he.ge
    obtain ⟨ψ, hp, hmin⟩ := hi.minimize he (minDisp P FreeGroup.of)
    exact ⟨B, ω, ψ, rfl, hp.ker_eq hm ((ker_germHom ω φ).trans he) ha hA,
      Eventually.of_forall (fun _ => Or.inl hl), hmin⟩
  · obtain ⟨hp, hf⟩ := h.1 hl
    obtain ⟨A, ha, he⟩ := hp.frame hf
    have hb : Bad Γ K := hm.1.resolve_right fun hh => hl hh.2
    obtain ⟨ω, φ, hK, hbad, -, hmin⟩ := A.exists_short P FreeGroup.of
      (FreeGroup.closure_range_of κ) (maximal_bad_of_critical hm hb)
    exact ⟨_, ω, φ, he, hK, Eventually.of_forall (fun k => Or.inr (hbad k)),
      minimalFor_frame A ha hmin⟩

-- Every finite subfamily of `D` has a common refinement satisfying the presentation alternative.
def Refinable (K : Subgroup (FreeGroup κ)) [K.Normal] (D : Set (Set (Subgroup (FreeGroup κ)))) :
    Prop :=
  ∀ d ⊆ D, d.Finite → ∃ B, PresentationAlternative K B ∧ ∀ H ∈ d, Refines K B H

private theorem Refinable.minimal [K.Normal] {D : Set (Set (Subgroup (FreeGroup κ)))}
    (h : Refinable K D) (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hm : Maximal (Critical Γ) K) :
    ∃ (ω : Ultrafilter ℕ) (φ : ℕ → FreeGroup κ →* Γ), stableKernel ω φ = K ∧
      (∀ᶠ k in ω, Large K ∨ ¬ K ≤ (φ k).ker) ∧
      ∀ H ∈ D, ∀ R, ShortRule K H (minDisp P FreeGroup.of) R → ∀ᶠ k in ω, φ k ∉ R := by
  have : Countable Γ := P.wordProd_surjective.countable
  have hs : Function.Surjective (FreeGroup.lift : (κ → Γ) → (FreeGroup κ →* Γ)) := by
    intro f
    exact ⟨fun i => f (.of i), FreeGroup.ext_hom _ _ fun i => FreeGroup.lift_apply_of⟩
  have : Countable (FreeGroup κ →* Γ) := hs.countable
  apply joint_minimum
  intro d hd hf
  obtain ⟨B, hp, hr⟩ := h d hd hf
  obtain ⟨B', ω, φ, hb, he, hl, hmin⟩ := hp.minimal hP hm
  refine ⟨B', ω, φ, fun H hh => ?_, he, hl, hmin⟩
  unfold Refines; rw [hb]; exact hr H hh

private theorem divergent_of_base (P : Group.Generators Γ ι) (hΓ : SmallAbelian Γ)
    (he : stableKernel ω φ = K) (hb : ∀ᶠ k in ω, Large K ∨ ¬ K ≤ (φ k).ker) :
    ∀ R : ℕ, ∀ᶠ k in ω, ∀ c : Γ, ∃ i, R < P.wordLength (c * φ k (.of i) * c⁻¹) := by
  subst K
  by_cases hl : Large (stableKernel ω φ)
  · exact divergent_of_large P hΓ (FreeGroup.closure_range_of κ) hl
  intro R
  by_contra hn
  have hs : ∀ᶠ k in ω, ∃ c : Γ, ∀ i, P.wordLength (c * φ k (.of i) * c⁻¹) ≤ R := by
    have ht := Ultrafilter.eventually_not.mpr hn
    push Not at ht
    exact ht
  obtain ⟨k, hk, hk'⟩ := (hb.and (factorsThroughLimit_of_eventually_conj_mem
    (FreeGroup.closure_range_of κ)
    (show {g : Γ | P.wordLength g ≤ R}.Finite from
      Set.finite_coe_iff.mp (P.finite_wordLength_le R)) hs)).exists
  exact hk.resolve_left hl hk'

-- Shortening on an allowed marking using a local test.
def LocallyShorter (K : Subgroup (FreeGroup κ)) (D : Set (Set (Subgroup (FreeGroup κ))))
    (P : Group.Generators Γ ι) (ω : Ultrafilter ℕ) (φ : ℕ → FreeGroup κ →* Γ) : Prop :=
  ∃ H ∈ D, ∃ R, ShortRule K H (minDisp P FreeGroup.of) R ∧ ∀ᶠ k in ω, φ k ∈ R

-- Joint refinement and local shortening exclude a maximal critical kernel.
theorem Refinable.contradiction [K.Normal] {D : Set (Set (Subgroup (FreeGroup κ)))}
    (h : Refinable K D) (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hm : Maximal (Critical Γ) K)
    (hs : ∀ (ω : Ultrafilter ℕ) (φ : ℕ → FreeGroup κ →* Γ), stableKernel ω φ = K →
      (∀ R : ℕ, ∀ᶠ k in ω, ∀ c : Γ, ∃ i, R < P.wordLength (c * φ k (.of i) * c⁻¹)) →
      ∀ (T : Type u) [MetricSpace T] [MulAction (FreeGroup κ ⧸ stableKernel ω φ) T]
        [IsIsometricSMul (FreeGroup κ ⧸ stableKernel ω φ) T], LimitAction P FreeGroup.of ω φ T →
      (¬ ∃ l : ℝ → T, Isometry l ∧ ∀ g : FreeGroup κ ⧸ stableKernel ω φ, ∀ t : ℝ,
        g • l t ∈ range l) → LocallyShorter K D P ω φ) : False := by
  obtain ⟨ω, φ, he, hb, hmin⟩ := h.minimal hP hm
  have hdiv := divergent_of_base P (smallAbelian_of_hyperbolic hP) he hb
  obtain ⟨T, hm, ha, hi, ht⟩ := exists_limitAction P FreeGroup.of hP
    (FreeGroup.closure_range_of κ) ω φ hdiv
  by_cases hl : ∃ l : ℝ → T, Isometry l ∧ ∀ g : FreeGroup κ ⧸ stableKernel ω φ, ∀ t : ℝ,
      g • l t ∈ range l
  · obtain ⟨l, hl, hinv⟩ := hl
    obtain ⟨k, hk, hk'⟩ := (hb.and (ht.factorsThroughLimit_of_line hl hinv)).exists
    subst K
    exact hk.resolve_left (not_large_of_line ht hl hinv) hk'
  · obtain ⟨H, hh, R, hr, hm⟩ := hs ω φ he hdiv T ht hl
    obtain ⟨k, hk, hn⟩ := (hm.and (hmin H hh R hr)).exists
    exact hn hk

end MathlibExt.GroupTheory.Shortening.Internal
