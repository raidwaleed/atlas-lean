/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.CaptureCriterion
public import MathlibExt.GroupTheory.TreeAction.FiniteEdges

/-!
# The bound on finite subgroups of a stable quotient
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)
open Group.Generators (exists_centralBounds)
open MathlibExt.GroupTheory.TreeAction
open MathlibExt.GroupTheory.TreeAction.Internal

open Filter Set Metric

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal

variable {F Γ G ι : Type*} [Group F] [Group Γ] [Group G]
  {K : Subgroup F} [K.Normal] {P : Group.Generators Γ ι} {δ : ℝ}

-- Each finite subgroup of a stable quotient embeds into the target.
private theorem Realized.finite_embedding (h : Realized Γ K) (A : Subgroup (F ⧸ K)) [Finite A] :
    ∃ f : A →* Γ, Function.Injective f := by
  obtain ⟨ω, φ, rfl⟩ := h
  let q := QuotientGroup.mk' (stableKernel ω φ)
  choose a ha using fun x : A => QuotientGroup.mk'_surjective (stableKernel ω φ) x.val
  have hmul : ∀ᶠ k in ω, ∀ x y : A, φ k (a (x * y)) = φ k (a x) * φ k (a y) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    have he : q (a (x * y)) = q (a x * a y) := by rw [map_mul, ha, ha, ha]; rfl
    filter_upwards [mem_stableKernel.mp (QuotientGroup.eq.mp he)] with k hk
    rwa [map_mul, map_inv, inv_mul_eq_one, map_mul] at hk
  have hi : ∀ᶠ k in ω, Function.Injective (fun x : A => φ k (a x)) := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases he : x = y
    · exact Eventually.of_forall fun _ _ => he
    have hn : (a x)⁻¹ * a y ∉ stableKernel ω φ := by
      intro hm
      have hh : q (a x) = q (a y) := QuotientGroup.eq.mpr hm
      rw [ha, ha] at hh
      exact he (Subtype.ext hh)
    have ht := Ultrafilter.eventually_not.mpr (show ¬ ∀ᶠ k in ω, φ k ((a x)⁻¹ * a y) = 1 from hn)
    filter_upwards [ht] with k hk hh
    exact (hk (by rw [map_mul, map_inv, hh, inv_mul_cancel])).elim
  obtain ⟨k, hm, ht⟩ := (hmul.and hi).exists
  exact ⟨MonoidHom.mk' (fun x : A => φ k (a x)) hm, ht⟩

-- A stable quotient with target a hyperbolic group has uniformly bounded finite subgroups.
theorem bounded_of_realized [Finite ι]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hr : Realized Γ K) : HasBoundedFiniteSubgroups (F ⧸ K) := by
  obtain ⟨n, hn⟩ := exists_centralBounds hP
  refine ⟨n, fun A hf => ?_⟩
  obtain ⟨f, hi⟩ := hr.finite_embedding A
  have hfin : (f.range : Set Γ).Finite := finite_range f
  have hle := (encard_le_coe_iff_finite_ncard_le.mp (hn.small f.range hfin)).2
  have hinj : Function.Injective f.rangeRestrict := fun _ _ h => hi (congrArg Subtype.val h)
  have : Finite f.range := hfin.to_subtype
  exact (Nat.card_le_card_of_injective _ hinj).trans hle

end MathlibExt.GroupTheory.Shortening.Internal
