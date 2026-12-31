/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Galois.Infinite

/-!
# Topological closure of subgroups of an infinite Galois group

For an algebraic extension `K / k`, not necessarily finite, normal or separable, the topological
closure (for the Krull topology) of a subgroup `H` of `Gal(K/k)` is the fixing subgroup of its
fixed field. The case of an infinite Galois extension `K / k` is the classical statement.
-/

@[expose] public section

open IntermediateField
open scoped Pointwise

namespace InfiniteGalois

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- **The closure of a Galois subgroup is the fixing group of its fixed field.** Let $K/k$ be an
algebraic extension, not necessarily finite, and give $\operatorname{Gal}(K/k)$ the Krull topology.
For every subgroup $H$ of $\operatorname{Gal}(K/k)$ with fixed field $K^H$, the closure of $H$
equals the subgroup of $\operatorname{Gal}(K/k)$ consisting of the automorphisms that fix $K^H$
pointwise. The classical statement for a Galois extension $K/k$, not necessarily finite, is the
special case in which $K/k$ is Galois. -/
theorem topologicalClosure_eq_fixingSubgroup_fixedField [Algebra.IsAlgebraic k K]
    (H : Subgroup Gal(K/k)) :
    H.topologicalClosure = (IntermediateField.fixedField H).fixingSubgroup := by
  -- fixing subgroups are closed for an algebraic extension
  have hcl : ∀ F : IntermediateField k K, IsClosed (F.fixingSubgroup : Set Gal(K/k)) := by
    intro F
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro σ hσ
    rw [Set.mem_compl_iff, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ
    push Not at hσ
    obtain ⟨a, haF, ha⟩ := hσ
    have : FiniteDimensional k k⟮a⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
    have hmem : σ ∈ σ • (k⟮a⟯.fixingSubgroup : Set Gal(K/k)) := by
      rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_mul_cancel]
      exact one_mem _
    refine Filter.mem_of_superset
      ((IsOpen.smul (k⟮a⟯.fixingSubgroup_isOpen) σ).mem_nhds hmem) ?_
    intro τ hτ
    rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe,
      IntermediateField.mem_fixingSubgroup_iff] at hτ
    have hfa := hτ a (IntermediateField.mem_adjoin_simple_self k a)
    rw [AlgEquiv.mul_apply] at hfa
    rw [Set.mem_compl_iff, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
    intro hall
    apply ha
    have h2 : τ a = σ a := by
      have := congrArg σ hfa
      rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
    rw [← h2]
    exact hall a haF
  apply le_antisymm
  · exact Subgroup.topologicalClosure_minimal H
      ((IntermediateField.le_fixedField_iff_le_fixingSubgroup _ _).mp le_rfl) (hcl _)
  · intro σ hσ
    rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
    change σ ∈ closure (H : Set Gal(K/k))
    rw [mem_closure_iff_nhds]
    intro t ht
    have ht1 : (σ * ·) ⁻¹' t ∈ nhds (1 : Gal(K/k)) := by
      rw [← map_mul_left_nhds_one σ] at ht
      exact ht
    obtain ⟨E, hEfin, hEsub⟩ := (krullTopology_mem_nhds_one_iff k K _).1 ht1
    have : FiniteDimensional k E := hEfin
    -- the compositum of the conjugates of `E` in `K`: finite and stable under `Gal(K/k)`
    set N : IntermediateField k K := normalClosure k E K with hN
    have : FiniteDimensional k N := normalClosure.is_finiteDimensional k E K
    have hEN : E ≤ N := le_normalClosure E
    have hle : ∀ τ : Gal(K/k), N.map (τ : K →ₐ[k] K) ≤ N := by
      intro τ
      rw [IntermediateField.map_le_iff_le_comap]
      change (⨆ f : E →ₐ[k] K, f.fieldRange) ≤ _
      refine iSup_le fun f => ?_
      rintro _ ⟨x, rfl⟩
      change τ (f x) ∈ N
      exact (le_iSup (fun g : E →ₐ[k] K => g.fieldRange) ((τ : K →ₐ[k] K).comp f)) ⟨x, rfl⟩
    have hstab : ∀ τ : Gal(K/k), N.map (τ : K →ₐ[k] K) = N := by
      intro τ
      refine le_antisymm (hle τ) ?_
      have h2 := IntermediateField.map_mono (τ : K →ₐ[k] K) (hle τ⁻¹)
      rw [IntermediateField.map_map] at h2
      have hid : ((τ : K →ₐ[k] K).comp ((τ⁻¹ : Gal(K/k)) : K →ₐ[k] K)) = AlgHom.id k K := by
        ext x
        change τ (τ⁻¹ x) = x
        rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
      rw [hid, IntermediateField.map_id] at h2
      exact h2
    -- restriction to `N`
    let ρ : Gal(K/k) →* Gal(N/k) :=
      { toFun := fun τ => (N.equivMap (τ : K →ₐ[k] K)).trans (IntermediateField.equivOfEq (hstab τ))
        map_one' := by ext x; rfl
        map_mul' := fun τ₁ τ₂ => by ext x; rfl }
    have hρ : ∀ τ (x : N), ((ρ τ x : N) : K) = τ (x : K) := fun _ _ => rfl
    let Hb : Subgroup Gal(N/k) := H.map ρ
    have hσb : ρ σ ∈ (IntermediateField.fixedField Hb).fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      rw [IntermediateField.mem_fixedField_iff] at hx
      apply Subtype.ext
      rw [hρ]
      apply hσ
      rw [IntermediateField.mem_fixedField_iff]
      intro h hh
      have := congrArg Subtype.val (hx (ρ h) ⟨h, hh, rfl⟩)
      rwa [hρ] at this
    rw [IntermediateField.fixingSubgroup_fixedField] at hσb
    obtain ⟨h, hh, hρh⟩ := hσb
    refine ⟨h, ?_, hh⟩
    have hmem : σ⁻¹ * h ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      have := congrArg (fun g : Gal(N/k) => ((g ⟨x, hEN hx⟩ : N) : K)) hρh
      simp only [hρ] at this
      rw [AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    simpa using hEsub hmem

end InfiniteGalois
