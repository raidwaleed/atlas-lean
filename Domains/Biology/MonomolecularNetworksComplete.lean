/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

namespace WantedExt.Biology.MonomolecularNetworksWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced

private lemma exists_affine_of_monomolecular {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ)
    (hreactant : ∀ r, (∀ s, N.src r s = 0) ∨
      ∃ s, N.src r s = 1 ∧ ∀ t, t ≠ s → N.src r t = 0)
    (k : ρ → ℝ) :
    ∃ (A : (S → ℝ) →L[ℝ] (S → ℝ)) (b : S → ℝ),
      ∀ z : S → ℝ, N.massActionField k z = A z + b := by
  classical
  let L : (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v s =>
        ∑ r : ρ,
          if h : ∃ s₀, N.src r s₀ = 1 ∧ ∀ t, t ≠ s₀ → N.src r t = 0 then
            k r * v h.choose * ((N.prod r s : ℝ) - N.src r s)
          else 0
      map_add' := fun u v => by
        ext s
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring
      map_smul' := fun c v => by
        ext s
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs <;> ring }
  let b : S → ℝ := fun s =>
    ∑ r : ρ,
      if ∀ s', N.src r s' = 0 then
        k r * ((N.prod r s : ℝ) - N.src r s)
      else 0
  refine ⟨L.toContinuousLinearMap, b, fun z => ?_⟩
  ext s
  simp only [ReactionNetwork.massActionField, Pi.add_apply, LinearMap.coe_toContinuousLinearMap',
    L, b, LinearMap.coe_mk, AddHom.coe_mk, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases hreactant r with hzero | hmono
  · simp [hzero]
  · have hnot : ¬ ∀ s', N.src r s' = 0 := by
      intro h0
      obtain ⟨s₀, hs₀, _⟩ := hmono
      have := h0 s₀
      omega
    have hprod : ∏ s', z s' ^ N.src r s' = z hmono.choose := by
      have hspec := hmono.choose_spec
      rw [Finset.prod_eq_single hmono.choose]
      · rw [hspec.1, pow_one]
      · intro t _ ht
        rw [hspec.2 t ht, pow_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    simp [hmono, hnot, hprod]

/-- **Monomolecular networks are not nondegenerately multistationary**
(Gross–Harrington–Meshkat–Shiu 2020, Proposition 5.3). For a reaction network with finitely
many species and reactions, suppose every reactant complex is either zero or a single species
with coefficient one. For any positive rate constants, two positive nondegenerate steady
states in the same stoichiometric compatibility class are equal. Nondegeneracy means that the
image of the derivative restricted to the stoichiometric subspace is that subspace.
The finiteness assumptions express the finite reaction networks of the source.

Source: E. Gross, H. Harrington, N. Meshkat and A. Shiu, "Joining and decomposing reaction
networks", Journal of Mathematical Biology (2020), Section 5, Definitions 5.1–5.2 and
Proposition 5.3, https://doi.org/10.1007/s00285-020-01477-y. -/
theorem eq_of_pos_nondegenerate_steadyState {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ)
    (hreactant : ∀ r, (∀ s, N.src r s = 0) ∨
      ∃ s, N.src r s = 1 ∧ ∀ t, t ≠ s → N.src r t = 0)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {x y : S → ℝ}
    (hx : ∀ s, 0 < x s) (hy : ∀ s, 0 < y s)
    (hxy : x - y ∈ N.stoichiometricSubspace)
    (hxe : N.massActionField k x = 0) (hye : N.massActionField k y = 0)
    (hxnd : N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) x).toLinearMap =
      N.stoichiometricSubspace)
    (hynd : N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) y).toLinearMap =
      N.stoichiometricSubspace) :
    x = y := by
  have _ : (∀ r, 0 < k r) ∧ (∀ s, 0 < x s) ∧ (∀ s, 0 < y s) ∧
      N.stoichiometricSubspace.map (fderiv ℝ (N.massActionField k) y).toLinearMap =
        N.stoichiometricSubspace := ⟨hk, hx, hy, hynd⟩
  obtain ⟨A, b, haff⟩ := exists_affine_of_monomolecular N hreactant k
  have hfun : N.massActionField k = fun z => A z + b := funext haff
  have hfderiv : fderiv ℝ (N.massActionField k) x = A := by
    rw [hfun]
    exact (A.hasFDerivAt.add_const b).fderiv
  rw [hfderiv] at hxnd
  have hAxy : A (x - y) = 0 := by
    rw [map_sub]
    have h1 : A x + b = 0 := (haff x).symm.trans hxe
    have h2 : A y + b = 0 := (haff y).symm.trans hye
    ext s
    have hs1 := congrFun h1 s
    have hs2 := congrFun h2 s
    simp only [Pi.add_apply, Pi.zero_apply] at hs1 hs2
    simp only [Pi.sub_apply, Pi.zero_apply]
    linarith
  have hmaps : ∀ w ∈ N.stoichiometricSubspace, A.toLinearMap w ∈ N.stoichiometricSubspace := by
    intro w hw
    rw [← hxnd]
    exact Submodule.mem_map_of_mem hw
  let f : N.stoichiometricSubspace →ₗ[ℝ] N.stoichiometricSubspace :=
    A.toLinearMap.restrict hmaps
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    rw [← hxnd, Submodule.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    exact ⟨⟨u, hu⟩, rfl⟩
  have hinj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hsurj
  have hf0 : f ⟨x - y, hxy⟩ = f 0 := by
    rw [map_zero]
    exact Subtype.ext hAxy
  have hsub0 : x - y = 0 := congrArg Subtype.val (hinj hf0)
  exact sub_eq_zero.mp hsub0

end WantedExt.Biology.MonomolecularNetworksWanted
