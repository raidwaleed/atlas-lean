/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.ShortLimitAction
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SublinearSplittings

/-!
# Shortening by deformation into the sublinear subgroup
-/

@[expose] public section

open Group.Generators (exists_minDisp_le)
open Group.Generators (minDisp)

open Filter Set Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal

variable {G Γ : Type*} [Group G] [Group Γ] {ι κ : Type*} {P : Group.Generators Γ ι}
  {ω : Ultrafilter ℕ}

-- When two sequences agree in the ultrapower on a finitely generated subgroup, their
-- restrictions to that subgroup agree almost everywhere.
private theorem eventually_eqOn_of_germHom {φ ψ : ℕ → G →* Γ} {A : Subgroup G} (hA : A.FG)
    (he : ∀ x ∈ A, germHom ω φ x = germHom ω ψ x) :
    ∀ᶠ k in ω, ∀ x ∈ A, φ k x = ψ k x := by
  have : Group.FG A := (Group.fg_iff_subgroup_fg A).mpr hA
  have h : germHom ω (fun k => (φ k).comp A.subtype) =
      germHom ω (fun k => (ψ k).comp A.subtype) := MonoidHom.ext fun x => he x x.2
  filter_upwards [eventually_eq_of_germHom_eq h] with k hk x hx
  exact DFunLike.congr_fun hk ⟨x, hx⟩

-- If the induced homomorphisms to the ultrapower are conjugate on a finitely generated
-- subgroup, the corresponding restrictions have the same kernel almost everywhere.
theorem eventually_ker_eqOn_of_conj {φ ψ : ℕ → G →* Γ} {A : Subgroup G} (hA : A.FG)
    {c : Germ (ω : Filter ℕ) Γ} (he : ∀ x ∈ A, germHom ω ψ x = c * germHom ω φ x * c⁻¹) :
    ∀ᶠ k in ω, ∀ x ∈ A, (φ k x = 1 ↔ ψ k x = 1) := by
  induction c using Germ.inductionOn with
  | _ r =>
    let ξ : ℕ → G →* Γ := fun k => (MulAut.conj (r k)).toMonoidHom.comp (φ k)
    have h : ∀ᶠ k in ω, ∀ x ∈ A, ψ k x = ξ k x :=
      eventually_eqOn_of_germHom hA he
    filter_upwards [h] with k hk x hx
    rw [hk x hx]
    change φ k x = 1 ↔ r k * φ k x * (r k)⁻¹ = 1
    rw [mul_inv_eq_one, mul_eq_left]

-- If the word lengths of all generator images are sublinear relative to diverging scales,
-- the minimum displacement is less than the scale almost everywhere. The family is finite and
-- nonempty and the scales are natural numbers.
theorem eventually_minDisp_lt [Finite κ] [Nonempty κ] {ψ : ℕ → G →* Γ} {s : κ → G}
    {μ : ℕ → ℕ} (hd : Tendsto (fun k => (μ k : ℝ)) ω atTop)
    (h : ∀ i, germHom ω ψ (s i) ∈ sublinear P ω (fun k => μ k)) :
    ∀ᶠ k in ω, minDisp P s (ψ k) < μ k := by
  have hall : ∀ᶠ k in ω, ∀ i, P.wordLength (ψ k (s i)) < μ k := by
    refine eventually_all.mpr fun i => ?_
    have ht : Tendsto (fun k => (P.wordLength (ψ k (s i)) : ℝ) / μ k) ω (𝓝 0) :=
      ofFun_mem_sublinear.mp (h i)
    filter_upwards [hd.eventually_gt_atTop 0, ht.eventually (gt_mem_nhds zero_lt_one)] with k hk h₁
    rw [div_lt_iff₀ hk, one_mul] at h₁
    exact_mod_cast h₁
  filter_upwards [hall] with k hk
  obtain ⟨i, hi⟩ := exists_minDisp_le P s (ψ k) 1
  simpa using hi.trans_lt (show P.wordLength ((1 : Γ)⁻¹ * ψ k (s i) * 1) < μ k by simpa using hk i)

end MathlibExt.GroupTheory.Shortening.Internal
