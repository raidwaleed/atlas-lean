/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LargeLimit
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.SublinearShortening
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TreeResolution

/-!
# Minimizing sequences relative to possibly infinitely generated subgroups
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)

universe u v

open Filter Set Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal

variable {G : Type v} {Γ : Type u} {U : Type*} [Group G] [Group Γ] [Group U]
  {ω : Ultrafilter ℕ} {ι κ : Type*} {K : Subgroup G} {H : Set (Subgroup G)}

-- Homomorphisms killing `K` and conjugate to `f` on each designated subgroup.
def Relative (K : Subgroup G) (H : Set (Subgroup G)) (f g : G →* U) : Prop :=
  K ≤ g.ker ∧ ∀ A ∈ H, ∃ c : U, ∀ x ∈ A, g x = c * f x * c⁻¹

-- A representation killing the kernel is relative to itself.
theorem Relative.refl {f : G →* U} (h : K ≤ f.ker) : Relative K H f f :=
  ⟨h, fun _ _ => ⟨1, by simp⟩⟩

private theorem Relative.trans {f g h : G →* U} (h₁ : Relative K H f g) (h₂ : Relative K H g h) :
    Relative K H f h := by
  refine ⟨h₂.1, fun A ha => ?_⟩
  obtain ⟨c, hc⟩ := h₁.2 A ha
  obtain ⟨d, hd⟩ := h₂.2 A ha
  exact ⟨d * c, fun x hx => by rw [hd x hx, hc x hx]; group⟩

-- At a maximal critical kernel that is large on a designated subgroup, every relative
-- representation based on a faithful representation of the quotient has the same kernel.
theorem Relative.ker_eq {φ : ℕ → G →* Γ} {f : G →* Germ (ω : Filter ℕ) Γ}
    (h : Relative K H f (germHom ω φ)) (hm : Maximal (Critical Γ) K)
    (hf : f.ker = K) {A : Subgroup G} (ha : A ∈ H) (hl : LargeOn K A) : stableKernel ω φ = K := by
  have hle := h.1
  rw [ker_germHom] at hle
  obtain ⟨c, hc⟩ := h.2 A ha
  refine stableKernel_eq_of_largeOn hm hl hle fun x hx => ?_
  rw [← ker_germHom, ← hf, MonoidHom.mem_ker, MonoidHom.mem_ker, hc x hx, mul_inv_eq_one,
    mul_eq_left]

-- The relative class of a representation to an ultrapower is internal if membership for
-- germs of sequences is tested by one sequence of sets of homomorphisms into the target.
def InternalClass (K : Subgroup G) (H : Set (Subgroup G)) (ω : Ultrafilter ℕ)
    (f : G →* Germ (ω : Filter ℕ) Γ) : Prop :=
  ∃ D : ℕ → Set (G →* Γ), ∀ φ : ℕ → G →* Γ,
    Relative K H f (germHom ω φ) ↔ ∀ᶠ k in ω, φ k ∈ D k

-- Minimize the given cost in an internal relative class.
theorem InternalClass.minimize {φ : ℕ → G →* Γ} (h : InternalClass K H ω (germHom ω φ))
    (he : stableKernel ω φ = K) (cost : (G →* Γ) → ℕ) :
    ∃ ψ : ℕ → G →* Γ, Relative K H (germHom ω φ) (germHom ω ψ) ∧
      ∀ ξ : ℕ → G →* Γ, Relative K H (germHom ω ψ) (germHom ω ξ) →
        ∀ᶠ k in ω, cost (ψ k) ≤ cost (ξ k) := by
  classical
  obtain ⟨D, hd⟩ := h
  have hf : ∀ᶠ k in ω, φ k ∈ D k := (hd φ).mp (Relative.refl (by rw [ker_germHom, he]))
  have hmin (k : ℕ) : ∃ g : G →* Γ, φ k ∈ D k → g ∈ D k ∧ ∀ u ∈ D k, cost g ≤ cost u := by
    by_cases hk : φ k ∈ D k
    · have he : ∃ m, ∃ u ∈ D k, cost u = m := ⟨_, φ k, hk, rfl⟩
      obtain ⟨u, hu, hcost⟩ := Nat.find_spec he
      exact ⟨u, fun _ => ⟨hu, fun v hv => hcost.trans_le (Nat.find_min' he ⟨v, hv, rfl⟩)⟩⟩
    · exact ⟨φ k, fun he => (hk he).elim⟩
  choose ψ hψ using hmin
  have hr : Relative K H (germHom ω φ) (germHom ω ψ) :=
    (hd ψ).mpr (hf.mono fun k hk => (hψ k hk).1)
  refine ⟨ψ, hr, fun ξ hξ => ?_⟩
  filter_upwards [hf, (hd ξ).mp (hr.trans hξ)] with k hk hk'
  exact (hψ k hk).2 _ hk'

-- The family of images of the designated subgroups in the quotient.
def images (K : Subgroup G) [K.Normal] (H : Set (Subgroup G)) : Set (Subgroup (G ⧸ K)) :=
  (fun A : Subgroup G => A.map (QuotientGroup.mk' K)) '' H

end MathlibExt.GroupTheory.Shortening.Internal
