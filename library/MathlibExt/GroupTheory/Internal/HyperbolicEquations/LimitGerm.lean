/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.Germ.Basic
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.Shortening

/-!
# Homomorphisms to an ultrapower

A sequence of homomorphisms to `Γ` induces a homomorphism to the ultrapower of `Γ`, whose kernel is
the stable kernel. Homomorphisms from a free group to the ultrapower come from sequences.
-/

@[expose] public section

open Group (stableKernel mem_stableKernel)

open Filter Set

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal

variable {G H Γ : Type*} [Group G] [Group H] [Group Γ] {ω : Ultrafilter ℕ}

-- The homomorphism taking each element to the germ of its sequence of images.
def germHom (ω : Ultrafilter ℕ) (φ : ℕ → G →* Γ) : G →* Germ (ω : Filter ℕ) Γ where
  toFun g := Germ.ofFun (fun k => φ k g)
  map_one' := by simp only [map_one]; rfl
  map_mul' a b := by simp only [map_mul]; rfl

-- Two sequences induce equal homomorphisms to the ultrapower exactly when each element has
-- matching images almost everywhere, with the exceptional set allowed to depend on the element.
private theorem germHom_eq_iff {φ ψ : ℕ → G →* Γ} :
    germHom ω φ = germHom ω ψ ↔ ∀ x, ∀ᶠ k in ω, φ k x = ψ k x :=
  ⟨fun h x => Germ.coe_eq.mp (DFunLike.congr_fun h x),
    fun h => MonoidHom.ext fun x => Germ.coe_eq.mpr (h x)⟩

-- For a finitely generated group, two sequences inducing the same homomorphism to the
-- ultrapower agree almost everywhere.
theorem eventually_eq_of_germHom_eq [Group.FG G] {φ ψ : ℕ → G →* Γ}
    (h : germHom ω φ = germHom ω ψ) : ∀ᶠ k in ω, φ k = ψ k := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  have hs : ∀ᶠ k in ω, ∀ x ∈ S, φ k x = ψ k x :=
    hSf.eventually_all.mpr fun x _ => germHom_eq_iff.mp h x
  exact hs.mono fun _ hk => MonoidHom.eq_of_eqOn_dense hS (fun x hx => hk x hx)

-- The kernel of the homomorphism to the ultrapower is the stable kernel.
theorem ker_germHom (ω : Ultrafilter ℕ) (φ : ℕ → G →* Γ) :
    (germHom ω φ).ker = stableKernel ω φ := by
  ext x
  exact Germ.coe_eq (f := fun k => φ k x) (g := 1)

-- The homomorphism on the stable quotient induced by a sequence of homomorphisms.
def limitHom (ω : Ultrafilter ℕ) (φ : ℕ → G →* Γ) :
    G ⧸ stableKernel ω φ →* Germ (ω : Filter ℕ) Γ :=
  QuotientGroup.lift _ (germHom ω φ) (ker_germHom ω φ).ge

-- A homomorphism to the ultrapower lifts if it is induced by a sequence of homomorphisms.
def Lifts (ω : Ultrafilter ℕ) (f : G →* Germ (ω : Filter ℕ) Γ) : Prop :=
  ∃ φ : ℕ → G →* Γ, germHom ω φ = f

-- Every homomorphism from a free group to the ultrapower lifts.
theorem lifts_free {κ : Type*} (f : FreeGroup κ →* Germ (ω : Filter ℕ) Γ) : Lifts ω f := by
  have hr : ∀ i : κ, ∃ r : ℕ → Γ, Germ.ofFun r = f (.of i) := by
    intro i
    exact Germ.inductionOn (f (.of i)) (fun r => ⟨r, rfl⟩)
  choose r hr using hr
  refine ⟨fun k => FreeGroup.lift (fun i => r i k), FreeGroup.ext_hom _ _ fun i => ?_⟩
  rw [← hr i]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun _ => FreeGroup.lift_apply_of)

end MathlibExt.GroupTheory.Shortening.Internal
