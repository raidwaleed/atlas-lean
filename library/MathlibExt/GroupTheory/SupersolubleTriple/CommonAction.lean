/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.Module.Torsion.Field

/-!
# Common scalar action for a product of two subgroups

For a left action and a factorization $G=KH$, a nonzero projection commuting with $K$ cannot
kill a nonzero common eigenvector of $H$ if its orbit spans the space. Keeping the
projection line-valued avoids choosing coordinates on the line.
-/

@[expose] public section

namespace SupersolubleTriple

open scoped Pointwise
open Submodule

variable {G k V : Type*} [Group G] [Field k] [AddCommGroup V] [Module k V]

/-- Vectors on which each member of `H` acts by a scalar that may depend on the member
and on the vector. This set includes zero. -/
def eigenvectors (ρ : G →* V ≃ₗ[k] V) (H : Subgroup G) : Set V :=
  {v | ∀ h ∈ H, ∃ c : k, ρ h v = c • v}

/-- There is a nonzero common eigenvector of `H` whose line admits an `H`-equivariant
projection from the whole space, written as an endomorphism. -/
def HasSplitLine (ρ : G →* V ≃ₗ[k] V) (H : Subgroup G) : Prop :=
  ∃ w ∈ eigenvectors ρ H, w ≠ 0 ∧ ∃ P : V →ₗ[k] V, P w = w ∧
    (∀ x, P x ∈ k ∙ w) ∧ ∀ h ∈ H, ∀ x, P (ρ h x) = ρ h (P x)

/-- The subgroup of elements whose action on the whole space is multiplication by a unit. -/
def scalarSubgroup (ρ : G →* V ≃ₗ[k] V) : Subgroup G where
  carrier := {g | ∃ c : kˣ, ∀ x : V, ρ g x = (c : k) • x}
  one_mem' := by
    refine ⟨1, fun x => ?_⟩
    rw [map_one, Units.val_one, one_smul]
    rfl
  mul_mem' := by
    rintro g h ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a * b, fun x => ?_⟩
    rw [map_mul, mul_apply_eq_comp, ha, hb, smul_smul, Units.val_mul]
  inv_mem' := by
    rintro g ⟨a, ha⟩
    refine ⟨a⁻¹, fun x => ?_⟩
    apply (ρ g).injective
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, ha, smul_smul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
    rfl

/-- The scalar subgroup of a linear action is normal. -/
instance scalarSubgroup_normal (ρ : G →* V ≃ₗ[k] V) : (scalarSubgroup ρ).Normal := by
  constructor
  rintro g ⟨a, ha⟩ h
  refine ⟨a, fun x => ?_⟩
  rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ha, map_smul,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one]
  rfl

variable {ρ : G →* V ≃ₗ[k] V} {H K : Subgroup G}

private theorem projection_ne_zero
    (hirr : ∀ v : V, v ≠ 0 → span k (Set.range fun g => ρ g v) = ⊤)
    (hKH : (K : Set G) * (H : Set G) = Set.univ)
    {P : V →ₗ[k] V} (hne : P ≠ 0) (hP : ∀ g ∈ K, ∀ x, P (ρ g x) = ρ g (P x))
    {v : V} (hv : v ∈ eigenvectors ρ H) (hv0 : v ≠ 0) : P v ≠ 0 := by
  intro hz
  apply hne
  apply LinearMap.ext_on_range (hirr v hv0)
  intro g
  obtain ⟨b, hb, a, ha, rfl⟩ := Set.mem_mul.mp (hKH.symm ▸ Set.mem_univ g :
    g ∈ (K : Set G) * (H : Set G))
  obtain ⟨c, hc⟩ := hv a ha
  rw [map_mul, mul_apply_eq_comp, hP b hb, hc, map_smul, hz, smul_zero, map_zero]
  rfl

private theorem scalar_on_opposite
    (hirr : ∀ v : V, v ≠ 0 → span k (Set.range fun g => ρ g v) = ⊤)
    (hKH : (K : Set G) * (H : Set G) = Set.univ) (hK : HasSplitLine ρ K)
    {d : G} (hdH : d ∈ H) (hdK : d ∈ K) :
    ∃ c : k, (∀ v ∈ eigenvectors ρ H, ρ d v = c • v) ∧
      ∃ w ∈ eigenvectors ρ K, w ≠ 0 ∧ ρ d w = c • w := by
  obtain ⟨w, hw, hw0, P, hfix, hline, hP⟩ := hK
  obtain ⟨c, hc⟩ := hw d hdK
  refine ⟨c, ?_, w, hw, hw0, hc⟩
  intro v hv
  by_cases hv0 : v = 0
  · simp [hv0]
  have hne : P ≠ 0 := fun h => hw0 (hfix.symm.trans (by rw [h]; rfl))
  have hPv := projection_ne_zero hirr hKH hne hP hv hv0
  obtain ⟨a, ha⟩ := hv d hdH
  have hac : a = c := by
    apply smul_left_injective k hPv
    calc
      a • P v = P (ρ d v) := by rw [ha, map_smul]
      _ = ρ d (P v) := hP d hdK v
      _ = c • P v := by
        obtain ⟨b, hb⟩ := mem_span_singleton.mp (hline v)
        rw [← hb, map_smul, hc, smul_comm]
  exact hac ▸ ha

/-- Suppose every nonzero orbit spans the space, `G = HK`, each subgroup has a split
eigenline, and the union of their two sets of eigenvectors spans the space. Then every
element of the intersection acts by a scalar. -/
theorem inf_le_scalarSubgroup
    (hirr : ∀ v : V, v ≠ 0 → span k (Set.range fun g => ρ g v) = ⊤)
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (hH : HasSplitLine ρ H)
    (hK : HasSplitLine ρ K) (hs : span k (eigenvectors ρ H) ⊔ span k (eigenvectors ρ K) = ⊤) :
    H ⊓ K ≤ scalarSubgroup ρ := by
  rintro d ⟨hdH, hdK⟩
  have hKH : (K : Set G) * (H : Set G) = Set.univ := by
    simpa only [mul_inv_rev, inv_coe_set, Set.inv_univ] using congrArg Inv.inv hHK
  obtain ⟨c, hc, w, hw, hw0, hdw⟩ := scalar_on_opposite hirr hKH hK hdH hdK
  obtain ⟨b, hb, _⟩ := scalar_on_opposite hirr hHK hH hdK hdH
  have hbc := smul_left_injective k hw0 ((hb w hw).symm.trans hdw)
  subst b
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hdw
    exact hw0 ((ρ d).injective (hdw.trans (map_zero _).symm))
  refine ⟨Units.mk0 c hc0, ?_⟩
  rw [← span_union] at hs
  have he : (ρ d).toLinearMap = c • (LinearMap.id : V →ₗ[k] V) := by
    apply LinearMap.ext_on hs
    rintro x (hx | hx)
    · exact hc x hx
    · exact hb x hx
  exact fun x => LinearMap.congr_fun he x

end SupersolubleTriple
