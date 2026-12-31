/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AdmissibleSubgroup
public import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# Projections onto admissible direct factors

The coordinate maps of an internal direct product commute with all operators preserving the
factors and with all inner automorphisms. The groups need not be finite or commutative.
-/

namespace MathlibExt

variable {A G : Type*} [Group A] [Group G] [MulDistribMulAction A G]

private theorem coordinate_projection_laws {ι : Type*} [Finite ι] [DecidableEq ι]
    (H : ι → Subgroup G) (e : (∀ j, H j) ≃* G) (he : ∀ j (x : H j), e (Pi.mulSingle j x) = x)
    (hH : ∀ j, (H j).IsAdmissible A) (i : ι) :
    let p := fun x => (e.symm x i).val
    (∀ x y, p (x * y) = p x * p y) ∧ p 1 = 1 ∧
      (∀ (a : A) x, p (a • x) = a • p x) ∧ ∀ g x, p (g * x * g⁻¹) = g * p x * g⁻¹ := by
  let p : G →* G := (H i).subtype.comp ((Pi.evalMonoidHom (fun j => H j) i).comp e.symm)
  have hp (t : ∀ j, H j) : p (e t) = (t i).val := by
    change (e.symm (e t) i).val = _
    rw [e.symm_apply_apply]
  have hfix (x : G) (hx : x ∈ H i) : p x = x := by
    have h := hp (Pi.mulSingle i (⟨x, hx⟩ : H i))
    rwa [he, Pi.mulSingle_eq_same] at h
  -- The join of the other factors is the trivial subgroup when i is the only index.
  let K := ⨆ j, ⨆ (_ : j ≠ i), H j
  have hle (j : ι) (hji : j ≠ i) : H j ≤ K := le_iSup₂ (f := fun j (_ : j ≠ i) => H j) j hji
  have hker : p.ker = K := by
    let _ := Fintype.ofFinite ι
    apply le_antisymm
    · intro x hx
      have h : e.symm x ∈ K.comap e.toMonoidHom := by
        rw [← Finset.noncommProd_mulSingle (e.symm x)]
        refine Subgroup.noncommProd_mem _ _ fun j _ => ?_
        change e (Pi.mulSingle j (e.symm x j)) ∈ K
        rw [he]
        by_cases hji : j = i
        · subst j
          change p x ∈ K
          rw [MonoidHom.mem_ker.mp hx]
          exact K.one_mem
        · exact hle j hji (e.symm x j).property
      change e (e.symm x) ∈ K at h
      rwa [e.apply_symm_apply] at h
    · refine iSup_le fun j => iSup_le fun hji => ?_
      intro x hx
      have h := hp (Pi.mulSingle j (⟨x, hx⟩ : H j))
      rw [he, Pi.mulSingle_eq_of_ne (Ne.symm hji)] at h
      exact h
  refine ⟨p.map_mul, p.map_one, ?_, ?_⟩
  · intro a x
    let f := MulDistribMulAction.toMonoidHom G a
    have hstable : p.ker ≤ p.ker.comap f := by
      rw [hker]
      refine iSup_le fun j => iSup_le fun hji => ?_
      exact (show H j ≤ (H j).comap f from fun y hy => (hH j a y).mp hy).trans
        (Subgroup.comap_mono (hle j hji))
    have hx : x / p x ∈ p.ker := p.div_mem_ker_iff.mpr (hfix _ (e.symm x i).property).symm
    have h : f (x / p x) ∈ p.ker := hstable hx
    rw [map_div, p.div_mem_ker_iff, hfix (f (p x)) ((hH i a (p x)).mp (e.symm x i).property)] at h
    exact h
  · intro g x
    obtain ⟨u, rfl⟩ := e.surjective g
    obtain ⟨v, rfl⟩ := e.surjective x
    change p (e u * e v * (e u)⁻¹) = e u * p (e v) * (e u)⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, hp, hp, ← he, ← he, ← map_mul, ← map_mul]
    apply congrArg e
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [Pi.mulSingle_eq_of_ne hji]

/-- **Projections onto admissible direct factors.** Let a group `A` act by automorphisms on `G`.
Suppose `n ≥ 1` and the `A`-invariant subgroups `H j` form an internal direct product: the
isomorphism `e` from their product to `G` restricts to the inclusion on every factor.
For each `i`, the projection onto `H i`, viewed as a map from `G` to itself, preserves products
and the identity and commutes with the action of `A` and with every inner automorphism of `G`.
The lower bound on `n` ensures a factor exists; the proof only needs the given index `i`. -/
public theorem normal_admissible_coordinate_projections (n : ℕ) (_hn : 1 ≤ n)
    (H : Fin n → Subgroup G) (e : (∀ j, H j) ≃* G) (he : ∀ j (x : H j), e (Pi.mulSingle j x) = x)
    (hH : ∀ j, (H j).IsAdmissible A) (i : Fin n) :
    let p := fun x => (e.symm x i).val
    (∀ x y, p (x * y) = p x * p y) ∧ p 1 = 1 ∧
      (∀ (a : A) x, p (a • x) = a • p x) ∧ ∀ g x, p (g * x * g⁻¹) = g * p x * g⁻¹ :=
  coordinate_projection_laws H e he hH i

end MathlibExt
