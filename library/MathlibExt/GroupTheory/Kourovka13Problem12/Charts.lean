/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.Kourovka13Problem12.LocalPresentation
import Mathlib.Tactic.Group

/-!
# Transport between pairs of vertex groups
-/

@[expose] public section

namespace MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal

open Filter Subgroup

universe u v w

variable {A : Type u} [Group A] {J : Type v} {Q : J → Type w} [∀ j, Group (Q j)]
    {L : Filter J} {f : ∀ j, A → Q j}

/- The stabilizer of `r` for the left-right action associated to two homomorphisms. -/
def twins {B C : Type*} [Group B] [Group C] (l : B →* A) (k : C →* A) (r : A) :
    Subgroup (B × C) where
  carrier := {p | l p.1 * r = r * k p.2}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change l x.1 * r = r * k x.2 at hx
    change l y.1 * r = r * k y.2 at hy
    simp [mul_assoc, hy, ← mul_assoc (l x.1) r, hx]
  inv_mem' {x} hx := by
    change l x.1 * r = r * k x.2 at hx
    change l (x.1)⁻¹ * r = r * k (x.2)⁻¹
    rw [map_inv, map_inv]
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hx, mul_inv_cancel_right]

/- Finite representatives of double cosets and finite generation of their stabilizers. -/
structure Charts (H K : Subgroup A) (E : Set A) where
  reps : Set A
  finite : reps.Finite
  cover : ∀ g ∈ E, ∃ r ∈ reps, ∃ (a : H) (b : K), g = a.val * r * b.val⁻¹
  disjoint : ∀ r ∈ reps, ∀ s ∈ reps, ∀ (a : H) (b : K), a.val * r = s * b.val → r = s
  fg : ∀ r ∈ reps, (twins H.subtype K.subtype r).FG

namespace Charts

variable {H K : Subgroup A} {E : Set A} (T : Charts H K E)
    {U : ∀ j, H →* Q j} {V : ∀ j, K →* Q j}

include T

/- For an eventually multiplicative family of maps agreeing eventually with homomorphisms on the
two subgroups, the maps eventually intertwine the homomorphisms at every representative. -/
private theorem compatible (hf : EventuallyMul L f)
    (hu : ∀ a : H, ∀ᶠ j in L, U j a = f j a.val)
    (hv : ∀ b : K, ∀ᶠ j in L, V j b = f j b.val) :
    ∀ᶠ j in L, ∀ r ∈ T.reps, ∀ (a : H) (b : K), a.val * r = r * b.val →
      U j a * f j r = f j r * V j b := by
  apply T.finite.eventually_all.mpr
  intro r hr
  obtain ⟨S, hS, hfin⟩ := (Subgroup.fg_iff _).mp (T.fg r hr)
  have ha (p : H × K) (hp : p ∈ S) : ∀ᶠ j in L, p ∈ twins (U j) (V j) (f j r) := by
    have h : p.1.val * r = r * p.2.val :=
      show p ∈ twins H.subtype K.subtype r from hS ▸ subset_closure hp
    filter_upwards [hu p.1, hv p.2, hf p.1.val r, hf r p.2.val] with j h₁ h₂ h₃ h₄
    change U j p.1 * f j r = f j r * V j p.2
    rw [h₁, h₂, ← h₃, h, h₄]
  filter_upwards [hfin.eventually_all.mpr ha] with j hj
  have hle : twins H.subtype K.subtype r ≤ twins (U j) (V j) (f j r) := by
    rw [← hS, closure_le]
    exact fun p hp => hj p hp
  exact fun a b hab => hle (show (a, b) ∈ twins H.subtype K.subtype r from hab)

/- An eventually multiplicative family of maps agreeing eventually with homomorphisms on the two
subgroups can be corrected on the double cosets so that it becomes eventually equivariant. -/
theorem correct (hf : EventuallyMul L f)
    (hu : ∀ a : H, ∀ᶠ j in L, U j a = f j a.val)
    (hv : ∀ b : K, ∀ᶠ j in L, V j b = f j b.val) :
    ∃ w : ∀ j, A → Q j, (∀ x ∈ E, ∀ᶠ j in L, w j x = f j x) ∧
      ∀ᶠ j in L, ∀ x ∈ E, ∀ (a : H) (b : K), a.val * x * b.val⁻¹ ∈ E →
        w j (a.val * x * b.val⁻¹) = U j a * w j x * (V j b)⁻¹ := by
  classical
  choose r hr u v he using T.cover
  let w (j : J) (x : A) := if h : x ∈ E then
    U j (u x h) * f j (r x h) * (V j (v x h))⁻¹ else 1
  refine ⟨w, ?_, ?_⟩
  · intro x hx
    filter_upwards [hu (u x hx), hv (v x hx), hf.inv (v x hx).val,
      hf (u x hx).val (r x hx), hf ((u x hx).val * r x hx) (v x hx).val⁻¹] with j h₁ h₂ h₃ h₄ h₅
    simp only [w, hx, ↓reduceDIte, h₁, h₂, ← h₃, ← h₄, ← h₅]
    exact congrArg (f j) (he x hx).symm
  filter_upwards [T.compatible hf hu hv] with j hj
  have well (x : A) (hx : x ∈ E) (s : A) (hs : s ∈ T.reps) (a : H) (b : K)
      (h : x = a.val * s * b.val⁻¹) : w j x = U j a * f j s * (V j b)⁻¹ := by
    have eq : (↑((u x hx)⁻¹ * a) : A) * s = r x hx * (↑((v x hx)⁻¹ * b) : A) := by
      simp only [coe_mul, coe_inv]
      calc
        _ = (u x hx).val⁻¹ * (a.val * s * b.val⁻¹) * b.val := by group
        _ = _ := by rw [h.symm.trans (he x hx)]; group
    have hsr := T.disjoint s hs _ (hr x hx) _ _ eq
    subst s
    have hw := hj _ (hr x hx) _ _ eq
    simp only [map_mul, map_inv] at hw
    rw [show w j x = _ from dite_eq_left hx]
    calc
      _ = U j (u x hx) * (f j (r x hx) * ((V j (v x hx))⁻¹ * V j b)) * (V j b)⁻¹ := by group
      _ = _ := by rw [← hw]; group
  intro x hx a b hab
  have eq : a.val * x * b.val⁻¹ = (↑(a * u x hx) : A) * r x hx * (↑(b * v x hx) : A)⁻¹ := by
    conv_lhs => rw [he x hx]
    rw [coe_mul, coe_mul]; group
  rw [well _ hab _ (hr x hx) _ _ eq, show w j x = _ from dite_eq_left hx, map_mul, map_mul]
  group

end Charts

end MathlibExt.GroupTheory.Kourovka13Problem12Wanted.Internal
