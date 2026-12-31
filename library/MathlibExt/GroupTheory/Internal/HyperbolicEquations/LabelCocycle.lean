/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.CarrierLabels
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.TreeShrink
import Mathlib.Tactic.Group

/-!
# Inducing cocycles with labels from vertex stabilizers
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open MulAction Set

namespace MathlibExt.GroupTheory.Shortening.Internal.Labels

variable {G U Z X : Type*} [Group G] [Group U] [MulAction G Z] [MulAction G X]
  {f : G →* U} (l : Labels f Z) {S : Subgroup U} {M : Set (Subgroup G)}

-- Compatibility of the local representation and labels at one vertex.
def Local (M : Set (Subgroup G)) (x : X) (b : G → S) (v : Z → U) : Prop :=
  ∀ A ∈ M, A ≤ stabilizer G x → ∃ c : U, (∀ g ∈ A, (b g : U) = c * f g * c⁻¹) ∧
    ∀ z, l.carries A z → v z = c * l.val z * c⁻¹

private theorem extend (x : X) (h : (l.restrict (stabilizer G x)).Deforms S (atVertex M x)) :
    ∃ (b : G → S) (v : Z → U), (∀ g h : G, g • x = x → h • x = x → b (g * h) = b g * b h) ∧
      (∀ g : G, g • x = x → ∀ z, v (g • z) = (b g : U) * v z * (b g : U)⁻¹) ∧
      l.Local M x b v := by
  classical
  obtain ⟨ψ, v, hv, hc⟩ := h
  let L := stabilizer G x
  let b (g : G) := if h : g ∈ L then ψ ⟨g, h⟩ else 1
  have hb (g : G) (h : g ∈ L) : b g = ψ ⟨g, h⟩ := dite_eq_left h
  refine ⟨b, v, fun g k hg hk => ?_, fun g hg z => ?_, fun A ha hle => ?_⟩
  · rw [hb _ (L.mul_mem hg hk), hb _ hg, hb _ hk]
    exact map_mul ψ ⟨g, hg⟩ ⟨k, hk⟩
  · rw [hb g hg]; exact hv ⟨g, hg⟩ z
  · obtain ⟨c, h₁, h₂⟩ := hc (A.subgroupOf L) ⟨A, ha, hle, rfl⟩
    refine ⟨c, fun g hg => ?_, fun z hz => h₂ z ?_⟩
    · rw [hb g (hle hg)]; exact h₁ ⟨g, hle hg⟩ hg
    · change l.carries ((A.subgroupOf L).map L.subtype) z
      rwa [Subgroup.map_subgroupOf_eq_of_le hle]

-- Induce the vertex data throughout the orbit.
theorem induce
    (hM : ∀ A ∈ M, ∀ g : G, A.map (MulAut.conj g).toMonoidHom ∈ M)
    (h : ∀ x : X, (l.restrict (stabilizer G x)).Deforms S (atVertex M x)) :
    ∃ (B : G → X → S) (v : X → Z → U), Cocycle B ∧
      (∀ g : G, ∀ x : X, ∀ z : Z, v (g • x) (g • z) = (B g x : U) * v x z * (B g x : U)⁻¹) ∧
      ∀ x : X, l.Local M x (fun g => B g x) (v x) := by
  choose b v hb hv hc using fun x => l.extend x (h x)
  obtain ⟨r, t, hr, ht⟩ := exists_orbit_selectors G X
  let k (g : G) (x : X) := (t (g • x))⁻¹ * g * t x
  have hk (g : G) (x : X) : k g x • r x = r x := by
    unfold k
    rw [mul_smul, ht, mul_smul, inv_smul_eq_iff, ← hr g x, ht]
  let B (g : G) (x : X) := b (r x) (k g x)
  let V (x : X) (z : Z) := v (r x) ((t x)⁻¹ • z)
  refine ⟨B, V, fun g h x => ?_, fun g x z => ?_, fun x A ha hle => ?_⟩
  · have hk' : k g (h • x) • r x = r x := by simpa only [hr] using hk g (h • x)
    have hm : k (g * h) x = k g (h • x) * k h x := by unfold k; rw [mul_smul]; group
    dsimp only [B]
    rw [hr h x, hm, hb (r x) _ _ hk' (hk h x)]
  · dsimp only [V, B]
    rw [hr g x, ← hv (r x) _ (hk g x), show k g x • ((t x)⁻¹ • z) = (t (g • x))⁻¹ • g • z by
      unfold k; rw [mul_smul, smul_inv_smul, mul_smul]]
  · let a := MulAut.conj (t x)⁻¹
    have hx : A.map a.toMonoidHom ≤ stabilizer G (r x) := by
      rintro _ ⟨g, hg, rfl⟩
      have hfix : g • x = x := hle hg
      change ((t x)⁻¹ * g * ((t x)⁻¹)⁻¹) • r x = r x
      rw [inv_inv, mul_smul, ht, mul_smul, hfix, inv_smul_eq_iff, ht]
    obtain ⟨c, he, he'⟩ := hc (r x) _ (hM A ha (t x)⁻¹) hx
    refine ⟨c * (f (t x))⁻¹, fun g hg => ?_, fun z hz => ?_⟩
    · have hfix : g • x = x := hle hg
      have hkg : k g x = a.toMonoidHom g := by simp [k, hfix, a]
      dsimp only [B]
      rw [hkg, he _ (Subgroup.mem_map_of_mem a.toMonoidHom hg)]
      change c * f ((t x)⁻¹ * g * ((t x)⁻¹)⁻¹) * c⁻¹ = _
      simp only [map_mul, map_inv]
      group
    · dsimp only [V]
      rw [he' _ ((l.conj _ _ _).mpr hz), l.equiv, map_inv]
      group

end MathlibExt.GroupTheory.Shortening.Internal.Labels
