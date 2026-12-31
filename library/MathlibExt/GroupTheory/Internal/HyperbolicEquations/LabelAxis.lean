/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.DiagonalAssignments
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LabelTwist

/-!
# Labelled shortening on an invariant line
-/

@[expose] public section

open Set Filter Metric Topology

namespace MathlibExt.GroupTheory.Shortening.Internal.Labels

variable {G U Z Γ ι : Type*} [Group G] [Group U] [Group Γ] [MulAction G Z]
  {f : G →* U} (l : Labels f Z) {H : Set (Subgroup G)}

private theorem deforms_of_centralizer {S : Subgroup U} (p : U) (ψ : G →* S)
    (hψ : ∀ x, p * (ψ x : U) * p⁻¹ * (f x)⁻¹ ∈ Subgroup.centralizer l.active)
    (hc : ∀ A : H, ∃ c, p * c ∈ Subgroup.centralizer l.active ∧
      ∀ x ∈ A.val, (ψ x : U) = c * f x * c⁻¹) : l.Deforms S H := by
  classical
  let v z := if l.carries ⊤ z then p⁻¹ * l.val z * p else 1
  have he (c : U) (hc : p * c ∈ Subgroup.centralizer l.active) (z : Z)
      (hz : l.carries ⊤ z) : v z = c * l.val z * c⁻¹ := by
    have hh := Subgroup.mem_centralizer_iff.mp hc _ ⟨z, hz, rfl⟩
    unfold v; rw [ite_eq_left hz]
    calc
      _ = p⁻¹ * (l.val z * (p * c)) * c⁻¹ := by group
      _ = _ := by rw [hh]; group
  refine ⟨ψ, v, fun g z => ?_, fun A hA => ?_⟩
  · by_cases hz : l.carries ⊤ z
    · have hm : p * ((ψ g : U) * p⁻¹ * (f g)⁻¹) ∈ Subgroup.centralizer l.active := by
        rw [← mul_assoc, ← mul_assoc]; exact hψ g
      rw [he _ hm _ ((l.active_smul g z).mpr hz), l.equiv]
      unfold v
      rw [ite_eq_left hz]; group
    · simp [v, l.active_smul, hz]
  · obtain ⟨c, h₁, h₂⟩ := hc ⟨A, hA⟩
    exact ⟨c, h₂, fun z hz => he c h₁ z (l.mono le_top hz)⟩

variable [Finite ι] {P : Group.Generators Γ ι} {δ : ℝ} {ω : Ultrafilter ℕ} {μ : ℕ → ℝ}
  {f : G →* Germ (ω : Filter ℕ) Γ} (l : Labels f Z)

private theorem deforms_diagonal [Countable G]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    (hμ : Tendsto μ ω atTop) (hH : H.Countable) (p : Germ (ω : Filter ℕ) Γ)
    (u : ℕ → G →* G) (d : ℕ → G → ℝ) (hd : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0))
    (hu : ∀ n x, LengthLimit P ω μ (p⁻¹ * f (u n x) * p) (d n x))
    (hm : ∀ n x, f (u n x) * (f x)⁻¹ ∈ Subgroup.centralizer l.active)
    (hc : ∀ n, ∀ A : H, ∃ b : G, f b ∈ Subgroup.centralizer l.active ∧
      ∀ x ∈ A.val, u n x = b * x * b⁻¹) : l.Deforms (sublinear P ω μ) H := by
  let F (n : ℕ) := (MulAut.conj p⁻¹).toMonoidHom.comp (f.comp (u n))
  have hF (n : ℕ) (x : G) : F n x = p⁻¹ * f (u n x) * p := by
    change p⁻¹ * f (u n x) * (p⁻¹)⁻¹ = _; rw [inv_inv]
  let L (x : G) (a : Germ (ω : Filter ℕ) Γ) := p * a * p⁻¹ * (f x)⁻¹ ∈ Subgroup.centralizer l.active
  let R (_ : H) (a : Germ (ω : Filter ℕ) Γ) := p * a ∈ Subgroup.centralizer l.active
  obtain ⟨C, hC⟩ := internal_centralizer hP l.active
  obtain ⟨r, hr⟩ := show ∃ r : ℕ → Γ, Germ.ofFun r = p from Germ.inductionOn p fun r => ⟨r, rfl⟩
  have hL (x : G) : ∃ T : ℕ → Γ → Prop, ∀ a : ℕ → Γ,
      L x (Germ.ofFun a) ↔ ∀ᶠ k in ω, T k (a k) := by
    obtain ⟨s, hs⟩ := show ∃ s : ℕ → Γ, Germ.ofFun s = f x from
      Germ.inductionOn (f x) fun s => ⟨s, rfl⟩
    refine ⟨fun k y => r k * y * (r k)⁻¹ * (s k)⁻¹ ∈ C k, fun a => ?_⟩
    unfold L; rw [← hr, ← hs]
    exact hC (fun k => r k * a k * (r k)⁻¹ * (s k)⁻¹)
  have hR (A : H) : ∃ T : ℕ → Γ → Prop, ∀ a : ℕ → Γ,
      R A (Germ.ofFun a) ↔ ∀ᶠ k in ω, T k (a k) := by
    refine ⟨fun k y => r k * y ∈ C k, fun a => ?_⟩
    unfold R; rw [← hr]; exact hC (fun k => r k * a k)
  have h₁ (n : ℕ) (x : G) : L x (F n x) := by
    unfold L; rw [hF, ← mul_assoc p, mul_inv_cancel_left, mul_inv_cancel_right]; exact hm n x
  have h₂ (n : ℕ) (A : H) : ∃ c, R A c ∧ ∀ x ∈ A.val, F n x = c * f x * c⁻¹ := by
    obtain ⟨b, hb, he⟩ := hc n A
    refine ⟨p⁻¹ * f b, ?_, fun x hx => ?_⟩
    · unfold R; rwa [mul_inv_cancel_left]
    · rw [hF, he x hx, map_mul, map_mul, map_inv]; group
  obtain ⟨ψ, hψ, hconj⟩ := diagonal_representations hH hμ f F d hd
    (fun n x => by rw [hF]; exact hu n x) L R hL hR h₁ h₂
  exact l.deforms_of_centralizer p ψ hψ hconj

-- A labelled deformation for the specified action on a line.
theorem deforms_on_line [Countable G] {L : Submodule ℤ ℝ} [Module.Finite ℤ L]
    (D : LineCoordinates G L) [Finite (commutatorSet D.positive)]
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ) (hμ : Tendsto μ ω atTop)
    (hd : ∀ a b : ℝ, a < b → ∃ g, a < (D.offset g : ℝ) ∧ (D.offset g : ℝ) < b)
    (p : Germ (ω : Filter ℕ) Γ) (hp : ∀ x, LengthLimit P ω μ (p⁻¹ * f x * p) |(D.offset x : ℝ)|)
    (hH : H.Countable) (h : ∀ A ∈ H, ∃ r, D.Fixes A r) : l.Deforms (sublinear P ω μ) H := by
  choose z hz hpos hlt hc using fun n : ℕ => l.small_twist hP D
    (D.exists_twist (D.tiny_translations hd)) (1 / (n + 1 : ℝ)) (by positivity)
  have ht : Tendsto (fun n => (D.offset (z n) : ℝ)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hpos n).le) (fun n => (hlt n).le)
  have ht' := ht.const_mul 2
  rw [mul_zero] at ht'
  obtain ⟨m, hm⟩ := exists_rounding L (fun n => mul_pos zero_lt_two (hpos n)) ht'
  let u (n : ℕ) := (hz n).deform (m n)
  have hh (n : ℕ) (k : ℤ) : f (z n ^ k) ∈ Subgroup.centralizer l.active := by
    rw [map_zpow]; exact Subgroup.zpow_mem _ (hc n) k
  refine l.deforms_diagonal hP hμ hH p u (fun n x => |(D.offset (u n x) : ℝ)|)
    (fun x => ?_) (fun n x => hp _) (fun n x => ?_) (fun n A => ?_)
  · have h₁ : Tendsto (fun n => (D.offset (u n x) : ℝ)) atTop (𝓝 0) :=
      (hm (D.offset x)).congr fun n => ((hz n).offset_deform _ _).symm
    simpa only [abs_zero] using h₁.abs
  · change f (z n ^ (2 * m n (D.offset x)) * x) * (f x)⁻¹ ∈ _
    rw [map_mul, mul_inv_cancel_right]; exact hh _ _
  · obtain ⟨r, hr⟩ := h A.val A.2
    obtain ⟨y, hy⟩ := hr.exists_offset
    refine ⟨z n ^ (m n y), hh _ _, fun x hx => ?_⟩
    have he := mul_inv_eq_iff_eq_mul.mp ((hz n).conj_zpow x (-m n y))
    rw [zpow_neg] at he
    change z n ^ (2 * m n (D.offset x)) * x = _
    rw [mul_assoc _ x, he, ← mul_assoc, ← zpow_add, hy x hx]
    cases D.flip x <;> simp [two_mul]

end MathlibExt.GroupTheory.Shortening.Internal.Labels
