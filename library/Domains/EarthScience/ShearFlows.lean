/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steady flows and translations in a shearing sheet

The plane has outward radial coordinate `x` and azimuthal coordinate `y`. Velocities are
total velocities in a frame rotating at rate `Ω`, including the shear `-qΩx`. The equations
are inviscid and have no vertical component. All time restrictions are on the fields and
equations, not on their spatial domains.
-/

open Set

namespace ShearFlows

/-- A point `(x, y, t)` of the plane and time. -/
public abbrev Pt := ℝ × ℝ × ℝ

/-- A scalar field in the shearing sheet. -/
public abbrev FieldR := Pt → ℝ

/-- The whole plane at times in `J`. -/
@[expose] public def region (J : Set ℝ) : Set Pt := {z | z.2.2 ∈ J}

/-- Radial partial derivative. -/
@[expose] public noncomputable def dx (f : FieldR) (z : Pt) := fderiv ℝ f z (1, 0, 0)

/-- Azimuthal partial derivative. -/
@[expose] public noncomputable def dy (f : FieldR) (z : Pt) := fderiv ℝ f z (0, 1, 0)

/-- Material derivative of `f` along the velocity `(u, v)`, including its time derivative. -/
@[expose] public noncomputable def adv (u v f : FieldR) (z : Pt) := fderiv ℝ f z (u z, v z, 1)

/-- The planar incompressible shearing-sheet equations on the time set `J`, with shear
rate `q * Ω` and pressure `p` per unit density. -/
@[expose] public def sheet (J : Set ℝ) (Ω q : ℝ) (u v p : FieldR) : Prop :=
  ContDiffOn ℝ 1 u (region J) ∧ ContDiffOn ℝ 1 v (region J) ∧ ContDiffOn ℝ 1 p (region J) ∧
    ∀ z ∈ region J, adv u v u z - 2 * Ω * v z = 2 * Ω * (q * Ω) * z.1 - dx p z ∧
      adv u v v z + 2 * Ω * u z = -dy p z ∧ dx u z + dy v z = 0

private theorem translate_on_open {J : Set ℝ} {Ω q : ℝ} {u v p : FieldR}
    (hJ : IsOpen J) (h : sheet J Ω q u v p) (a b : ℝ) :
    let S := q * Ω
    let T := fun z : Pt => (z.1 + a, z.2.1 + b - S * a * z.2.2, z.2.2)
    sheet J Ω q (u ∘ T) (fun z => v (T z) + S * a) (p ∘ T) := by
  intro S T
  obtain ⟨hu, hv, hp, he⟩ := h
  have hT : ContDiff ℝ 1 T := by unfold T; fun_prop
  have hmap : MapsTo T (region J) (region J) := fun _ hz => hz
  refine ⟨hu.comp hT.contDiffOn hmap, (hv.comp hT.contDiffOn hmap).add contDiffOn_const,
    hp.comp hT.contDiffOn hmap, ?_⟩
  intro z hz
  have ho : IsOpen (region J) := hJ.preimage (continuous_snd.comp continuous_snd)
  have dT (w : Pt) : fderiv ℝ T z w = (w.1, w.2.1 - S * a * w.2.2, w.2.2) := by
    have dz := hasFDerivAt_id (𝕜 := ℝ) z
    have ht := (dz.fst.add_const a).prodMk
      (((dz.snd.fst.add_const b).fun_sub (dz.snd.snd.const_smul (S * a))).prodMk dz.snd.snd)
    exact congrArg (fun L : Pt →L[ℝ] Pt => L w) ht.fderiv
  have chain {f : FieldR} (hf : ContDiffOn ℝ 1 f (region J)) (w : Pt) :
      fderiv ℝ (f ∘ T) z w = fderiv ℝ f (T z) (w.1, w.2.1 - S * a * w.2.2, w.2.2) := by
    have hdf := hf.differentiableOn_one.differentiableAt (ho.mem_nhds (hmap hz))
    rw [fderiv_comp z hdf (hT.differentiable_one z), ContinuousLinearMap.comp_apply, dT]
  have dv : fderiv ℝ (fun z => v (T z) + S * a) z = fderiv ℝ (v ∘ T) z :=
    fderiv_add_const (f := v ∘ T) _
  obtain ⟨hx, hy, hdiv⟩ := he (T z) (hmap hz)
  -- The velocity correction cancels the time component of the spatial shift.
  simp only [adv, dx, dy, dv, chain hu, chain hv, chain hp, Function.comp_apply, mul_zero,
    mul_one, sub_zero, add_sub_cancel_right]
  refine ⟨?_, hy, hdiv⟩
  change adv u v u (T z) - 2 * Ω * (v (T z) + S * a) = _ - dx p (T z)
  change adv u v u (T z) - 2 * Ω * v (T z) = 2 * Ω * S * (z.1 + a) - dx p (T z) at hx
  unfold S at *
  linarith only [hx]

/-- A planar shearing-sheet solution on an open time interval remains a solution for any
shear translation `(x+a, y+b-Sat, t)` with `S = qΩ`, provided `Sa` is added to the translated
azimuthal velocity. The interval and positive rotation hypotheses `_hi` and `_hΩ` specify the
model; the identity holds on any open time set at any rotation rate. -/
public theorem shear_translation (J : Set ℝ) (Ω q a b : ℝ) (u v p : FieldR)
    (hJ : IsOpen J) (_hi : J.OrdConnected) (_hΩ : 0 < Ω) (h : sheet J Ω q u v p) :
    let S := q * Ω
    let T := fun z : Pt => (z.1 + a, z.2.1 + b - S * a * z.2.2, z.2.2)
    sheet J Ω q (u ∘ T) (fun z => v (T z) + S * a) (p ∘ T) :=
  translate_on_open hJ h a b

/-- The planar Keplerian equations with linear drag, constant densities and no self-gravity.
The total velocities are `(d, v)` for dust and `(g, w)` for gas. The stopping time is `t`, the
dust-to-gas density ratio is `ε`, and the gas pressure acceleration is `2ηΩK`. -/
@[expose] public def coupled (J : Set ℝ) (Ω t ε η K : ℝ) (d v g w : FieldR) : Prop :=
  ContDiffOn ℝ 1 d (region J) ∧ ContDiffOn ℝ 1 v (region J) ∧
  ContDiffOn ℝ 1 g (region J) ∧ ContDiffOn ℝ 1 w (region J) ∧
  ∀ z ∈ region J, dx d z + dy v z = 0 ∧ dx g z + dy w z = 0 ∧
    adv d v d z - 2 * Ω * v z = 3 * Ω ^ 2 * z.1 - (d z - g z) / t ∧
    adv d v v z + 2 * Ω * d z = -(v z - w z) / t ∧
    adv g w g z - 2 * Ω * w z = 3 * Ω ^ 2 * z.1 + 2 * η * Ω * K + ε * (d z - g z) / t ∧
    adv g w w z + 2 * Ω * g z = ε * (v z - w z) / t

/-- Linear balance for constant radial and azimuthal offsets `(d, v)` and `(g, w)` from
Keplerian shear, in dust and gas order. -/
@[expose] public def balance (Ω t ε η K d v g w : ℝ) : Prop :=
  0 = 2 * Ω * v - (d - g) / t ∧ 0 = -Ω * d / 2 - (v - w) / t ∧
  0 = 2 * Ω * w + 2 * η * Ω * K + ε * (d - g) / t ∧ 0 = -Ω * g / 2 + ε * (v - w) / t

private theorem coupled_on_nonempty {J : Set ℝ} (hJ : J.Nonempty) (Ω t ε η K d v g w : ℝ) :
    coupled J Ω t ε η K (fun _ => d) (fun z => -(3 / 2) * Ω * z.1 + v)
      (fun _ => g) (fun z => -(3 / 2) * Ω * z.1 + w) ↔ balance Ω t ε η K d v g w := by
  have dv (c : ℝ) (z u : Pt) : fderiv ℝ (fun z : Pt => -(3 / 2) * Ω * z.1 + c) z u =
      -(3 / 2) * Ω * u.1 := by
    have h := ((hasFDerivAt_id (𝕜 := ℝ) z).fst.const_smul (-(3 / 2) * Ω)).add_const c
    exact congrArg (fun L : Pt →L[ℝ] ℝ => L u) h.fderiv
  constructor
  · rintro ⟨-, -, -, -, he⟩
    obtain ⟨τ, hτ⟩ := hJ
    have h := he (0, 0, τ) hτ
    simp only [dx, dy, adv, dv, fderiv_const_apply, zero_apply, add_sub_add_left_eq_sub,
      neg_div] at h
    obtain ⟨-, -, h₁, h₂, h₃, h₄⟩ := h
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨contDiffOn_const, by fun_prop, contDiffOn_const, by fun_prop, ?_⟩
    intro z _
    simp only [dx, dy, adv, dv, fderiv_const_apply, zero_apply, add_sub_add_left_eq_sub,
      neg_div, mul_zero, add_zero, true_and]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- On a nonempty open time interval, constant offsets from Keplerian shear solve the
coupled dust and gas equations exactly when they satisfy the four linear balances.
The rotation rate, stopping time, density ratio and circular speed are positive, while
`η` is arbitrary. The underscored hypotheses specify this physical setting; the algebraic
identity needs only a nonempty time set. -/
public theorem coupled_iff_balance (J : Set ℝ) (_ho : IsOpen J) (_hi : J.OrdConnected)
    (hJ : J.Nonempty) (Ω t ε η K d v g w : ℝ) (_hΩ : 0 < Ω) (_ht : 0 < t) (_hε : 0 < ε)
    (_hK : 0 < K) :
    coupled J Ω t ε η K (fun _ => d) (fun z => -(3 / 2) * Ω * z.1 + v)
      (fun _ => g) (fun z => -(3 / 2) * Ω * z.1 + w) ↔ balance Ω t ε η K d v g w :=
  coupled_on_nonempty hJ Ω t ε η K d v g w

/-- For positive rotation rate `Ω`, stopping time `t`, densities `ρd, ρg`, pressure parameter
`η` and circular speed `K`, the local Keplerian balance has a unique solution. Write
`ε = ρd / ρg`, `T = Ωt`, `B = (1+ε)²+T²`. The radial velocities are `2ηKT/B` times `(-1, ε)`,
and the azimuthal offsets from shear are `-ηK/B` times `(1+ε, 1+ε+T²)`, in dust and gas order.
Dust moves inward, gas moves outward and the total radial mass flux vanishes. -/
public theorem opposite_drifts (Ω t ρd ρg η K : ℝ) (hΩ : 0 < Ω) (ht : 0 < t) (hd : 0 < ρd)
    (hg : 0 < ρg) (hη : 0 < η) (hK : 0 < K) :
    let ε := ρd / ρg
    let T := Ω * t
    let B := (1 + ε) ^ 2 + T ^ 2
    let A := 2 * η * K * T / B
    (∀ d v g w, balance Ω t ε η K d v g w ↔
      d = -A ∧ g = ε * A ∧ v = -η * K / B * (1 + ε) ∧ w = -η * K / B * (1 + ε + T ^ 2)) ∧
    -A < 0 ∧ 0 < ε * A ∧ ρd * (-A) + ρg * (ε * A) = 0 := by
  intro ε T B A
  have hε : 0 < ε := div_pos hd hg
  have hT : 0 < T := mul_pos hΩ ht
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := by unfold A; positivity
  refine ⟨?_, neg_neg_of_pos hA, mul_pos hε hA, ?_⟩
  · intro d v g w
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄⟩
      -- Eliminate the drag terms by adding the density-weighted equations.
      have hg' : g = -ε * d := by
        apply mul_left_cancel₀ hΩ.ne'
        linear_combination 2 * ε * h₂ + 2 * h₄
      have hw : w = -η * K - ε * v := by
        apply mul_left_cancel₀ hΩ.ne'
        linear_combination -ε / 2 * h₁ - h₃ / 2
      rw [hg'] at h₁
      rw [hw] at h₂
      field_simp at h₁ h₂
      have hr : 2 * T * v = (1 + ε) * d := by unfold T; linarith only [h₁]
      have ha : T * d + 2 * (1 + ε) * v = -2 * η * K := by unfold T; linarith only [h₂]
      have hd' : d = -A := by
        unfold A
        rw [← neg_div, eq_div_iff hB.ne']
        unfold B
        linear_combination -(1 + ε) * hr + T * ha
      have hv : v = -η * K / B * (1 + ε) := by
        rw [div_mul_eq_mul_div, eq_div_iff hB.ne']
        unfold B
        linear_combination (T * hr + (1 + ε) * ha) / 2
      refine ⟨hd', by rw [hg', hd']; ring, hv, ?_⟩
      rw [hw, hv]
      field_simp
      unfold B
      ring
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      unfold balance A
      refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> simp only [B, T] <;> ring
  · rw [← mul_assoc, show ρg * ε = ρd from mul_div_cancel₀ _ hg.ne']
    ring

end ShearFlows
