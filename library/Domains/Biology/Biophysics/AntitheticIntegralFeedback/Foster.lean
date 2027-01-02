/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A drift inequality controlling the exit rate and the first moments -/

noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal

open Matrix Set

-- When the second controller population is large the accessibility gap gives
-- a strictly negative constant drift, and the open variables give linear drift.
private lemma negative_side {a b u m δ e c z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hm : 0 < m) (hd : 0 < δ) (he : 0 < e) (hc : 0 < c) (hz : z ≤ -δ - e * u + c * a) :
    2 * max (u + -m * (a-b)) 0 * z ≤ -2*δ*m*b - 2*e*u^2 + 2*(e*m+c)*u*a + 2*c*m*a*b +
      2*δ*m*(1+u+a) := by
  let U := max (u + -m * (a-b)) 0
  have hlo : u + -m * (a-b) ≤ U := le_max_left _ _
  have hup : U ≤ u + m*b := max_le (by linarith [mul_nonneg hm.le ha]) (by positivity)
  have h₁ := mul_le_mul_of_nonneg_left hz (show 0 ≤ U from le_max_right _ _)
  have h₂ := mul_le_mul_of_nonneg_left hlo hd.le
  have h₃ := mul_le_mul_of_nonneg_left hlo (mul_nonneg he.le hu)
  have h₄ := mul_le_mul_of_nonneg_left hup (mul_nonneg hc.le ha)
  have h₅ : 0 ≤ e*m*u*b := by positivity
  have h₆ : 0 ≤ δ*m*(1+u) := by positivity
  change 2 * U * z ≤ _
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, mul_nonneg hd.le hu]

-- The inverse row produces drift of the opposite sign in the first population.
private lemma positive_side {a b u r α M R L z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hα : 0 < α) (hM : 0 < M) (hR : 0 < R) (hL : 0 ≤ L) (hr : |r| ≤ R * u)
    (hz : z ≤ L - α * a) :
    2 * max (r + M*(a-b)) 0 * z ≤ -2*α*M*a^2 + 2*α*R*u*a + 2*α*M*a*b +
      2*L*(R+M)*(1+u+a) := by
  let H := max (r + M*(a-b)) 0
  have hlo : -R*u + M*(a-b) ≤ H := by
    refine le_trans ?_ (le_max_left _ _)
    linarith only [(abs_le.mp hr).1]
  have hup : H ≤ (R+M)*(1+u+a) := by
    refine max_le ?_ (by positivity)
    linarith only [(abs_le.mp hr).2, mul_nonneg hM.le hb, mul_nonneg hR.le ha,
      mul_nonneg hM.le hu, hR, hM]
  change 2 * H * z ≤ _
  linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ H from le_max_right _ _),
    mul_le_mul_of_nonneg_left hlo (mul_nonneg hα.le ha), mul_le_mul_of_nonneg_left hup hL]

private lemma mixed {e D α M : ℝ} (he : 0 < e) (hM : (D ^ 2 / e + 1) ≤ α * M) (u a : ℝ) :
    -2*e*u^2 + 2*D*u*a - 2*α*M*a^2 ≤ -e*u^2 - a^2 := by
  have hh : 2*D*u*a ≤ e*u^2 + D^2/e*a^2 := by
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ he]
    linarith only [sq_nonneg (e*u-D*a)]
  have hp : 0 ≤ D^2/e*a^2 := by positivity
  linarith only [hh, hp, sq_nonneg a, mul_le_mul_of_nonneg_right hM (sq_nonneg a)]

namespace Problem

variable {d K : ℕ} (P : Problem d K)

private abbrev c₁ := P.k * P.v 0
private abbrev α := -(P.k * P.A⁻¹ P.ℓ 0)
private abbrev τ := P.gap * P.m
private abbrev U := obs P.v (-P.m)
private abbrev H (M : ℝ) := obs (P.A⁻¹ P.ℓ) M

private lemma cpos : 0 < P.c₁ := mul_pos P.hk (P.hv _)
private lemma apos : 0 < P.α := neg_pos.mpr (mul_neg_of_pos_of_neg P.hk P.gain)
private lemma tpos : 0 < P.τ := mul_pos P.gap_pos P.mpos

private lemma first {e : ℝ} (he : 0 < e) (hlin : ∀ x,
    P.v ⬝ᵥ (P.A *ᵥ realVec x) ≤ -P.c * P.u x - e * P.u x) :
    ∃ F : ℝ, ∀ p ∈ P.space,
      let a : ℝ := p.2.1
      let b : ℝ := p.2.2
      let u := P.u p.1
      gen P.q (fun y => max (P.U y) 0 ^ 2) p ≤
        -2*P.τ*b - 2*e*u^2 + 2*(e*P.m+P.c₁)*u*a + 2*P.c₁*P.m*a*b + F*(1+u+a) := by
  obtain ⟨B,_,hb⟩ := P.square P.v (-P.m)
  refine ⟨B + 2*P.τ, fun p hp => ?_⟩
  have hy : P.v P.ℓ * p.1 P.ℓ ≤ P.u p.1 := by
    unfold u linForm dotProduct realVec
    exact Finset.single_le_sum (f := fun i => P.v i * p.1 i)
      (fun i _ => mul_nonneg (P.hv i).le (Nat.cast_nonneg _)) (Finset.mem_univ _)
  have hm : P.m * P.θ = P.c * P.v P.ℓ := div_mul_cancel₀ _ P.hθ.ne'
  have hz : gen P.q P.U p ≤ -P.gap - e*P.u p.1 + P.c₁*p.2.1 := by
    rw [U, P.gen_obs _ _ p hp, gap, c₁]
    linarith only [hlin p.1, mul_le_mul_of_nonneg_left hy P.hc.le,
      congrArg (fun r : ℝ => r * p.1 P.ℓ) hm]
  have hh := negative_side (Nat.cast_nonneg p.2.1) (Nat.cast_nonneg p.2.2) (P.unn p.1)
    P.mpos P.gap_pos he P.cpos hz
  refine (hb p hp).trans ?_
  change 2 * max (P.u p.1 + -P.m * ((p.2.1 : ℝ) - p.2.2)) 0 * gen P.q P.U p + _ ≤ _
  dsimp only [τ]
  linarith only [hh]

private lemma second {R M : ℝ} (hR : 0 < R) (hr : ∀ x,
    |linForm (P.A⁻¹ P.ℓ) x| ≤ R * P.u x) (hM : 0 < M) (hm : 1 ≤ M * P.θ) :
    ∃ G : ℝ, ∀ p ∈ P.space,
      let a : ℝ := p.2.1
      let b : ℝ := p.2.2
      let u := P.u p.1
      gen P.q (fun y => max (P.H M y) 0 ^ 2) p ≤
        -2*P.α*M*a^2 + 2*P.α*R*u*a + 2*P.α*M*a*b + G*(1+u+a) := by
  obtain ⟨B,_,hb⟩ := P.square (P.A⁻¹ P.ℓ) M
  let L := |P.A⁻¹ P.ℓ ⬝ᵥ P.b + M*P.μ|
  refine ⟨B + 2*L*(R+M), fun p hp => ?_⟩
  have hz : gen P.q (P.H M) p ≤ L - P.α*p.2.1 := by
    rw [H, P.gen_obs _ _ p hp, P.inv_linear, α]
    have ht := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) (p.1 P.ℓ))
    linarith only [ht, show P.A⁻¹ P.ℓ ⬝ᵥ P.b + M*P.μ ≤ L from le_abs_self _]
  have hh := positive_side (Nat.cast_nonneg p.2.1) (Nat.cast_nonneg p.2.2) (P.unn p.1)
    P.apos hM hR (show 0 ≤ L from abs_nonneg _) (hr p.1) hz
  refine (hb p hp).trans ?_
  change 2 * max (linForm (P.A⁻¹ P.ℓ) p.1 + M * ((p.2.1 : ℝ) - p.2.2)) 0 *
    gen P.q (P.H M) p + _ ≤ _
  linarith only [hh]

private lemma cost_bound : ∃ B : ℝ, ∀ p ∈ P.space,
    totalRate P.q p + size p ≤ B * (1 + P.u p.1 + p.2.1) + p.2.2 + P.η*p.2.1*p.2.2 := by
  obtain ⟨B, _, hB⟩ := P.costs
  refine ⟨B, fun p hp => ?_⟩
  have hh := P.exit_le p
  unfold pairRate at hh
  unfold size
  linarith only [hB p hp, hh]

private lemma certificate : ∃ V : State d → ℝ, (∀ p, 0 ≤ V p) ∧ ∃ C : ℝ, ∀ p ∈ P.space,
    gen P.q V p + totalRate P.q p + size p ≤ C := by
  obtain ⟨e,he,he'⟩ := P.margin
  obtain ⟨R,hR,hr⟩ := lin_bound P.hv (P.A⁻¹ P.ℓ)
  let D := e * P.m + P.c₁ + P.α*R
  let M := max (1/P.θ) ((D^2/e + 1)/P.α)
  have hM : 0 < M := (div_pos zero_lt_one P.hθ).trans_le (le_max_left _ _)
  have hM₁ : 1 ≤ M * P.θ := (div_le_iff₀ P.hθ).mp (le_max_left _ _)
  have hM₂ : D^2/e + 1 ≤ P.α*M := by
    rw [mul_comm P.α]
    exact (div_le_iff₀ P.apos).mp (le_max_right _ _)
  obtain ⟨F,hf⟩ := P.first he he'
  obtain ⟨G,hg⟩ := P.second hR hr hM hM₁
  obtain ⟨B,hb⟩ := P.cost_bound
  let J := (2*P.c₁*P.m + 2*P.α*M + P.τ*P.η) / P.η
  have hj : J * P.η = 2*P.c₁*P.m + 2*P.α*M + P.τ*P.η := div_mul_cancel₀ _ P.hη.ne'
  let T := F + G + P.τ*B
  obtain ⟨C₁,hu⟩ := absorb he T
  obtain ⟨C₂,ha⟩ := absorb (show (0 : ℝ) < 1 by norm_num) T
  let V (p : State d) := max (P.U p) 0 ^ 2 + max (P.H M p) 0 ^ 2 + J * p.2.1
  have ht := P.tpos
  have jpos : 0 < J := by
    have := P.cpos; have := P.apos; have := P.mpos; have := P.hη
    unfold J; positivity
  refine ⟨fun p => P.τ⁻¹ * V p, fun p => by unfold V; positivity,
    (C₁+C₂+T+J*P.μ)/P.τ,fun p hp => ?_⟩
  rw [gen_mul, add_assoc, ← le_sub_iff_add_le, inv_mul_eq_div, div_le_iff₀ ht,
    sub_mul, div_mul_cancel₀ _ ht.ne']
  have hq := mixed he hM₂ (P.u p.1) p.2.1
  have hc := mul_le_mul_of_nonneg_left (hb p hp) ht.le
  have hje := congrArg (fun s : ℝ => s * p.2.1 * p.2.2) hj
  have hf' := hf p hp
  have hg' := hg p hp
  have h₁ := hu (P.u p.1)
  have h₂ := ha p.2.1
  have h₃ := mul_nonneg ht.le (Nat.cast_nonneg (α := ℝ) p.2.2)
  dsimp only [D] at hq
  dsimp only at hf' hg' hje
  unfold V
  rw [gen_add P.rates, gen_add P.rates, gen_mul, P.gen_a]
  unfold pairRate
  dsimp only [T] at h₁ h₂ ⊢
  linarith only [h₁,h₂,h₃,hc,hf',hg',hq,hje]

public lemma foster : Drift P.q P.space size where
  toRates := P.rates
  ne := P.ne.prod ⟨(0,0),mem_univ _⟩
  closed := P.stays
  irr := P.irreducible P.output
  nonneg p := by unfold size; positivity
  proper := proper_size
  foster := P.certificate

end Problem
end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal
