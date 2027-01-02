/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.ProcessB
public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.FourthDerivative
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.InverseDeriv
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Extension
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Abel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Process B followed by the fourth derivative test

For `R ≥ 1`, `p < a < b < q`, `l₂, l₃, l > 0` and a phase `f` of class `C⁴` on `ℝ` with `f'' > 0`
on `(p, q)`, suppose that on `[a, b]` we have `l₂ ≤ f'' ≤ R l₂`, `-l₃ ≤ f''' ≤ 0` and
`l ≤ |3 f'''^2 - f'' f''''| / f''^5 ≤ R l`. Up to its error terms, process B
(`sum_exp_processB`) expresses the sum of `e(f(n))` over `(a, b]` as `e(1/8)` times the sum over
the integers `μ ∈ (f'(a), f'(b)]` of `e(ψ(μ)) / √(f''(Y(μ)))`, where `ψ(μ) = f(Y(μ)) - μ Y(μ)` and
`Y` inverts `f'`. The fourth derivative of `ψ` is `(f'' f'''' - 3 f'''^2)/f''^5` at `Y(μ)`
(`dual_phase_props`), so the fourth derivative test (`norm_sum_exp_fourth_deriv`) bounds the
partial sums, and summation by parts gives the estimate. This is the exponent pair
`(2/7, 4/7) = B (1/14, 11/14)`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex Set
open scoped Real Topology

/- The partial sums of the dual sum, by the fourth derivative test. -/
private lemma partial_fourth {Ψ : ℝ → ℝ} (hΨ : ContDiff ℝ 4 Ψ) {R l C₄ : ℝ} (hl : 0 < l)
    (h4 : ∀ {f : ℝ → ℝ} {M B : ℕ}, 1 ≤ M → B ≤ 2 * M → (M : ℝ) ^ (-3 : ℝ) ≤ l → l ≤ 1 →
      ContDiff ℝ 4 f →
      (∀ x ∈ Set.Icc (M : ℝ) (2 * M), l ≤ |iteratedDeriv 4 f x| ∧ |iteratedDeriv 4 f x| ≤ R * l) →
      ‖∑ n ∈ Finset.Ico M B, cexp (2 * π * I * (f n : ℂ))‖ ≤
        C₄ * (M * l ^ (1 / 14 : ℝ) + (M : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ))))
    (m : ℤ) (k : ℕ)
    (hb : ∀ x ∈ Set.Icc ((m : ℝ) + 1) (m + k),
      l ≤ |iteratedDeriv 4 Ψ x| ∧ |iteratedDeriv 4 Ψ x| ≤ R * l) :
    ‖∑ j ∈ Finset.range k, cexp (2 * π * Ψ ((m + 1 + j : ℤ) : ℝ) * I)‖ ≤
      max C₄ 1 * (k * l ^ (1 / 14 : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ))) +
        l ^ (-(1 / 3 : ℝ)) + 1 := by
  have hC : (1 : ℝ) ≤ max C₄ 1 := le_max_right _ _
  have hA0 : ∀ k : ℕ, 0 ≤ (k : ℝ) * l ^ (1 / 14 : ℝ) + (k : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 :
      ℝ)) :=
    fun k => by positivity
  have hl3 : 0 ≤ l ^ (-(1 / 3 : ℝ)) := by positivity
  have hnorm : ∀ y : ℝ, ‖cexp (2 * π * y * I)‖ = 1 := fun y => by
    rw [show (2 * π * y * I : ℂ) = ((2 * π * y : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp only [range_zero, sum_empty, norm_zero]
    have := hA0 0; nlinarith
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [sum_range_succ]
  refine (norm_add_le _ _).trans ?_
  rw [hnorm]
  have hmono : (k' : ℝ) * l ^ (1 / 14 : ℝ) + (k' : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) ≤
      ((k' + 1 : ℕ) : ℝ) * l ^ (1 / 14 : ℝ) + ((k' + 1 : ℕ) : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 :
          ℝ)) := by
    have h1 : (k' : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k'
    gcongr
  have htriv : ‖∑ j ∈ Finset.range k', cexp (2 * π * Ψ ((m + 1 + j : ℤ) : ℝ) * I)‖ ≤ k' := by
    refine (norm_sum_le _ _).trans ?_
    simp [hnorm]
  suffices h : ‖∑ j ∈ Finset.range k', cexp (2 * π * Ψ ((m + 1 + j : ℤ) : ℝ) * I)‖ ≤
      max C₄ 1 * ((k' : ℝ) * l ^ (1 / 14 : ℝ) + (k' : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ))) +
        l ^ (-(1 / 3 : ℝ)) by
    have := mul_le_mul_of_nonneg_left hmono (by linarith : (0 : ℝ) ≤ max C₄ 1)
    linarith
  rcases Nat.eq_zero_or_pos k' with hk' | hk'
  · subst hk'; simp only [range_zero, sum_empty, norm_zero, Nat.cast_zero]
    have := hA0 0; simp only [Nat.cast_zero] at this; nlinarith
  have hk'1 : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  by_cases hl1 : 1 < l
  · -- the trivial bound
    have : (k' : ℝ) ≤ k' * l ^ (1 / 14 : ℝ) := by
      have : 1 ≤ l ^ (1 / 14 : ℝ) := Real.one_le_rpow hl1.le (by norm_num)
      nlinarith
    have h2 : (k' : ℝ) * l ^ (1 / 14 : ℝ) ≤ max C₄ 1 * ((k' : ℝ) * l ^ (1 / 14 : ℝ) +
        (k' : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ))) := by
      have h3 : 0 ≤ (k' : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) := by positivity
      have h4 : 0 ≤ (k' : ℝ) * l ^ (1 / 14 : ℝ) := by positivity
      nlinarith
    linarith
  push Not at hl1
  by_cases hshort : l < (k' : ℝ) ^ (-3 : ℝ)
  · -- a short sum
    have : (k' : ℝ) ≤ l ^ (-(1 / 3 : ℝ)) := by
      have h1 : l ^ (-(1 / 3 : ℝ)) ≥ ((k' : ℝ) ^ (-3 : ℝ)) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hl hshort.le (by norm_num)
      rw [← Real.rpow_mul (by positivity)] at h1
      norm_num at h1
      exact h1
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ max C₄ 1) (hA0 k')
    linarith
  push Not at hshort
  -- the fourth derivative test on the shifted phase
  set s : ℝ := (m : ℝ) + 1 - k' with hs
  have hf : ContDiff ℝ 4 (fun x => Ψ (x + s)) := hΨ.comp (contDiff_id.add contDiff_const)
  have hbd : ∀ x ∈ Set.Icc (k' : ℝ) (2 * k'), l ≤ |iteratedDeriv 4 (fun x => Ψ (x + s)) x| ∧
      |iteratedDeriv 4 (fun x => Ψ (x + s)) x| ≤ R * l := by
    intro x hx
    rw [iteratedDeriv_comp_add_const]
    refine hb (x + s) ⟨by rw [hs]; linarith [hx.1], ?_⟩
    rw [hs]; push_cast; linarith [hx.2]
  have h := h4 (f := fun x => Ψ (x + s)) (M := k') (B := 2 * k') hk' le_rfl hshort hl1 hf hbd
  have heq : ∑ j ∈ Finset.range k', cexp (2 * π * Ψ ((m + 1 + j : ℤ) : ℝ) * I) =
      ∑ n ∈ Finset.Ico k' (2 * k'), cexp (2 * π * I * ((fun x => Ψ (x + s)) n : ℂ)) := by
    rw [Finset.sum_Ico_eq_sum_range, show 2 * k' - k' = k' by omega]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hs]
    congr 1
    push_cast
    ring_nf
  rw [heq]
  refine h.trans ?_
  have := hA0 k'
  have h5 : C₄ * ((k' : ℝ) * l ^ (1 / 14 : ℝ) + (k' : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ))) ≤
      max C₄ 1 * ((k' : ℝ) * l ^ (1 / 14 : ℝ) + (k' : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ))) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) this
  linarith

/- Facts about the inverse of `f'` on `[f'(a), f'(b)]`. -/
private lemma inv_facts {f : ℝ → ℝ} (hf : ContDiff ℝ 4 f) {p a b q : ℝ} (hpa : p < a) (hab : a < b)
    (hbq : b < q) (hpos : ∀ x ∈ Set.Ioo p q, 0 < deriv^[2] f x) :
    ∀ μ ∈ Set.Icc (deriv f a) (deriv f b), μ ∈ deriv f '' Set.Ioo p q ∧
      invG (deriv f) p q μ ∈ Set.Icc a b ∧ deriv f (invG (deriv f) p q μ) = μ := by
  have hd1 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 3 1).differentiable (by norm_num)
  intro μ hμ
  have hcont : ContinuousOn (deriv f) (Set.Icc a b) := hd1.continuous.continuousOn
  obtain ⟨x, hx, hxμ⟩ := intermediate_value_Icc hab.le hcont hμ
  have hxI : x ∈ Set.Ioo p q := ⟨hpa.trans_le hx.1, hx.2.trans_lt hbq⟩
  have hmem : μ ∈ deriv f '' Set.Ioo p q := ⟨x, hxI, hxμ⟩
  have hG : ∀ y ∈ Set.Ioo p q, HasDerivAt (deriv f) (deriv^[2] f y) y := fun y _ =>
    (hd1 y).hasDerivAt
  have hinj := (strictMonoOn_of_deriv_pos (convex_Ioo p q)
    (fun y _ => (hd1 y).continuousAt.continuousWithinAt) (fun y hy => by
      rw [interior_Ioo] at hy; rw [(hG y hy).deriv]; exact hpos y hy)).injOn
  have hY := G_invG_of hmem
  have hYI := invG_mem_of hmem
  have heq : invG (deriv f) p q μ = x := hinj hYI hxI (by rw [hY, hxμ])
  exact ⟨hmem, heq ▸ hx, hY⟩

/- The final arithmetic of process B followed by the fourth derivative test. -/
private lemma baab_final {S D : ℂ} {CB' C₄' s A l3 X Y Z K : ℝ}
    (hBB : ‖S - D‖ ≤ CB' * (s + (X + Y + Z))) (hD : ‖D‖ ≤ (s + s) * K)
    (hK : K ≤ C₄' * (A + l3 + 1)) (hA : 0 ≤ A) (hl3 : 0 ≤ l3) (hs : 0 ≤ s)
    (hE : 0 ≤ X + Y + Z) (hC4 : 1 ≤ C₄') (hCB : 0 ≤ CB') :
    ‖S‖ ≤ (CB' + 2 * C₄') * (s * (A + l3 + 1) + X + Y + Z) := by
  have h1 : ‖S‖ ≤ ‖S - D‖ + ‖D‖ := (norm_le_insert' S D).trans (le_of_eq (add_comm _ _))
  have h2 : (s + s) * K ≤ 2 * C₄' * (s * (A + l3 + 1)) := by
    have := mul_le_mul_of_nonneg_left hK (by positivity : 0 ≤ s + s)
    nlinarith
  have h3 : s ≤ s * (A + l3 + 1) := by nlinarith
  have h4 : CB' * (s + (X + Y + Z)) ≤ CB' * (s * (A + l3 + 1) + X + Y + Z) := by
    have : s + (X + Y + Z) ≤ s * (A + l3 + 1) + X + Y + Z := by linarith
    exact mul_le_mul_of_nonneg_left this hCB
  have h5 : 2 * C₄' * (s * (A + l3 + 1)) ≤ 2 * C₄' * (s * (A + l3 + 1) + X + Y + Z) := by
    have : s * (A + l3 + 1) ≤ s * (A + l3 + 1) + X + Y + Z := by linarith
    exact mul_le_mul_of_nonneg_left this (by linarith)
  nlinarith

/- The dual phase of `f` on `[f'(a), f'(b)]`, extended to a phase of class `C⁴` on `ℝ`. -/
private lemma baab_dual {f : ℝ → ℝ} {p a b q : ℝ} (hpa : p < a) (hab : a < b) (hbq : b < q)
    (hf : ContDiff ℝ 4 f) (hpos : ∀ x ∈ Set.Ioo p q, 0 < deriv^[2] f x) :
    ∃ Ψ : ℝ → ℝ, ContDiff ℝ 4 Ψ ∧
      (∀ μ ∈ Set.Icc (deriv f a) (deriv f b),
        Ψ μ = f (invG (deriv f) p q μ) - μ * invG (deriv f) p q μ) ∧
      (∀ μ ∈ Set.Icc (deriv f a) (deriv f b), iteratedDeriv 4 Ψ μ =
        -(3 * deriv^[3] f (invG (deriv f) p q μ) ^ 2 -
          deriv^[2] f (invG (deriv f) p q μ) * deriv^[4] f (invG (deriv f) p q μ)) /
          deriv^[2] f (invG (deriv f) p q μ) ^ 5) := by
  have hd1 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 3 1).differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv (deriv f)) :=
    (hf.iterate_deriv' 2 2).differentiable (by norm_num)
  have hd3 : Differentiable ℝ (deriv (deriv (deriv f))) :=
    (hf.iterate_deriv' 1 3).differentiable (by norm_num)
  have hc4 : Continuous (deriv (deriv (deriv (deriv f)))) := (hf.iterate_deriv' 0 4).continuous
  have e2 : deriv^[2] f = deriv (deriv f) := rfl
  have e3 : deriv^[3] f = deriv (deriv (deriv f)) := rfl
  have e4 : deriv^[4] f = deriv (deriv (deriv (deriv f))) := rfl
  set Y := invG (deriv f) p q with hY
  set ψ : ℝ → ℝ := fun μ => f (Y μ) - μ * Y μ with hψ
  have hfacts := inv_facts hf hpa hab hbq hpos
  -- the dual phase is `C^4` near `[f'(a), f'(b)]`
  have hG : ∀ x ∈ Set.Ioo p q, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x _ =>
    (hd1 x).hasDerivAt
  have hG₁ : ∀ x ∈ Set.Ioo p q, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) x :=
    fun x _ => (hd2 x).hasDerivAt
  have hG₂ : ∀ x ∈ Set.Ioo p q, HasDerivAt (deriv (deriv (deriv f)))
      (deriv (deriv (deriv (deriv f))) x) x := fun x _ => (hd3 x).hasDerivAt
  have hF : ∀ x ∈ Set.Ioo p q, HasDerivAt f (deriv f x) x := fun x _ =>
    (hf.differentiable (by norm_num) x).hasDerivAt
  obtain ⟨hψc, hψ4⟩ := dual_phase_props hG hG₁ hG₂ hc4.continuousOn (fun x hx => hpos x hx) hF
  set a₁ := (p + a) / 2
  set b₁ := (b + q) / 2
  set a₀ := (p + a₁) / 2
  set b₀ := (b₁ + q) / 2
  have hmono : StrictMonoOn (deriv f) (Set.Ioo p q) :=
    strictMonoOn_of_deriv_pos (convex_Ioo p q)
      (fun y _ => (hd1 y).continuousAt.continuousWithinAt) (fun y hy => by
        rw [interior_Ioo] at hy; rw [(hG y hy).deriv]; exact hpos y hy)
  have hpa₀ : p < a₀ := by simp only [a₀, a₁]; linarith
  have ha₀a₁ : a₀ < a₁ := by simp only [a₀, a₁]; linarith
  have ha₁a : a₁ < a := by simp only [a₁]; linarith
  have hbb₁ : b < b₁ := by simp only [b₁]; linarith
  have hb₁b₀ : b₁ < b₀ := by simp only [b₀, b₁]; linarith
  have hb₀q : b₀ < q := by simp only [b₀, b₁]; linarith
  have mem : ∀ {x}, p < x → x < q → x ∈ Set.Ioo p q := fun h1 h2 => ⟨h1, h2⟩
  have hsub : Set.Ioo (deriv f a₀) (deriv f b₀) ⊆ deriv f '' Set.Ioo p q := by
    intro μ hμ
    obtain ⟨y, hy, hyμ⟩ := intermediate_value_Icc (by linarith : a₀ ≤ b₀)
      hd1.continuous.continuousOn (Set.Ioo_subset_Icc_self hμ)
    exact ⟨y, mem (by linarith [hy.1]) (by linarith [hy.2]), hyμ⟩
  have hc1 : deriv f a₀ < deriv f a₁ := hmono (mem hpa₀ (by linarith)) (mem (by linarith)
    (by linarith)) ha₀a₁
  have hc2 : deriv f a₁ ≤ deriv f b₁ := (hmono.monotoneOn (mem (by linarith) (by linarith))
    (mem (by linarith) (by linarith)) (by linarith))
  have hc3 : deriv f b₁ < deriv f b₀ := hmono (mem (by linarith) (by linarith))
    (mem (by linarith) hb₀q) hb₁b₀
  obtain ⟨Ψ, hΨ, hΨeq⟩ := exists_contDiff_extend_Ioo (n := 4) hc1 hc2 hc3 (hψc.mono hsub)
  have hfa : deriv f a₁ < deriv f a := hmono (mem (by linarith) (by linarith))
    (mem hpa (by linarith)) ha₁a
  have hfb : deriv f b < deriv f b₁ := hmono (mem (by linarith) (by linarith))
    (mem (by linarith) (by linarith)) hbb₁
  have hrange : ∀ μ ∈ Set.Icc (deriv f a) (deriv f b), μ ∈ Set.Ioo (deriv f a₁) (deriv f b₁) :=
    fun μ hμ => ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hΨval : ∀ μ ∈ Set.Icc (deriv f a) (deriv f b), Ψ μ = ψ μ := fun μ hμ =>
    (hΨeq μ (hrange μ hμ)).eq_of_nhds
  have hΨ4 : ∀ μ ∈ Set.Icc (deriv f a) (deriv f b), iteratedDeriv 4 Ψ μ = iteratedDeriv 4 ψ μ := by
    intro μ hμ
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate]
    exact (iterate_deriv_eq_of_eventuallyEq isOpen_Ioo hΨeq 4 μ (hrange μ hμ)).eq_of_nhds
  refine ⟨Ψ, hΨ, hΨval, fun μ hμ => ?_⟩
  rw [hΨ4 μ hμ, hψ4 μ (hfacts μ hμ).1]
  rfl

/- Process B followed by the fourth derivative test. -/
public theorem norm_sum_exp_BAAB : ∀ R : ℝ, 1 ≤ R → ∃ C : ℝ,
    ∀ {f : ℝ → ℝ} {p a b q l₂ l₃ l : ℝ}, p < a → a < b → b < q → 0 < l₂ → 0 < l₃ → 0 < l →
    ContDiff ℝ 4 f → (∀ x ∈ Set.Ioo p q, 0 < deriv^[2] f x) →
    (∀ x ∈ Set.Icc a b, l₂ ≤ deriv^[2] f x ∧ deriv^[2] f x ≤ R * l₂) →
    (∀ x ∈ Set.Icc a b, deriv^[3] f x ≤ 0 ∧ -deriv^[3] f x ≤ l₃) →
    (∀ x ∈ Set.Icc a b,
      l ≤ |3 * deriv^[3] f x ^ 2 - deriv^[2] f x * deriv^[4] f x| / deriv^[2] f x ^ 5 ∧
      |3 * deriv^[3] f x ^ 2 - deriv^[2] f x * deriv^[4] f x| / deriv^[2] f x ^ 5 ≤ R * l) →
    ‖∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I)‖ ≤
      C * (l₂ ^ (-(1 / 2 : ℝ)) * ((deriv f b - deriv f a + 1) * l ^ (1 / 14 : ℝ) +
          (deriv f b - deriv f a + 1) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) +
          l ^ (-(1 / 3 : ℝ)) + 1) +
        l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) + Real.log (2 + (b - a) * l₂) +
        (b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ)) := by
  intro R hR
  obtain ⟨CB, hB⟩ := sum_exp_processB R hR
  obtain ⟨C₄, h4⟩ := norm_sum_exp_fourth_deriv R hR
  set C₄' := max C₄ 1 with hC₄'
  set CB' := max CB 0 with hCB'
  refine ⟨CB' + 2 * C₄', fun {f p a b q l₂ l₃ l} hpa hab hbq hl₂ hl₃ hl hf hpos hb2 hb3 hb4 => ?_⟩
  have hd1 : Differentiable ℝ (deriv f) := (hf.iterate_deriv' 3 1).differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv (deriv f)) :=
    (hf.iterate_deriv' 2 2).differentiable (by norm_num)
  set Y := invG (deriv f) p q with hY
  have hfacts := inv_facts hf hpa hab hbq hpos
  obtain ⟨Ψ, hΨ, hΨval, hΨ4⟩ := baab_dual hpa hab hbq hf hpos
  have hG : ∀ x ∈ Set.Ioo p q, HasDerivAt (deriv f) (deriv (deriv f) x) x := fun x _ =>
    (hd1 x).hasDerivAt
  have hmono : StrictMonoOn (deriv f) (Set.Ioo p q) :=
    strictMonoOn_of_deriv_pos (convex_Ioo p q)
      (fun y _ => (hd1 y).continuousAt.continuousWithinAt) (fun y hy => by
        rw [interior_Ioo] at hy; rw [(hG y hy).deriv]; exact hpos y hy)
  have mem : ∀ {x}, p < x → x < q → x ∈ Set.Ioo p q := fun h1 h2 => ⟨h1, h2⟩
  -- process B
  have hb3' : ∀ x ∈ Set.Icc a b, |deriv^[3] f x| ≤ l₃ := fun x hx => by
    rw [abs_of_nonpos (hb3 x hx).1]; exact (hb3 x hx).2
  set m₁ := ⌊deriv f a⌋ with hm₁
  set m₂ := ⌊deriv f b⌋ with hm₂
  have hνr : ∀ ν : ℤ, ν ∈ Finset.Ioc m₁ m₂ → (ν : ℝ) ∈ Set.Icc (deriv f a) (deriv f b) := by
    intro ν hν
    rw [Finset.mem_Ioc] at hν
    exact ⟨(Int.floor_lt.mp hν.1).le, Int.le_floor.mp hν.2⟩
  have hBB := hB hab hl₂ hl₃ (hf.of_le (by norm_num)) hb2 hb3' (fun ν => Y ν) fun ν hν =>
    ⟨(hfacts ν (hνr ν hν)).2.1, (hfacts ν (hνr ν hν)).2.2⟩
  -- the weights
  set w : ℤ → ℝ := fun ν => 1 / Real.sqrt (deriv^[2] f (Y ν)) with hw
  have hdual : ∑ ν ∈ Finset.Ioc m₁ m₂, cexp (2 * π * (f (Y ν) - ν * Y ν + 1 / 8) * I) /
      (Real.sqrt (deriv^[2] f (Y ν)) : ℂ) = cexp (2 * π * (1 / 8 : ℝ) * I) *
      ∑ ν ∈ Finset.Ioc m₁ m₂, (w ν : ℂ) * cexp (2 * π * Ψ ν * I) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [hΨval ν (hνr ν hν)]
    simp only [hw]
    rw [div_eq_mul_inv, show ((1 / Real.sqrt (deriv^[2] f (Y ν)) : ℝ) : ℂ) =
      ((Real.sqrt (deriv^[2] f (Y ν)) : ℝ) : ℂ)⁻¹ by push_cast; ring]
    rw [show (2 * π * ((f (Y ν) : ℂ) - ν * Y ν + 1 / 8) * I) =
      2 * π * ((1 / 8 : ℝ) : ℂ) * I + 2 * π * ((f (Y ν) - ν * Y ν : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_add]
    ring
  -- reindex the dual sum
  set N₀ : ℕ := (m₂ - m₁).toNat with hN₀
  have hre : ∀ g : ℤ → ℂ, ∑ ν ∈ Finset.Ioc m₁ m₂, g ν = ∑ j ∈ Finset.range N₀, g (m₁ + 1 + j) := by
    intro g
    refine Finset.sum_bij' (fun ν _ => (ν - m₁ - 1).toNat) (fun j _ => m₁ + 1 + j) ?_ ?_ ?_ ?_ ?_
    · intro ν hν; simp only [Finset.mem_Ioc] at hν; simp only [Finset.mem_range]; omega
    · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ioc]; omega
    · intro ν hν; simp only [Finset.mem_Ioc] at hν; omega
    · intro j _; omega
    · intro ν hν; simp only [Finset.mem_Ioc] at hν; congr 1; omega
  have hjr : ∀ j < N₀, ((m₁ + 1 + j : ℤ) : ℝ) ∈ Set.Icc (deriv f a) (deriv f b) := fun j hj => by
    have hj2 : j < (m₂ - m₁).toNat := hj
    exact hνr _ (by simp only [Finset.mem_Ioc]; omega)
  -- monotonicity of the weights
  have hanti : AntitoneOn (deriv^[2] f) (Set.Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hd2.continuous.continuousOn hd2.differentiableOn
      fun x hx => (hb3 x (interior_subset hx)).1
  have hYmono : ∀ ν₁ ∈ Set.Icc (deriv f a) (deriv f b), ∀ ν₂ ∈ Set.Icc (deriv f a) (deriv f b),
      ν₁ ≤ ν₂ → Y ν₁ ≤ Y ν₂ := by
    intro ν₁ h1 ν₂ h2 h12
    by_contra hc
    push Not at hc
    have h1' := hfacts ν₁ h1
    have h2' := hfacts ν₂ h2
    have := hmono (mem (hpa.trans_le h2'.2.1.1) (h2'.2.1.2.trans_lt hbq))
      (mem (hpa.trans_le h1'.2.1.1) (h1'.2.1.2.trans_lt hbq)) hc
    rw [h1'.2.2, h2'.2.2] at this
    linarith
  have hwb : ∀ ν : ℤ, (ν : ℝ) ∈ Set.Icc (deriv f a) (deriv f b) → 0 ≤ w ν ∧ w ν ≤ l₂ ^ (-(1 / 2 :
      ℝ)) := by
    intro ν hν
    have hYI := (hfacts ν hν).2.1
    have h2 := (hb2 _ hYI).1
    refine ⟨by simp only [hw]; positivity, ?_⟩
    simp only [hw]
    rw [Real.rpow_neg hl₂.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hl₂) (Real.sqrt_le_sqrt h2)
  have hwmono : ∀ ν₁ ν₂ : ℤ, (ν₁ : ℝ) ∈ Set.Icc (deriv f a) (deriv f b) →
      (ν₂ : ℝ) ∈ Set.Icc (deriv f a) (deriv f b) → ν₁ ≤ ν₂ → w ν₁ ≤ w ν₂ := by
    intro ν₁ ν₂ h1 h2 h12
    have hY := hYmono _ h1 _ h2 (by exact_mod_cast h12)
    have hY1 := (hfacts _ h1).2.1
    have hY2 := (hfacts _ h2).2.1
    have := hanti hY1 hY2 hY
    simp only [hw]
    have hp2 : 0 < deriv^[2] f (Y ν₂) := lt_of_lt_of_le hl₂ (hb2 _ hY2).1
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp2) (Real.sqrt_le_sqrt this)
  -- the unweighted partial sums of the dual sum
  set Λ : ℝ := deriv f b - deriv f a + 1 with hΛ
  have hN₀Λ : (N₀ : ℝ) ≤ Λ := by
    have h1 : ((N₀ : ℤ) : ℝ) = (m₂ : ℝ) - m₁ := by
      rw [hN₀, Int.toNat_of_nonneg (by
        have := Int.floor_mono (show deriv f a ≤ deriv f b from
          (hmono.monotoneOn (mem hpa (by linarith)) (mem (by linarith) hbq) hab.le))
        omega)]
      push_cast; ring
    have h2 : (N₀ : ℝ) = ((N₀ : ℤ) : ℝ) := by norm_cast
    rw [h2, h1, hm₁, hm₂, hΛ]
    linarith [Int.floor_le (deriv f b), Int.lt_floor_add_one (deriv f a)]
  set K : ℝ := C₄' * (Λ * l ^ (1 / 14 : ℝ) + Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ))) +
    l ^ (-(1 / 3 : ℝ)) + 1 with hK
  have hpart : ∀ n ≤ N₀, ‖∑ j ∈ Finset.range n, cexp (2 * π * Ψ ((m₁ + 1 + j : ℤ) : ℝ) *
      I)‖ ≤ K := by
    intro n hn
    have hbd : ∀ x ∈ Set.Icc ((m₁ : ℝ) + 1) (m₁ + n),
        l ≤ |iteratedDeriv 4 Ψ x| ∧ |iteratedDeriv 4 Ψ x| ≤ R * l := by
      intro x hx
      have hxr : x ∈ Set.Icc (deriv f a) (deriv f b) := by
        constructor
        · linarith [hx.1, Int.lt_floor_add_one (deriv f a)]
        · have h1 : (m₁ : ℝ) + n ≤ m₂ := by
            have hn2 : n ≤ (m₂ - m₁).toNat := hn
            have hm12 : m₁ ≤ m₂ := Int.floor_mono (hmono.monotoneOn (mem hpa (by linarith))
              (mem (by linarith) hbq) hab.le)
            have : (m₁ + n : ℤ) ≤ m₂ := by omega
            exact_mod_cast this
          linarith [hx.2, Int.floor_le (deriv f b)]
      rw [hΨ4 x hxr]
      have hYI := (hfacts x hxr).2.1
      have hp : 0 < deriv^[2] f (invG (deriv f) p q x) := lt_of_lt_of_le hl₂ (hb2 _ hYI).1
      rw [neg_div, abs_neg, abs_div, abs_of_pos (pow_pos hp 5)]
      exact hb4 _ hYI
    have h := partial_fourth hΨ hl h4 m₁ n hbd
    refine h.trans ?_
    have hn' : (n : ℝ) ≤ Λ := le_trans (by exact_mod_cast hn) hN₀Λ
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (n : ℝ) * l ^ (1 / 14 : ℝ) + (n : ℝ) ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) ≤
        Λ * l ^ (1 / 14 : ℝ) + Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) := by gcongr
    have hC1 : (0 : ℝ) ≤ C₄' := le_trans zero_le_one (le_max_right _ _)
    simp only [hK]
    nlinarith
  -- summation by parts
  have habel := norm_sum_mul_le (N := N₀) (fun j => w (m₁ + 1 + j))
    (fun j => cexp (2 * π * Ψ ((m₁ + 1 + j : ℤ) : ℝ) * I)) (R := l₂ ^ (-(1 / 2 : ℝ)))
    (V := l₂ ^ (-(1 / 2 : ℝ))) (K := K) (by positivity)
    (fun j hj => by rw [abs_of_nonneg (hwb _ (hjr j hj)).1]; exact (hwb _ (hjr j hj)).2)
    (by
      rcases Nat.eq_zero_or_pos N₀ with h0 | h0
      · rw [h0]; simp; positivity
      have htel : ∑ j ∈ Finset.range (N₀ - 1), |w (m₁ + 1 + (j + 1 : ℕ)) - w (m₁ + 1 + j)| =
          w (m₁ + 1 + (N₀ - 1 : ℕ)) - w (m₁ + 1 + (0 : ℕ)) := by
        rw [← Finset.sum_range_sub (fun j : ℕ => w (m₁ + 1 + j))]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [abs_of_nonneg (sub_nonneg.mpr (hwmono _ _ (hjr j (by omega)) (hjr (j + 1) (by omega))
          (by push_cast; omega)))]
      have h1 := (hwb _ (hjr (N₀ - 1) (by omega))).2
      have h2 := (hwb _ (hjr 0 h0)).1
      rw [htel]
      exact (sub_le_self _ h2).trans h1)
    hpart
  -- assemble
  have hD : ‖∑ ν ∈ Finset.Ioc m₁ m₂, cexp (2 * π * (f (Y ν) - ν * Y ν + 1 / 8) * I) /
      (Real.sqrt (deriv^[2] f (Y ν)) : ℂ)‖ ≤ (l₂ ^ (-(1 / 2 : ℝ)) + l₂ ^ (-(1 / 2 : ℝ))) * K := by
    rw [hdual, norm_mul, show (2 * π * ((1 / 8 : ℝ) : ℂ) * I) = ((2 * π * (1 / 8) : ℝ) : ℂ) * I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, hre]
    exact habel
  have hΛ1 : 1 ≤ Λ := by
    have := hmono.monotoneOn (mem hpa (by linarith)) (mem (by linarith) hbq) hab.le
    simp only [hΛ]; linarith
  have hA0 : 0 ≤ Λ * l ^ (1 / 14 : ℝ) + Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) := by
    have : (0 : ℝ) ≤ Λ := by linarith
    positivity
  have hE0 : 0 ≤ l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) + Real.log (2 + (b - a) * l₂) +
      (b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ) := by
    have h1 : 0 ≤ Real.log (2 + (b - a) * l₂) := Real.log_nonneg (by nlinarith)
    have h2 : 0 ≤ (b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ) := by
      have : 0 ≤ b - a := by linarith
      positivity
    have h3 : 0 ≤ l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) := by positivity
    linarith
  have hBB' : ‖∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) -
      ∑ ν ∈ Finset.Ioc m₁ m₂, cexp (2 * π * (f (Y ν) - ν * Y ν + 1 / 8) * I) /
        (Real.sqrt (deriv^[2] f (Y ν)) : ℂ)‖ ≤ CB' * (l₂ ^ (-(1 / 2 : ℝ)) +
        (l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) + Real.log (2 + (b - a) * l₂) +
          (b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ))) := by
    refine hBB.trans ?_
    rw [show l₂ ^ (-(1 / 2 : ℝ)) + l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) +
        Real.log (2 + (b - a) * l₂) + (b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ) =
        l₂ ^ (-(1 / 2 : ℝ)) + (l₂ ^ (-(4 / 5 : ℝ)) * l₃ ^ (1 / 5 : ℝ) +
        Real.log (2 + (b - a) * l₂) + (b - a) * l₂ ^ (1 / 5 : ℝ) * l₃ ^ (1 / 5 : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hl3 : (0 : ℝ) ≤ l ^ (-(1 / 3 : ℝ)) + 1 := by positivity
  have hKA : K ≤ C₄' * (Λ * l ^ (1 / 14 : ℝ) + Λ ^ (3 / 4 : ℝ) * l ^ (-(1 / 14 : ℝ)) +
      l ^ (-(1 / 3 : ℝ)) + 1) := by
    have h1 : (1 : ℝ) ≤ C₄' := le_max_right _ _
    have h2 := mul_nonneg (sub_nonneg.mpr h1) hl3
    simp only [hK]; nlinarith
  exact baab_final hBB' hD hKA hA0 (by positivity)
    (by positivity) hE0 (le_max_right _ _) (le_max_right _ _)

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
