/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open scoped BigOperators Topology InnerProductSpace

namespace WantedExt.Physics

section Helpers

open PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

private noncomputable def pauliVec : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![spinHalfJx 2, spinHalfJy 2, spinHalfJz 2]

private lemma pauliVec_dot_swap (a b c d : Fin 2) :
    ∑ j : Fin 3, pauliVec j a c * pauliVec j b d =
      2 * (if a = d ∧ b = c then (1 : ℂ) else 0) -
        (if a = c ∧ b = d then (1 : ℂ) else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Fin.sum_univ_three, pauliVec, spinHalfJx, spinHalfJy, spinHalfJz,
      PauliMatrix.pauliMatrix] <;>
    norm_num

private def swapCfg {N : ℕ} (n : ZMod N) (t : ZMod N → Fin 2) : ZMod N → Fin 2 :=
  fun r => if r = n then t (n + 1) else if r = n + 1 then t n else t r

private lemma zmod_one_ne_zero {N : ℕ} [NeZero N] (hN : 3 ≤ N) : (1 : ZMod N) ≠ 0 := by
  intro h
  have h1 : (1 : ZMod N).val = 0 := by rw [h, ZMod.val_zero]
  have h2 : (1 : ZMod N).val = 1 := ZMod.val_one_eq_one_mod N ▸ Nat.mod_eq_of_lt (by omega)
  omega

private lemma zmod_add_one_ne {N : ℕ} [NeZero N] (hN : 3 ≤ N) (n : ZMod N) : n + 1 ≠ n := by
  intro h
  have h1 : (1 : ZMod N) = 0 := by
    have := congrArg (fun x => x - n) h
    simpa using this
  exact zmod_one_ne_zero hN h1

private lemma zmod_add_two_ne {N : ℕ} [NeZero N] (hN : 3 ≤ N) (n : ZMod N) : n + 1 ≠ n - 1 := by
  intro h
  have h2 : (2 : ZMod N) = 0 := by
    have := congrArg (fun x => x - (n - 1)) h
    have hsub : n + 1 - (n - 1) = (2 : ZMod N) := by ring
    simpa [hsub] using this
  have hv : (2 : ZMod N).val = 0 := by rw [h2, ZMod.val_zero]
  have hv2 : (2 : ZMod N).val = 2 := by
    rw [show (2 : ZMod N) = ((2 : ℕ) : ZMod N) from rfl, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)]
  omega

private lemma swapCfg_involutive {N : ℕ} [NeZero N] (hN : 3 ≤ N) (n : ZMod N)
    (t : ZMod N → Fin 2) : swapCfg n (swapCfg n t) = t := by
  have hne : n + 1 ≠ n := zmod_add_one_ne hN n
  funext r
  by_cases hr1 : r = n
  · subst hr1
    simp [swapCfg, hne]
  · by_cases hr2 : r = n + 1
    · subst hr2
      simp [swapCfg, hne]
    · simp [swapCfg, hr1, hr2]

private def swapCfgEquiv {N : ℕ} [NeZero N] (hN : 3 ≤ N) (n : ZMod N) :
    (ZMod N → Fin 2) ≃ (ZMod N → Fin 2) where
  toFun := swapCfg n
  invFun := swapCfg n
  left_inv := swapCfg_involutive hN n
  right_inv := swapCfg_involutive hN n

private lemma bond_mul_apply {N : ℕ} [NeZero N] (hN : 3 ≤ N) (n : ZMod N)
    (s t : ZMod N → Fin 2) :
    letI : DecidableEq (ZMod N → Fin 2) := Classical.decEq _
    let site : Matrix (Fin 2) (Fin 2) ℂ → ZMod N →
        Matrix (ZMod N → Fin 2) (ZMod N → Fin 2) ℂ :=
      fun B k => Matrix.of fun a b =>
        B (a k) (b k) * ∏ j ∈ Finset.univ.erase k, (if a j = b j then 1 else 0)
    (∑ j : Fin 3, site (pauliVec j) n * site (pauliVec j) (n + 1)) s t =
      2 * (if s = swapCfg n t then (1 : ℂ) else 0) -
        (if s = t then (1 : ℂ) else 0) := by
  classical
  intro site
  have hne : n + 1 ≠ n := zmod_add_one_ne hN n
  have hterm : ∀ j : Fin 3,
      (site (pauliVec j) n * site (pauliVec j) (n + 1)) s t =
        if ∀ r : ZMod N, r ≠ n → r ≠ n + 1 → s r = t r then
          pauliVec j (s n) (t n) * pauliVec j (s (n + 1)) (t (n + 1))
        else 0 := by
    intro j
    rw [Matrix.mul_apply]
    let u₀ : ZMod N → Fin 2 := fun r => if r = n then t n else s r
    have hvanish : ∀ u : ZMod N → Fin 2, u ≠ u₀ →
        site (pauliVec j) n s u * site (pauliVec j) (n + 1) u t = 0 := by
      intro u hu
      have hex : ∃ r : ZMod N, u r ≠ u₀ r := Function.ne_iff.mp hu
      rcases hex with ⟨r, hr⟩
      by_cases hrn : r = n
      · subst hrn
        have hrt : u r ≠ t r := by simpa [u₀] using hr
        have hmem : r ∈ Finset.univ.erase (r + 1) :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        have hprod0 :
            (∏ i ∈ Finset.univ.erase (r + 1), (if u i = t i then (1 : ℂ) else 0)) = 0 :=
          Finset.prod_eq_zero hmem (by simp [hrt])
        simp [site, hprod0]
      · have hrs : s r ≠ u r := by
          have : u r ≠ s r := by simpa [u₀, hrn] using hr
          exact this.symm
        have hmem : r ∈ Finset.univ.erase n :=
          Finset.mem_erase.mpr ⟨hrn, Finset.mem_univ _⟩
        have hprod0 :
            (∏ i ∈ Finset.univ.erase n, (if s i = u i then (1 : ℂ) else 0)) = 0 :=
          Finset.prod_eq_zero hmem (by simp [hrs])
        simp [site, hprod0]
    rw [Finset.sum_eq_single u₀ (fun u _ hu => hvanish u hu)
      (fun h => absurd (Finset.mem_univ _) h)]
    have hprod1 : (∏ i ∈ Finset.univ.erase n, (if s i = u₀ i then (1 : ℂ) else 0)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hin : i ≠ n := (Finset.mem_erase.mp hi).1
      simp [u₀, hin]
    have hu0n : u₀ n = t n := by simp [u₀]
    have hu0n1 : u₀ (n + 1) = s (n + 1) := by simp [u₀, hne]
    simp only [site, Matrix.of_apply, hprod1, mul_one, hu0n, hu0n1]
    by_cases hout : ∀ r : ZMod N, r ≠ n → r ≠ n + 1 → s r = t r
    · have hprod2 :
          (∏ i ∈ Finset.univ.erase (n + 1), (if u₀ i = t i then (1 : ℂ) else 0)) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hin1 : i ≠ n + 1 := (Finset.mem_erase.mp hi).1
        by_cases hin : i = n
        · subst hin; simp [u₀]
        · simp [u₀, hin, hout i hin hin1]
      rw [ite_eq_left hout, hprod2, mul_one]
    · push Not at hout
      rcases hout with ⟨r, hrn, hrn1, hne_st⟩
      have hmem : r ∈ Finset.univ.erase (n + 1) :=
        Finset.mem_erase.mpr ⟨hrn1, Finset.mem_univ _⟩
      have hprod2 :
          (∏ i ∈ Finset.univ.erase (n + 1), (if u₀ i = t i then (1 : ℂ) else 0)) = 0 :=
        Finset.prod_eq_zero hmem (by simp [u₀, hrn, hne_st])
      have hnot : ¬ ∀ r : ZMod N, r ≠ n → r ≠ n + 1 → s r = t r :=
        fun h => hne_st (h r hrn hrn1)
      rw [ite_eq_right hnot, hprod2, mul_zero, mul_zero]
  rw [Matrix.sum_apply]
  simp_rw [hterm]
  by_cases hout : ∀ r : ZMod N, r ≠ n → r ≠ n + 1 → s r = t r
  · simp_rw [ite_eq_left hout]
    rw [pauliVec_dot_swap]
    have hswap : (s n = t (n + 1) ∧ s (n + 1) = t n) ↔ s = swapCfg n t := by
      constructor
      · rintro ⟨h1, h2⟩
        funext r
        by_cases hr1 : r = n
        · subst hr1; simp [swapCfg, h1]
        · by_cases hr2 : r = n + 1
          · subst hr2; simp [swapCfg, hne, h2]
          · simp [swapCfg, hr1, hr2, hout r hr1 hr2]
      · intro h
        rw [h]
        simp [swapCfg, hne]
    have heq : (s n = t n ∧ s (n + 1) = t (n + 1)) ↔ s = t := by
      constructor
      · rintro ⟨h1, h2⟩
        funext r
        by_cases hr1 : r = n
        · subst hr1; exact h1
        · by_cases hr2 : r = n + 1
          · subst hr2; exact h2
          · exact hout r hr1 hr2
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
    simp only [hswap, heq]
    by_cases h1 : s = swapCfg n t <;> by_cases h2 : s = t <;> simp [h1, h2]
  · simp_rw [ite_eq_right hout]
    rw [Finset.sum_const_zero]
    have hnswap : s ≠ swapCfg n t := by
      intro h
      apply hout
      intro r hr1 hr2
      rw [h]
      simp [swapCfg, hr1, hr2]
    have hneq : s ≠ t := by
      intro h
      apply hout
      intro r _ _
      rw [h]
    simp [hnswap, hneq]

private lemma exp_zmod_add_one {N : ℕ} [NeZero N] (q : ℤ) (m : ZMod N) :
    Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) *
        (((m + 1 : ZMod N).val : ℕ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          ((m.val : ℕ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hval : (m + 1 : ZMod N).val = (m.val + 1) % N := by
    rw [ZMod.val_add]
    have h1 : (1 : ZMod N).val = 1 % N := ZMod.val_one_eq_one_mod N
    rw [h1, Nat.add_mod_mod]
  let d : ℕ := (m.val + 1) / N
  have hdiv : ((m + 1 : ZMod N).val : ℂ) = (m.val : ℂ) + 1 - (N : ℂ) * (d : ℂ) := by
    have hnat : (m + 1 : ZMod N).val + N * d = m.val + 1 := by
      rw [hval]
      exact Nat.mod_add_div (m.val + 1) N
    have hcast : ((m + 1 : ZMod N).val : ℂ) + (N : ℂ) * (d : ℂ) = (m.val : ℂ) + 1 := by
      exact_mod_cast hnat
    linear_combination hcast
  rw [hdiv, ← Complex.exp_add]
  let z : ℤ := -(q * (d : ℤ))
  have hexp_eq : Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) *
        ((m.val : ℂ) + 1 - (N : ℂ) * (d : ℂ)) =
      (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) * (m.val : ℂ) +
        Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ)) +
        (z : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [z]
    push_cast
    field_simp [hNne]
    ring
  rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma exp_zmod_sub_one {N : ℕ} [NeZero N] (q : ℤ) (m : ZMod N) :
    Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) *
        (((m - 1 : ZMod N).val : ℕ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          ((m.val : ℕ) : ℂ)) *
        Complex.exp (-(Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ))) := by
  have h := exp_zmod_add_one (N := N) q (m - 1)
  have hm : (m - 1) + 1 = m := sub_add_cancel m 1
  rw [hm] at h
  calc Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) *
          (((m - 1 : ZMod N).val : ℕ) : ℂ))
      = (Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            (((m - 1 : ZMod N).val : ℕ) : ℂ)) *
          Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ))) *
          Complex.exp (-(Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ))) := by
        symm
        rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) *
            ((m.val : ℕ) : ℂ)) *
          Complex.exp (-(Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ))) :=
        congrArg (· * _) h.symm

private lemma sum_exp_zmod_orthog {N : ℕ} [NeZero N] (p q : ZMod N) :
    ∑ m : ZMod N,
      Complex.exp (Complex.I * (2 * Real.pi * ((q.val : ℝ) - (p.val : ℝ)) / (N : ℝ) : ℝ) *
        (m.val : ℂ)) =
    if p = q then (N : ℂ) else 0 := by
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases hpq : p = q
  · subst hpq
    simp [ZMod.card]
  · simp only [hpq, ↓reduceIte]
    let ζ : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((q.val : ℝ) - (p.val : ℝ)) / (N : ℝ)))
    have hsum_fin :
        (∑ m : ZMod N,
          Complex.exp (Complex.I * (2 * Real.pi * ((q.val : ℝ) - (p.val : ℝ)) / (N : ℝ) : ℝ) *
            (m.val : ℂ))) =
        ∑ m ∈ Finset.range N, ζ ^ m := by
      have h1 : (∑ m : ZMod N,
          Complex.exp (Complex.I * (2 * Real.pi * ((q.val : ℝ) - (p.val : ℝ)) / (N : ℝ) : ℝ) *
            (m.val : ℂ))) = ∑ m : Fin N, ζ ^ m.1 := by
        cases N with
        | zero => exact absurd rfl (NeZero.ne 0)
        | succ n =>
          refine Finset.sum_congr rfl fun m _ => ?_
          simp only [ζ, ← Complex.exp_nat_mul]
          congr 1
          change Complex.I * ↑(2 * Real.pi * (↑q.val - ↑p.val) / ↑(n + 1)) * (m.val : ℂ) =
            (m.val : ℂ) * (Complex.I * (2 * ↑Real.pi * (↑↑q.val - ↑↑p.val) / ↑↑(n + 1)))
          push_cast
          ring
      rw [h1, Fin.sum_univ_eq_sum_range]
    rw [hsum_fin]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨r, hr⟩
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (((q.val : ℤ) - (p.val : ℤ) : ℤ) : ℂ) = ((r * (N : ℤ) : ℤ) : ℂ) := by
        have h2 : (2 * Real.pi * Complex.I : ℂ) * (((q.val : ℂ) - (p.val : ℂ)) / (N : ℂ)) =
            (2 * Real.pi * Complex.I : ℂ) * (r : ℂ) := by
          have hr' : Complex.I * (2 * Real.pi * ((q.val : ℂ) - (p.val : ℂ)) / (N : ℂ)) =
              (r : ℂ) * (2 * Real.pi * Complex.I) := by
            push_cast at hr
            exact hr
          calc (2 * Real.pi * Complex.I : ℂ) * (((q.val : ℂ) - (p.val : ℂ)) / (N : ℂ))
              = Complex.I * (2 * Real.pi * ((q.val : ℂ) - (p.val : ℂ)) / (N : ℂ)) := by ring
            _ = (r : ℂ) * (2 * Real.pi * Complex.I) := hr'
            _ = (2 * Real.pi * Complex.I) * (r : ℂ) := by ring
        have h3 := mul_left_cancel₀ hpi h2
        have h4 := congrArg (· * (N : ℂ)) h3
        push_cast
        field_simp [hNne] at h4
        linear_combination h4
      have hint : (q.val : ℤ) - (p.val : ℤ) = r * (N : ℤ) := Int.cast_injective hrat
      have hqlt : q.val < N := ZMod.val_lt q
      have hplt : p.val < N := ZMod.val_lt p
      have hne_val : (q.val : ℤ) ≠ (p.val : ℤ) := by
        intro h
        exact hpq (ZMod.val_injective N (Int.ofNat.inj h).symm)
      have hr0 : r = 0 := by
        by_contra hr
        rcases lt_or_gt_of_ne hr with hlt | hgt <;> nlinarith
      subst hr0
      simp only [zero_mul, sub_eq_zero] at hint
      exact hne_val hint
    have hζN : ζ ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      let z : ℤ := (q.val : ℤ) - (p.val : ℤ)
      have harg : (N : ℂ) *
          (Complex.I * (2 * Real.pi * ((q.val : ℝ) - (p.val : ℝ)) / (N : ℝ))) =
          (z : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [z]
        push_cast
        field_simp [hNne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hζN, sub_self, zero_div]

private lemma tendsto_two_mul_one_sub_cos_div_sq (A : ℝ) :
    Filter.Tendsto (fun k : ℝ => 2 * A * (1 - Real.cos k) / k ^ 2) (𝓝[≠] 0) (𝓝 A) := by
  have hsin : Filter.Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hd := hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_sin 0)
    rw [Real.cos_zero] at hd
    refine hd.congr fun t => ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hhalf : Filter.Tendsto (fun k : ℝ => k / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Filter.Tendsto (fun k : ℝ => k / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (continuous_id.div_const (2 : ℝ)).continuousAt (x := (0 : ℝ)).tendsto
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      exact div_ne_zero hk (by norm_num)
  have hcomp : Filter.Tendsto (fun k : ℝ => A * (Real.sin (k / 2) / (k / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 A) := by
    have h1 := ((hsin.comp hhalf).pow 2).const_mul A
    simpa using h1
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : k ≠ 0 := hk
  have hcos : 1 - Real.cos k = 2 * Real.sin (k / 2) ^ 2 := by
    have h := Real.cos_two_mul' (k / 2)
    have h2 : 2 * (k / 2) = k := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (k / 2)
    linarith
  rw [hcos]
  field_simp [hk0]

end Helpers

/-- On a periodic ring of `N ≥ 3` spin-half sites, the Hamiltonian
`H = -(A / 2) ∑ n, σₙ · σₙ₊₁` has polarized energy `Eg = -N * A / 2`.
The Pauli matrices are the prerequisite spin-half matrices evaluated at `hbar = 2`.
The tensor product is represented in its orthonormal computational basis by the complex
Euclidean space on configurations `ZMod N → Fin 2`, with `0` spin up and `1` spin down.

The polarized product state is an eigenvector. The one-flip product states span an invariant
subspace, with site energy `Eg + 2 * A` and nearest-neighbour hopping term `-A`.
For every integer `q`, the normalized wave at `k = 2 * pi * q / N` is an eigenvector of energy
`Eg + 2 * A * (1 - cos k)`. Representatives `q = 0, ..., N - 1` give `N` distinct vectors
forming an orthonormal basis of the one-flip span. If `A > 0`, `Eg` is the least eigenvalue of
the full Hamiltonian and the one-magnon energies belong to `[Eg, Eg + 4 * A]`.
The quadratic refinement is the punctured limit of the dispersion function as real `k → 0`;
the allowed momenta for a fixed finite ring are discrete.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume III, New Millennium Edition, Section 15-1, especially Eq. (15.6) and the spin-wave
dispersion, https://www.feynmanlectures.caltech.edu/III_15.html#Ch15-S1.
The source treats an infinite chain with the ground energy shifted to zero; this statement
uses periodic ends and restores the ground energy. -/
public theorem one_magnon_states (N : ℕ) (hN : 3 ≤ N) (A : ℝ) :
    letI : NeZero N := ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hN)⟩
    letI : DecidableEq (ZMod N → Fin 2) := Classical.decEq _
    let Config := ZMod N → Fin 2
    let SpinSpace := EuclideanSpace ℂ Config
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJx 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJy 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJz 2]
    let site : Matrix (Fin 2) (Fin 2) ℂ → ZMod N → Matrix Config Config ℂ :=
      fun B n => Matrix.of fun s t =>
        B (s n) (t n) * ∏ j ∈ Finset.univ.erase n, (if s j = t j then 1 else 0)
    let H : SpinSpace →ₗ[ℂ] SpinSpace :=
      Matrix.toEuclideanLin
        ((-(A : ℂ) / 2) • ∑ n : ZMod N, ∑ j : Fin 3, site (σ j) n * site (σ j) (n + 1))
    let polarized : SpinSpace := EuclideanSpace.single (fun _ => 0) 1
    let flip : ZMod N → SpinSpace :=
      fun m => EuclideanSpace.single (fun n => if n = m then 1 else 0) 1
    let W : Submodule ℂ SpinSpace := Submodule.span ℂ (Set.range flip)
    let Eg : ℝ := -(N : ℝ) * A / 2
    let energy : ℝ → ℝ := fun k => Eg + 2 * A * (1 - Real.cos k)
    let wave : ℝ → SpinSpace := fun k =>
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
        ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • flip m
    let momentum : ZMod N → ℝ := fun q => 2 * Real.pi * (q.val : ℝ) / (N : ℝ)
    polarized ≠ 0 ∧ H polarized = (Eg : ℂ) • polarized ∧
    (∀ m : ZMod N,
      H (flip m) = ((Eg + 2 * A : ℝ) : ℂ) • flip m -
        (A : ℂ) • (flip (m + 1) + flip (m - 1))) ∧
    (∀ v ∈ W, H v ∈ W) ∧
    (∀ q : ℤ, let k := 2 * Real.pi * (q : ℝ) / (N : ℝ)
      wave k ≠ 0 ∧ H (wave k) = (energy k : ℂ) • wave k) ∧
    (Orthonormal ℂ (fun q : ZMod N => wave (momentum q)) ∧
      Submodule.span ℂ (Set.range (fun q : ZMod N => wave (momentum q))) = W ∧
      Function.Injective (fun q : ZMod N => wave (momentum q)) ∧
      Fintype.card (ZMod N) = N) ∧
    (0 < A →
      IsLeast {E : ℝ | ∃ v : SpinSpace, v ≠ 0 ∧ H v = (E : ℂ) • v} Eg ∧
      (∀ k : ℝ, Eg ≤ energy k ∧ energy k ≤ Eg + 4 * A) ∧
      Filter.Tendsto (fun k : ℝ => 2 * A * (1 - Real.cos k) / k ^ 2)
        (𝓝[≠] 0) (𝓝 A)) := by
  have : NeZero N := ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hN)⟩
  let : DecidableEq (ZMod N → Fin 2) := Classical.decEq _
  intro Config SpinSpace σ site H polarized flip W Eg energy wave momentum
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtN_ne : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hNpos).ne'
  have hH_apply : ∀ (v : SpinSpace) (s : Config),
      (H v) s = (Eg : ℂ) * v s + (A : ℂ) * ∑ n : ZMod N, (v s - v (swapCfg n s)) := by
    intro v s
    have h1 : (H v) s = (-(A : ℂ) / 2) *
        ∑ n : ZMod N, (2 * v (swapCfg n s) - v s) := by
      have hmv : (H v) s =
          Matrix.mulVec
            ((-(A : ℂ) / 2) • ∑ n : ZMod N, ∑ j : Fin 3, site (σ j) n * site (σ j) (n + 1))
            v.ofLp s := rfl
      rw [hmv, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec, Finset.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      change ∑ t : Config, (∑ j : Fin 3, site (σ j) n * site (σ j) (n + 1)) s t * v t =
        2 * v (swapCfg n s) - v s
      have hbond : ∀ t : Config,
          (∑ j : Fin 3, site (σ j) n * site (σ j) (n + 1)) s t =
            2 * (if s = swapCfg n t then (1 : ℂ) else 0) - (if s = t then (1 : ℂ) else 0) :=
        fun t => bond_mul_apply hN n s t
      simp_rw [hbond, sub_mul]
      rw [Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_eq_single (swapCfg n s)]
        · rw [swapCfg_involutive hN n s]; simp
        · intro t _ ht
          have hne : s ≠ swapCfg n t := fun h => ht (by rw [h, swapCfg_involutive hN n t])
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single s]
        · simp
        · intro t _ ht
          simp [ht.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      ZMod.card, nsmul_eq_mul, Eg]
    push_cast
    ring
  have hpol_ne : polarized ≠ 0 := by
    intro h0
    have := congrArg (fun x : SpinSpace => x (fun _ => 0)) h0
    simp [polarized] at this
  have hpol_eig : H polarized = (Eg : ℂ) • polarized := by
    ext s
    rw [hH_apply]
    have hswap0 : ∀ n : ZMod N, swapCfg n (fun _ => (0 : Fin 2)) = fun _ => 0 := by
      intro n; funext r; simp [swapCfg]
    have hsum0 : ∑ n : ZMod N, (polarized s - polarized (swapCfg n s)) = 0 := by
      refine Finset.sum_eq_zero fun n _ => ?_
      have hiff : s = (fun _ => 0) ↔ swapCfg n s = (fun _ => 0) := by
        constructor
        · intro hs; rw [hs, hswap0 n]
        · intro hs; rw [← swapCfg_involutive hN n s, hs, hswap0 n]
      simp [polarized, EuclideanSpace.single, hiff]
    simp only [hsum0, mul_zero, add_zero]
    rfl
  have hflip_eig : ∀ m : ZMod N,
      H (flip m) = ((Eg + 2 * A : ℝ) : ℂ) • flip m -
        (A : ℂ) • (flip (m + 1) + flip (m - 1)) := by
    intro m
    ext s
    rw [hH_apply]
    let fcfg : ZMod N → Config := fun k r => if r = k then 1 else 0
    have hne1 : m + 1 ≠ m := zmod_add_one_ne hN m
    have hne2 : m + 1 ≠ m - 1 := zmod_add_two_ne hN m
    have hne3 : m - 1 ≠ m := fun h => hne1 (by
      have := congrArg (· + 1) h; simpa using this.symm)
    have hswap_flip : ∀ n : ZMod N, swapCfg n (fcfg m) =
        if n = m then fcfg (m + 1) else if n = m - 1 then fcfg (m - 1) else fcfg m := by
      intro n
      have hnn1 : n + 1 ≠ n := zmod_add_one_ne hN n
      by_cases hnm : n = m
      · subst hnm
        simp only [↓reduceIte]
        funext r
        by_cases hr1 : r = n
        · subst hr1; simp [swapCfg, fcfg, hne1, hne1.symm]
        · by_cases hr2 : r = n + 1
          · subst hr2; simp [swapCfg, fcfg, hne1]
          · simp [swapCfg, fcfg, hr1, hr2]
      · by_cases hnm1 : n = m - 1
        · subst hnm1
          simp only [hnm, ↓reduceIte]
          have hm1 : m - 1 + 1 = m := sub_add_cancel m 1
          funext r
          by_cases hr1 : r = m - 1
          · subst hr1; simp [swapCfg, fcfg, hm1]
          · by_cases hr2 : r = m
            · subst hr2; simp [swapCfg, fcfg, hm1, hne3.symm, hne3]
            · simp [swapCfg, fcfg, hm1, hr1, hr2]
        · simp only [hnm, hnm1, ↓reduceIte]
          have hmn1 : m ≠ n + 1 := fun h => hnm1 (by rw [h]; simp)
          funext r
          by_cases hr1 : r = n
          · subst hr1; simp [swapCfg, fcfg, hnm, hmn1.symm]
          · by_cases hr2 : r = n + 1
            · subst hr2; simp [swapCfg, fcfg, hnn1, hnm, hmn1.symm]
            · simp [swapCfg, fcfg, hr1, hr2]
    have hflip_eq : ∀ k : ZMod N, flip k = EuclideanSpace.single (fcfg k) 1 := fun _ => rfl
    have hsum_eq : ∑ n : ZMod N, (flip m s - flip m (swapCfg n s)) =
        2 * flip m s - (flip (m + 1) s + flip (m - 1) s) := by
      have hiff : ∀ n : ZMod N,
          flip m (swapCfg n s) =
            if n = m then flip (m + 1) s
            else if n = m - 1 then flip (m - 1) s
            else flip m s := by
        intro n
        have hswap_iff : swapCfg n s = fcfg m ↔ s = swapCfg n (fcfg m) := by
          constructor
          · intro h; rw [← h, swapCfg_involutive hN n s]
          · intro h; rw [h, swapCfg_involutive hN n (fcfg m)]
        simp only [hflip_eq, EuclideanSpace.single, PiLp.single_apply, hswap_iff, hswap_flip n]
        by_cases hnm : n = m
        · by_cases hs : s = fcfg (m + 1) <;> simp [hnm, hs]
        · by_cases hnm1 : n = m - 1
          · by_cases hs : s = fcfg (m - 1) <;> simp [hnm1, hs, zmod_one_ne_zero hN]
          · by_cases hs : s = fcfg m <;> simp [hnm, hnm1, hs]
      simp_rw [hiff]
      have hsplit : ∑ n : ZMod N,
          (flip m s - if n = m then flip (m + 1) s
            else if n = m - 1 then flip (m - 1) s else flip m s) =
          (flip m s - flip (m + 1) s) + (flip m s - flip (m - 1) s) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
        have hmem1 : m - 1 ∈ Finset.univ.erase m :=
          Finset.mem_erase.mpr ⟨hne3, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ hmem1]
        have hrest : ∑ n ∈ (Finset.univ.erase m).erase (m - 1),
            (flip m s - if n = m then flip (m + 1) s
              else if n = m - 1 then flip (m - 1) s else flip m s) = 0 := by
          refine Finset.sum_eq_zero fun n hn => ?_
          have hn1 : n ≠ m - 1 := (Finset.mem_erase.mp hn).1
          have hn2 : n ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
          simp [hn1, hn2]
        rw [hrest, add_zero]
        simp [hne3]
      rw [hsplit]
      ring
    rw [hsum_eq]
    change (Eg : ℂ) * (flip m).ofLp s +
        (A : ℂ) * (2 * (flip m).ofLp s - ((flip (m + 1)).ofLp s + (flip (m - 1)).ofLp s)) =
      ((Eg + 2 * A : ℝ) : ℂ) * (flip m).ofLp s -
        (A : ℂ) * ((flip (m + 1)).ofLp s + (flip (m - 1)).ofLp s)
    push_cast
    ring
  have hW_inv : ∀ v ∈ W, H v ∈ W := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨m, rfl⟩
      rw [hflip_eig m]
      refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)) ?_
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.subset_span ⟨m + 1, rfl⟩) (Submodule.subset_span ⟨m - 1, rfl⟩))
    · rw [map_zero]; exact Submodule.zero_mem W
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem W hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem W c hx
  have hflip_ortho : Orthonormal ℂ flip := by
    rw [orthonormal_iff_ite]
    intro m₁ m₂
    have hiff : (fun n : ZMod N => if n = m₁ then (1 : Fin 2) else 0) =
        (fun n : ZMod N => if n = m₂ then (1 : Fin 2) else 0) ↔ m₁ = m₂ := by
      constructor
      · intro h
        have hm := congrFun h m₁
        simp only [↓reduceIte] at hm
        by_contra hne
        simp [hne] at hm
      · intro h; rw [h]
    change ⟪EuclideanSpace.single (fun n => if n = m₁ then (1 : Fin 2) else 0) (1 : ℂ),
        EuclideanSpace.single (fun n => if n = m₂ then (1 : Fin 2) else 0) 1⟫_ℂ = _
    rw [EuclideanSpace.inner_single_left]
    by_cases h : m₁ = m₂
    · subst h; simp
    · have hne : (fun n : ZMod N => if n = m₁ then (1 : Fin 2) else 0) ≠
          (fun n : ZMod N => if n = m₂ then (1 : Fin 2) else 0) := mt hiff.mp h
      simp [h, EuclideanSpace.single, hne]
  have hwave_eig : ∀ q : ℤ, let k := 2 * Real.pi * (q : ℝ) / (N : ℝ)
      wave k ≠ 0 ∧ H (wave k) = (energy k : ℂ) • wave k := by
    intro q k
    have hne : wave k ≠ 0 := by
      intro h0
      have hinner : ⟪flip 0, wave k⟫_ℂ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) := by
        simp only [wave, inner_smul_right, inner_sum]
        rw [Finset.sum_eq_single (0 : ZMod N)]
        · rw [orthonormal_iff_ite.mp hflip_ortho 0 0]; simp
        · intro m _ hm
          rw [orthonormal_iff_ite.mp hflip_ortho 0 m]
          simp [hm.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h0, inner_zero_right] at hinner
      exact inv_ne_zero hsqrtN_ne hinner.symm
    refine ⟨hne, ?_⟩
    have h1 : H (wave k) = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
        ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • H (flip m) := by
      simp only [wave, map_smul, map_sum]
    rw [h1]
    simp_rw [hflip_eig, smul_sub, smul_add, smul_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have hshift_p :
        (∑ m : ZMod N,
          (Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) * (A : ℂ)) • flip (m + 1)) =
        ((A : ℂ) * Complex.exp (-(Complex.I * (k : ℂ)))) •
          ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • flip m := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun m => ?_
      simp only [Equiv.coe_addRight, smul_smul]
      congr 1
      have h := exp_zmod_add_one (N := N) q m
      change Complex.exp (Complex.I * (k : ℂ) * ((m + 1 : ZMod N).val : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) * Complex.exp (Complex.I * (k : ℂ)) at h
      rw [h]
      calc Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) * (A : ℂ)
          = (A : ℂ) * (Complex.exp (-(Complex.I * (k : ℂ))) * Complex.exp (Complex.I * (k : ℂ))) *
              Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]; ring
        _ = (A : ℂ) * Complex.exp (-(Complex.I * (k : ℂ))) *
              (Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) *
                Complex.exp (Complex.I * (k : ℂ))) := by ring
    have hshift_m :
        (∑ m : ZMod N,
          (Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) * (A : ℂ)) • flip (m - 1)) =
        ((A : ℂ) * Complex.exp (Complex.I * (k : ℂ))) •
          ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • flip m := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (-1 : ZMod N)) _ _ fun m => ?_
      simp only [Equiv.coe_addRight, ← sub_eq_add_neg, smul_smul]
      congr 1
      have h := exp_zmod_sub_one (N := N) q m
      change Complex.exp (Complex.I * (k : ℂ) * ((m - 1 : ZMod N).val : ℂ)) =
          Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) *
            Complex.exp (-(Complex.I * (k : ℂ))) at h
      rw [h]
      calc Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) * (A : ℂ)
          = (A : ℂ) * (Complex.exp (Complex.I * (k : ℂ)) * Complex.exp (-(Complex.I * (k : ℂ)))) *
              Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) := by
            rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]; ring
        _ = (A : ℂ) * Complex.exp (Complex.I * (k : ℂ)) *
              (Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) *
                Complex.exp (-(Complex.I * (k : ℂ)))) := by ring
    have hdiag :
        (∑ m : ZMod N,
          (Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) * ((Eg + 2 * A : ℝ) : ℂ)) • flip m) =
        ((Eg + 2 * A : ℝ) : ℂ) •
          ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • flip m := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [smul_smul, mul_comm]
    rw [hdiag, hshift_p, hshift_m]
    let S := ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • flip m
    have hcos : Complex.exp (-(Complex.I * (k : ℂ))) + Complex.exp (Complex.I * (k : ℂ)) =
        2 * (Real.cos k : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]
      have hneg : -(Complex.I * (k : ℂ)) = -((k : ℂ) * Complex.I) := by ring
      have hpos : Complex.I * (k : ℂ) = (k : ℂ) * Complex.I := by ring
      rw [hneg, hpos]
      ring_nf
    calc ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
          (((Eg + 2 * A : ℝ) : ℂ) • S -
            (((A : ℂ) * Complex.exp (-(Complex.I * (k : ℂ)))) • S +
              ((A : ℂ) * Complex.exp (Complex.I * (k : ℂ))) • S))
        = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
          ((((Eg + 2 * A : ℝ) : ℂ) -
            (A : ℂ) * (Complex.exp (-(Complex.I * (k : ℂ))) +
              Complex.exp (Complex.I * (k : ℂ)))) • S) := by
          congr 1
          rw [← add_smul, ← sub_smul, mul_add]
      _ = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) • ((energy k : ℂ) • S) := by
          congr 2
          rw [hcos]
          simp only [energy]
          push_cast
          ring
      _ = (energy k : ℂ) • wave k := by
          simp only [wave, S, smul_smul, mul_comm]
  have hwave_ortho : Orthonormal ℂ (fun q : ZMod N => wave (momentum q)) := by
    rw [orthonormal_iff_ite]
    intro p q
    have hterm : ∀ m₁ : ZMod N,
        (∑ m₂ : ZMod N,
          ⟪Complex.exp (Complex.I * (momentum p : ℂ) * (m₁.val : ℂ)) • flip m₁,
            Complex.exp (Complex.I * (momentum q : ℂ) * (m₂.val : ℂ)) • flip m₂⟫_ℂ) =
        Complex.exp (Complex.I *
          (2 * Real.pi * ((q.val : ℝ) - (p.val : ℝ)) / (N : ℝ) : ℝ) * (m₁.val : ℂ)) := by
      intro m₁
      rw [Finset.sum_eq_single m₁]
      · rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hflip_ortho m₁ m₁]
        simp only [↓reduceIte, mul_one, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, map_natCast, ← Complex.exp_add]
        congr 1
        simp only [momentum]
        push_cast
        ring
      · intro m₂ _ hm2
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hflip_ortho m₁ m₂,
          ite_eq_right (Ne.symm hm2)]
        simp
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only [wave]
    rw [inner_smul_left, inner_smul_right, sum_inner]
    simp only [Complex.conj_ofReal, map_inv₀]
    simp_rw [inner_sum, hterm]
    rw [sum_exp_zmod_orthog p q]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte]
      have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
      field_simp [hsqrtN_ne]
      rw [sq, hsq]
    · simp [hpq]
  have hwave_span : Submodule.span ℂ (Set.range (fun q : ZMod N => wave (momentum q))) = W := by
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨q, rfl⟩
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨m, rfl⟩
      have hinv : flip m = ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
          ∑ q : ZMod N,
            Complex.exp (-(Complex.I * (momentum q : ℂ) * (m.val : ℂ))) • wave (momentum q) := by
        simp only [wave, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have hinner : ∀ m' : ZMod N,
            (∑ q : ZMod N,
              ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
                (Complex.exp (-(Complex.I * (momentum q : ℂ) * (m.val : ℂ))) *
                  ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
                    Complex.exp (Complex.I * (momentum q : ℂ) * (m'.val : ℂ))))) • flip m') =
            (if m = m' then (1 : ℂ) else 0) • flip m' := by
          intro m'
          rw [← Finset.sum_smul]
          congr 1
          have hfactor : ∀ q : ZMod N,
              (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
                (Complex.exp (-(Complex.I * (momentum q : ℂ) * (m.val : ℂ))) *
                  ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
                    Complex.exp (Complex.I * (momentum q : ℂ) * (m'.val : ℂ)))) =
              ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) *
                Complex.exp (Complex.I *
                  (2 * Real.pi * ((m'.val : ℝ) - (m.val : ℝ)) / (N : ℝ) : ℝ) * (q.val : ℂ)) := by
            intro q
            rw [show (Real.sqrt (N : ℝ) : ℂ)⁻¹ *
                (Complex.exp (-(Complex.I * (momentum q : ℂ) * (m.val : ℂ))) *
                  ((Real.sqrt (N : ℝ) : ℂ)⁻¹ *
                    Complex.exp (Complex.I * (momentum q : ℂ) * (m'.val : ℂ)))) =
                ((Real.sqrt (N : ℝ) : ℂ)⁻¹ * (Real.sqrt (N : ℝ) : ℂ)⁻¹) *
                  (Complex.exp (-(Complex.I * (momentum q : ℂ) * (m.val : ℂ))) *
                    Complex.exp (Complex.I * (momentum q : ℂ) * (m'.val : ℂ))) by ring]
            rw [← Complex.exp_add]
            congr 2
            simp only [momentum]
            push_cast
            ring
          simp_rw [hfactor]
          rw [← Finset.mul_sum, sum_exp_zmod_orthog m m']
          by_cases hmm' : m = m'
          · subst hmm'
            simp only [↓reduceIte]
            have hsq : (Real.sqrt (N : ℝ) : ℂ) * (Real.sqrt (N : ℝ) : ℂ) = (N : ℂ) := by
              rw [← Complex.ofReal_mul, Real.mul_self_sqrt hNpos.le, Complex.ofReal_natCast]
            field_simp [hsqrtN_ne]
            rw [sq, hsq]
          · simp [hmm']
        simp_rw [hinner]
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hm'
          simp [hm'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinv]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => ?_)
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  have hwave_inj : Function.Injective (fun q : ZMod N => wave (momentum q)) :=
    hwave_ortho.linearIndependent.injective
  refine ⟨hpol_ne, hpol_eig, hflip_eig, hW_inv, hwave_eig,
    ⟨hwave_ortho, hwave_span, hwave_inj, ZMod.card N⟩, ?_⟩
  intro hA
  refine ⟨⟨⟨polarized, hpol_ne, hpol_eig⟩, ?_⟩, ?_, tendsto_two_mul_one_sub_cos_div_sq A⟩
  · rintro E ⟨v, hv_ne, hv_eig⟩
    have hv_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have hre_lhs : (⟪v, H v⟫_ℂ).re = E * ‖v‖ ^ 2 := by
      rw [hv_eig, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [Complex.mul_re, sq]
    have hre_rhs : (⟪v, H v⟫_ℂ).re =
        Eg * ‖v‖ ^ 2 +
          (A / 2) * ∑ n : ZMod N, ∑ s : Config, ‖v s - v (swapCfg n s)‖ ^ 2 := by
      have hinner : ⟪v, H v⟫_ℂ =
          (Eg : ℂ) * (‖v‖ ^ 2 : ℂ) +
            (A : ℂ) * ∑ n : ZMod N, ∑ s : Config, star (v s) * (v s - v (swapCfg n s)) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, Pi.star_apply, hH_apply]
        have hstep : ∑ s : Config,
            ((Eg : ℂ) * v s + (A : ℂ) * ∑ n : ZMod N, (v s - v (swapCfg n s))) * star (v s) =
            ∑ s : Config, (Eg : ℂ) * (star (v s) * v s) +
              ∑ s : Config, ∑ n : ZMod N, (A : ℂ) * (star (v s) * (v s - v (swapCfg n s))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [add_mul, mul_right_comm (A : ℂ), Finset.mul_sum]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun n _ => by ring
        rw [hstep]
        congr 1
        · have hnorm_sq : ∑ s : Config, star (v s) * v s = (‖v‖ ^ 2 : ℂ) := by
            have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v
            rw [EuclideanSpace.inner_eq_star_dotProduct] at this
            simpa [dotProduct, Pi.star_apply, mul_comm] using this
          rw [← Finset.mul_sum, hnorm_sq]
        · rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.mul_sum]
      have hre_inner : (⟪v, H v⟫_ℂ).re =
          Eg * ‖v‖ ^ 2 +
            A * ∑ n : ZMod N, ∑ s : Config, (star (v s) * (v s - v (swapCfg n s))).re := by
        have hcast : (Eg : ℂ) * ((‖v‖ : ℂ) ^ 2) = ((Eg * ‖v‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hinner, Complex.add_re, hcast, Complex.ofReal_re]
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      rw [hre_inner]
      congr 1
      have hsym : ∀ n : ZMod N,
          ∑ s : Config, (star (v s) * (v s - v (swapCfg n s))).re =
            (1 / 2) * ∑ s : Config, ‖v s - v (swapCfg n s)‖ ^ 2 := by
        intro n
        have hswap_sum : ∑ s : Config, ‖v (swapCfg n s)‖ ^ 2 = ∑ s : Config, ‖v s‖ ^ 2 :=
          Fintype.sum_equiv (swapCfgEquiv hN n) _ _ (fun _ => rfl)
        have hexpand : ∀ s : Config,
            ‖v s - v (swapCfg n s)‖ ^ 2 =
              ‖v s‖ ^ 2 + ‖v (swapCfg n s)‖ ^ 2 -
                2 * (star (v s) * v (swapCfg n s)).re := by
          intro s
          have h1 := Complex.normSq_sub (v s) (v (swapCfg n s))
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq]
          have h2 : (v s * starRingEnd ℂ (v (swapCfg n s))).re =
              (star (v s) * v (swapCfg n s)).re := by
            rw [← Complex.conj_re (v s * starRingEnd ℂ (v (swapCfg n s)))]
            simp [mul_comm]
          linarith
        have hsum_exp : ∑ s : Config, ‖v s - v (swapCfg n s)‖ ^ 2 =
            2 * ∑ s : Config, (‖v s‖ ^ 2 - (star (v s) * v (swapCfg n s)).re) := by
          simp_rw [hexpand]
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hswap_sum, ← Finset.mul_sum,
            Finset.sum_sub_distrib]
          ring
        have hterm_re : ∀ s : Config,
            (star (v s) * (v s - v (swapCfg n s))).re =
              ‖v s‖ ^ 2 - (star (v s) * v (swapCfg n s)).re := by
          intro s
          rw [mul_sub, Complex.sub_re, ← Complex.normSq_eq_norm_sq]
          have hmul : (star (v s) * v s).re = Complex.normSq (v s) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          rw [hmul]
        simp_rw [hterm_re]
        rw [hsum_exp]
        ring
      simp_rw [hsym]
      rw [← Finset.mul_sum]
      ring
    have hnonneg : 0 ≤ (A / 2) * ∑ n : ZMod N, ∑ s : Config, ‖v s - v (swapCfg n s)‖ ^ 2 :=
      mul_nonneg (by linarith)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith
  · intro k
    have h1 := Real.neg_one_le_cos k
    have h2 := Real.cos_le_one k
    simp only [energy]
    constructor <;> nlinarith

end WantedExt.Physics
