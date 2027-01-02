/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.DualWeyl
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Extension
import MathlibExt.NumberTheory.ZetaTwelfthMomentFiveSevenths.ExponentPair.Abel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Process B for the differenced logarithmic phase

For `K, h > 0`, natural `1 ≤ M < B ≤ 2M` and `h ≤ M - 1/2`, process B (`sum_exp_processB`) turns
the sum of `e(g(n))`, `g(x) = (K/h) log(1 + h/x)`, over `M ≤ n < B` into the dual sum of
`e(φ(u) + 1/8)/√(g''(X(u)))` over the integers `u` with `g'(M - 1/2) < -u ≤ g'(B - 1/2)`, where
`X(u) = dX K h u` and `φ = dPhi K h`, up to the error terms of process B. In the application
`K = th/(2π)`.
-/

noncomputable section

namespace MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal

open Finset Complex Set
open scoped Real

/- The logarithmic phase `g(x) = (K/h) log(1 + h/x)`, used for `h > 0` on `(0, ∞)`. -/
@[expose] public def gPh (K h x : ℝ) : ℝ := K / h * Real.log (1 + h / x)

private lemma hasDerivAt_gPh {K h x : ℝ} (hh : 0 < h) (hx : 0 < x) :
    HasDerivAt (gPh K h) (K / h * (1 / (x + h) - 1 / x)) x := by
  have h1 : HasDerivAt (fun x => 1 + h / x) (-(h / x ^ 2)) x := by
    have := ((hasDerivAt_inv hx.ne').const_mul h).const_add 1
    refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq ?_
    filter_upwards with y
    simp [div_eq_mul_inv]
  have hpos : 0 < 1 + h / x := by positivity
  have := (h1.log hpos.ne').const_mul (K / h)
  refine this.congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_inv_add {h x : ℝ} (hx : 0 < x + h) (k : ℕ) :
    HasDerivAt (fun x => 1 / (x + h) ^ k) (-(k / (x + h) ^ (k + 1))) x := by
  have h1 : HasDerivAt (fun x => (x + h) ^ k) (k * (x + h) ^ (k - 1)) x := by
    have := ((hasDerivAt_id' x).add_const h).fun_pow k
    simpa using this
  have := h1.inv (pow_ne_zero k hx.ne')
  refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
    simp [one_div])
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk; simp
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    field_simp
    push_cast
    ring

/- For `h > 0`, `g` is of class `C⁴` on `(0, ∞)`, with the following derivatives. -/
private lemma gPh_derivs {K h : ℝ} (hh : 0 < h) :
    ContDiffOn ℝ 4 (gPh K h) (Ioi 0) ∧ ∀ x ∈ Ioi (0 : ℝ),
      deriv (gPh K h) x = K / h * (1 / (x + h) - 1 / x) ∧
      deriv^[2] (gPh K h) x = K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2) ∧
      deriv^[3] (gPh K h) x = K / h * (2 / (x + h) ^ 3 - 2 / (x + 0) ^ 3) ∧
      deriv^[4] (gPh K h) x = K / h * (6 / (x + 0) ^ 4 - 6 / (x + h) ^ 4) := by
  have hpos : ∀ x ∈ Ioi (0 : ℝ), 0 < x + h := fun x hx => by simp only [Set.mem_Ioi] at hx; linarith
  have hpos0 : ∀ x ∈ Ioi (0 :
      ℝ), 0 < x + 0 := fun x hx => by simp only [Set.mem_Ioi] at hx; linarith
  have d0 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (gPh K h) (K / h * (1 / (x + h) - 1 / x)) x :=
    fun x hx => hasDerivAt_gPh hh hx
  have d1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => K / h * (1 / (x + h) - 1 / x))
      (K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2)) x := by
    intro x hx
    have a1 := hasDerivAt_inv_add (hpos x hx) 1
    have a2 := hasDerivAt_inv_add (hpos0 x hx) 1
    have := (a1.sub a2).const_mul (K / h)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp)
    push_cast; ring
  have d2 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2))
      (K / h * (2 / (x + h) ^ 3 - 2 / (x + 0) ^ 3)) x := by
    intro x hx
    have a1 := hasDerivAt_inv_add (hpos0 x hx) 2
    have a2 := hasDerivAt_inv_add (hpos x hx) 2
    have := (a1.sub a2).const_mul (K / h)
    refine this.congr_deriv ?_
    push_cast; ring
  have d3 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun x => K / h * (2 / (x + h) ^ 3 - 2 / (x + 0) ^ 3))
      (K / h * (6 / (x + 0) ^ 4 - 6 / (x + h) ^ 4)) x := by
    intro x hx
    have a1 := hasDerivAt_inv_add (hpos x hx) 3
    have a2 := hasDerivAt_inv_add (hpos0 x hx) 3
    have := ((a1.const_mul 2).sub (a2.const_mul 2)).const_mul (K / h)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
      simp only [Pi.sub_apply]; ring)
    push_cast; ring
  have d4c : ContinuousOn (fun x => K / h * (6 / (x + 0) ^ 4 - 6 / (x + h) ^ 4)) (Ioi 0) := by
    refine continuousOn_const.mul (ContinuousOn.sub ?_ ?_)
    · exact continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero 4 (hpos0 x hx).ne'
    · exact continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero 4 (hpos x hx).ne'
  obtain ⟨hc, hd⟩ := contDiffOn_four_of_hasDerivAt isOpen_Ioi d0 d1 d2 d3 d4c
  exact ⟨hc, fun x hx => ⟨(d0 x hx).deriv, hd x hx⟩⟩

/- For `K, h, M > 0`, bounds for `g''(x)` and `|g'''(x)|` when `M/2 ≤ x ≤ 2M` and `h ≤ x`. -/
public lemma gPh_bounds {K h M x : ℝ} (hK : 0 < K) (hh : 0 < h) (hM : 0 < M) (hx1 : M / 2 ≤ x)
    (hx2 : x ≤ 2 * M) (hhx : h ≤ x) :
    K / (16 * M ^ 3) ≤ K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2) ∧
    K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2) ≤ 384 * (K / (16 * M ^ 3)) ∧
    |K / h * (2 / (x + h) ^ 3 - 2 / (x + 0) ^ 3)| ≤ 224 * K / M ^ 4 := by
  have hx0 : 0 < x := by linarith
  have e2 : K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2) = K * (2 * x + h) / (x ^ 2 * (x + h) ^
      2) := by
    field_simp; ring
  have e3 : K / h * (2 / (x + h) ^ 3 - 2 / (x + 0) ^ 3) =
      -(2 * K * (3 * x ^ 2 + 3 * x * h + h ^ 2) / (x ^ 3 * (x + h) ^ 3)) := by
    field_simp; ring
  rw [e2, e3, abs_neg, abs_of_pos (by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (x + h) ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    have h2 : x ^ 3 ≤ 8 * M ^ 3 := by
      have := pow_le_pow_left₀ hx0.le hx2 3; nlinarith
    calc K * (x ^ 2 * (x + h) ^ 2) ≤ K * (x ^ 2 * (4 * x ^ 2)) := by gcongr
      _ = K * 4 * x * x ^ 3 := by ring
      _ ≤ K * 4 * x * (8 * M ^ 3) := by gcongr
      _ = K * (2 * x) * (16 * M ^ 3) := by ring
      _ ≤ K * (2 * x + h) * (16 * M ^ 3) := by gcongr; linarith
  · rw [show 384 * (K / (16 * M ^ 3)) = 24 * K / M ^ 3 by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : x ^ 2 ≤ (x + h) ^ 2 := by nlinarith
    have h2 : M ^ 3 ≤ 8 * x ^ 3 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ M / 2) hx1 3; nlinarith
    calc K * (2 * x + h) * M ^ 3 ≤ K * (3 * x) * (8 * x ^ 3) := by gcongr; linarith
      _ = 24 * K * (x ^ 2 * x ^ 2) := by ring
      _ ≤ 24 * K * (x ^ 2 * (x + h) ^ 2) := by gcongr
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : x ^ 3 ≤ (x + h) ^ 3 := pow_le_pow_left₀ hx0.le (by linarith) 3
    have h2 : M ^ 4 ≤ 16 * x ^ 4 := by nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ M / 2) hx1 4]
    have h3 : 3 * x ^ 2 + 3 * x * h + h ^ 2 ≤ 7 * x ^ 2 := by nlinarith
    nlinarith [pow_pos hx0 3, mul_le_mul_of_nonneg_left h1 (pow_pos hx0 3).le, pow_pos hM 4,
      mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * K * M ^ 4),
      mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 14 * K * x ^ 2)]

/- Process B for the differenced logarithmic phase. -/
public theorem first_B : ∃ C : ℝ, 0 ≤ C ∧ ∀ {K h : ℝ} {M B : ℕ}, 0 < K → 0 < h → 1 ≤ M → M < B →
    B ≤ 2 * M → h ≤ (M : ℝ) - 1 / 2 →
    ‖∑ n ∈ Finset.Ico M B, cexp (2 * π * gPh K h n * I) -
      ∑ u ∈ Finset.Ico (-⌊K / h * (1 / ((B : ℝ) - 1 / 2 + h) - 1 / ((B : ℝ) - 1 / 2))⌋).toNat
          (-⌊K / h * (1 / ((M : ℝ) - 1 / 2 + h) - 1 / ((M : ℝ) - 1 / 2))⌋).toNat,
        cexp (2 * π * (dPhi K h u + 1 / 8) * I) /
          (Real.sqrt (K / h * (1 / (dX K h u + 0) ^ 2 - 1 / (dX K h u + h) ^ 2)) : ℂ)‖ ≤
      C * ((K / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) +
        (K / (16 * M ^ 3)) ^ (-(4 / 5 : ℝ)) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ) +
        Real.log (2 + M * (K / (16 * M ^ 3))) +
        M * (K / (16 * M ^ 3)) ^ (1 / 5 : ℝ) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ)) := by
  obtain ⟨CB, hCB⟩ := sum_exp_processB 384 (by norm_num)
  refine ⟨max CB 0, le_max_right _ _, fun {K h M B} hK hh hM hMB hB hha => ?_⟩
  have hm0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hm1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set a : ℝ := (M : ℝ) - 1 / 2 with ha
  set b : ℝ := (B : ℝ) - 1 / 2 with hb
  have hBM : (M : ℝ) + 1 ≤ B := by exact_mod_cast hMB
  have hB2 : (B : ℝ) ≤ 2 * M := by exact_mod_cast hB
  have ha0 : 0 < a := by linarith
  have hab : a < b := by linarith
  obtain ⟨hgc, hgd⟩ := gPh_derivs (K := K) hh
  obtain ⟨f, hf, hfeq⟩ := exists_contDiff_extend_Ioi (n := 4) (by linarith : (0 : ℝ) < a / 2) hgc
  have hU : ∀ x ∈ Ioi (a / 2), gPh K h =ᶠ[nhds x] f := fun x hx => (hfeq x hx).symm
  have hk : ∀ k : ℕ, ∀ x ∈ Ioi (a / 2), deriv^[k] f x = deriv^[k] (gPh K h) x := fun k x hx =>
    ((iterate_deriv_eq_of_eventuallyEq isOpen_Ioi hU k x hx).eq_of_nhds).symm
  have hval : ∀ x ∈ Ioi (a / 2), f x = gPh K h x := fun x hx => ((hU x hx).eq_of_nhds).symm
  have hI : ∀ x ∈ Icc a b, x ∈ Ioi (a / 2) := fun x hx => by
    simp only [Set.mem_Ioi]; linarith [hx.1]
  have hI0 : ∀ x ∈ Icc a b, x ∈ Ioi (0 : ℝ) := fun x hx => by
    simp only [Set.mem_Ioi]; linarith [hx.1]
  have hb2 : ∀ x ∈ Icc a b, K / (16 * M ^ 3) ≤ deriv^[2] f x ∧
      deriv^[2] f x ≤ 384 * (K / (16 * M ^ 3)) := fun x hx => by
    have hg := gPh_bounds (x := x) hK hh hm0 (by linarith [hx.1]) (by linarith [hx.2])
      (by linarith [hx.1])
    rw [hk 2 x (hI x hx), (hgd x (hI0 x hx)).2.1]; exact ⟨hg.1, hg.2.1⟩
  have hb3 : ∀ x ∈ Icc a b, |deriv^[3] f x| ≤ 224 * K / M ^ 4 := fun x hx => by
    have hg := gPh_bounds (x := x) hK hh hm0 (by linarith [hx.1]) (by linarith [hx.2])
      (by linarith [hx.1])
    rw [hk 3 x (hI x hx), (hgd x (hI0 x hx)).2.2.1]; exact hg.2.2
  have hd1 : ∀ x ∈ Ioi (a / 2), deriv f x = K / h * (1 / (x + h) - 1 / x) := fun x hx => by
    have := hk 1 x hx
    simp only [Function.iterate_one] at this
    rw [this]
    exact (hgd x (by simp only [Set.mem_Ioi] at hx ⊢; linarith)).1
  have eg : ∀ z, 0 < z → K / h * (1 / (z + h) - 1 / z) = -(K / (z * (z + h))) := fun z hz => by
    field_simp; ring
  have hg'mono : StrictMonoOn (fun x => K / h * (1 / (x + h) - 1 / x)) (Ioi 0) := by
    intro x hx y hy hxy
    simp only [Set.mem_Ioi] at hx hy
    simp only
    rw [eg x hx, eg y hy, neg_lt_neg_iff]
    apply div_lt_div_of_pos_left hK (by positivity) (by nlinarith)
  have ha2 : a ∈ Ioi (a / 2) := hI a ⟨le_rfl, hab.le⟩
  have hb2' : b ∈ Ioi (a / 2) := hI b ⟨hab.le, le_rfl⟩
  have hdual : ∀ ν : ℤ, ν ∈ Finset.Ioc ⌊deriv f a⌋ ⌊deriv f b⌋ →
      dX K h (-(ν : ℝ)) ∈ Icc a b ∧ deriv f (dX K h (-(ν : ℝ))) = ν := by
    intro ν hν
    rw [Finset.mem_Ioc] at hν
    have h1 : deriv f a < ν := Int.floor_lt.mp hν.1
    have h2 : (ν : ℝ) ≤ deriv f b := Int.le_floor.mp hν.2
    rw [hd1 a ha2] at h1
    rw [hd1 b hb2'] at h2
    have hb0 : K / h * (1 / (b + h) - 1 / b) < 0 := by
      rw [eg b (by linarith)]
      have hbp : 0 < b := by linarith
      have : 0 < K / (b * (b + h)) := div_pos hK (mul_pos hbp (by linarith))
      linarith
    have hν0 : (ν : ℝ) < 0 := lt_of_le_of_lt h2 hb0
    have hu : 0 < -(ν : ℝ) := by linarith
    have hX := dX_pos hK hh.le hu
    have hm := dX_mul hK hh.le hu
    set X := dX K h (-(ν : ℝ)) with hXdef
    have hgX : K / h * (1 / (X + h) - 1 / X) = ν := by
      rw [eg X hX, hm]; field_simp
    have hXa : a < X := by
      by_contra hc; push Not at hc
      have := hg'mono.monotoneOn hX ha0 hc
      linarith
    have hXb : X ≤ b := by
      by_contra hc; push Not at hc
      have := hg'mono (show b ∈ Ioi (0:ℝ) by simp only [Set.mem_Ioi]; linarith) hX hc
      linarith
    refine ⟨⟨hXa.le, hXb⟩, ?_⟩
    rw [hd1 X (by simp only [Set.mem_Ioi]; linarith), hgX]
  have hl₂ : 0 < K / (16 * M ^ 3) := by positivity
  have hl₃ : 0 < 224 * K / M ^ 4 := by positivity
  have hPB := hCB hab hl₂ hl₃ (hf.of_le (by norm_num)) hb2 hb3 (fun ν => dX K h (-(ν : ℝ))) hdual
  -- the original sum
  have hfa : ⌊a⌋ = (M : ℤ) - 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hfb : ⌊b⌋ = (B : ℤ) - 1 := by rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  have hsum1 : ∑ n ∈ Finset.Ioc ⌊a⌋ ⌊b⌋, cexp (2 * π * f n * I) =
      ∑ n ∈ Finset.Ico M B, cexp (2 * π * gPh K h n * I) := by
    rw [hfa, hfb]
    refine Finset.sum_bij' (fun n _ => n.toNat) (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_Ico]; omega
    · intro n hn; simp only [Finset.mem_Ico] at hn; simp only [Finset.mem_Ioc]; omega
    · intro n hn; simp only [Finset.mem_Ioc] at hn; omega
    · intro n _; simp
    · intro n hn
      simp only [Finset.mem_Ioc] at hn
      have hn' : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
        have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hn', hval n (by
        simp only [Set.mem_Ioi]
        have : (M : ℤ) ≤ n := by omega
        have : (M : ℝ) ≤ n := by exact_mod_cast this
        linarith)]
  -- the dual sum
  have hA : deriv f a = K / h * (1 / ((M : ℝ) - 1 / 2 + h) - 1 / ((M : ℝ) - 1 / 2)) := hd1 a ha2
  have hB' : deriv f b = K / h * (1 / ((B : ℝ) - 1 / 2 + h) - 1 / ((B : ℝ) - 1 / 2)) := hd1 b hb2'
  have hBneg : ⌊deriv f b⌋ ≤ -1 := by
    have : deriv f b < 0 := by
      rw [hd1 b hb2', eg b (by linarith)]
      have hbp : 0 < b := by linarith
      have : 0 < K / (b * (b + h)) := div_pos hK (mul_pos hbp (by linarith))
      linarith
    have := Int.floor_le (deriv f b)
    have : (⌊deriv f b⌋ : ℝ) < 0 := by linarith
    have : ⌊deriv f b⌋ < 0 := by exact_mod_cast this
    omega
  have hsum2 : ∑ ν ∈ Finset.Ioc ⌊deriv f a⌋ ⌊deriv f b⌋,
      cexp (2 * π * (f ((fun ν : ℤ => dX K h (-(ν : ℝ))) ν) - ν * (fun ν : ℤ => dX K h (-(ν : ℝ)))
          ν +
        1 / 8) * I) / (Real.sqrt (deriv^[2] f ((fun ν : ℤ => dX K h (-(ν : ℝ))) ν)) : ℂ) =
      ∑ u ∈ Finset.Ico (-⌊deriv f b⌋).toNat (-⌊deriv f a⌋).toNat,
        cexp (2 * π * (dPhi K h u + 1 / 8) * I) /
          (Real.sqrt (K / h * (1 / (dX K h u + 0) ^ 2 - 1 / (dX K h u + h) ^ 2)) : ℂ) := by
    refine Finset.sum_bij' (fun ν _ => (-ν).toNat) (fun u _ => -(u : ℤ)) ?_ ?_ ?_ ?_ ?_
    · intro ν hν; simp only [Finset.mem_Ioc] at hν; simp only [Finset.mem_Ico]; omega
    · intro u hu; simp only [Finset.mem_Ico] at hu; simp only [Finset.mem_Ioc]; omega
    · intro ν hν; simp only [Finset.mem_Ioc] at hν; omega
    · intro u _; simp
    · intro ν hν
      have hd := hdual ν hν
      simp only at hd ⊢
      have hνneg : ν < 0 := by simp only [Finset.mem_Ioc] at hν; omega
      have hu' : (((-ν).toNat : ℕ) : ℝ) = -(ν : ℝ) := by
        have : (((-ν).toNat : ℕ) : ℤ) = -ν := Int.toNat_of_nonneg (by omega)
        have h2 : ((((-ν).toNat : ℕ) : ℤ) : ℝ) = ((-ν : ℤ) : ℝ) := by rw [this]
        push_cast at h2; exact h2
      rw [hu']
      have hXI := hI _ hd.1
      rw [hval _ hXI, hk 2 _ hXI, (hgd _ (by simp only [Set.mem_Ioi] at hXI ⊢; linarith)).2.1]
      congr 2
      simp only [dPhi, gPh]
      push_cast; ring
  rw [hsum1, hsum2, hA, hB'] at hPB
  refine hPB.trans ?_
  have hba : b - a ≤ M := by linarith
  have hba0 : 0 ≤ b - a := by linarith
  have hlog : Real.log (2 + (b - a) * (K / (16 * M ^ 3))) ≤ Real.log (2 + M * (K / (16 * M ^ 3))) :=
    Real.log_le_log (by positivity) (by nlinarith)
  have h5 : (b - a) * (K / (16 * M ^ 3)) ^ (1 / 5 : ℝ) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ) ≤
      M * (K / (16 * M ^ 3)) ^ (1 / 5 : ℝ) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ) := by
    gcongr
  have hnn : 0 ≤ (K / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) +
      (K / (16 * M ^ 3)) ^ (-(4 / 5 : ℝ)) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ) +
      Real.log (2 + (b - a) * (K / (16 * M ^ 3))) +
      (b - a) * (K / (16 * M ^ 3)) ^ (1 / 5 : ℝ) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + (b - a) * (K / (16 * M ^ 3)) by
      have : 0 ≤ (b - a) * (K / (16 * M ^ 3)) := by positivity
      linarith)
    positivity
  calc CB * ((K / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) +
        (K / (16 * M ^ 3)) ^ (-(4 / 5 : ℝ)) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ) +
        Real.log (2 + (b - a) * (K / (16 * M ^ 3))) +
        (b - a) * (K / (16 * M ^ 3)) ^ (1 / 5 : ℝ) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ))
      ≤ max CB 0 * ((K / (16 * M ^ 3)) ^ (-(1 / 2 : ℝ)) +
        (K / (16 * M ^ 3)) ^ (-(4 / 5 : ℝ)) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ) +
        Real.log (2 + (b - a) * (K / (16 * M ^ 3))) +
        (b - a) * (K / (16 * M ^ 3)) ^ (1 / 5 : ℝ) * (224 * K / M ^ 4) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
    _ ≤ _ := by gcongr

/- The dual points of the range of `first_B` lie in `[M - 1/2, B - 1/2]`. -/
private lemma dual_point_mem {K h a b : ℝ} (hK : 0 < K) (hh : 0 < h) (ha : 0 < a) (hab : a < b)
    {u : ℕ} (hu1 : (-⌊K / h * (1 / (b + h) - 1 / b)⌋).toNat ≤ u)
    (hu2 : u < (-⌊K / h * (1 / (a + h) - 1 / a)⌋).toNat) :
    dX K h u ∈ Icc a b := by
  have eg : ∀ z, 0 < z → K / h * (1 / (z + h) - 1 / z) = -(K / (z * (z + h))) := fun z hz => by
    field_simp; ring
  have hb0 : 0 < b := by linarith
  have hgb : K / h * (1 / (b + h) - 1 / b) < 0 := by
    rw [eg b hb0]; have : 0 < K / (b * (b + h)) := div_pos hK (mul_pos hb0 (by linarith))
    linarith
  have hfl : ⌊K / h * (1 / (b + h) - 1 / b)⌋ ≤ -1 := by
    have := Int.floor_le (K / h * (1 / (b + h) - 1 / b))
    have : (⌊K / h * (1 / (b + h) - 1 / b)⌋ : ℝ) < 0 := by linarith
    have : ⌊K / h * (1 / (b + h) - 1 / b)⌋ < 0 := by exact_mod_cast this
    omega
  have hupos : 1 ≤ u := by omega
  have hu0 : (0 : ℝ) < u := by exact_mod_cast hupos
  -- the integer `-u` lies in `(⌊g'(a)⌋, ⌊g'(b)⌋]`
  have h1 : ⌊K / h * (1 / (a + h) - 1 / a)⌋ < -(u : ℤ) := by omega
  have h2 : -(u : ℤ) ≤ ⌊K / h * (1 / (b + h) - 1 / b)⌋ := by omega
  have h1' : K / h * (1 / (a + h) - 1 / a) < -(u : ℝ) := by
    have := Int.floor_lt.mp h1; push_cast at this; exact this
  have h2' : -(u : ℝ) ≤ K / h * (1 / (b + h) - 1 / b) := by
    have := Int.le_floor.mp h2; push_cast at this; exact this
  have hX := dX_pos hK hh.le hu0
  have hm := dX_mul hK hh.le hu0
  set X := dX K h u
  have hgX : K / h * (1 / (X + h) - 1 / X) = -(u : ℝ) := by
    rw [eg X hX, hm]; field_simp
  have hmono : ∀ x y : ℝ, 0 < x → x ≤ y → K / h * (1 / (x + h) - 1 / x) ≤ K / h * (1 / (y + h) - 1
      / y) := by
    intro x y hx hxy
    rw [eg x hx, eg y (by linarith), neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith)
  constructor
  · by_contra hc; push Not at hc
    have := hmono X a hX hc.le
    linarith
  · by_contra hc; push Not at hc
    have h3 : K / h * (1 / (b + h) - 1 / b) < K / h * (1 / (X + h) - 1 / X) := by
      rw [eg b hb0, eg X hX, neg_lt_neg_iff]
      exact div_lt_div_of_pos_left hK (by positivity) (by nlinarith)
    linarith

/- For `K, h > 0`, `X` and `g''` are antitone on `(0, ∞)`. -/
private lemma dX_anti {K h : ℝ} (hK : 0 < K) (hh : 0 < h) {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    dX K h v ≤ dX K h u := by
  have hv : 0 < v := by linarith
  have h1 := dX_mul hK hh.le hu
  have h2 := dX_mul hK hh.le hv
  have hXu := dX_pos hK hh.le hu
  have hXv := dX_pos hK hh.le hv
  by_contra hc; push Not at hc
  have : K / v ≤ K / u := div_le_div_of_nonneg_left hK.le hu huv
  nlinarith

private lemma gpp_anti {K h : ℝ} (hK : 0 < K) (hh : 0 < h) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    K / h * (1 / (y + 0) ^ 2 - 1 / (y + h) ^ 2) ≤ K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2) := by
  have hy : 0 < y := by linarith
  have e : ∀ z, 0 < z → K / h * (1 / (z + 0) ^ 2 - 1 / (z + h) ^ 2) =
      K * (2 * z + h) / (z ^ 2 * (z + h) ^ 2) := fun z hz => by field_simp; ring
  rw [e x hx, e y hy, div_le_div_iff₀ (by positivity) (by positivity)]
  -- `(2y + h) x² (x+h)² ≤ (2x + h) y² (y+h)²`
  have h1 : x * (x + h) ≤ y * (y + h) := by nlinarith
  have h2 : (2 * y + h) * (x * (x + h)) ≤ (2 * x + h) * (y * (y + h)) := by
    have := mul_nonneg (sub_nonneg.mpr hxy) (by positivity : 0 ≤ 2 * x * y + h * (x + y) + h ^ 2)
    nlinarith
  have h3 : 0 ≤ x * (x + h) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ K * (x * (x + h))),
    mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ K * (2 * x + h) * (y * (y + h)))]

/- Summation by parts for the dual sum of `first_B`. -/
public lemma norm_dual_sum_le {K h a b l₂ Kp : ℝ} (hK : 0 < K) (hh : 0 < h) (ha : 0 < a)
    (hab : a < b) (hl₂ : 0 < l₂)
    (hG : ∀ x ∈ Icc a b, l₂ ≤ K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2))
    (hKp : ∀ U : ℕ, (-⌊K / h * (1 / (b + h) - 1 / b)⌋).toNat ≤ U →
      U ≤ (-⌊K / h * (1 / (a + h) - 1 / a)⌋).toNat →
      ‖∑ u ∈ Finset.Ico (-⌊K / h * (1 / (b + h) - 1 / b)⌋).toNat U, cexp (2 * π * dPhi K h u * I)‖ ≤
        Kp) :
    ‖∑ u ∈ Finset.Ico (-⌊K / h * (1 / (b + h) - 1 / b)⌋).toNat
        (-⌊K / h * (1 / (a + h) - 1 / a)⌋).toNat,
      cexp (2 * π * (dPhi K h u + 1 / 8) * I) /
        (Real.sqrt (K / h * (1 / (dX K h u + 0) ^ 2 - 1 / (dX K h u + h) ^ 2)) : ℂ)‖ ≤
      (l₂ ^ (-(1 / 2 : ℝ)) + l₂ ^ (-(1 / 2 : ℝ))) * Kp := by
  set U₁ := (-⌊K / h * (1 / (b + h) - 1 / b)⌋).toNat with hU₁
  set U₂ := (-⌊K / h * (1 / (a + h) - 1 / a)⌋).toNat with hU₂
  set G : ℝ → ℝ := fun x => K / h * (1 / (x + 0) ^ 2 - 1 / (x + h) ^ 2) with hGdef
  set w : ℕ → ℝ := fun u => 1 / Real.sqrt (G (dX K h u)) with hw
  have hmem : ∀ u, U₁ ≤ u → u < U₂ → dX K h u ∈ Icc a b := fun u h1 h2 =>
    dual_point_mem hK hh ha hab h1 h2
  have hwb : ∀ u, U₁ ≤ u → u < U₂ → 0 ≤ w u ∧ w u ≤ l₂ ^ (-(1 / 2 : ℝ)) := by
    intro u h1 h2
    have hX := hmem u h1 h2
    have hGX := hG _ hX
    refine ⟨by simp only [hw]; positivity, ?_⟩
    simp only [hw]
    rw [Real.rpow_neg hl₂.le, ← Real.sqrt_eq_rpow, one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr hl₂) (Real.sqrt_le_sqrt hGX)
  have hwanti : ∀ u v, U₁ ≤ u → u ≤ v → v < U₂ → w v ≤ w u := by
    intro u v h1 huv h2
    have hXu := hmem u h1 (by omega)
    have hXv := hmem v (by omega) h2
    have hupos : (0 : ℝ) < u := by
      have : 1 ≤ U₁ := by
        have eg : K / h * (1 / (b + h) - 1 / b) < 0 := by
          have hb0 : 0 < b := by linarith
          have e : K / h * (1 / (b + h) - 1 / b) = -(K / (b * (b + h))) := by field_simp; ring
          rw [e]; have : 0 < K / (b * (b + h)) := div_pos hK (mul_pos hb0 (by linarith)); linarith
        have := Int.floor_le (K / h * (1 / (b + h) - 1 / b))
        have : (⌊K / h * (1 / (b + h) - 1 / b)⌋ : ℝ) < 0 := by linarith
        have : ⌊K / h * (1 / (b + h) - 1 / b)⌋ < 0 := by exact_mod_cast this
        omega
      exact_mod_cast (show 0 < u by omega)
    have hXX := dX_anti hK hh hupos (show (u : ℝ) ≤ v by exact_mod_cast huv)
    have hXv0 : 0 < dX K h v := by linarith [hXv.1]
    have hGG := gpp_anti hK hh hXv0 hXX
    simp only [hw, hGdef]
    have hp : 0 < K / h * (1 / (dX K h u + 0) ^ 2 - 1 / (dX K h u + h) ^ 2) :=
      lt_of_lt_of_le hl₂ (hG _ hXu)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp) (Real.sqrt_le_sqrt hGG)
  -- factor out `e(1/8)` and reindex
  have he : ∑ u ∈ Finset.Ico U₁ U₂, cexp (2 * π * (dPhi K h u + 1 / 8) * I) /
      (Real.sqrt (G (dX K h u)) : ℂ) =
      cexp (2 * π * (1 / 8 : ℝ) * I) * ∑ j ∈ Finset.range (U₂ - U₁),
        ((w (U₁ + j) : ℝ) : ℂ) * cexp (2 * π * dPhi K h ((U₁ + j : ℕ) : ℝ) * I) := by
    rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hw]
    rw [div_eq_mul_inv, show (((1 / Real.sqrt (G (dX K h ((U₁ + j : ℕ) : ℝ))) : ℝ)) : ℂ) =
      ((Real.sqrt (G (dX K h ((U₁ + j : ℕ) : ℝ))) : ℝ) : ℂ)⁻¹ by push_cast; ring]
    rw [show (2 * π * ((dPhi K h ((U₁ + j : ℕ) : ℝ) : ℂ) + 1 / 8) * I) =
      2 * π * ((1 / 8 : ℝ) : ℂ) * I + 2 * π * (dPhi K h ((U₁ + j : ℕ) : ℝ) :
          ℂ) * I by push_cast; ring,
      Complex.exp_add]
    ring
  show ‖∑ u ∈ Finset.Ico U₁ U₂, cexp (2 * π * (dPhi K h u + 1 / 8) * I) /
      (Real.sqrt (G (dX K h u)) : ℂ)‖ ≤ _
  rw [he, norm_mul, show (2 * π * ((1 / 8 : ℝ) : ℂ) * I) = ((2 * π * (1 / 8) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine norm_sum_mul_le (fun j => w (U₁ + j)) _ (by positivity)
    (fun j hj => by rw [abs_of_nonneg (hwb _ (by omega) (by omega)).1]; exact (hwb _ (by omega) (by
        omega)).2)
    ?_ ?_
  · rcases Nat.eq_zero_or_pos (U₂ - U₁) with h0 | h0
    · rw [h0]; simp; positivity
    have htel : ∑ j ∈ Finset.range (U₂ - U₁ - 1), |w (U₁ + (j + 1)) - w (U₁ + j)| =
        w (U₁ + 0) - w (U₁ + (U₂ - U₁ - 1)) := by
      have : ∀ j ∈ Finset.range (U₂ - U₁ - 1), |w (U₁ + (j + 1)) - w (U₁ + j)| =
          w (U₁ + j) - w (U₁ + (j + 1)) := by
        intro j hj
        rw [Finset.mem_range] at hj
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hwanti _ _ (by omega) (by omega) (by
            omega)))]
      rw [Finset.sum_congr rfl this, Finset.sum_range_sub' (fun j => w (U₁ + j))]
    rw [htel]
    have := (hwb (U₁ + 0) (by omega) (by omega)).2
    have := (hwb (U₁ + (U₂ - U₁ - 1)) (by omega) (by omega)).1
    linarith
  · intro n hn
    have hgab : K / h * (1 / (a + h) - 1 / a) ≤ K / h * (1 / (b + h) - 1 / b) := by
      have e : ∀ z, 0 < z → K / h * (1 / (z + h) - 1 / z) = -(K / (z * (z + h))) := fun z hz => by
        field_simp; ring
      rw [e a ha, e b (by linarith), neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hK.le (by positivity) (by nlinarith)
    have hU12 : U₁ ≤ U₂ := by
      have := Int.floor_mono hgab
      simp only [hU₁, hU₂]; omega
    have := hKp (U₁ + n) (by omega) (by omega)
    rw [Finset.sum_Ico_eq_sum_range, show U₁ + n - U₁ = n by omega] at this
    simpa using this

end MetaMathlibExt.ZetaTwelfthMomentFiveSevenths.Internal
