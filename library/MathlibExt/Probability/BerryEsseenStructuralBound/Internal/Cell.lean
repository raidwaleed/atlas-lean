/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BerryEsseenConstantXiaoLi2026UnverifiedUpperBoundHolds
import MathlibExt.Probability.BerryEsseenStructuralBound.Internal.CharFun
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The structural Berry–Esseen bound on a rectangle

For a standardized law with third absolute moment `β` and a positive integer `n`, put `H = β + 1`
and `a = H / √n`. The Boolean function `cellCheck` takes a cell, that is a rectangle of pairs
`(a, H)` which may be unbounded in `H`, and a table of 800 rows for the characteristic function. If
it returns `true`, then for every law and every `n` whose pair `(a, H)` lies in the cell, the
distribution function of the normalized sum differs from that of the standard normal law by at most
`0.34445 * (β + 0.489) / √n` (`cellCheck_sound`).
-/

public section

open Real Set MeasureTheory ProbabilityTheory BerryEsseenModel
open BerryEsseenWanted.UpperBound4395.Internal

namespace BerryEsseenWanted.StructuralBound.Internal

variable {μ : Measure ℝ}

/-! ### The modulus on a row of the grid -/

/- An upper bound, in units of `1 / S0`, for `exp (-(v + v ^ 2 / h) * num / den)`, where `v` is the
majorant value of the row `w` and `h = h2 / 10 ^ 8`. For `h2 = 0` the quadratic term is left out. -/
@[expose] def modulusUp (h2 num den : ℕ) (_s : ℕ) (w : Row) : ℕ :=
  force (Nat.add w.2.2.1 (Nat.div (Nat.mul (Nat.mul w.2.2.1 w.2.2.1) 100000000) (Nat.mul h2 S0)))
    fun v => expU (Nat.div (Nat.mul v num) den)

private lemma pow_le_modulusUp {N : ℕ} {ws : List Row} (hW : RowsOK N ws)
    (h0 : ∀ i < N, (rw' ws i).2.1 = 0) (h : IsStandardizedLaw μ) {i m h2 num den : ℕ} (hi : i < N)
    {t : ℝ} (ht : t ∈ Ioo ((i : ℝ) / N) ((i + 1 : ℝ) / N))
    (hh2 : 100000000 / (h2 : ℝ) ≤ 1 / (thirdMoment μ + 1) ^ 2)
    (hnd : (num : ℝ) / den ≤ m / (thirdMoment μ + 1) ^ 2) (s : ℕ) :
    ‖charFun μ (123 / 20 * t / (thirdMoment μ + 1))‖ ^ m ≤
      (modulusUp h2 num den s (rw' ws i) : ℕ) / S0 := by
  have hS := S0R_pos
  have hH0 : 0 < thirdMoment μ + 1 := by linarith [thirdMoment_nonnegative μ]
  have h1 := hW.m i hi μ h t ht.1.le ht.2.le
  rw [h0 i hi, Nat.cast_zero, zero_div, add_zero] at h1
  have e : modulusUp h2 num den s (rw' ws i) = expU (((rw' ws i).2.2.1 +
      (rw' ws i).2.2.1 * (rw' ws i).2.2.1 * 100000000 / (h2 * S0)) * num / den) := by
    unfold modulusUp; rw [force_eq]; rfl
  rw [e]
  generalize (rw' ws i).2.2.1 = V at h1 ⊢
  refine (pow_le_exp_neg (norm_nonneg _) (v := (V : ℝ) / S0 / (thirdMoment μ + 1) ^ 2)
    (by positivity) (h1.trans (le_of_eq (by ring))) m).trans (expU_ub ?_)
  have h3 : ((V * V * 100000000 / (h2 * S0) : ℕ) : ℝ) ≤
      V * (V / S0 / (thirdMoment μ + 1) ^ 2) := by
    refine Nat.cast_div_le.trans ?_
    push_cast
    calc (V : ℝ) * V * 100000000 / (h2 * S0) = V * (V / S0) * (100000000 / h2) := by ring
      _ ≤ V * (V / S0) * (1 / (thirdMoment μ + 1) ^ 2) := by gcongr
      _ = _ := by ring
  have h4 : (((V + V * V * 100000000 / (h2 * S0)) * num / den : ℕ) : ℝ) ≤ _ := Nat.cast_div_le
  push_cast at h4
  rw [div_le_iff₀ hS]
  refine h4.trans ?_
  calc ((V : ℝ) + ((V * V * 100000000 / (h2 * S0) : ℕ) : ℝ)) * num / den
      = (V + ((V * V * 100000000 / (h2 * S0) : ℕ) : ℝ)) * (num / den) := by ring
    _ ≤ (V + V * (V / S0 / (thirdMoment μ + 1) ^ 2)) * (m / (thirdMoment μ + 1) ^ 2) := by gcongr
    _ = _ := by field_simp

/-! ### The sums of a cell -/

/- The two sweeps over the grid for all `a` with `al ≤ 10⁴ a ≤ ah`. The frequencies go up to
`T = 123 / 20 / a`, the cut-off between the sweeps is `k / 800 * T`. The continuation `K` gets upper
bounds for the two sums of the difference with the Gaussian, and one for all other terms after
division by `a`. -/
@[expose] def cellSums (mv qv : ℕ → Row → ℕ) (ws : List Row) (al ah k : ℕ)
    (K : ℕ → ℕ → ℕ → Bool) : Bool :=
  force (2 * (20 * 800) ^ 2 * (al * al)) fun dl =>
  force (2 * (20 * 800) ^ 2 * (ah * ah)) fun dh =>
  force (123 ^ 2 * 10 ^ 8) fun c =>
  let t := runA nxE mv (c * S0 / dh) (c * S0 / dl) (123 ^ 3 * 10 ^ 12) (3 * (20 * 800) ^ 3 * al ^ 3)
    (123 ^ 5 * 10 ^ 20) (5 * (20 * 800) ^ 5 * al ^ 5) (ws.take k)
  force t.g fun g => force t.P2 fun P2 =>
  force (loopB nxE qv (ws.drop k) 0 0) fun S3 =>
  force ((P2 / 2 + 1 + S3) / 800 + 1 + (c * (k * S0) / (6 * 800 * dl) + 1) +
    tlU g (c * (k * k)) dh) fun tot =>
  force (t.Z0 / 800 + 1) fun z0 => force (t.Z2 / 800 + 1) fun z2 =>
  force (10000 * tot / al + 1) fun A => K z0 z2 A

private lemma cellSums_sound {ws : List Row} (hW : RowsOK 800 ws) (h : IsStandardizedLaw μ)
    (n : ℕ+) {al ah k : ℕ} (hal : 0 < al) (hk1 : 1 ≤ k) (hk2 : k ≤ 400) {r a α γ : ℝ}
    (hrd : r = √(n.1 : ℝ)) (ha : a = (thirdMoment μ + 1) / r)
    (ha1 : (al : ℝ) / 10000 ≤ a) (ha2 : a ≤ (ah : ℝ) / 10000)
    (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hQ : ∀ s, 0 < s → ‖Qf μ s‖ ≤ s * (α + γ * (s * r) ^ 2))
    {mv qv : ℕ → Row → ℕ}
    (hmv : ∀ s, ∀ i : ℕ, i < 800 →
      ∀ t ∈ Ioo ((i : ℝ) / ((800 : ℕ) : ℝ)) ((i + 1 : ℝ) / ((800 : ℕ) : ℝ)),
        ‖charFun μ (123 / 20 * t / (thirdMoment μ + 1))‖ ^ (n.1 - 1) ≤ (mv s (rw' ws i) : ℝ) / S0)
    (hqv : ∀ s, ∀ i : ℕ, i < 800 →
      ∀ t ∈ Ioo ((i : ℝ) / ((800 : ℕ) : ℝ)) ((i + 1 : ℝ) / ((800 : ℕ) : ℝ)),
        ‖charFun μ (123 / 20 * t / (thirdMoment μ + 1))‖ ^ n.1 ≤ (qv s (rw' ws i) : ℝ) / S0)
    {K : ℕ → ℕ → ℕ → Bool} (hc : cellSums mv qv ws al ah k K = true) :
    ∃ z0 z2 A : ℕ, K z0 z2 A = true ∧ ∀ x : ℝ, |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      1 / r * (α * ((z0 : ℝ) / S0) + γ * ((z2 : ℝ) / S0)) + a * ((A : ℝ) / S0) := by
  have hS := S0R_pos
  have hH0 : 0 < thirdMoment μ + 1 := by linarith [thirdMoment_nonnegative μ]
  have hr : 0 < r := by rw [hrd]; exact Real.sqrt_pos.2 (by exact_mod_cast n.2)
  have ha0 : 0 < a := by rw [ha]; positivity
  have hal0 : (0 : ℝ) < al := by exact_mod_cast hal
  have hah0 : (0 : ℝ) < ah := by linarith [ha0.trans_le ha2]
  have hah : 0 < ah := by exact_mod_cast hah0
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hlen : (ws.take k).length = k := by rw [List.length_take, hW.len]; omega
  -- the upper end of the frequencies, for `a` and for the two ends of the cell
  obtain ⟨T, hT⟩ : ∃ T, T = 123 / 20 / a := ⟨_, rfl⟩
  obtain ⟨Th, hTh⟩ : ∃ T, T = 123 / 20 / ((ah : ℝ) / 10000) := ⟨_, rfl⟩
  obtain ⟨Tl, hTl⟩ : ∃ T, T = 123 / 20 / ((al : ℝ) / 10000) := ⟨_, rfl⟩
  have hTh0 : 0 < Th := by rw [hTh]; positivity
  have hThT : Th ≤ T := by rw [hT, hTh]; gcongr
  have hTTl : T ≤ Tl := by rw [hT, hTl]; gcongr
  have hT0 : 0 < T := hTh0.trans_le hThT
  have hTl0 : 0 < Tl := hT0.trans_le hTTl
  have harg : ∀ t : ℝ, T * t / r = 123 / 20 * t / (thirdMoment μ + 1) := fun t => by
    rw [hT, ha]; field_simp
  -- names for the numbers of the evaluator
  unfold cellSums at hc
  simp only [force_eq] at hc
  rw [runA_eq] at hc
  obtain ⟨zh, hzh⟩ : ∃ z, z = 123 ^ 2 * 10 ^ 8 * S0 / (2 * (20 * 800) ^ 2 * (ah * ah)) := ⟨_, rfl⟩
  obtain ⟨zl, hzl⟩ : ∃ z, z = 123 ^ 2 * 10 ^ 8 * S0 / (2 * (20 * 800) ^ 2 * (al * al)) := ⟨_, rfl⟩
  rw [← hzh, ← hzl] at hc
  obtain ⟨P, hPd⟩ : ∃ P : Par, P = ⟨ex zh, ex zl, mu (ex zh) (ex zh), mu (ex zl) (ex zl),
    123 ^ 3 * 10 ^ 12, 3 * (20 * 800) ^ 3 * al ^ 3, 123 ^ 5 * 10 ^ 20,
    5 * (20 * 800) ^ 5 * al ^ 5⟩ := ⟨_, rfl⟩
  rw [← hPd] at hc
  obtain ⟨t, htd⟩ : ∃ t, t = stA nxE mv P (ws.take k) S0 k := ⟨_, rfl⟩
  rw [← htd] at hc
  obtain ⟨S3, hS3⟩ : ∃ q, q = loopB nxE qv (ws.drop k) 0 0 := ⟨_, rfl⟩
  rw [← hS3] at hc
  refine ⟨_, _, _, hc, fun x => ?_⟩
  have hP : ParOK P (Th ^ 2 / (2 * ((800 : ℕ) : ℝ) ^ 2)) (Tl ^ 2 / (2 * ((800 : ℕ) : ℝ) ^ 2))
      (Tl ^ 3 / (3 * ((800 : ℕ) : ℝ) ^ 3)) (Tl ^ 5 / (5 * ((800 : ℕ) : ℝ) ^ 5)) := by
    rw [hPd, hTh, hTl]
    refine parOK_of ?_ ?_ (le_of_eq ?_) (le_of_eq ?_) (by positivity) (by positivity)
    · rw [hzh]; refine floor_scaled ?_
      push_cast; field_simp; norm_num
    · rw [hzl]; refine floor_scaled ?_
      push_cast; field_simp; norm_num
    · push_cast; field_simp; norm_num
    · push_cast; field_simp; norm_num
  have hM := run_sound (nx := nxE) (mv := mv) (qv := qv) (s0 := S0) hW (by norm_num) hk1 (by omega)
    h n hrd hTh0 hThT hTTl hα hγ
    (fun u hu => by
      have hu0 := hu.1
      refine (hQ _ (by positivity)).trans (le_of_eq ?_)
      field_simp)
    hP (by gcongr) (by gcongr)
    (fun i hi u hu => by
      rw [harg]; unfold mA; rw [rw'_take hi]; exact hmv _ i (by omega) u hu)
    (fun j => if j = 0 then t.s else 0) (by rw [htd]; simp) (fun i _ => by simp [nxE])
    (fun i hi u hu => by rw [harg]; exact hqv _ (k + i) (by omega) u hu) x
  have hS3' : loopB nxE qv (ws.drop k) t.s 0 = S3 := by
    rw [hS3]
    cases ws.drop k with
    | nil => rfl
    | cons w' ws' => simp only [loopB, force_eq]; rfl
  simp only at hM
  rw [← htd, hS3'] at hM
  refine hM.trans ?_
  -- round the outputs up
  have hz : ∀ z : ℕ, (z : ℝ) / S0 / ((800 : ℕ) : ℝ) ≤ ((z / 800 + 1 : ℕ) : ℝ) / S0 := fun z =>
    ceil_scaled (by norm_num) (le_of_eq (by field_simp))
  have hg := ceil_scaled (a := 123 ^ 2 * 10 ^ 8 * (k * S0))
    (b := 6 * 800 * (2 * (20 * 800) ^ 2 * (al * al))) (by positivity)
    (y := (k : ℝ) * Tl ^ 2 / (12 * ((800 : ℕ) : ℝ) ^ 3)) (le_of_eq (by
      rw [hTl]; push_cast; field_simp; norm_num))
  have hr0 : 0 ≤ rT ((Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) := by unfold rT; positivity
  have htl : 1 / π * (exp (-(Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) *
      rT ((Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) / 2) ≤
        (tlU t.g (123 ^ 2 * 10 ^ 8 * (k * k)) (2 * (20 * 800) ^ 2 * (ah * ah)) : ℝ) / S0 := by
    refine tlU_ub (by positivity) (by positivity) ?_ (exp_pos _).le ?_
    · rw [hTh]; push_cast; field_simp; norm_num
    · have := (invA (nx := nxE) (mv := mv) (ws := ws.take k) (s0 := S0) hP k hlen.ge).hg
      rw [← htd] at this
      refine le_trans (le_of_eq ?_) this
      congr 1; push_cast; field_simp
  have htot := tot_ub (P2 := t.P2) (S3 := S3) (N := 800) (by norm_num) hg htl
  generalize (t.P2 / 2 + 1 + S3) / 800 + 1 + _ + _ = tot at htot ⊢
  have hTr : Tl / T = a / ((al : ℝ) / 10000) := by rw [hTl, hT]; field_simp
  have hTr1 : 1 ≤ Tl / T := by rw [le_div_iff₀ hT0]; linarith
  have hA : Tl / T * ((tot : ℝ) / S0) ≤ a * (((10000 * tot / al + 1 : ℕ) : ℝ) / S0) := by
    rw [hTr, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (ceil_scaled hal (le_of_eq ?_)) ha0.le
    push_cast; field_simp
  have h9 := mul_le_mul_of_nonneg_right hTr1 (by positivity :
    0 ≤ (S3 : ℝ) / S0 / ((800 : ℕ) : ℝ) +
      1 / π * (exp (-(Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) *
        rT ((Th * ((k : ℝ) / ((800 : ℕ) : ℝ))) ^ 2 / 2) / 2))
  have h10 := mul_le_mul_of_nonneg_left htot (by positivity : 0 ≤ Tl / T)
  have h11 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hz t.Z0) hα)
    (mul_le_mul_of_nonneg_left (hz t.Z2) hγ)) (by positivity : 0 ≤ 1 / r)
  linarith only [h9, h10, h11, hA]

/-! ### The check of a cell -/

/- The check of the cell of all `(a, H)` with `al ≤ 10⁴ a ≤ ah` and `Hl ≤ 10⁴ H ≤ Hh`, where
`Hh = 0` stands for no upper bound on `H`. With `a / H` replaced by its upper bound `ah / Hl`, the
estimate is affine in the third moment. The two comparisons say that its slope is at most `0.34445`
and that it holds at the lower end of `H`. -/
@[expose] def cellCheck (ws : List Row) (al ah Hl Hh k : ℕ) : Bool :=
  Nat.ble 1 k && Nat.ble k 400 &&
  force (Hh * Hh) fun h2 => force (100000000 * (Hl * Hl - ah * ah)) fun num =>
  force (ah * ah * (Hl * Hl)) fun den => force (ah * ah) fun ah2 =>
  cellSums (modulusUp h2 num den) (modulusUp h2 100000000 ah2) ws al ah k fun z0 z2 A =>
    Nat.ble (50000 * z0 + 100000 * A) (34445 * S0) &&
    Nat.ble (2 * (Hl * Hl) * (Hl - 10000) * z0 + 10000 * (ah * ah) * z2 + 4 * (Hl * Hl * Hl) * A)
      (4 * (Hl * Hl) * (344450000000 * (Hl - 5110)))

private lemma close_cell {β a H z0 z2 A : ℝ} {ah Hl : ℕ} (hHl : 10000 ≤ Hl) (hH : H = β + 1)
    (hH1 : (Hl : ℝ) / 10000 ≤ H) (ha0 : 0 ≤ a) (ha2 : a ≤ (ah : ℝ) / 10000) (hz2 : 0 ≤ z2)
    (c1 : 50000 * z0 + 100000 * A ≤ 34445)
    (c2 : 2 * (Hl * Hl : ℝ) * (Hl - 10000) * z0 + 10000 * (ah * ah : ℝ) * z2 +
      4 * (Hl * Hl * Hl : ℝ) * A ≤ 4 * (Hl * Hl : ℝ) * (34445 / 100000 * (Hl - 5110))) :
    β / 2 * z0 + (a / H) ^ 2 / 4 * z2 + H * A ≤ 34445 / 100000 * (β + 489 / 1000) := by
  have hl : (0 : ℝ) < Hl := by exact_mod_cast (by omega : 0 < Hl)
  have h1 : a / H ≤ ah / Hl := by
    have : a / H ≤ ((ah : ℝ) / 10000) / ((Hl : ℝ) / 10000) := by gcongr
    refine this.trans (le_of_eq ?_); field_simp
  have h2 : (a / H) ^ 2 / 4 * z2 ≤ ((ah : ℝ) / Hl) ^ 2 / 4 * z2 := by
    have : 0 ≤ a / H := div_nonneg ha0 ((by positivity : (0 : ℝ) ≤ Hl / 10000).trans hH1)
    gcongr
  have h3 : (Hl / 10000 - 1) / 2 * z0 + ((ah : ℝ) / Hl) ^ 2 / 4 * z2 + Hl / 10000 * A ≤
      34445 / 100000 * (Hl / 10000 - 1 + 489 / 1000) := by
    have h4 := div_le_div_of_nonneg_right c2 (by positivity : (0 : ℝ) ≤ 40000 * Hl ^ 2)
    refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq ?_)) <;> field_simp <;> ring
  have h5 := mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 hH1)
  subst hH
  linarith

lemma cellCheck_sound {ws : List Row} (hW : RowsOK 800 ws) (h0 : ∀ i < 800, (rw' ws i).2.1 = 0)
    (h : IsStandardizedLaw μ) (n : ℕ+) {al ah Hl Hh k : ℕ} (hal : 0 < al) (hHl : 10000 ≤ Hl)
    (hc : cellCheck ws al ah Hl Hh k = true)
    (ha1 : (al : ℝ) / 10000 ≤ (thirdMoment μ + 1) / √(n.1 : ℝ))
    (ha2 : (thirdMoment μ + 1) / √(n.1 : ℝ) ≤ (ah : ℝ) / 10000)
    (hH1 : (Hl : ℝ) / 10000 ≤ thirdMoment μ + 1)
    (hH2 : Hh = 0 ∨ thirdMoment μ + 1 ≤ (Hh : ℝ) / 10000) (x : ℝ) :
    |cdf (normalizedLaw μ n) x - normalCDF x| ≤
      34445 / 100000 * (thirdMoment μ + 489 / 1000) / √(n.1 : ℝ) := by
  have hS := S0R_pos
  have hb := thirdMoment_nonnegative μ
  have hn' : (0 : ℝ) < n.1 := by exact_mod_cast n.2
  have hr := Real.sqrt_pos.2 hn'
  have hr2 : √(n.1 : ℝ) ^ 2 = n.1 := Real.sq_sqrt hn'.le
  have hl0 : (0 : ℝ) < Hl := by exact_mod_cast (by omega : 0 < Hl)
  have ha0 : 0 < (thirdMoment μ + 1) / √(n.1 : ℝ) := by positivity
  have hah0 : (0 : ℝ) < ah := by linarith [ha0.trans_le ha2]
  -- the factors `n / H ^ 2`, `1 / H ^ 2` and `(n - 1) / H ^ 2` of the exponents
  have hR : 100000000 / ((ah * ah : ℕ) : ℝ) ≤ n.1 / (thirdMoment μ + 1) ^ 2 := by
    have h1 := pow_le_pow_left₀ ha0.le ha2 2
    rw [div_pow, div_pow, hr2, div_le_div_iff₀ hn' (by norm_num)] at h1
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hL : 1 / (thirdMoment μ + 1) ^ 2 ≤ 100000000 / ((Hl * Hl : ℕ) : ℝ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hH1 2
    rw [div_pow, div_le_iff₀ (by norm_num)] at h1
    push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hU : 100000000 / ((Hh * Hh : ℕ) : ℝ) ≤ 1 / (thirdMoment μ + 1) ^ 2 := by
    rcases hH2 with rfl | hH2
    · rw [Nat.mul_zero, Nat.cast_zero, div_zero]; positivity
    · have h1 := pow_le_pow_left₀ (by positivity) hH2 2
      have h2 : (0 : ℝ) < Hh := by linarith
      rw [div_pow, le_div_iff₀ (by norm_num)] at h1
      push_cast; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
  have hN : ((100000000 * (Hl * Hl - ah * ah) : ℕ) : ℝ) / ((ah * ah * (Hl * Hl) : ℕ) : ℝ) ≤
      ((n.1 - 1 : ℕ) : ℝ) / (thirdMoment μ + 1) ^ 2 := by
    rcases le_total (ah * ah) (Hl * Hl) with hle | hle
    · rw [Nat.cast_sub n.2, Nat.cast_one, sub_div]
      refine le_trans (le_of_eq ?_) (sub_le_sub hR hL)
      push_cast [Nat.cast_sub hle]; field_simp
    · rw [Nat.sub_eq_zero_of_le hle, mul_zero, Nat.cast_zero, zero_div]; positivity
  unfold cellCheck at hc
  simp only [force_eq, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, hc⟩ := hc
  obtain ⟨z0, z2, A, hK, hD⟩ := cellSums_sound hW h n hal (Nat.le_of_ble_eq_true c1)
    (Nat.le_of_ble_eq_true c2) rfl rfl ha1 ha2 (α := thirdMoment μ / 2) (γ := 1 / (4 * n.1))
    (by positivity) (by positivity) (fun s hs => (norm_Qf_le h hs).trans (le_of_eq (by
      rw [mul_pow, hr2]; field_simp)))
    (fun s i hi t ht => pow_le_modulusUp hW h0 h hi ht hU hN s)
    (fun s i hi t ht => pow_le_modulusUp hW h0 h hi ht hU hR s) hc
  rw [Bool.and_eq_true] at hK
  have k1 : ((50000 * z0 + 100000 * A : ℕ) : ℝ) ≤ ((34445 * S0 : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.le_of_ble_eq_true hK.1)
  have k2 := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true hK.2)
  push_cast [Nat.cast_sub hHl, Nat.cast_sub (by omega : 5110 ≤ Hl)] at k1 k2
  have hfin := close_cell (β := thirdMoment μ) (a := (thirdMoment μ + 1) / √(n.1 : ℝ))
    (H := thirdMoment μ + 1) (z0 := z0 / S0) (z2 := z2 / S0) (A := A / S0) hHl rfl hH1 ha0.le ha2
    (by positivity) (by
      have := div_le_div_of_nonneg_right k1 hS.le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> field_simp)
    (by
      have := div_le_div_of_nonneg_right k2 hS.le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · field_simp
      · rw [S0_real]; ring)
  refine (hD x).trans ?_
  rw [le_div_iff₀ hr]
  refine le_trans (le_of_eq ?_) hfin
  rw [div_right_comm (thirdMoment μ + 1), div_self (by positivity), div_pow, hr2]
  field_simp

end BerryEsseenWanted.StructuralBound.Internal
