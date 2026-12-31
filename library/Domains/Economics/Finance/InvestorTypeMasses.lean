/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.Finance.OverTheCounterSearch
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import MathlibExt.Analysis.ODE.ScalarAutonomous
import MathlibExt.Analysis.ODE.ScalarLinearIntegratingFactor

/-! # Long-run investor masses in an over-the-counter market

The vector coordinates are high owners, high nonowners, low owners and low nonowners.
All initial value problems and uniqueness statements concern only nonnegative times.
-/

open Set Filter Topology Real MathlibExt.Analysis.ODE

namespace Domains.Economics.Finance.OverTheCounterSearch

open InvestorType

noncomputable section

local notation "State" => Fin 4 → ℝ
local notation "J" => Ici (0 : ℝ)

private def valid (s : ℝ) (x : State) : Prop :=
  (∀ i, x i ∈ Icc 0 1) ∧ x 0 + x 1 + x 2 + x 3 = 1 ∧ x 0 + x 2 = s

private def drift (l r u d : ℝ) (x : State) : State :=
  let a := 2 * l * x 1 * x 2 + r * min (x 2) (x 1)
  ![a + u * x 2 - d * x 0, -a + u * x 3 - d * x 1,
    -a - u * x 2 + d * x 0, a - u * x 3 + d * x 1]

private def solution (s l r u d : ℝ) (m : ℝ → State) : Prop :=
  ∀ t ∈ J, valid s (m t) ∧ HasDerivWithinAt m (drift l r u d (m t)) J t

private def lowMass (m : ℝ → State) (t : ℝ) := m t 2 + m t 3
private def recover (s w x : ℝ) : State := ![s - x, 1 - s - w + x, x, w - x]
private def coeff (s l r u d w : ℝ) := u + d + r + 2 * l * (1 - s - w)
private def inflow (s r d w : ℝ) := d * s + r * max 0 (s + w - 1)
private def rate (s l r u d w z : ℝ) :=
  inflow s r d w - coeff s l r u d w * z - 2 * l * z ^ 2
private def root (s l r u d w : ℝ) :=
  (√((coeff s l r u d w) ^ 2 + 8 * l * inflow s r d w) - coeff s l r u d w) / (4 * l)

variable {s l r u d : ℝ} {m : ℝ → State}

private lemma drift_lip (l r u d : ℝ) : LocallyLipschitz (drift l r u d) := by
  let F := fun p : (Fin 4 → ℝ) × ℝ =>
    let a := 2 * l * p.1 1 * p.1 2 + r * p.2
    ![a + u * p.1 2 - d * p.1 0, -a + u * p.1 3 - d * p.1 1,
      -a - u * p.1 2 + d * p.1 0, a - u * p.1 3 + d * p.1 1]
  let H := fun x : State => (x, min (x 2) (x 1))
  have he (i : Fin 4) : LipschitzWith 1 (fun x : State => x i) :=
    LipschitzWith.of_dist_le_mul fun x y => by simpa using dist_le_pi_dist x y i
  have hH : LocallyLipschitz H :=
    (LipschitzWith.id (α := Fin 4 → ℝ)).locallyLipschitz.prodMk
      ((he 2).min (he 1)).locallyLipschitz
  have hF : ContDiff ℝ 1 F := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> dsimp [F] <;> fun_prop
  rw [show drift l r u d = F ∘ H by rfl]
  exact hF.locallyLipschitz.comp hH

private lemma drift_sum (l r u d : ℝ) (x : State) : ∑ i, drift l r u d x i = 0 := by
  rw [Fin.sum_univ_four]
  simp [drift]
  ring

-- On a face the only surviving trade flow is inward. Switching also points inward.
private lemma drift_face (hl : 0 < l) (hr : 0 < r) (hu : 0 < u) (hd : 0 < d)
    {x : State} (hx : ∀ i, 0 ≤ x i) (i : Fin 4) (hi : x i = 0) :
    0 ≤ drift l r u d x i := by
  have ha : 0 ≤ 2 * l * x 1 * x 2 + r * min (x 2) (x 1) :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (hx 1)) (hx 2))
      (mul_nonneg hr.le (le_min (hx 2) (hx 1)))
  fin_cases i <;> simp at hi
  · simpa [drift, hi] using add_nonneg ha (mul_nonneg hu.le (hx 2))
  · simpa [drift, hi, min_eq_right (hx 2)] using mul_nonneg hu.le (hx 3)
  · simpa [drift, hi, min_eq_left (hx 1)] using mul_nonneg hd.le (hx 0)
  · simpa [drift, hi] using add_nonneg ha (mul_nonneg hd.le (hx 1))

private lemma conserved {f : ℝ → ℝ} (h : ∀ t ≥ 0, HasDerivAt f 0 t)
    (t : ℝ) (ht : 0 ≤ t) : f t = f 0 := by
  exact (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun a ha => (h a ha).differentiableAt.differentiableWithinAt)
    (fun a ha => by rw [((h a ha).hasFDerivAt.hasFDerivWithinAt.fderivWithin
      (uniqueDiffOn_Ici 0 a ha))]; simp) ht le_rfl

private lemma exists_path (hl : 0 < l) (hr : 0 < r) (hu : 0 < u) (hd : 0 < d)
    {y : State} (hy : valid s y) : ∃ m, solution s l r u d m ∧ m 0 = y := by
  have hy' : y ∈ solidSimplex (Fin 4) :=
    ⟨fun i => (hy.1 i).1, by rw [Fin.sum_univ_four, hy.2.1]⟩
  obtain ⟨m, hm, h⟩ := exists_forward_solution_solidSimplex (drift_lip l r u d)
    (fun x hx => ⟨drift_face hl hr hu hd hx.1, fun _ => (drift_sum _ _ _ _ _).le⟩) 0 hy'
  have ht (t : ℝ) (ht : 0 ≤ t) := hasDerivAt_pi.mp (h t ht).2
  have total : ∀ t ≥ 0, HasDerivAt (fun a => m a 0 + m a 1 + m a 2 + m a 3) 0 t := by
    intro t h0
    exact (((ht t h0 0).add (ht t h0 1)).add (ht t h0 2) |>.add (ht t h0 3)).congr_deriv
      (by simpa only [Fin.sum_univ_four] using drift_sum l r u d (m t))
  have owners : ∀ t ≥ 0, HasDerivAt (fun a => m a 0 + m a 2) 0 t := by
    intro t h0
    exact ((ht t h0 0).add (ht t h0 2)).congr_deriv (by simp [drift])
  refine ⟨m, ?_, hm⟩
  intro t h0
  have hS := (h t h0).1
  refine ⟨⟨fun i => ⟨hS.1 i, ?_⟩, ?_, ?_⟩, (h t h0).2.hasDerivWithinAt⟩
  · exact (Finset.single_le_sum (f := m t) (fun j _ => hS.1 j) (Finset.mem_univ i)).trans hS.2
  · simpa only [hm, hy.2.1] using conserved total t h0
  · simpa only [hm, hy.2.2] using conserved owners t h0

private lemma low_equation (hm : solution s l r u d m) (t : ℝ) (ht : t ∈ J) :
    lowMass m t ∈ Icc 0 1 ∧
      HasDerivWithinAt (lowMass m) (d - (u + d) * lowMass m t) J t := by
  obtain ⟨⟨hb, hsum, _⟩, h⟩ := hm t ht
  have h' := hasDerivWithinAt_pi.mp h
  refine ⟨⟨add_nonneg (hb 2).1 (hb 3).1, ?_⟩, ((h' 2).add (h' 3)).congr_deriv ?_⟩
  · unfold lowMass
    linarith [(hb 0).1, (hb 1).1]
  · simp [lowMass, drift]
    linear_combination d * hsum

private lemma fraction_mem (hu : 0 < u) (hd : 0 < d) : d / (u + d) ∈ Icc (0 : ℝ) 1 :=
  ⟨by positivity, (div_le_one (by positivity : 0 < u + d)).mpr (by linarith)⟩

private lemma low_formula (hm : solution s l r u d m) (hu : 0 < u) (hd : 0 < d)
    (t : ℝ) (ht : t ∈ J) : lowMass m t = d / (u + d) +
      (lowMass m 0 - d / (u + d)) * exp (-(u + d) * t) := by
  let k := u + d
  let v := d / k
  let g := fun a => v + (lowMass m 0 - v) * exp (-k * a)
  have hk : k * v = d := mul_div_cancel₀ d (by unfold k; positivity : k ≠ 0)
  have hg (a : ℝ) : HasDerivAt g (d - k * g a) a := by
    have he := ((hasDerivAt_id' a).const_mul (-k)).exp
    refine ((he.const_mul (lowMass m 0 - v)).const_add v).congr_deriv ?_
    unfold g
    linear_combination hk
  have he : EqOn (lowMass m) g (Icc 0 t) := by
    apply eqOn_Icc_of_hasDerivWithinAt_linear (A := fun a => k * a) (c := fun _ => k)
      (k := fun _ => d)
    · exact fun a _ => ((hasDerivAt_id' a).const_mul k).hasDerivWithinAt.congr_deriv (mul_one k)
    · exact fun a ha => (low_equation hm a ha.1).2.mono Icc_subset_Ici_self
    · exact fun a _ => (hg a).hasDerivWithinAt
    · simp [g]
  exact he (right_mem_Icc.mpr ht)

private lemma low_limit (hm : solution s l r u d m) (hu : 0 < u) (hd : 0 < d) :
    Tendsto (lowMass m) atTop (𝓝 (d / (u + d))) := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (add_pos hu hd))
  have h := (he.const_mul (lowMass m 0 - d / (u + d))).const_add (d / (u + d))
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  simpa only [Function.comp_apply, id_eq, neg_mul] using (low_formula hm hu hd t ht).symm

/-- **Exponential convergence of low-type mass.** For any supply in `[0,1]`, nonnegative
meeting rates and positive switching rates `u,d`, the total low mass obeys the linear
switching equation, including its right derivative at zero. Its distance to `d / (u+d)` is
at most `exp (-(u+d)t)`, uniformly over all such solutions at fixed switching rates. -/
public theorem investor_low_mass_converges :
    ∀ (s l r u d : ℝ),
    let S := Fin 4 → ℝ
    let valid := fun x : S => (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
      x 0 + x 1 + x 2 + x 3 = 1 ∧ x 0 + x 2 = s
    let F := fun x : S =>
      let a := 2 * l * x 1 * x 2 + r * min (x 2) (x 1)
      ![a + u * x 2 - d * x 0, -a + u * x 3 - d * x 1,
        -a - u * x 2 + d * x 0, a - u * x 3 + d * x 1]
    let sol := fun m : ℝ → S => ∀ t ∈ J, valid (m t) ∧ HasDerivWithinAt m (F (m t)) J t
    let W := fun m : ℝ → S => fun t => m t 2 + m t 3
    s ∈ Icc 0 1 → 0 ≤ l → 0 ≤ r → 0 < u → 0 < d → ∀ m, sol m →
    let w := W m
    let v := d / (u + d)
    (∀ t ∈ J, HasDerivWithinAt w (d - (u + d) * w t) J t ∧
      w t = v + (w 0 - v) * exp (-(u + d) * t) ∧ |w t - v| ≤ exp (-(u + d) * t)) ∧
      Tendsto w atTop (𝓝 v) := by
  intro s l r u d S valid F sol W _ _ _ hu hd m hm w v
  change solution s l r u d m at hm
  refine ⟨fun t ht => ⟨(low_equation hm t ht).2, low_formula hm hu hd t ht, ?_⟩,
    low_limit hm hu hd⟩
  change |lowMass m t - v| ≤ _
  rw [low_formula hm hu hd t ht, show d / (u + d) = v from rfl, add_sub_cancel_left,
    abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (exp_pos _).le
    (Real.dist_le_of_mem_Icc_01 (low_equation hm 0 le_rfl).1 (fraction_mem hu hd))

private lemma recover_eq {x : State} (h : valid s x) : x = recover s (x 2 + x 3) (x 2) := by
  funext i
  fin_cases i <;> simp [recover] <;> linarith [h.2.1, h.2.2]

private lemma recover_valid {w z : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    valid s (recover s w z) ↔ z ∈ Icc (max 0 (s + w - 1)) (min s w) := by
  simp only [valid, Fin.forall_fin_succ, mem_Icc, le_min_iff, max_le_iff]
  simp [recover]
  grind

private lemma drift_recover (s l r u d w z : ℝ) :
    drift l r u d (recover s w z) =
      let g := rate s l r u d w z
      let b := d - (u + d) * w
      ![-g, -b + g, g, b - g] := by
  have h : min z (1 - s - w + z) = z - max 0 (s + w - 1) := by
    rw [min_def, max_def]
    split_ifs <;> linarith
  funext i
  fin_cases i <;> simp [drift, recover, rate, coeff, inflow, h] <;> ring

private lemma owner_deriv (hm : solution s l r u d m) (t : ℝ) (ht : t ∈ J) :
    HasDerivWithinAt (fun a => m a 2) (rate s l r u d (lowMass m t) (m t 2)) J t := by
  refine (hasDerivWithinAt_pi.mp (hm t ht).2 2).congr_deriv ?_
  exact congrFun ((congrArg (drift l r u d) (recover_eq (hm t ht).1)).trans
    (drift_recover _ _ _ _ _ _ _)) 2

private lemma interior_mass (hs : s ∈ Ioo (0 : ℝ) 1) (hl : 0 < l) (hr : 0 < r)
    (hu : 0 < u) (hd : 0 < d) (hm : solution s l r u d m) (t : ℝ) (ht : 0 < t) :
    ∀ i, m t i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨hb, hsum, hown⟩, hder⟩ := hm t ht.le
  have zero (i : Fin 4) (hi : m t i = 0) : drift l r u d (m t) i = 0 := by
    have hmin : IsLocalMin (fun a => m a i) t := by
      filter_upwards [Ici_mem_nhds ht] with a ha
      exact hi.le.trans ((hm a ha).1.1 i).1
    exact hmin.hasDerivAt_eq_zero ((hasDerivWithinAt_pi.mp hder i).hasDerivAt (Ici_mem_nhds ht))
  have ha : 0 ≤ 2 * l * m t 1 * m t 2 + r * min (m t 2) (m t 1) :=
    add_nonneg (mul_nonneg (mul_nonneg (by positivity) (hb 1).1) (hb 2).1)
      (mul_nonneg hr.le (le_min (hb 2).1 (hb 1).1))
  have hpos (i : Fin 4) : 0 < m t i := by
    by_contra! hn
    have he := le_antisymm hn (hb i).1
    have hz := zero i he
    fin_cases i <;> simp at he
    · apply (add_pos_of_nonneg_of_pos ha (mul_pos hu
        (show 0 < m t 2 by linarith [hs.1]))).ne'
      simpa [drift, he] using hz
    · apply (mul_pos hu (show 0 < m t 3 by linarith [hs.2])).ne'
      simpa [drift, he, min_eq_right (hb 2).1] using hz
    · apply (mul_pos hd (show 0 < m t 0 by linarith [hs.1])).ne'
      simpa [drift, he, min_eq_left (hb 1).1] using hz
    · apply (add_pos_of_nonneg_of_pos ha (mul_pos hd
        (show 0 < m t 1 by linarith [hs.2]))).ne'
      simpa [drift, he] using hz
  intro i
  refine ⟨hpos i, ?_⟩
  fin_cases i <;> simp <;> linarith [hpos 0, hpos 1, hpos 2, hpos 3]

/-- **Scalar equation for low-type owners.** For interior supply and strictly positive rates,
fix a low mass `w` in `[0,1]` satisfying the switching equation. The reconstructed masses
solve the system exactly when the owner mass `x` stays in the feasible interval and solves
the quadratic equation with coefficients `B,C`. Every solution has this form and has all
coordinates in `(0,1)` at positive times. Derivatives at zero are from the right. -/
public theorem investor_scalar_reduction :
    ∀ (s l r u d : ℝ),
    let S := Fin 4 → ℝ
    let valid := fun x : S => (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
      x 0 + x 1 + x 2 + x 3 = 1 ∧ x 0 + x 2 = s
    let F := fun x : S =>
      let a := 2 * l * x 1 * x 2 + r * min (x 2) (x 1)
      ![a + u * x 2 - d * x 0, -a + u * x 3 - d * x 1,
        -a - u * x 2 + d * x 0, a - u * x 3 + d * x 1]
    let sol := fun m : ℝ → S => ∀ t ∈ J, valid (m t) ∧ HasDerivWithinAt m (F (m t)) J t
    let W := fun m : ℝ → S => fun t => m t 2 + m t 3
    let B := fun w => u + d + r + 2 * l * (1 - s - w)
    let C := fun w => d * s + r * max 0 (s + w - 1)
    let G := fun w z => C w - B w * z - 2 * l * z ^ 2
    s ∈ Ioo 0 1 → 0 < l → 0 < r → 0 < u → 0 < d →
    let R := fun (w x : ℝ → ℝ) t => ![s - x t, 1 - s - w t + x t, x t, w t - x t]
    let low := fun w => ∀ t ∈ J, w t ∈ Icc (0 : ℝ) 1 ∧
      HasDerivWithinAt w (d - (u + d) * w t) J t
    (∀ w, low w → ∀ x, sol (R w x) ↔ ∀ t ∈ J,
      x t ∈ Icc (max 0 (s + w t - 1)) (min s (w t)) ∧ HasDerivWithinAt x (G (w t) (x t)) J t) ∧
    (∀ m, sol m → low (W m) ∧ EqOn m (R (W m) (fun t => m t 2)) J ∧
      ∀ t > 0, ∀ i, m t i ∈ Ioo 0 1) := by
  intro s l r u d S valid F sol W B C G hs hl hr hu hd R low
  constructor
  · intro w hw x
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    refine and_congr (recover_valid hs (hw t ht).1) ?_
    change HasDerivWithinAt (R w x) (drift l r u d (recover s (w t) (x t))) J t ↔ _
    rw [drift_recover, hasDerivWithinAt_pi]
    refine ⟨fun h => h 2, fun hx i => ?_⟩
    have h := (hw t ht).2
    fin_cases i
    · exact hx.const_sub s
    · exact (h.const_sub (1 - s)).add hx
    · exact hx
    · exact h.sub hx
  · intro m hm
    change solution s l r u d m at hm
    exact ⟨low_equation hm, fun t ht => recover_eq (hm t ht).1, interior_mass hs hl hr hu hd hm⟩

private lemma root_properties (hs : s ∈ Ioo (0 : ℝ) 1) (hl : 0 < l) (hr : 0 < r)
    (hu : 0 < u) (hd : 0 < d) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    let R := root s l r u d w
    R ∈ Ioo 0 s ∧ ∀ z ≥ 0, d ≤ coeff s l r u d w + 2 * l * (R + z) ∧
      rate s l r u d w z = -(coeff s l r u d w + 2 * l * (R + z)) * (z - R) := by
  intro R
  let B := coeff s l r u d w
  let C := inflow s r d w
  have hC : d * s ≤ C := le_add_of_nonneg_right (mul_nonneg hr.le (le_max_left _ _))
  have hc := lt_of_lt_of_le (mul_pos hd hs.1) hC
  have hΔ : B ^ 2 < B ^ 2 + 8 * l * C := lt_add_of_pos_right _ (by positivity)
  have hsq := Real.sq_sqrt (le_trans (sq_nonneg B) hΔ.le)
  have hR : 0 < R := by
    apply div_pos _ (by positivity)
    apply sub_pos.mpr
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (hΔ.trans_eq hsq.symm)
  have he : (B + 2 * l * R) * R = C := by
    have he' : 4 * l * R + B = √(B ^ 2 + 8 * l * C) := by
      change 4 * l * ((√(B ^ 2 + 8 * l * C) - B) / (4 * l)) + B = _
      rw [mul_div_cancel₀ _ (by positivity), sub_add_cancel]
    apply mul_left_cancel₀ (by positivity : (8 : ℝ) * l ≠ 0)
    rw [← he'] at hsq
    linear_combination hsq
  have hfac (z : ℝ) : rate s l r u d w z = -(B + 2 * l * (R + z)) * (z - R) := by
    change C - B * z - 2 * l * z ^ 2 = _
    linear_combination -he
  have hneg : rate s l r u d w s < 0 := by
    have hm : max 0 (s + w - 1) ≤ s := max_le hs.1.le (by linarith [hw.2])
    unfold rate inflow coeff
    linarith only [mul_le_mul_of_nonneg_left hm hr.le, mul_pos hu hs.1,
      mul_nonneg (mul_pos hl hs.1).le (sub_nonneg.mpr hw.2)]
  have hsR : R < s := by
    have hcoef : 0 < B + 2 * l * R := pos_of_mul_pos_left (he.symm ▸ hc) hR.le
    by_contra! hn
    rw [hfac] at hneg
    exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos
      (by linarith [mul_pos hl hs.1]) (sub_nonpos.mpr hn))
  refine ⟨⟨hR, hsR⟩, fun z hz => ⟨?_, hfac z⟩⟩
  change d ≤ B + 2 * l * (R + z)
  apply le_of_mul_le_mul_right _ hR
  linarith only [he, hC, mul_le_mul_of_nonneg_left hsR.le hd.le,
    mul_nonneg (mul_nonneg hl.le hz) hR.le]

private lemma rate_lip (s l r u d w : ℝ) : LocallyLipschitz (rate s l r u d w) := by
  have h : ContDiff ℝ 1 (rate s l r u d w) := by unfold rate; fun_prop
  exact h.locallyLipschitz

/-- **Uniform convergence for frozen low mass.** For interior supply and four positive rates,
the frozen equation has a unique nonnegative zero, continuous in `w` and strictly between zero
and supply. For any independent `w,a ∈ [0,1]` its solution starting at `a` exists uniquely on
the nonnegative half-line, stays in `[0,1]` and approaches the zero at rate at least `d`,
with prefactor `|a - root w| ≤ 1`. The derivative at zero is from the right. -/
public theorem investor_frozen_solution_estimate :
    ∀ (s l r u d : ℝ),
    let B := fun w => u + d + r + 2 * l * (1 - s - w)
    let C := fun w => d * s + r * max 0 (s + w - 1)
    let G := fun w z => C w - B w * z - 2 * l * z ^ 2
    s ∈ Ioo 0 1 → 0 < l → 0 < r → 0 < u → 0 < d →
    let root := fun w => (√((B w) ^ 2 + 8 * l * C w) - B w) / (4 * l)
    ContinuousOn root (Icc 0 1) ∧ ∀ w ∈ Icc 0 1,
    root w ∈ Ioo 0 s ∧ (∀ z ≥ 0, G w z = 0 ↔ z = root w) ∧
    ∀ a ∈ Icc (0 : ℝ) 1,
    let sol := fun z : ℝ → ℝ => z 0 = a ∧ ∀ t ∈ J, HasDerivWithinAt z (G w (z t)) J t
    ∃ z, sol z ∧ (∀ y, sol y → EqOn y z J) ∧ ∀ t ∈ J, z t ∈ Icc 0 1 ∧
      |z t - root w| ≤ |a - root w| * exp (-d * t) ∧
      |a - root w| * exp (-d * t) ≤ exp (-d * t) := by
  intro s l r u d B C G hs hl hr hu hd R
  refine ⟨?_, fun w hw => ?_⟩
  · unfold R B C
    fun_prop (disch := positivity)
  obtain ⟨hR, hfac⟩ := root_properties hs hl hr hu hd hw
  let k := fun z => B w + 2 * l * (R w + z)
  have hk (z : ℝ) (hz : 0 ≤ z) : d ≤ k z := (hfac z hz).1
  have he (z : ℝ) (hz : 0 ≤ z) : G w z = -k z * (z - R w) := (hfac z hz).2
  refine ⟨hR, fun z hz => ?_, fun a ha => ?_⟩
  · rw [he z hz, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (hd.trans_le (hk z hz)).ne'),
      sub_eq_zero]
  intro sol
  have hR' : R w ∈ Icc (0 : ℝ) 1 := ⟨hR.1.le, (hR.2.trans hs.2).le⟩
  have h0 : 0 ≤ G w 0 := by
    rw [he 0 le_rfl]
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hd.le.trans (hk 0 le_rfl)))
      (sub_nonpos.mpr hR'.1)
  have h1 : G w 1 ≤ 0 := by
    rw [he 1 zero_le_one]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hd.le.trans (hk 1 zero_le_one)))
      (sub_nonneg.mpr hR'.2)
  have hLip : LocallyLipschitz (G w) := rate_lip _ _ _ _ _ _
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)) hLip.locallyLipschitzOn
  obtain ⟨z, hza, hz, hdz⟩ := exists_forall_hasDerivAt_mem_Icc zero_le_one hK h0 h1 0 ha
  have dz : ∀ t ∈ J, HasDerivWithinAt z (G w (z t)) J t := fun t ht =>
    (hdz t ht).hasDerivWithinAt
  refine ⟨z, ⟨hza, dz⟩, fun y hy => eqOn_Ici_of_isIntegralCurveOn hLip hy.2 dz
    (hy.1.trans hza.symm), fun t ht => ⟨hz t ht, ?_, ?_⟩⟩
  · have h := ComparisonBounds.abs_le_of_decay (w := fun a => z a - R w)
      (a := fun a => k (z a)) (g := fun _ => 0) (G := 0) hd
      (fun a h => ((hdz a h).sub_const _).congr_deriv (by rw [he _ (hz a h).1, add_zero]))
      (fun a h => hk _ (hz a h).1) (by simp) ht
    simpa only [hza, zero_div, add_zero] using h
  · exact mul_le_of_le_one_left (exp_pos _).le (Real.dist_le_of_mem_Icc_01 ha hR')

-- Start the comparison late enough that even the steady error from the forcing is small.
private lemma forced_limit {f a g : ℝ → ℝ} (hd : 0 < d)
    (hf : ∀ t > 0, HasDerivAt f (-a t * f t + g t) t)
    (ha : ∀ t > 0, d ≤ a t) (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := Metric.tendsto_nhds.mp hg (ε / 2 * d) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and he)
  have hb (t : ℝ) (ht : T ≤ t) : |f t| ≤ |f T| * exp (-d * (t - T)) + ε / 2 := by
    have h := ComparisonBounds.abs_le_of_decay (w := fun x => f (T + x))
      (a := fun x => a (T + x)) (g := fun x => g (T + x)) (G := ε / 2 * d) hd
      (fun x hx => by
        simpa using (hf (T + x) (hT _ (le_add_of_nonneg_right hx)).1).comp_const_add T x)
      (fun x hx => ha _ (hT _ (le_add_of_nonneg_right hx)).1)
      (fun x hx => by
        simpa [Real.dist_eq] using (hT _ (le_add_of_nonneg_right hx)).2.le) (sub_nonneg.mpr ht)
    simpa only [add_sub_cancel, add_zero, mul_div_cancel_right₀ _ hd.ne'] using h
  have ht : Tendsto (fun t : ℝ => d * (t - T)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hd |>.congr
      fun t => by simp [sub_eq_add_neg]
  have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).const_mul |f T|
  rw [mul_zero] at hlim
  filter_upwards [eventually_ge_atTop T, hlim.eventually (gt_mem_nhds (half_pos hε))] with t ht h
  rw [Real.dist_eq, sub_zero]
  simp only [Function.comp_apply] at h
  exact (hb t ht).trans_lt (by rw [neg_mul]; linarith)

private lemma owner_limit (hs : s ∈ Ioo (0 : ℝ) 1) (hl : 0 < l) (hr : 0 < r)
    (hu : 0 < u) (hd : 0 < d) (hm : solution s l r u d m) :
    Tendsto (fun t => m t 2) atTop (𝓝 (root s l r u d (d / (u + d)))) := by
  let v := d / (u + d)
  let R := root s l r u d v
  let B := coeff s l r u d
  let C := inflow s r d
  let a := fun t => B v + 2 * l * (R + m t 2)
  let g := fun t => C (lowMass m t) - C v - (B (lowMass m t) - B v) * m t 2
  have hfac := (root_properties hs hl hr hu hd (fraction_mem hu hd)).2
  apply tendsto_sub_nhds_zero_iff.mp
  apply forced_limit (a := a) (g := g) hd
  · intro t ht
    refine (((owner_deriv hm t ht.le).hasDerivAt (Ici_mem_nhds ht)).sub_const _).congr_deriv ?_
    have he : rate s l r u d v (m t 2) = -a t * (m t 2 - R) :=
      (hfac _ ((hm t ht.le).1.1 2).1).2
    change rate s l r u d (lowMass m t) (m t 2) = -a t * (m t 2 - R) + g t
    rw [← he]
    unfold g C B rate
    ring
  · exact fun t ht => (hfac _ ((hm t ht.le).1.1 2).1).1
  · have hw : Tendsto (lowMass m) atTop (𝓝 v) := low_limit hm hu hd
    have hB := tendsto_sub_nhds_zero_iff.mpr
      ((show Continuous B by unfold B coeff; fun_prop).continuousAt.tendsto.comp hw)
    have hC := tendsto_sub_nhds_zero_iff.mpr
      ((show Continuous C by unfold C inflow; fun_prop).continuousAt.tendsto.comp hw)
    have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun t => m t 2) := by
      apply isBoundedUnder_of_eventually_le (a := 1)
      filter_upwards [eventually_ge_atTop 0] with t ht
      have h := (hm t ht).1.1 2
      simpa [Real.norm_eq_abs, abs_of_nonneg h.1] using h.2
    simpa only [sub_zero, Function.comp_apply, g] using hC.sub (hB.zero_mul_isBoundedUnder_le hb)

private lemma path_limit (hs : s ∈ Ioo (0 : ℝ) 1) (hl : 0 < l) (hr : 0 < r)
    (hu : 0 < u) (hd : 0 < d) (hm : solution s l r u d m) :
    let v := d / (u + d)
    Tendsto m atTop (𝓝 (recover s v (root s l r u d v))) := by
  intro v
  have hc : Continuous (fun p : ℝ × ℝ => recover s p.1 p.2) := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [recover] <;> fun_prop
  have h := (low_limit hm hu hd).prodMk_nhds (owner_limit hs hl hr hu hd hm)
  refine (hc.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht using (recover_eq (hm t ht).1).symm

private lemma stationary_iff (s l r u d : ℝ) (x : State) :
    solution s l r u d (fun _ => x) ↔ valid s x ∧ drift l r u d x = 0 := by
  constructor
  · intro h
    obtain ⟨hx, he⟩ := h 1 zero_le_one
    exact ⟨hx, (he.hasDerivAt (Ici_mem_nhds zero_lt_one)).unique (hasDerivAt_const _ _)⟩
  · rintro ⟨hx, he⟩ t _
    rw [he]
    exact ⟨hx, hasDerivWithinAt_const _ _ _⟩

private lemma limit_valid {x : State} (hm : solution s l r u d m) (h : Tendsto m atTop (𝓝 x)) :
    valid s x := by
  have he := tendsto_pi_nhds.mp h
  refine ⟨fun i => isClosed_Icc.mem_of_tendsto (he i) ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 0] with t ht using (hm t ht).1.1 i
  · refine tendsto_nhds_unique ((((he 0).add (he 1)).add (he 2)).add (he 3))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht using (hm t ht).1.2.1.symm
  · refine tendsto_nhds_unique ((he 0).add (he 2)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with t ht using (hm t ht).1.2.2.symm

/-- **Global convergence of the four investor masses.** For supply strictly between zero and
one and all four rates positive, there is a unique feasible equilibrium. Every initial vector
in the unit cube satisfying total mass one and owner mass equal to supply admits a solution
on `[0,∞)`, unique there, converging to that equilibrium. -/
public theorem investor_mass_global_convergence :
    ∀ (s l r u d : ℝ),
    let S := Fin 4 → ℝ
    let valid := fun x : S => (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧
      x 0 + x 1 + x 2 + x 3 = 1 ∧ x 0 + x 2 = s
    let F := fun x : S =>
      let a := 2 * l * x 1 * x 2 + r * min (x 2) (x 1)
      ![a + u * x 2 - d * x 0, -a + u * x 3 - d * x 1,
        -a - u * x 2 + d * x 0, a - u * x 3 + d * x 1]
    let sol := fun m : ℝ → S => ∀ t ∈ J, valid (m t) ∧ HasDerivWithinAt m (F (m t)) J t
    s ∈ Ioo 0 1 → 0 < l → 0 < r → 0 < u → 0 < d →
    ∃ x, valid x ∧ F x = 0 ∧ (∀ y, valid y → F y = 0 → y = x) ∧
      ∀ y, valid y → ∃ m, sol m ∧ m 0 = y ∧ (∀ q, sol q → q 0 = y → EqOn q m J) ∧
        Tendsto m atTop (𝓝 x) := by
  intro s l r u d S valid F sol hs hl hr hu hd
  let v := d / (u + d)
  let x := recover s v (root s l r u d v)
  have hinit : valid (recover s 0 0) := (recover_valid hs ⟨le_rfl, zero_le_one⟩).mpr
    ⟨max_le le_rfl (by linarith [hs.2]), le_min hs.1.le le_rfl⟩
  obtain ⟨m, hm, _⟩ := exists_path hl hr hu hd (s := s) hinit
  have hlim := path_limit hs hl hr hu hd hm
  have hLip := drift_lip l r u d
  have hode : IsIntegralCurveOn m (fun _ => drift l r u d) J := fun t ht => (hm t ht).2
  refine ⟨x, limit_valid hm hlim, apply_eq_zero_of_tendsto hode hLip.continuous.continuousAt hlim,
    fun y hy he => ?_, fun y hy => ?_⟩
  · have h := (stationary_iff s l r u d y).mpr ⟨hy, he⟩
    exact tendsto_nhds_unique tendsto_const_nhds (path_limit hs hl hr hu hd h)
  · obtain ⟨z, hz, h0⟩ := exists_path hl hr hu hd (s := s) (y := y) hy
    refine ⟨z, hz, h0, fun q hq hq0 => ?_, path_limit hs hl hr hu hd hz⟩
    exact eqOn_Ici_of_isIntegralCurveOn hLip (fun t ht => (hq t ht).2)
      (fun t ht => (hz t ht).2) (hq0.trans h0.symm)

/-! ## The investor-type formulation -/

private def pack (y : InvestorType → ℝ) : State := ![y ho, y hn, y lo, y ln]

private def unpack (x : State) : InvestorType → ℝ
  | ho => x 0
  | hn => x 1
  | lo => x 2
  | ln => x 3

private lemma pack_unpack (x : State) : pack (unpack x) = x := by
  funext i
  fin_cases i <;> rfl

private lemma unpack_pack (y : InvestorType → ℝ) : unpack (pack y) = y := by
  funext i
  cases i <;> rfl

private lemma pack_valid (s : ℝ) (y : InvestorType → ℝ) : valid s (pack y) ↔
    (∀ i, y i ∈ Icc 0 1) ∧ y ho + y hn + y lo + y ln = 1 ∧ y ho + y lo = s := by
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h i
    cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
  · intro h i
    fin_cases i <;> simp [pack, h]

private lemma masses_iff (p : Parameters) (μ : InvestorType → ℝ → ℝ) :
    IsInvestorTypeMasses p μ ↔ solution p.supply p.contactRate p.marketmakerRate p.upRate
      p.downRate (fun t => pack fun i => μ i t) := by
  constructor
  · intro h t ht
    obtain ⟨hb, ht', hs, hlo, hhn, hho, hln⟩ := h t ht
    refine ⟨(pack_valid _ _).mpr ⟨hb, ht', hs⟩, hasDerivWithinAt_pi.mpr fun i => ?_⟩
    fin_cases i
    · exact hho
    · exact hhn
    · exact hlo
    · exact hln
  · intro h t ht
    obtain ⟨hv, h'⟩ := h t ht
    obtain ⟨hb, htot, hs⟩ := (pack_valid _ _).mp hv
    have he := hasDerivWithinAt_pi.mp h'
    exact ⟨hb, htot, hs, he 2, he 1, he 0, he 3⟩

/-- For any investor-type solution with both switching rates positive, the total low mass
satisfies the linear switching equation and the explicit exponential formula on `[0,∞)`.
It converges to the stationary low fraction with error bounded by `exp (-k*t)`, where `k` is
the sum of the switching rates. Supply may be zero or one and meeting rates may vanish. -/
public theorem IsInvestorTypeMasses.low_mass_converges {p : Parameters}
    {μ : InvestorType → ℝ → ℝ} (h : IsInvestorTypeMasses p μ)
    (hu : 0 < (p.upRate : ℝ)) (hd : 0 < (p.downRate : ℝ)) :
    let w := fun t => μ lo t + μ ln t
    let k := (p.upRate : ℝ) + p.downRate
    let v := (p.downRate : ℝ) / k
    (∀ t ≥ 0, HasDerivWithinAt w (p.downRate - k * w t) J t ∧
      w t = v + (w 0 - v) * exp (-k * t) ∧ |w t - v| ≤ exp (-k * t)) ∧
      Tendsto w atTop (𝓝 v) := by
  exact investor_low_mass_converges p.supply p.contactRate p.marketmakerRate p.upRate p.downRate
    p.supply.property p.contactRate.coe_nonneg p.marketmakerRate.coe_nonneg hu hd
    (fun t => pack fun i => μ i t) ((masses_iff p μ).mp h)

private lemma steady_iff (p : Parameters) (y : InvestorType → ℝ) :
    IsSteadyState p y ↔ valid p.supply (pack y) ∧
      drift p.contactRate p.marketmakerRate p.upRate p.downRate (pack y) = 0 :=
  (masses_iff p (fun i _ => y i)).trans (stationary_iff _ _ _ _ _ (pack y))

/-- **Attraction of the unique steady state.** If supply is strictly between zero and one and
all meeting and switching rates are positive, the investor-type masses have a unique steady
state. Every initial vector in `[0,1]` with total mass one and owner mass equal to supply
has a solution, unique for nonnegative times, converging in every coordinate to that state. -/
public theorem exists_unique_steadyState_and_convergence (p : Parameters)
    (hs : (p.supply : ℝ) ∈ Ioo 0 1) (hl : 0 < (p.contactRate : ℝ))
    (hr : 0 < (p.marketmakerRate : ℝ)) (hu : 0 < (p.upRate : ℝ)) (hd : 0 < (p.downRate : ℝ)) :
    ∃ z, IsSteadyState p z ∧ (∀ y, IsSteadyState p y → y = z) ∧
      ∀ y : InvestorType → ℝ, (∀ i, y i ∈ Icc 0 1) →
        y ho + y hn + y lo + y ln = 1 → y ho + y lo = p.supply →
        ∃ μ, IsInvestorTypeMasses p μ ∧ (∀ i, μ i 0 = y i) ∧
          (∀ ν, IsInvestorTypeMasses p ν → (∀ i, ν i 0 = y i) → ∀ i, EqOn (ν i) (μ i) J) ∧
          ∀ i, Tendsto (μ i) atTop (𝓝 (z i)) := by
  obtain ⟨x, hx, he, huniq, hsol⟩ := investor_mass_global_convergence p.supply p.contactRate
    p.marketmakerRate p.upRate p.downRate hs hl hr hu hd
  refine ⟨unpack x, (steady_iff p _).mpr ?_, ?_, ?_⟩
  · rw [pack_unpack]
    exact ⟨hx, he⟩
  · intro y hy
    obtain ⟨hy, h0⟩ := (steady_iff p y).mp hy
    rw [← huniq (pack y) hy h0, unpack_pack]
  · intro y hb ht hs'
    obtain ⟨m, hm, h0, hq, hlim⟩ := hsol (pack y) ((pack_valid _ _).mpr ⟨hb, ht, hs'⟩)
    refine ⟨fun i t => unpack (m t) i, (masses_iff p _).mpr ?_, ?_, ?_, ?_⟩
    · simp only [pack_unpack]
      exact hm
    · intro i
      change unpack (m 0) i = y i
      rw [h0, unpack_pack]
    · intro ν hν hν0 i t htime
      have h := hq (fun a => pack fun j => ν j a) ((masses_iff p ν).mp hν)
        (congrArg pack (funext hν0)) htime
      simpa only [unpack_pack] using congrFun (congrArg unpack h) i
    · intro i
      have h := tendsto_pi_nhds.mp hlim
      cases i
      · exact h 0
      · exact h 1
      · exact h 2
      · exact h 3

end

end Domains.Economics.Finance.OverTheCounterSearch
