/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.Complex.Bloch
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import MathlibExt.Analysis.Complex.LogOnBall
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

open Set Filter Topology Metric Bornology

namespace MathlibExt.Analysis.Complex.GreatPicardWanted

/-!
# Great Picard theorem (essential singularity)
-/

/-- **Essential isolated singularity.** A function $f : \mathbb{C} \to \mathbb{C}$ has an
essential isolated singularity at $c \in \mathbb{C}$ when $f$ is holomorphic on some punctured
disc $0 < |z - c| < r$ with $r > 0$, $f(z)$ has no finite limit as $z \to c$ with $z \ne c$, and
$|f(z)|$ does not tend to $\infty$ as $z \to c$ with $z \ne c$. -/
def IsEssentialIsolatedSingularityAt (f : ℂ → ℂ) (c : ℂ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ f (Metric.ball c r \ {c})) ∧
  ¬ (∃ l : ℂ, Tendsto f (𝓝[≠] c) (𝓝 l)) ∧
  ¬ Tendsto (fun z => ‖f z‖) (𝓝[≠] c) Filter.atTop

/-- Every point of the plane is at distance less than `6` from a point where `Complex.cosh` takes an
odd integer value. -/
private theorem gp_cosh_odd_net (q : ℂ) :
    ∃ ω : ℂ, ∃ k : ℤ, ‖q - ω‖ < 6 ∧ Complex.cosh ω = 2 * k + 1 := by
  wlog hq : 0 ≤ q.re generalizing q
  · obtain ⟨ω, k, hω, hk⟩ := this (-q) (by simpa using (not_le.mp hq).le)
    exact ⟨-ω, k, by rwa [← norm_neg, neg_sub', neg_neg], by rwa [Complex.cosh_neg]⟩
  -- On `[q.re, q.re + 2]` the function `cosh` grows by at least `2`, so it hits an odd integer.
  have hgrow : Real.cosh q.re + 2 ≤ Real.cosh (q.re + 2) := by
    have h := Real.cosh_sub (q.re + 1) 1
    rw [add_sub_cancel_right] at h
    rw [show q.re + 2 = q.re + 1 + 1 by ring, Real.cosh_add (q.re + 1)]
    nlinarith [Real.self_le_sinh_iff.mpr zero_le_one,
      Real.self_le_sinh_iff.mpr (show 0 ≤ q.re + 1 by linarith)]
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico two_pos (1 : ℝ) (Real.cosh q.re)
  obtain ⟨a, ha, hcosh⟩ := intermediate_value_Icc (by linarith) Real.continuous_cosh.continuousOn
    ⟨hk.1, hk.2.le.trans hgrow⟩
  -- The period `2πi` brings the imaginary part within `π` of that of `q`.
  obtain ⟨m, hm, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos q.im (-Real.pi)
  rw [zsmul_eq_mul] at hcosh hm
  refine ⟨a - m * (2 * Real.pi * Complex.I), k, ?_, ?_⟩
  · calc ‖q - (a - m * (2 * Real.pi * Complex.I))‖
        ≤ |q.re - a| + |q.im + m * (2 * Real.pi)| := by
          simpa using Complex.norm_le_abs_re_add_abs_im (q - (a - m * (2 * Real.pi * Complex.I)))
      _ ≤ 2 + Real.pi := add_le_add (abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩)
          (abs_le.mpr ⟨hm.1.le, by linarith [hm.2]⟩)
      _ < 6 := by linarith [Real.pi_lt_d2]
  · rw [Complex.cosh_periodic.sub_int_mul_eq, ← Complex.ofReal_cosh, hcosh]
    push_cast
    ring

/-- Bloch rescaling: a uniform derivative bound from omitted balls. -/
private theorem gp_bloch_deriv_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ H : ℂ → ℂ, ∀ z : ℂ, ∀ R δ : ℝ, 0 < R →
      DifferentiableOn ℂ H (Metric.ball z R) →
      (∀ p : ℂ, ¬ (Metric.ball p δ ⊆ H '' Metric.ball z R)) →
      ‖deriv H z‖ ≤ δ / (B * R) := by
  obtain ⟨B, hB, hbloch⟩ := MathlibExt.Analysis.Complex.BlochWanted.bloch
  refine ⟨B, hB, fun H z R δ hR hH hδ => ?_⟩
  by_contra! hlt
  -- Apply Bloch's theorem to `w ↦ H (z + R w) / a` with `a = R * deriv H z`.
  obtain ⟨a, ha⟩ : ∃ a : ℂ, R * deriv H z = a := ⟨_, rfl⟩
  have hδa : δ < ‖a‖ * B := by
    rw [← ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    linarith [(div_lt_iff₀ (mul_pos hB hR)).mp hlt]
  rcases eq_or_ne a 0 with rfl | h0
  · rw [norm_zero, zero_mul] at hδa
    exact hδ 0 (by simp [Metric.ball_eq_empty.mpr hδa.le])
  have hmaps : Set.MapsTo (fun w : ℂ => z + R * w) (Metric.ball 0 1) (Metric.ball z R) :=
    fun w hw => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR (mem_ball_zero_iff.mp hw)
  have hderiv : deriv (fun w : ℂ => H (z + R * w) / a) 0 = 1 := by
    rw [deriv_div_const, deriv_comp_mul_left (R : ℂ) (fun w => H (z + w)), deriv_comp_const_add,
      mul_zero, add_zero, smul_eq_mul, ha, div_self h0]
  obtain ⟨V, w₀, -, hV, -, -, himg⟩ := hbloch _ ((hH.comp (by fun_prop) hmaps).div_const a) hderiv
  refine hδ (a • w₀) ((Metric.ball_subset_ball hδa.le).trans ?_)
  rw [← smul_ball h0, ← himg]
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨_, hmaps (hV hv), (mul_div_cancel₀ _ h0).symm⟩

/-- For `w ≠ 0` with `‖w‖ ≤ A` and `‖w‖⁻¹ ≤ A`, the principal logarithm satisfies
`‖Complex.log w‖ ≤ A - 1 + π`. -/
private theorem gp_norm_log_le (w : ℂ) (hw : w ≠ 0) (A : ℝ) (hA : ‖w‖ ≤ A)
    (hA' : ‖w‖⁻¹ ≤ A) : ‖Complex.log w‖ ≤ A - 1 + Real.pi := by
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hup := Real.log_le_sub_one_of_pos hpos
  have hlow := Real.one_sub_inv_le_log_of_pos hpos
  have hlog : |Real.log ‖w‖| ≤ A - 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hle := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
  rw [Complex.log_re, Complex.log_im] at hle
  linarith [Complex.abs_arg_le_pi w]

/-- Schottky construction. Let `0 < ρ`, and let `g` be holomorphic on `ball ζ₀ ρ`, omit the values
`0` and `1` there and satisfy `‖g ζ₀ - 1‖ ≤ 1 / 2`. Then some `H`, holomorphic on this ball with
`‖H ζ₀‖ ≤ 6`, satisfies `g = -exp (πi cosh H)` on the ball, and `cosh H` omits the odd integers
there. -/
private theorem gp_schottky_aux (g : ℂ → ℂ) (ζ₀ : ℂ) (ρ : ℝ) (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (Metric.ball ζ₀ ρ))
    (h0 : ∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 0) (h1 : ∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 1)
    (hc : ‖g ζ₀ - 1‖ ≤ 1 / 2) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (Metric.ball ζ₀ ρ) ∧ ‖H ζ₀‖ ≤ 6 ∧
      ∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ = -Complex.exp (Real.pi * Complex.I * Complex.cosh (H ζ)) ∧
        ∀ k : ℤ, Complex.cosh (H ζ) ≠ 2 * k + 1 := by
  have hmem := Metric.mem_ball_self (x := ζ₀) hρ
  -- `u = log (-g) / (πi)` omits the odd integers, because `g` omits `1`.
  obtain ⟨u, hu, hu0, hgu⟩ : ∃ u : ℂ → ℂ, DifferentiableOn ℂ u (Metric.ball ζ₀ ρ) ∧
      ‖u ζ₀‖ ≤ 4 / 3 ∧ ∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ = -Complex.exp (Real.pi * Complex.I * u ζ) := by
    have h0' : ∀ ζ ∈ Metric.ball ζ₀ ρ, -g ζ ≠ 0 := fun ζ hζ => neg_ne_zero.mpr (h0 ζ hζ)
    obtain ⟨L, hL, hL0, hLg⟩ := exists_log_of_ne_zero_on_ball ζ₀ ρ (fun ζ => -g ζ) hg.neg h0' _
      (Complex.exp_log (h0' ζ₀ hmem)) hmem
    refine ⟨fun ζ => L ζ / (Real.pi * Complex.I), hL.div_const _, ?_, fun ζ hζ => ?_⟩
    · have hc' := abs_le.mp ((abs_norm_sub_norm_le (g ζ₀) 1).trans hc)
      rw [norm_one, ← norm_neg (g ζ₀)] at hc'
      have h := gp_norm_log_le _ (h0' ζ₀ hmem) 2 (by linarith)
        (inv_le_of_inv_le₀ two_pos (by linarith))
      change ‖L ζ₀ / (Real.pi * Complex.I)‖ ≤ 4 / 3
      rw [hL0, norm_div, show ‖(Real.pi * Complex.I : ℂ)‖ = Real.pi by simp,
        div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_three]
    · rw [mul_div_cancel₀ _ (by simp [Real.pi_ne_zero]), hLg ζ hζ, neg_neg]
  have hodd : ∀ ζ ∈ Metric.ball ζ₀ ρ, ∀ k : ℤ, u ζ ≠ 2 * k + 1 := fun ζ hζ k hk => h1 ζ hζ <| by
    rw [hgu ζ hζ, hk, neg_eq_iff_eq_neg, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by ring⟩
  -- For a square root `v` of `u ^ 2 - 1`, the logarithm `H` of `u + v` satisfies `cosh H = u`.
  obtain ⟨v, hv, hv2⟩ : ∃ v : ℂ → ℂ, DifferentiableOn ℂ v (Metric.ball ζ₀ ρ) ∧
      ∀ ζ ∈ Metric.ball ζ₀ ρ, v ζ ^ 2 = u ζ ^ 2 - 1 := by
    have hu1 : ∀ ζ ∈ Metric.ball ζ₀ ρ, u ζ ^ 2 - 1 ≠ 0 := fun ζ hζ => sub_ne_zero.mpr <|
      sq_ne_one_iff.mpr ⟨fun h => hodd ζ hζ 0 (h.trans (by norm_num)),
        fun h => hodd ζ hζ (-1) (h.trans (by norm_num))⟩
    obtain ⟨S, hS, -, hSu⟩ := exists_log_of_ne_zero_on_ball ζ₀ ρ (fun ζ => u ζ ^ 2 - 1)
      ((hu.pow 2).sub_const 1) hu1 _ (Complex.exp_log (hu1 ζ₀ hmem)) hmem
    refine ⟨fun ζ => Complex.exp (S ζ / 2), (hS.div_const 2).cexp, fun ζ hζ => ?_⟩
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, hSu ζ hζ]
  have huv : ∀ ζ ∈ Metric.ball ζ₀ ρ, (u ζ + v ζ) * (u ζ - v ζ) = 1 := fun ζ hζ => by
    linear_combination -hv2 ζ hζ
  have hne : ∀ ζ ∈ Metric.ball ζ₀ ρ, u ζ + v ζ ≠ 0 := fun ζ hζ =>
    left_ne_zero_of_mul (huv ζ hζ ▸ one_ne_zero)
  obtain ⟨H, hH, hH0, hHuv⟩ := exists_log_of_ne_zero_on_ball ζ₀ ρ (fun ζ => u ζ + v ζ)
    (hu.add hv) hne _ (Complex.exp_log (hne ζ₀ hmem)) hmem
  have hcosh : ∀ ζ ∈ Metric.ball ζ₀ ρ, Complex.cosh (H ζ) = u ζ := fun ζ hζ => by
    rw [Complex.cosh, Complex.exp_neg, hHuv ζ hζ, inv_eq_of_mul_eq_one_right (huv ζ hζ)]
    ring
  refine ⟨H, hH, ?_, fun ζ hζ => hcosh ζ hζ ▸ ⟨hgu ζ hζ, hodd ζ hζ⟩⟩
  have hv0 : ‖v ζ₀‖ ≤ 5 / 3 := by
    have h := norm_sub_le (u ζ₀ ^ 2) 1
    rw [← hv2 ζ₀ hmem, norm_pow, norm_pow, norm_one] at h
    nlinarith [norm_nonneg (u ζ₀), norm_nonneg (v ζ₀)]
  rw [hH0]
  refine (gp_norm_log_le _ (hne ζ₀ hmem) 3 ((norm_add_le _ _).trans (by linarith)) ?_).trans
    (by linarith [Real.pi_lt_d2])
  rw [← norm_inv, inv_eq_of_mul_eq_one_right (huv ζ₀ hmem)]
  exact (norm_sub_le _ _).trans (by linarith)

/-- Schottky estimate on half-discs via Bloch. There is a constant `M`, independent of `g`, `ζ₀` and
`ρ`, such that `‖g ζ‖ ≤ M` for all `ζ ∈ closedBall ζ₀ (ρ / 2)` whenever `0 < ρ`, `g` is holomorphic
on `ball ζ₀ ρ` and omits the values `0` and `1` there, and `‖g ζ₀ - 1‖ ≤ 1 / 2`. -/
private theorem gp_schottky :
    ∃ M : ℝ, ∀ g : ℂ → ℂ, ∀ ζ₀ : ℂ, ∀ ρ : ℝ, 0 < ρ →
      DifferentiableOn ℂ g (Metric.ball ζ₀ ρ) →
      (∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 0) →
      (∀ ζ ∈ Metric.ball ζ₀ ρ, g ζ ≠ 1) →
      ‖g ζ₀ - 1‖ ≤ 1 / 2 →
      ∀ ζ ∈ Metric.closedBall ζ₀ (ρ / 2), ‖g ζ‖ ≤ M := by
  obtain ⟨B, hB, hbound⟩ := gp_bloch_deriv_bound
  refine ⟨Real.exp (Real.pi * Real.exp (6 + 6 / B)), fun g ζ₀ ρ hρ hg h0 h1 hc ζ hζ => ?_⟩
  obtain ⟨H, hH, hH0, hgH⟩ := gp_schottky_aux g ζ₀ ρ hρ hg h0 h1 hc
  have hsub := Metric.closedBall_subset_ball (x := ζ₀) (half_lt_self hρ)
  -- `H '' ball ζ₀ ρ` contains no ball of radius `6`, because `cosh H` omits the odd integers.
  have hderiv : ∀ z ∈ Metric.closedBall ζ₀ (ρ / 2), ‖deriv H z‖ ≤ 6 / (B * (ρ / 2)) := by
    intro z hz
    have hball : Metric.ball z (ρ / 2) ⊆ Metric.ball ζ₀ ρ :=
      Metric.ball_subset_ball' (by linarith [Metric.mem_closedBall.mp hz])
    refine hbound H z (ρ / 2) 6 (half_pos hρ) (hH.mono hball) fun p hp => ?_
    obtain ⟨ω, k, hω, hk⟩ := gp_cosh_odd_net p
    obtain ⟨ζ', hζ', rfl⟩ := hp (by rwa [mem_ball_iff_norm'] : ω ∈ Metric.ball p 6)
    exact (hgH ζ' (hball hζ')).2 k hk
  have hle := (convex_closedBall ζ₀ (ρ / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hH.differentiableAt (Metric.isOpen_ball.mem_nhds (hsub hx))) hderiv
    (Metric.mem_closedBall_self (half_pos hρ).le) hζ
  have hHζ : ‖H ζ‖ ≤ 6 + 6 / B := by
    have h : 6 / (B * (ρ / 2)) * ‖ζ - ζ₀‖ ≤ 6 / B := by
      calc _ ≤ 6 / (B * (ρ / 2)) * (ρ / 2) := by gcongr; exact mem_closedBall_iff_norm.mp hζ
        _ = 6 / B := by field_simp
    linarith [norm_sub_norm_le (H ζ) (H ζ₀)]
  have hcosh : ‖Complex.cosh (H ζ)‖ ≤ Real.exp ‖H ζ‖ := by
    rw [Complex.cosh, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
    linarith [norm_add_le (Complex.exp (H ζ)) (Complex.exp (-H ζ)),
      Complex.norm_exp_le_exp_norm (H ζ), norm_neg (H ζ) ▸ Complex.norm_exp_le_exp_norm (-H ζ)]
  rw [(hgH ζ (hsub hζ)).1, norm_neg]
  refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_mul, show ‖(Real.pi * Complex.I : ℂ)‖ = Real.pi by simp]
  gcongr
  exact hcosh.trans (Real.exp_le_exp.mpr hHζ)

/-- Uniform bound on circles via the exponential map and Schottky. Let `f` be holomorphic on
`ball c R \ {c}` and omit the values `0` and `1` there. Then there is a constant `M`, independent of
`z₁`, such that `‖f z‖ ≤ M` on every circle `‖z - c‖ = ‖z₁ - c‖` through a point `z₁ ≠ c` with
`‖z₁ - c‖ * exp 8 ≤ R` and `‖f z₁ - 1‖ ≤ 1 / 2`. -/
private theorem gp_circle_bound (f : ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : DifferentiableOn ℂ f (Metric.ball c R \ {c}))
    (h0 : ∀ z ∈ Metric.ball c R \ {c}, f z ≠ 0)
    (h1 : ∀ z ∈ Metric.ball c R \ {c}, f z ≠ 1) :
    ∃ M : ℝ, ∀ z₁ z : ℂ, z₁ ≠ c → ‖z₁ - c‖ * Real.exp 8 ≤ R →
      ‖f z₁ - 1‖ ≤ 1 / 2 → ‖z - c‖ = ‖z₁ - c‖ → ‖f z‖ ≤ M := by
  obtain ⟨M, hM⟩ := gp_schottky
  refine ⟨M, fun z₁ z hz₁ hR1 hfz₁ hrr => ?_⟩
  rw [← sub_ne_zero] at hz₁
  have hmaps : Set.MapsTo (fun ζ => c + (z₁ - c) * Complex.exp ζ) (Metric.ball 0 8)
      (Metric.ball c R \ {c}) := fun ζ hζ => by
    refine ⟨?_, by simp [hz₁]⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left ?_ (norm_pos_iff.mpr hz₁)) hR1
    exact (Complex.norm_exp_le_exp_norm ζ).trans_lt (Real.exp_lt_exp.mpr (mem_ball_zero_iff.mp hζ))
  -- `z = c + (z₁ - c) * exp ζ` for `ζ = log ((z - c) / (z₁ - c))`, and `‖ζ‖ ≤ π`.
  have hw : ‖(z - c) / (z₁ - c)‖ = 1 := by rw [norm_div, hrr, div_self (norm_ne_zero_iff.mpr hz₁)]
  have hw0 : (z - c) / (z₁ - c) ≠ 0 := norm_pos_iff.mp (hw ▸ one_pos)
  have hlog := gp_norm_log_le _ hw0 1 hw.le (by rw [hw, inv_one])
  have h := hM (fun ζ => f (c + (z₁ - c) * Complex.exp ζ)) 0 8 (by norm_num)
    (hf.comp (by fun_prop) hmaps) (fun ζ hζ => h0 _ (hmaps hζ)) (fun ζ hζ => h1 _ (hmaps hζ))
    (by simpa using hfz₁) _ (mem_closedBall_zero_iff.mpr (hlog.trans (by linarith [Real.pi_lt_d2])))
  rwa [Complex.exp_log hw0, mul_div_cancel₀ _ hz₁, add_sub_cancel] at h

/-- Maximum modulus on an annulus. If `0 < r₁`, `r₂ < R`, `f` is holomorphic on `ball c R \ {c}` and
`‖f z‖ ≤ M` on the circles `‖z - c‖ = r₁` and `‖z - c‖ = r₂`, then `‖f z‖ ≤ M` whenever
`r₁ < ‖z - c‖ < r₂`. -/
private theorem gp_annulus_max (f : ℂ → ℂ) (c : ℂ) (R r₁ r₂ M : ℝ)
    (hf : DifferentiableOn ℂ f (Metric.ball c R \ {c}))
    (h01 : 0 < r₁) (h2R : r₂ < R)
    (hlo : ∀ z : ℂ, ‖z - c‖ = r₁ → ‖f z‖ ≤ M)
    (hhi : ∀ z : ℂ, ‖z - c‖ = r₂ → ‖f z‖ ≤ M) :
    ∀ z : ℂ, r₁ < ‖z - c‖ → ‖z - c‖ < r₂ → ‖f z‖ ≤ M := by
  intro z h1 h2
  have hcont : Continuous fun w : ℂ => ‖w - c‖ := by fun_prop
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := (fun w => ‖w - c‖) ⁻¹' Set.Ioo r₁ r₂)
    (Metric.isBounded_ball.subset fun w hw => mem_ball_iff_norm.mpr hw.2)
    (hf.mono fun w hw => ?_).diffContOnCl (fun w hw => ?_) (subset_closure ⟨h1, h2⟩)
  · have hw' := hcont.closure_preimage_subset _ hw
    rw [closure_Ioo (h1.trans h2).ne] at hw'
    exact ⟨mem_ball_iff_norm.mpr (hw'.2.trans_lt h2R),
      sub_ne_zero.mp (norm_pos_iff.mp (h01.trans_le hw'.1))⟩
  · have hw' := hcont.frontier_preimage_subset _ hw
    rw [frontier_Ioo (h1.trans h2)] at hw'
    exact hw'.elim (hlo w) (hhi w)

/-- If `f` is differentiable at all points `z ≠ c` near `c` and `‖f z‖ ≤ M` for these `z`, then
`f z` has a finite limit as `z → c` with `z ≠ c`. -/
private theorem gp_limit_of_bounded {f : ℂ → ℂ} {c : ℂ} {M : ℝ}
    (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z) (hM : ∀ᶠ z in 𝓝[≠] c, ‖f z‖ ≤ M) :
    ∃ l : ℂ, Tendsto f (𝓝[≠] c) (𝓝 l) :=
  ⟨_, Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hf
    (Filter.isBoundedUnder_of_eventually_le (a := M + ‖f c‖) (hM.mono fun _ hz =>
      (norm_sub_le _ _).trans (add_le_add_left hz _)))⟩

/-- If `0 < R`, `f` is holomorphic on `ball c R \ {c}` and omits the values `0` and `1` there, and
`‖f z - 1‖ ≤ 1 / 2` for points `z ≠ c` arbitrarily close to `c`, then some constant `M` satisfies
`‖f z‖ ≤ M` at all points `z ≠ c` near `c`. -/
private theorem gp_eventually_bounded (f : ℂ → ℂ) (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball c R \ {c}))
    (h0 : ∀ z ∈ Metric.ball c R \ {c}, f z ≠ 0)
    (h1 : ∀ z ∈ Metric.ball c R \ {c}, f z ≠ 1)
    (hfreq : ∃ᶠ z in 𝓝[≠] c, ‖f z - 1‖ ≤ 1 / 2) :
    ∃ M : ℝ, ∀ᶠ z in 𝓝[≠] c, ‖f z‖ ≤ M := by
  obtain ⟨M, hcirc⟩ := gp_circle_bound f c R hf h0 h1
  have hpick : ∀ s : ℝ, 0 < s → ∃ z, z ≠ c ∧ ‖z - c‖ < s ∧ ‖f z - 1‖ ≤ 1 / 2 := fun s hs => by
    obtain ⟨z, hz, hzs, hzc⟩ := (hfreq.and_eventually
      (sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds c hs) {c})).exists
    exact ⟨z, hzc, mem_ball_iff_norm.mp hzs, hz⟩
  have hexp := Real.exp_pos 8
  obtain ⟨z₁, hz₁, hr₁, hf₁⟩ := hpick (R / Real.exp 8) (by positivity)
  rw [lt_div_iff₀ hexp] at hr₁
  have hz₁0 : 0 < ‖z₁ - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₁)
  refine ⟨M, ?_⟩
  filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds c hz₁0) {c}] with z hz
  have hzr := mem_ball_iff_norm.mp hz.1
  obtain ⟨z₂, hz₂, hr₂, hf₂⟩ := hpick ‖z - c‖ (norm_pos_iff.mpr (sub_ne_zero.mpr hz.2))
  exact gp_annulus_max f c R ‖z₂ - c‖ ‖z₁ - c‖ M hf (norm_pos_iff.mpr (sub_ne_zero.mpr hz₂))
    ((le_mul_of_one_le_right hz₁0.le (Real.one_le_exp (by norm_num))).trans_lt hr₁)
    (fun w => hcirc z₂ w hz₂ ((mul_lt_mul_of_pos_right (hr₂.trans hzr) hexp).trans hr₁).le hf₂)
    (fun w => hcirc z₁ w hz₁ hr₁.le hf₁) z hr₂ hzr

/-- If `f` is differentiable at all points `z ≠ c` near `c` and `ε < ‖f z - w‖` for these `z`, where
`0 < ε`, then, as `z → c` with `z ≠ c`, either `f z` has a finite limit or `‖f z‖ → ∞`. -/
private theorem gp_limit_or_pole {f : ℂ → ℂ} {c w : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hf : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z) (hw : ∀ᶠ z in 𝓝[≠] c, ε < ‖f z - w‖) :
    (∃ l : ℂ, Tendsto f (𝓝[≠] c) (𝓝 l)) ∨ Tendsto (fun z => ‖f z‖) (𝓝[≠] c) atTop := by
  have hne : ∀ᶠ z in 𝓝[≠] c, f z - w ≠ 0 := hw.mono fun z hz => norm_pos_iff.mp (hε.trans hz)
  obtain ⟨l, hl⟩ := gp_limit_of_bounded (f := fun z => (f z - w)⁻¹) (M := ε⁻¹)
    (hf.mp (hne.mono fun z hz hfz => (hfz.sub_const w).inv hz))
    (hw.mono fun z hz => by rw [norm_inv]; exact inv_anti₀ hε hz.le)
  have hfw : f = fun z => w + ((f z - w)⁻¹)⁻¹ := by simp
  rw [hfw]
  rcases eq_or_ne l 0 with rfl | hl0
  · refine Or.inr (tendsto_norm_atTop_iff_cobounded.mpr ((tendsto_const_add_cobounded w).comp ?_))
    exact tendsto_inv₀_nhdsNE_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hl, hne.mono fun _ => inv_ne_zero⟩)
  · exact Or.inl ⟨_, (hl.inv₀ hl0).const_add w⟩

/-- If the fibre `{z ∈ ball c r \ {c} | f z = w}` is finite for some `r` with `0 < r`, then
`f z ≠ w` at all points `z ≠ c` near `c`. -/
private theorem gp_eventually_omit {f : ℂ → ℂ} {c w : ℂ}
    (h : ∃ r : ℝ, 0 < r ∧ Set.Finite {z ∈ Metric.ball c r \ {c} | f z = w}) :
    ∀ᶠ z in 𝓝[≠] c, f z ≠ w := by
  obtain ⟨r, hr, hfin⟩ := h
  filter_upwards [sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds c hr) {c},
    nhdsNE_le_cofinite c hfin.compl_mem_cofinite] with z hz h hzw using h ⟨hz, hzw⟩

/--
**Great Picard theorem.** Suppose $f : \mathbb{C} \to \mathbb{C}$ has an essential isolated
singularity at $c \in \mathbb{C}$. Then there is at most one $w \in \mathbb{C}$ for which some
$r > 0$ makes the set $\{z : 0 < |z - c| < r,\ f(z) = w\}$ finite; that is, with at most one
exception, $f$ takes every complex value infinitely often on every punctured disc around $c$.

Source: Great Picard theorem, E. Picard 1879; see Ahlfors, Complex Analysis; Lean
is essential isolated singularity version with finite-fiber exceptional set subsingleton, at most
one value finitely often near c.

Proves `Wanted` entry `greatPicard`.
-/
theorem greatPicard
    {f : ℂ → ℂ} {c : ℂ} (hf : IsEssentialIsolatedSingularityAt f c) :
    Set.Subsingleton
      {w : ℂ | ∃ r : ℝ, 0 < r ∧ Set.Finite {z ∈ Metric.ball c r \ {c} | f z = w}} := by
  intro w₁ hw₁ w₂ hw₂
  by_contra hne
  obtain ⟨⟨r, hr, hf⟩, hlim, hpole⟩ := hf
  have hw : w₂ - w₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hball := sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds c hr) {c}
  have hdiff : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ f z := by
    filter_upwards [hball] with z hz
    exact hf.differentiableAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds hz)
  -- As `f` has neither a limit nor a pole at `c`, it takes values close to `w₂` near `c`.
  have hfreq : ∃ᶠ z in 𝓝[≠] c, ‖f z - w₂‖ ≤ ‖w₂ - w₁‖ / 2 := fun h =>
    (gp_limit_or_pole (half_pos (norm_pos_iff.mpr hw)) hdiff
      (h.mono fun z => not_le.mp)).elim hlim hpole
  -- Hence `(f - w₁) / (w₂ - w₁)`, which omits `0` and `1` near `c`, is bounded near `c`.
  obtain ⟨R, hR, h⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.inter_mem hball ((gp_eventually_omit hw₁).and (gp_eventually_omit hw₂)))
  obtain ⟨M, hM⟩ := gp_eventually_bounded (fun z => (f z - w₁) / (w₂ - w₁)) c R hR
    (((hf.mono fun z hz => (h hz).1).sub_const _).div_const _)
    (fun z hz => div_ne_zero (sub_ne_zero.mpr (h hz).2.1) hw)
    (fun z hz hz1 => (h hz).2.2 (sub_left_injective ((div_eq_one_iff_eq hw).mp hz1)))
    (hfreq.mono fun z hz => by
      rw [div_sub_one hw, sub_sub_sub_cancel_right, norm_div, div_le_iff₀ (norm_pos_iff.mpr hw)]
      linarith)
  obtain ⟨l, hl⟩ := gp_limit_of_bounded (hdiff.mono fun z hz => (hz.sub_const w₁).div_const _) hM
  exact hlim ⟨w₁ + (w₂ - w₁) * l, by
    simpa [mul_div_cancel₀ _ hw] using (hl.const_mul (w₂ - w₁)).const_add w₁⟩

/-- **Little Picard theorem.** A nonconstant entire function $g : \mathbb{C} \to \mathbb{C}$
omits at most one complex value. This follows by applying Great Picard at infinity. -/
theorem littlePicard {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hnc : ¬ ∃ c, ∀ z, g z = c) :
    Set.Subsingleton {w : ℂ | ∀ z, g z ≠ w} := by
  intro a ha b hb
  let G (z : ℂ) := g z⁻¹
  have hinv : Tendsto (Inv.inv : ℂ → ℂ) (cocompact ℂ) (𝓝[≠] 0) := by
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded'
  have hess : IsEssentialIsolatedSingularityAt G 0 := by
    refine ⟨⟨1, zero_lt_one, fun z hz ↦ ?_⟩, ?_, ?_⟩
    · have hz0 : z ≠ 0 := hz.2
      exact ((hg z⁻¹).comp z (differentiableAt_id.inv hz0)).differentiableWithinAt
    · rintro ⟨c, hc⟩
      have hlim : Tendsto g (cocompact ℂ) (𝓝 c) := by
        simpa [Function.comp_def, G] using hc.comp hinv
      exact hnc ⟨c, fun z ↦ hg.apply_eq_of_tendsto_cocompact z hlim⟩
    · intro h
      -- A pole at infinity would make the entire reciprocal of g - a tend to zero.
      have hlim : Tendsto g (cocompact ℂ) (cobounded ℂ) := by
        simpa [Function.comp_def, G] using (tendsto_norm_atTop_iff_cobounded.mp h).comp hinv
      have hdiff := (hg.sub_const a).inv (fun z ↦ sub_ne_zero.mpr (ha z))
      have heq := hdiff.apply_eq_of_tendsto_cocompact 0
        (tendsto_inv₀_cobounded.comp ((tendsto_sub_const_cobounded a).comp hlim))
      exact inv_ne_zero (sub_ne_zero.mpr (ha 0)) heq
  have exceptional (w : ℂ) (hw : ∀ z, g z ≠ w) :
      ∃ r : ℝ, 0 < r ∧ Set.Finite {z ∈ Metric.ball 0 r \ {0} | G z = w} := by
    refine ⟨1, zero_lt_one, Set.finite_empty.subset ?_⟩
    exact fun z hz ↦ (hw z⁻¹ hz.2).elim
  exact greatPicard hess (exceptional a ha) (exceptional b hb)

end MathlibExt.Analysis.Complex.GreatPicardWanted
