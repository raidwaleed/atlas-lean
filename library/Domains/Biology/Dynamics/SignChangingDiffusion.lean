/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.FisherKPPClassification
public import MathlibExt.Dynamics.PoincareBendixson
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Instances.Real.Lemmas
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# Smooth monotone travelling waves with sign-changing diffusivity

For `lambda > 0` and `Di > 4 Dg > 0` the aggregation diffusivity
`D(u) = Di (1 - 4 u + 3 u ^ 2) + Dg (4 u - 3 u ^ 2)` is positive on `[0, α) ∪ (β, 1]` and
negative on `(α, β)` for two zeros `0 < α < β < 1`. This file proves
`exists_smooth_monotone_wave` (Li, van Heijster, Marangell and Simpson 2020, Theorem 1): for
every speed `c ≥ 2 √(lambda Di)` there is a `C¹`, nonincreasing profile `u` from `1` to `0`
whose flux `D(u) u'` has derivative `-c u' - lambda u (1 - u)` at every point, including the
points where `D(u) = 0`.

## Proof

Along a decreasing wave, the squared flux `Q = (D(u) u')²`, read as a function of `u`, solves
`Q' = ± 2 c √Q - 2 F(u)` with `F = D R`. The three intervals `(0, α)`, `(α, β)`, `(β, 1)` each
join a saddle (`α` or `1`) to a node (`0` or `β`). On each of them, in the distance `t` from the
saddle:

* a solution of `Q' = 2 G(t) - 2 c √Q`, `Q(0) = 0`, is the uniform limit of the solutions with
  the Lipschitz cut-off `√(max Q δ²)`; they are uniformly Cauchy because `-√` is nonincreasing;
* `Q > 0` inside, and the barrier `Q ≤ (c / 2)² (distance to the node)²` holds because
  `c² ≥ 4 lambda Di` and `Di > 4 Dg`;
* comparison with `(m ± ε)² t²` gives `√Q / t → m` at the saddle, where
  `m² + c m = G′₊(0) = g(0)` uses the right derivative;
* at `β` on the two adjoining segments, a logarithmic escape argument followed by comparison
  gives the same slow characteristic root from both sides.

The glued flux `P(u)` is differentiable on `(0, 1)`, the slope `q = P / D` extends continuously
and negatively through `α` and `β`, and inverting `z(u) = ∫ du / q` gives the profile.

## References

* Y. Li, P. van Heijster, R. Marangell and M. J. Simpson, *Travelling wave solutions in a
  negative nonlinear diffusion-reaction model*, J. Math. Biol. 81 (2020), 1495–1522,
  Theorem 1, https://doi.org/10.1007/s00285-020-01547-1.
-/

@[expose] public section

namespace WantedExt.Biology.SignChangingDiffusionWanted

open Filter Topology Set
open scoped ContDiff

/-- Diffusivity of isolated (`Di`) and grouped (`Dg`) agents:
`D(s) = Di * (1 - 4 * s + 3 * s ^ 2) + Dg * (4 * s - 3 * s ^ 2)`. -/
def diffusivity (Di Dg s : ℝ) : ℝ :=
  Di * (1 - 4 * s + 3 * s ^ 2) + Dg * (4 * s - 3 * s ^ 2)

/-- Logistic reaction with proliferation rate `lambda`. -/
def reaction (lambda s : ℝ) : ℝ := lambda * s * (1 - s)

/-- A classical, non-shock-fronted profile for `U(x,t) = u(x - c*t)` solving
`U_t = (D(U) U_x)_x + R(U)`. Here smoothness means `C¹` regularity with a pointwise
differentiable flux. The flux equation also holds at zeros of `D`. -/
def IsSmoothWaveProfile (Di Dg lambda c : ℝ) (u : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧
    ∀ z : ℝ, HasDerivAt (fun y => diffusivity Di Dg (u y) * deriv u y)
      (-c * deriv u z - reaction lambda (u z)) z

/-! ### Existence for `Q' = 2 G - 2 c √Q` -/

private lemma sqrt_cut_lipschitz {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    |√(max a (d ^ 2)) - √(max b (d ^ 2))| ≤ |a - b| / (2 * d) := by
  set A := max a (d ^ 2) with hA
  set B := max b (d ^ 2) with hB
  have hA0 : d ^ 2 ≤ A := le_max_right _ _
  have hB0 : d ^ 2 ≤ B := le_max_right _ _
  have hsA : d ≤ √A := Real.le_sqrt_of_sq_le hA0
  have hsB : d ≤ √B := Real.le_sqrt_of_sq_le hB0
  have hAB : |A - B| ≤ |a - b| := abs_max_sub_max_le_abs a b (d ^ 2)
  have key : (√A - √B) * (√A + √B) = A - B := by
    have h1 := Real.sq_sqrt (le_trans (sq_nonneg d) hA0)
    have h2 := Real.sq_sqrt (le_trans (sq_nonneg d) hB0)
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  calc |√A - √B| * (2 * d) ≤ |√A - √B| * (√A + √B) := by gcongr; linarith
    _ = |A - B| := by
      rw [← abs_of_pos (show 0 < √A + √B by linarith), ← abs_mul, key]
    _ ≤ |a - b| := hAB

private lemma sqrt_cut_sub_le {d : ℝ} (hd : 0 < d) (a : ℝ) :
    0 ≤ √(max a (d ^ 2)) - √a ∧ √(max a (d ^ 2)) - √a ≤ d := by
  refine ⟨sub_nonneg.2 (Real.sqrt_le_sqrt (le_max_left _ _)), ?_⟩
  have hs := Real.sqrt_nonneg a
  have ha : a ≤ √a ^ 2 := by
    rcases le_total 0 a with h | h
    · rw [Real.sq_sqrt h]
    · nlinarith
  have : √(max a (d ^ 2)) ≤ √a + d :=
    Real.sqrt_le_iff.2 ⟨by positivity, max_le (by nlinarith) (by nlinarith)⟩
  linarith

private lemma abs_sqrt_sub_sqrt_le (a b : ℝ) : |√a - √b| ≤ √|a - b| := by
  have hx := Real.sqrt_nonneg a
  have hy := Real.sqrt_nonneg b
  have sq_eq : ∀ x : ℝ, √x ^ 2 = max x 0 := fun x => by
    rcases le_total 0 x with h | h
    · rw [Real.sq_sqrt h, max_eq_left h]
    · rw [Real.sqrt_eq_zero'.2 h, max_eq_right h]; ring
  have h1 : |√a ^ 2 - √b ^ 2| ≤ |a - b| := by
    rw [sq_eq, sq_eq]; exact abs_max_sub_max_le_abs a b 0
  rw [Real.le_sqrt (abs_nonneg _) (abs_nonneg _), sq_abs]
  refine le_trans ?_ h1
  rcases le_total (√a) (√b) with h | h
  · rw [abs_of_nonpos (by nlinarith)]; nlinarith
  · rw [abs_of_nonneg (by nlinarith)]; nlinarith

private lemma tendstoUniformlyOn_of_abs_le {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : Set ℝ}
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n, ∀ x ∈ s, |F n x - f x| ≤ b n) :
    TendstoUniformlyOn F f atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn x hx
  rw [Real.dist_eq, abs_sub_comm]
  exact (h n x hx).trans_lt hn

private lemma exists_sqrt_ode_aux {G : ℝ → ℝ} (hG : Continuous G) {c : ℝ} (hc : 0 < c)
    (t₀ : ℝ) : ∃ Q : ℝ → ℝ, Q t₀ = 0 ∧ (∀ T, ContinuousOn Q (Icc t₀ T)) ∧
      ∀ t, t₀ < t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t := by
  set δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => by positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set f : ℕ → ℝ → ℝ → ℝ := fun n t x => 2 * G t - 2 * c * √(max x (δ n ^ 2)) with hf
  have hfc : ∀ n, Continuous (Function.uncurry (f n)) := fun n =>
    (continuous_const.mul (hG.comp continuous_fst)).sub
      (continuous_const.mul ((continuous_snd.max continuous_const).sqrt))
  have hfl : ∀ n t, LipschitzWith ⟨c / δ n, (div_pos hc (hδpos n)).le⟩ (f n t) := by
    intro n t
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simp only [Real.dist_eq, hf]
    have := sqrt_cut_lipschitz (hδpos n) x y
    have hδn := hδpos n
    calc |2 * G t - 2 * c * √(max x (δ n ^ 2)) - (2 * G t - 2 * c * √(max y (δ n ^ 2)))|
        = 2 * c * |√(max x (δ n ^ 2)) - √(max y (δ n ^ 2))| := by
          rw [show 2 * G t - 2 * c * √(max x (δ n ^ 2)) - (2 * G t - 2 * c * √(max y (δ n ^ 2)))
            = -(2 * c) * (√(max x (δ n ^ 2)) - √(max y (δ n ^ 2))) by ring, abs_mul, abs_neg,
            abs_of_pos (by positivity)]
      _ ≤ 2 * c * (|x - y| / (2 * δ n)) := by gcongr
      _ = c / δ n * |x - y| := by field_simp
  choose X hX using fun n =>
    (MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_global_exists_of_global_lipschitz
      (f n) t₀ 0 _ (hfc n) (hfl n)).exists
  have hXd : ∀ n t, HasDerivAt (X n) (f n t (X n t)) t := fun n => (hX n).2
  have hX0 : ∀ n, X n t₀ = 0 := fun n => (hX n).1
  have one : ∀ n m t, t₀ ≤ t → X n t - X m t ≤ 4 * c * (δ n + δ m) * (t - t₀) := by
    intro n m t ht
    have hδn := hδpos n
    have hδm := hδpos m
    refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => X n s - X m s)
      (f' := fun s => f n s (X n s) - f m s (X m s))
      (B := fun s => 4 * c * (δ n + δ m) * (s - t₀)) (B' := fun _ => 4 * c * (δ n + δ m))
      (fun s _ => ((hXd n s).sub (hXd m s)).continuousAt.continuousWithinAt)
      (fun s _ => ((hXd n s).sub (hXd m s)).hasDerivWithinAt) (by simp [hX0])
      (by fun_prop) (fun s _ => ?_) (fun s hs heq => ?_) ⟨ht, le_rfl⟩
    · simpa using (((hasDerivAt_id s).sub_const t₀).const_mul
        (4 * c * (δ n + δ m))).hasDerivWithinAt
    · have hpos : 0 ≤ 4 * c * (δ n + δ m) * (s - t₀) :=
        mul_nonneg (by positivity) (sub_nonneg.2 hs.1)
      have heq' : X n s - X m s = 4 * c * (δ n + δ m) * (s - t₀) := heq
      have hge : X m s ≤ X n s := by linarith
      have h1 := sqrt_cut_sub_le (hδpos n) (X n s)
      have h2 := sqrt_cut_sub_le (hδpos m) (X m s)
      have h3 : √(X m s) ≤ √(X n s) := Real.sqrt_le_sqrt hge
      have hA : -(δ m) ≤ √(max (X n s) (δ n ^ 2)) - √(max (X m s) (δ m ^ 2)) := by linarith
      simp only [hf]
      nlinarith [mul_le_mul_of_nonneg_left hA hc.le]
  have hest : ∀ n m t, t₀ ≤ t → |X n t - X m t| ≤ 4 * c * (δ n + δ m) * (t - t₀) := by
    intro n m t ht
    rw [abs_le]
    refine ⟨?_, one n m t ht⟩
    have := one m n t ht
    linarith
  set Q : ℝ → ℝ := fun t => limUnder atTop (fun n => X n t) with hQ
  have hQlim : ∀ t, t₀ ≤ t → Tendsto (fun n => X n t) atTop (𝓝 (Q t)) := by
    intro t ht
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ?_)
    refine cauchySeq_of_le_tendsto_0 (fun N => 8 * c * δ N * (t - t₀)) (fun n m N hn hm => ?_) ?_
    · rw [Real.dist_eq]
      refine (hest n m t ht).trans ?_
      have hn' : δ n ≤ δ N := by
        simp only [hδ]; gcongr
      have hm' : δ m ≤ δ N := by
        simp only [hδ]; gcongr
      have := sub_nonneg.2 ht
      calc 4 * c * (δ n + δ m) * (t - t₀) ≤ 4 * c * (δ N + δ N) * (t - t₀) := by gcongr
        _ = 8 * c * δ N * (t - t₀) := by ring
    · simpa using ((hδlim.const_mul (8 * c)).mul_const (t - t₀))
  have hXQ : ∀ n t, t₀ ≤ t → |X n t - Q t| ≤ 4 * c * δ n * (t - t₀) := by
    intro n t ht
    have h1 : Tendsto (fun m => |X n t - X m t|) atTop (𝓝 (|X n t - Q t|)) :=
      ((tendsto_const_nhds.sub (hQlim t ht))).abs
    have h2 : Tendsto (fun m => 4 * c * (δ n + δ m) * (t - t₀)) atTop
        (𝓝 (4 * c * (δ n + 0) * (t - t₀))) :=
      ((tendsto_const_nhds.add hδlim).const_mul (4 * c)).mul_const _
    have := le_of_tendsto_of_tendsto' h1 h2 (fun m => hest n m t ht)
    simpa using this
  refine ⟨Q, ?_, fun T => ?_, fun t ht => ?_⟩
  · have := hQlim t₀ le_rfl
    simp only [hX0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  · have hu : TendstoUniformlyOn X Q atTop (Icc t₀ T) := by
      refine tendstoUniformlyOn_of_abs_le (b := fun n => 4 * c * δ n * |T - t₀|) ?_ ?_
      · simpa using ((hδlim.const_mul (4 * c)).mul_const |T - t₀|)
      · intro n x hx
        refine (hXQ n x hx.1).trans ?_
        have : x - t₀ ≤ |T - t₀| := by
          rw [abs_of_nonneg (by linarith [hx.1, hx.2])]; linarith [hx.2]
        have := hδpos n
        gcongr
    exact hu.continuousOn (Frequently.of_forall fun n =>
      fun x _ => (hXd n x).continuousAt.continuousWithinAt)
  · set T := t + 1
    have hb : Tendsto (fun n => 2 * c * (δ n + √(4 * c * δ n * (T - t₀))))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => √(4 * c * δ n * (T - t₀))) atTop (𝓝 0) := by
        have := ((hδlim.const_mul (4 * c)).mul_const (T - t₀)).sqrt
        simpa using this
      simpa using (hδlim.add h1).const_mul (2 * c)
    have hu : TendstoUniformlyOn (fun n x => f n x (X n x))
        (fun x => 2 * G x - 2 * c * √(Q x)) atTop (Ioo t₀ T) := by
      refine tendstoUniformlyOn_of_abs_le hb fun n x hx => ?_
      have h1 := sqrt_cut_sub_le (hδpos n) (X n x)
      have h2 := abs_sqrt_sub_sqrt_le (X n x) (Q x)
      have h3 : √|X n x - Q x| ≤ √(4 * c * δ n * (T - t₀)) := by
        refine Real.sqrt_le_sqrt ((hXQ n x hx.1.le).trans ?_)
        have := hδpos n
        gcongr
        linarith [hx.2]
      simp only [hf]
      rw [show 2 * G x - 2 * c * √(max (X n x) (δ n ^ 2)) - (2 * G x - 2 * c * √(Q x))
        = -(2 * c) * ((√(max (X n x) (δ n ^ 2)) - √(X n x)) + (√(X n x) - √(Q x))) by ring,
        abs_mul, abs_neg, abs_of_pos (by positivity)]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg h1.1]
      linarith [h1.2]
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hu
      (Eventually.of_forall fun n x _ => hXd n x) (fun x hx => hQlim x hx.1.le)
      ⟨ht, by linarith⟩

/-- Existence of a forward solution of `Q' = 2 G - 2 c √Q`, `Q(0) = 0`, for `c > 0`
and continuous `G` vanishing on `(-∞, 0]`. -/
private lemma exists_sqrt_ode {G : ℝ → ℝ} (hG : Continuous G) (hG0 : ∀ t ≤ 0, G t = 0)
    {c : ℝ} (hc : 0 < c) : ∃ Q : ℝ → ℝ, Q 0 = 0 ∧
      ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t := by
  obtain ⟨Q, hQ0, hQc, hQd⟩ := exists_sqrt_ode_aux hG hc (-1)
  have hint : interior (Icc (-1 : ℝ) 0) = Ioo (-1) 0 := interior_Icc
  have hanti : AntitoneOn Q (Icc (-1) 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hQc 0)
      (fun x hx => ?_) (fun x hx => ?_) <;> rw [hint] at hx
    · exact (hQd x hx.1).differentiableAt.differentiableWithinAt
    · rw [(hQd x hx.1).deriv, hG0 x hx.2.le]
      have := Real.sqrt_nonneg (Q x)
      nlinarith
  have hle : ∀ x ∈ Icc (-1 : ℝ) 0, Q x ≤ 0 := fun x hx => by
    have := hanti ⟨le_rfl, by norm_num⟩ hx hx.1
    rwa [hQ0] at this
  have hmono : MonotoneOn Q (Icc (-1) 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hQc 0)
      (fun x hx => ?_) (fun x hx => ?_) <;> rw [hint] at hx
    · exact (hQd x hx.1).differentiableAt.differentiableWithinAt
    · rw [(hQd x hx.1).deriv, hG0 x hx.2.le,
        Real.sqrt_eq_zero'.2 (hle x (Ioo_subset_Icc_self hx))]
      simp
  have h0 : Q 0 = 0 := by
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    rw [hQ0] at this
    exact le_antisymm (hle 0 ⟨by norm_num, le_rfl⟩) this
  exact ⟨Q, h0, fun t ht => hQd t (by linarith)⟩

/-! ### One-sided limits and comparison -/

private lemma tendsto_const_sub_nhdsLT (a : ℝ) :
    Tendsto (fun u => a - u) (𝓝[<] a) (𝓝[>] 0) := by
  simpa using ContinuousWithinAt.tendsto_nhdsWithin (f := fun u => a - u) (s := Iio a) (x := a)
    (t := Ioi 0) (by fun_prop) fun u hu => sub_pos.2 hu

private lemma tendsto_sub_const_nhdsGT (a : ℝ) :
    Tendsto (fun u => u - a) (𝓝[>] a) (𝓝[>] 0) := by
  simpa using ContinuousWithinAt.tendsto_nhdsWithin (f := fun u => u - a) (s := Ioi a) (x := a)
    (t := Ioi 0) (by fun_prop) fun u hu => sub_pos.2 hu

private lemma tendsto_sub_const_nhdsLT (a b : ℝ) :
    Tendsto (fun u => u - a) (𝓝[<] b) (𝓝[<] (b - a)) :=
  (show ContinuousWithinAt (fun u : ℝ => u - a) (Iio b) b by fun_prop).tendsto_nhdsWithin
    fun _ hu => sub_lt_sub_right hu a

private lemma tendsto_const_sub_nhdsGT (a b : ℝ) :
    Tendsto (fun u => a - u) (𝓝[>] b) (𝓝[<] (a - b)) :=
  (show ContinuousWithinAt (fun u : ℝ => a - u) (Ioi b) b by fun_prop).tendsto_nhdsWithin
    fun _ hu => sub_lt_sub_left hu a

/-- If `K > 0`, `b < L` and `f` has derivative `f' v ≤ -K / (L - v)` at every `v ∈ [b, L)`,
then `f` tends to `-∞` at `L` from the left. -/
private lemma tendsto_atBot_of_deriv_le {f f' : ℝ → ℝ} {L K b : ℝ} (hK : 0 < K) (hb : b < L)
    (hf : ∀ v ∈ Ico b L, HasDerivAt f (f' v) v) (h : ∀ v ∈ Ico b L, f' v ≤ -(K / (L - v))) :
    Tendsto f (𝓝[<] L) atBot := by
  have hd : ∀ v ∈ Ico b L,
      HasDerivAt (fun s => f s - K * Real.log (L - s)) (f' v + K / (L - v)) v := fun v hv => by
    convert (hf v hv).sub ((((hasDerivAt_id' v).const_sub L).log
      (sub_pos.2 hv.2).ne').const_mul K) using 1
    ring
  have hanti : AntitoneOn (fun s => f s - K * Real.log (L - s)) (Ico b L) :=
    antitoneOn_of_deriv_nonpos (convex_Ico b L)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv)).differentiableAt.differentiableWithinAt)
      fun v hv => by
        rw [(hd v (interior_subset hv)).deriv]
        linarith [h v (interior_subset hv)]
  refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_right _ (f b - K * Real.log (L - b))
    ((Real.tendsto_log_nhdsGT_zero.comp (tendsto_const_sub_nhdsLT L)).const_mul_atBot hK))
  filter_upwards [Ioo_mem_nhdsLT hb] with v hv
  have := hanti ⟨le_rfl, hb⟩ ⟨hv.1.le, hv.2⟩ hv.1.le
  simp only [Function.comp_apply] at this ⊢
  linarith

/-- Comparison from above on `[a, b]`, `0 ≤ a`: a solution `Q` of `Q' = 2 G - 2 c √Q` on `[0, ∞)`
with `Q a ≤ B a` stays below a differentiable `B` with `2 G - 2 c √B < B'` on `[a, b)`. -/
private lemma sol_le_of_lt {G Q B B' : ℝ → ℝ} {c a b : ℝ} (ha : 0 ≤ a)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hBd : ∀ x, HasDerivAt B (B' x) x) (h0 : Q a ≤ B a)
    (hlt : ∀ x ∈ Ico a b, 2 * G x - 2 * c * √(B x) < B' x) : ∀ x ∈ Icc a b, Q x ≤ B x :=
  image_le_of_deriv_right_lt_deriv_boundary'
    (fun x hx => (hQd x (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hQd x (ha.trans hx.1)).hasDerivWithinAt) h0
    (fun x _ => (hBd x).continuousAt.continuousWithinAt) (fun x _ => (hBd x).hasDerivWithinAt)
    fun x hx heq => by rw [heq]; exact hlt x hx

/-- Comparison from below on `[a, b]`, `0 ≤ a`: a solution `Q` of `Q' = 2 G - 2 c √Q` on `[0, ∞)`
with `B a ≤ Q a` stays above a differentiable `B` with `B' < 2 G - 2 c √B` on `[a, b)`. -/
private lemma le_sol_of_lt {G Q B B' : ℝ → ℝ} {c a b : ℝ} (ha : 0 ≤ a)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hBd : ∀ x, HasDerivAt B (B' x) x) (h0 : B a ≤ Q a)
    (hlt : ∀ x ∈ Ico a b, B' x < 2 * G x - 2 * c * √(B x)) : ∀ x ∈ Icc a b, B x ≤ Q x :=
  image_le_of_deriv_right_lt_deriv_boundary'
    (fun x _ => (hBd x).continuousAt.continuousWithinAt) (fun x _ => (hBd x).hasDerivWithinAt) h0
    (fun x hx => (hQd x (ha.trans hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (hQd x (ha.trans hx.1)).hasDerivWithinAt)
    fun x hx heq => by rw [← heq]; exact hlt x hx

private lemma hasDerivAt_sq_sub (p L x : ℝ) :
    HasDerivAt (fun t => p ^ 2 * (L - t) ^ 2) (-(2 * p ^ 2 * (L - x))) x := by
  convert (((hasDerivAt_id' x).const_sub L).pow 2).const_mul (p ^ 2) using 1
  push_cast; ring

private lemma hasDerivAt_sq_add (p θ x : ℝ) :
    HasDerivAt (fun t => p ^ 2 * t ^ 2 + θ * t) (2 * p ^ 2 * x + θ) x := by
  convert ((hasDerivAt_pow 2 x).const_mul (p ^ 2)).add ((hasDerivAt_id' x).const_mul θ) using 1
  push_cast; ring

/-! ### A saddle-to-node segment -/

private lemma exists_lt_of_hasDerivAt_pos {f : ℝ → ℝ} {f' x a : ℝ} (hf : HasDerivAt f f' x)
    (hf' : 0 < f') (ha : a < x) : ∃ y ∈ Ioo a x, f y < f x := by
  obtain ⟨y, hy1, hy2⟩ := (((hasDerivAt_iff_tendsto_slope_left_right.1 hf).1.eventually
    (lt_mem_nhds hf')).and (Ioo_mem_nhdsLT ha)).exists
  rw [slope_comm, slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 hy2.2)] at hy1
  exact ⟨y, hy2, sub_pos.1 hy1⟩

private lemma seg_pos {G Q : ℝ → ℝ} {c L : ℝ} (hQ0 : Q 0 = 0)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGpos : ∀ t ∈ Ioo 0 L, 0 < G t) : ∀ t ∈ Ioo 0 L, 0 < Q t := by
  intro t1 ht1
  by_contra hneg
  rw [not_lt] at hneg
  have hs : √(Q t1) = 0 := Real.sqrt_eq_zero'.2 hneg
  have hd := hQd t1 ht1.1.le
  rw [hs] at hd
  obtain ⟨t2, ht2, hlt⟩ :=
    exists_lt_of_hasDerivAt_pos hd (by have := hGpos t1 ht1; linarith) ht1.1
  have hcont : ContinuousOn Q (Icc 0 t1) := fun x hx =>
    (hQd x hx.1).continuousAt.continuousWithinAt
  obtain ⟨tm, htm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.2 ht1.1.le⟩ hcont
  have hle2 : Q tm ≤ Q t2 := hmin ⟨ht2.1.le, ht2.2.le⟩
  have htm0 : tm ≠ 0 := by rintro rfl; linarith
  have htm1 : tm ≠ t1 := by rintro rfl; linarith
  have htmI : tm ∈ Ioo 0 t1 :=
    ⟨lt_of_le_of_ne htm.1 (Ne.symm htm0), lt_of_le_of_ne htm.2 htm1⟩
  have hloc : IsLocalMin Q tm := hmin.isLocalMin (Icc_mem_nhds htmI.1 htmI.2)
  have hd2 := hloc.hasDerivAt_eq_zero (hQd tm htm.1)
  rw [Real.sqrt_eq_zero'.2 (by linarith)] at hd2
  have := hGpos tm ⟨htmI.1, htmI.2.trans ht1.2⟩
  linarith

private lemma seg_barrier {G Q h : ℝ → ℝ} {c L : ℝ} (hc : 0 < c) (hQ0 : Q 0 = 0)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t) (hh : ∀ t ∈ Ico 0 L, h t < c ^ 2 / 4) :
    ∀ t ∈ Icc 0 L, Q t ≤ (c / 2) ^ 2 * (L - t) ^ 2 := by
  refine sol_le_of_lt le_rfl hQd (hasDerivAt_sq_sub (c / 2) L) (by rw [hQ0]; positivity)
    fun x hx => ?_
  have hLx : 0 < L - x := sub_pos.2 hx.2
  rw [← mul_pow, Real.sqrt_sq (by positivity), hGh x (Ico_subset_Icc_self hx)]
  nlinarith [mul_pos hLx (sub_pos.2 (hh x hx))]

private lemma sqrt_div_le_of_le {q p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (h : q ≤ p ^ 2 * r ^ 2) :
    √q / r ≤ p := by
  rw [div_le_iff₀ hr]
  exact Real.sqrt_le_iff.2 ⟨by positivity, by rwa [mul_pow]⟩

private lemma le_sqrt_div_of_le {q p r : ℝ} (hr : 0 < r) (h : p ^ 2 * r ^ 2 ≤ q) :
    p ≤ √q / r := by
  rw [le_div_iff₀ hr]
  exact Real.le_sqrt_of_sq_le (by rwa [mul_pow])

private lemma le_of_forall_le_add_mul {x y t : ℝ} (ht : 0 < t) (h : ∀ θ > 0, x ≤ y + θ * t) :
    x ≤ y :=
  le_of_forall_pos_le_add fun ε hε => by
    simpa [div_mul_cancel₀ _ ht.ne'] using h (ε / t) (div_pos hε ht)

private lemma seg_saddle {G Q g : ℝ → ℝ} {c m L : ℝ} (hc : 0 < c) (hm : 0 < m) (hL : 0 < L)
    (hQ0 : Q 0 = 0) (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGg : ∀ t ∈ Icc 0 L, G t = t * g t) (hg : ContinuousAt g 0)
    (hgm : g 0 = m ^ 2 + c * m) : Tendsto (fun t => √(Q t) / t) (𝓝[>] 0) (𝓝 m) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- lower bound
    set p := (max a 0 + m) / 2 with hp
    have hp0 : 0 < p := by have := le_max_right a 0; rw [hp]; linarith
    have hpm : p < m := by
      rw [hp]; have := max_lt ha hm; linarith
    have hap : a < p := by rw [hp]; have := le_max_left a 0; have := max_lt ha hm; linarith
    have hlt : p ^ 2 + c * p < g 0 := by rw [hgm]; nlinarith
    obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 (hg.eventually (lt_mem_nhds hlt))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hL)] with t ht
    refine lt_of_lt_of_le hap (le_sqrt_div_of_le ht.1 ?_)
    refine le_of_forall_le_add_mul ht.1 fun θ hθ => ?_
    have := le_sol_of_lt (b := t) le_rfl hQd (hasDerivAt_sq_add p (-θ)) (by simp [hQ0])
      (fun x hx => ?_) t ⟨ht.1.le, le_rfl⟩
    · linarith
    have hx0 := hx.1
    have hsq : √(p ^ 2 * x ^ 2 + -θ * x) ≤ p * x :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    have hgx : p ^ 2 + c * p < g x := hδg (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
      linarith [hx.2, ht.2, min_le_left δ L])
    rw [hGg x ⟨hx0, by linarith [hx.2, ht.2, min_le_right δ L]⟩]
    nlinarith [mul_le_mul_of_nonneg_left hsq hc.le, mul_le_mul_of_nonneg_left hgx.le hx0]
  · -- upper bound
    set p := (m + a) / 2 with hp
    have hp0 : 0 < p := by rw [hp]; linarith
    have hpm : m < p := by rw [hp]; linarith
    have hap : p < a := by rw [hp]; linarith
    have hlt : g 0 < p ^ 2 + c * p := by rw [hgm]; nlinarith
    obtain ⟨δ, hδ, hδg⟩ := Metric.eventually_nhds_iff.1 (hg.eventually (gt_mem_nhds hlt))
    filter_upwards [Ioo_mem_nhdsGT (lt_min hδ hL)] with t ht
    refine lt_of_le_of_lt (sqrt_div_le_of_le hp0.le ht.1 ?_) hap
    refine le_of_forall_le_add_mul ht.1 fun θ hθ => sol_le_of_lt (b := t) le_rfl hQd
      (hasDerivAt_sq_add p θ) (by simp [hQ0]) (fun x hx => ?_) t ⟨ht.1.le, le_rfl⟩
    have hx0 := hx.1
    have hsq : p * x ≤ √(p ^ 2 * x ^ 2 + θ * x) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hgx : g x < p ^ 2 + c * p := hδg (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0]
      linarith [hx.2, ht.2, min_le_left δ L])
    rw [hGg x ⟨hx0, by linarith [hx.2, ht.2, min_le_right δ L]⟩]
    nlinarith [mul_le_mul_of_nonneg_left hsq hc.le, mul_le_mul_of_nonneg_left hgx.le hx0]

/-! ### The slow approach to the node -/

/-- If `κ > 0`, `b < L` and `f` has derivative `f'` on `[b, L)` with
`f' v (L - v) + 2 f v + κ (L - v)² ≤ 0` there, then `f s / (L - s)²` tends to `-∞` at `L` from
the left: its derivative is at most `-κ / (L - s)`. -/
private lemma tendsto_ratio_atBot {f f' : ℝ → ℝ} {L κ b : ℝ} (hκ : 0 < κ) (hb : b < L)
    (hf : ∀ v ∈ Ico b L, HasDerivAt f (f' v) v)
    (h : ∀ v ∈ Ico b L, f' v * (L - v) + 2 * f v + κ * (L - v) ^ 2 ≤ 0) :
    Tendsto (fun s => f s / (L - s) ^ 2) (𝓝[<] L) atBot := by
  refine tendsto_atBot_of_deriv_le (f' := fun v => (f' v * (L - v) + 2 * f v) / (L - v) ^ 3)
    hκ hb (fun v hv => ?_) fun v hv => ?_
  · have hne : L - v ≠ 0 := (sub_pos.2 hv.2).ne'
    convert (hf v hv).div (((hasDerivAt_id' v).const_sub L).pow 2) (pow_ne_zero 2 hne) using 1
    simp only [Pi.pow_apply]
    field_simp
    push_cast; ring
  · have hr : 0 < L - v := sub_pos.2 hv.2
    rw [← neg_div, div_le_div_iff₀ (pow_pos hr 3) hr]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (h v hv) hr.le]

private lemma seg_node_upper {G Q h : ℝ → ℝ} {c L mn mp p : ℝ} (hL : 0 < L) (hmn : 0 < mn)
    (hcm : c = mn + mp) (hp1 : mn < p) (hp2 : p ≤ c / 2)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t) (hh : ContinuousAt h L) (hhL : h L = mn * mp)
    (hQpos : ∀ t ∈ Ioo 0 L, 0 < Q t) (hbar : ∀ t ∈ Icc 0 L, Q t ≤ (c / 2) ^ 2 * (L - t) ^ 2) :
    ∀ᶠ t in 𝓝[<] L, Q t ≤ p ^ 2 * (L - t) ^ 2 := by
  set κ := (p - mn) * (mp - p) with hκ
  have hκpos : 0 < κ := mul_pos (by linarith) (by linarith)
  have hlt : h L < c * p - p ^ 2 - κ / 2 := by rw [hhL, hcm]; nlinarith
  obtain ⟨t1, ht1L, hnear⟩ := (mem_nhdsLE_iff_exists_Icc_subset).1
    (mem_nhdsWithin_of_mem_nhds ((hh.eventually (gt_mem_nhds hlt)).and (lt_mem_nhds hL)))
  obtain ⟨t2, ht2, hQt2⟩ : ∃ t2 ∈ Ico t1 L, Q t2 ≤ p ^ 2 * (L - t2) ^ 2 := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hlim := tendsto_ratio_atBot hκpos ht1L
      (fun x hx => hQd x (hnear (Ico_subset_Icc_self hx)).2.le) fun x hx => ?_
    · obtain ⟨x, hx0, hx⟩ := ((hlim.eventually_lt_atBot 0).and (Ioo_mem_nhdsLT hL)).exists
      exact (div_nonneg (hQpos x hx).le (sq_nonneg _)).not_gt hx0
    obtain ⟨hhx, hx0⟩ := hnear (Ico_subset_Icc_self hx)
    have hr : 0 < L - x := sub_pos.2 hx.2
    have hs1 : p * (L - x) ≤ √(Q x) :=
      Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact (hcon x hx).le)
    have hs2 : √(Q x) ≤ c / 2 * (L - x) := Real.sqrt_le_iff.2
      ⟨mul_nonneg (by linarith) hr.le, by rw [mul_pow]; exact hbar x ⟨hx0.le, hx.2.le⟩⟩
    rw [hGh x ⟨hx0.le, hx.2.le⟩]
    nlinarith [Real.sq_sqrt (hQpos x ⟨hx0, hx.2⟩).le, mul_lt_mul_of_pos_right hhx (pow_pos hr 2),
      mul_nonneg (sub_nonneg.2 hs1) (show 0 ≤ c * (L - x) - √(Q x) - p * (L - x) by nlinarith)]
  have ht20 := (hnear (Ico_subset_Icc_self ht2)).2
  filter_upwards [Ioo_mem_nhdsLT ht2.2] with t ht
  refine sol_le_of_lt ht20.le hQd (hasDerivAt_sq_sub p L) hQt2 (fun x hx => ?_) t
    ⟨ht.1.le, ht.2.le⟩
  have hr : 0 < L - x := sub_pos.2 hx.2
  have hhx := (hnear ⟨ht2.1.trans hx.1, hx.2.le⟩).1
  rw [← mul_pow, Real.sqrt_sq (mul_nonneg (by linarith) hr.le),
    hGh x ⟨ht20.le.trans hx.1, hx.2.le⟩]
  nlinarith [mul_lt_mul_of_pos_right hhx hr, mul_pos hκpos hr]

private lemma seg_node_lower {G Q h : ℝ → ℝ} {c L mn mp p : ℝ} (hL : 0 < L) (hmnp : mn < mp)
    (hcm : c = mn + mp) (hp0 : 0 < p) (hp1 : p < mn)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t) (hh : ContinuousAt h L) (hhL : h L = mn * mp)
    (hQpos : ∀ t ∈ Ioo 0 L, 0 < Q t) :
    ∀ᶠ t in 𝓝[<] L, p ^ 2 * (L - t) ^ 2 ≤ Q t := by
  set κ := (mn - p) * (mp - p) with hκ
  have hκpos : 0 < κ := mul_pos (by linarith) (by linarith)
  have hlt : c * p - p ^ 2 + κ / 2 < h L := by rw [hhL, hcm]; nlinarith
  obtain ⟨t1, ht1L, hnear⟩ := (mem_nhdsLE_iff_exists_Icc_subset).1
    (mem_nhdsWithin_of_mem_nhds ((hh.eventually (lt_mem_nhds hlt)).and (lt_mem_nhds hL)))
  obtain ⟨t2, ht2, hQt2⟩ : ∃ t2 ∈ Ico t1 L, p ^ 2 * (L - t2) ^ 2 ≤ Q t2 := by
    by_contra hcon
    simp only [not_exists, not_and, not_le] at hcon
    have hlim := tendsto_ratio_atBot (f := fun s => -Q s) hκpos ht1L
      (fun x hx => (hQd x (hnear (Ico_subset_Icc_self hx)).2.le).neg) fun x hx => ?_
    · obtain ⟨x, hx0, hx⟩ :=
        ((hlim.eventually_lt_atBot (-p ^ 2)).and (Ioo_mem_nhdsLT ht1L)).exists
      rw [div_lt_iff₀ (pow_pos (sub_pos.2 hx.2) 2)] at hx0
      linarith [hcon x (Ioo_subset_Ico_self hx)]
    obtain ⟨hhx, hx0⟩ := hnear (Ico_subset_Icc_self hx)
    have hr : 0 < L - x := sub_pos.2 hx.2
    have hs1 : √(Q x) ≤ p * (L - x) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow]; exact (hcon x hx).le⟩
    rw [hGh x ⟨hx0.le, hx.2.le⟩]
    nlinarith [Real.sq_sqrt (hQpos x ⟨hx0, hx.2⟩).le, mul_lt_mul_of_pos_right hhx (pow_pos hr 2),
      mul_nonneg (sub_nonneg.2 hs1) (show 0 ≤ c * (L - x) - √(Q x) - p * (L - x) by nlinarith)]
  have ht20 := (hnear (Ico_subset_Icc_self ht2)).2
  filter_upwards [Ioo_mem_nhdsLT ht2.2] with t ht
  refine le_sol_of_lt ht20.le hQd (hasDerivAt_sq_sub p L) hQt2 (fun x hx => ?_) t
    ⟨ht.1.le, ht.2.le⟩
  have hr : 0 < L - x := sub_pos.2 hx.2
  have hhx := (hnear ⟨ht2.1.trans hx.1, hx.2.le⟩).1
  rw [← mul_pow, Real.sqrt_sq (by positivity), hGh x ⟨ht20.le.trans hx.1, hx.2.le⟩]
  nlinarith [mul_lt_mul_of_pos_right hhx hr, mul_pos hκpos hr]

/-! ### From a slope function to the wave profile -/

private lemma inv_le_neg_div {x C w : ℝ} (hx : x < 0) (h : -x ≤ C * w) : x⁻¹ ≤ -(C⁻¹ / w) := by
  have := inv_anti₀ (neg_pos.2 hx) h
  rw [mul_inv, inv_neg] at this
  rw [div_eq_mul_inv]
  linarith

private lemma wave_of_slope {Di Dg lambda c : ℝ} {P q P' : ℝ → ℝ}
    (hq : ∀ v ∈ Ioo (0 : ℝ) 1, q v < 0) (hqc : ∀ v ∈ Ioo (0 : ℝ) 1, ContinuousAt q v)
    (hP : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' v) v)
    (hflux : ∀ v ∈ Ioo (0 : ℝ) 1, diffusivity Di Dg v * q v = P v)
    (hode : ∀ v ∈ Ioo (0 : ℝ) 1, P' v * q v = -c * q v - reaction lambda v)
    {a C : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hC : 0 < C) (h0 : ∀ v ∈ Ioc 0 a, -q v ≤ C * v)
    {b C' : ℝ} (hb : b ∈ Ioo a 1) (hC' : 0 < C') (h1 : ∀ v ∈ Ico b 1, -q v ≤ C' * (1 - v)) :
    ∃ u : ℝ → ℝ, IsSmoothWaveProfile Di Dg lambda c u ∧ Antitone u ∧
      (∀ z : ℝ, 0 ≤ u z) ∧ Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0) := by
  set r : ℝ → ℝ := fun v => (q v)⁻¹ with hr
  have hrc : ContinuousOn r (Ioo 0 1) := fun v hv =>
    ((hqc v hv).inv₀ (hq v hv).ne).continuousWithinAt
  have hsub : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1, uIcc v w ⊆ Ioo 0 1 :=
    fun v hv w hw => ordConnected_Ioo.uIcc_subset hv hw
  have hint : ∀ v ∈ Ioo (0 : ℝ) 1, ∀ w ∈ Ioo (0 : ℝ) 1,
      IntervalIntegrable r MeasureTheory.volume v w :=
    fun v hv w hw => (hrc.mono (hsub v hv w hw)).intervalIntegrable
  set Z : ℝ → ℝ := fun v => ∫ w in a..v, r w with hZ
  have hZd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt Z (r v) v := fun v hv =>
    intervalIntegral.integral_hasDerivAt_right (hint a ha v hv)
      (hrc.stronglyMeasurableAtFilter isOpen_Ioo v hv) ((hqc v hv).inv₀ (hq v hv).ne)
  have hZanti : StrictAntiOn Z (Ioo 0 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
      (fun v hv => (hZd v hv).continuousAt.continuousWithinAt) fun v hv => ?_
    rw [interior_Ioo] at hv
    rw [(hZd v hv).deriv]
    exact inv_lt_zero.2 (hq v hv)
  -- `Z → +∞` at `0`
  have hlim0 : ∀ M : ℝ, ∃ v ∈ Ioo 0 a, M < Z v := by
    intro M
    have hna : -a < 0 := neg_lt_zero.2 ha.1
    have hlim := tendsto_atBot_of_deriv_le (f := fun s => -Z (-s)) (f' := fun s => r (-s))
      (inv_pos.2 hC) hna (fun v hv => ?_) fun v hv => ?_
    · obtain ⟨s, hs, hsI⟩ := ((hlim.eventually_lt_atBot (-M)).and (Ioo_mem_nhdsLT hna)).exists
      exact ⟨-s, ⟨neg_pos.2 hsI.2, neg_lt.1 hsI.1⟩, neg_lt_neg_iff.1 hs⟩
    · exact ((hZd (-v) ⟨neg_pos.2 hv.2, (neg_le.1 hv.1).trans_lt ha.2⟩).comp v
        (hasDerivAt_neg v)).neg.congr_deriv (by ring)
    · rw [zero_sub]
      exact inv_le_neg_div (hq _ ⟨neg_pos.2 hv.2, (neg_le.1 hv.1).trans_lt ha.2⟩)
        (h0 _ ⟨neg_pos.2 hv.2, neg_le.1 hv.1⟩)
  -- `Z → -∞` at `1`
  have hlim1 : ∀ M : ℝ, ∃ v ∈ Ioo b 1, Z v < M := by
    intro M
    have hI : ∀ v ∈ Ico b 1, v ∈ Ioo (0 : ℝ) 1 := fun v hv =>
      ⟨(ha.1.trans hb.1).trans_le hv.1, hv.2⟩
    obtain ⟨v, hv, hvI⟩ := (((tendsto_atBot_of_deriv_le (inv_pos.2 hC') hb.2
      (fun v hv => hZd v (hI v hv)) fun v hv => inv_le_neg_div (hq v (hI v hv))
        (h1 v hv)).eventually_lt_atBot M).and (Ioo_mem_nhdsLT hb.2)).exists
    exact ⟨v, hvI, hv⟩
  have hsurj : ∀ z : ℝ, ∃ v ∈ Ioo (0 : ℝ) 1, Z v = z := by
    intro z
    obtain ⟨v1, hv1, hz1⟩ := hlim0 z
    obtain ⟨v2, hv2, hz2⟩ := hlim1 z
    have h12 : v1 ≤ v2 := by linarith [hv1.2, hb.1, hv2.1]
    have hIcc : Icc v1 v2 ⊆ Ioo 0 1 := fun x hx =>
      ⟨hv1.1.trans_le hx.1, lt_of_le_of_lt hx.2 hv2.2⟩
    obtain ⟨v, hv, hZv⟩ := intermediate_value_Icc' h12
      (fun x hx => (hZd x (hIcc hx)).continuousAt.continuousWithinAt) ⟨hz2.le, hz1.le⟩
    exact ⟨v, hIcc hv, hZv⟩
  choose u hu hZu using hsurj
  have hleft : ∀ v ∈ Ioo (0 : ℝ) 1, u (Z v) = v := fun v hv =>
    hZanti.injOn (hu (Z v)) hv (hZu (Z v))
  have hrange : range u = Ioo 0 1 :=
    (range_subset_iff.2 hu).antisymm fun v hv => ⟨Z v, hleft v hv⟩
  have hanti : StrictAnti u := by
    intro z1 z2 h12
    by_contra hcon
    rw [not_lt] at hcon
    have := hZanti.antitoneOn (hu z1) (hu z2) hcon
    rw [hZu, hZu] at this
    linarith
  have hucont : ∀ z, ContinuousAt u z := by
    intro z
    have hmono : MonotoneOn (fun y => -u y) univ := fun x _ y _ hxy =>
      neg_le_neg (hanti.antitone hxy)
    have himg : Ioo (-1 : ℝ) 0 ⊆ (fun y => -u y) '' univ := by
      intro y hy
      refine ⟨Z (-y), trivial, ?_⟩
      simp only
      rw [hleft (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩, neg_neg]
    have h := continuousAt_of_monotoneOn_of_image_mem_nhds hmono univ_mem
      (mem_of_superset (Ioo_mem_nhds (by linarith [(hu z).2]) (by linarith [(hu z).1])) himg)
    simpa using h.neg
  have hud : ∀ z, HasDerivAt u (q (u z)) z := by
    intro z
    have := HasDerivAt.of_local_left_inverse (hucont z) (hZd (u z) (hu z))
      (inv_ne_zero (hq (u z) (hu z)).ne) (Eventually.of_forall hZu)
    simpa [hr] using this
  have hderiv : deriv u = fun z => q (u z) := funext fun z => (hud z).deriv
  refine ⟨u, ⟨?_, fun z => ?_⟩, hanti.antitone, fun z => (hu z).1.le,
    tendsto_atBot_isLUB hanti.antitone (hrange ▸ isLUB_Ioo one_pos),
    tendsto_atTop_isGLB hanti.antitone (hrange ▸ isGLB_Ioo one_pos)⟩
  · refine contDiff_one_iff_deriv.2 ⟨fun z => (hud z).differentiableAt, ?_⟩
    rw [hderiv, continuous_iff_continuousAt]
    exact fun z => ContinuousAt.comp (g := q) (hqc (u z) (hu z)) (hucont z)
  · have hfun : (fun y => diffusivity Di Dg (u y) * deriv u y) = fun y => P (u y) := by
      funext y
      rw [hderiv]
      exact hflux (u y) (hu y)
    rw [hfun, hderiv]
    have := (hP (u z) (hu z)).comp z (hud z)
    rw [hode (u z) (hu z)] at this
    exact this

/-! ### Assembling a segment -/

private lemma exists_segment {G g h : ℝ → ℝ} {c L m : ℝ} (hc : 0 < c) (hL : 0 < L) (hm : 0 < m)
    (hG : Continuous G) (hG0 : ∀ t ≤ 0, G t = 0)
    (hGg : ∀ t ∈ Icc 0 L, G t = t * g t) (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t)
    (hg : ContinuousAt g 0) (hgm : g 0 = m ^ 2 + c * m)
    (hGpos : ∀ t ∈ Ioo 0 L, 0 < G t) (hh : ∀ t ∈ Ico 0 L, h t < c ^ 2 / 4) :
    ∃ Q : ℝ → ℝ, Q 0 = 0 ∧ Q L = 0 ∧ (∀ t ∈ Ioo 0 L, 0 < Q t) ∧
      (∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t) ∧
      (∀ t ∈ Icc 0 L, Q t ≤ (c / 2) ^ 2 * (L - t) ^ 2) ∧
      Tendsto (fun t => √(Q t) / t) (𝓝[>] 0) (𝓝 m) := by
  obtain ⟨Q, hQ0, hQd⟩ := exists_sqrt_ode hG hG0 hc
  have hpos := seg_pos hQ0 hQd hGpos
  have hbar := seg_barrier hc hQ0 hQd hGh hh
  refine ⟨Q, hQ0, le_antisymm ?_ ?_, hpos, hQd, hbar, seg_saddle hc hm hL hQ0 hQd hGg hg hgm⟩
  · simpa using hbar L ⟨hL.le, le_rfl⟩
  · exact ge_of_tendsto ((hQd L hL.le).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsLT hL] with t ht using (hpos t ht).le)

private lemma seg_node {G Q h : ℝ → ℝ} {c L mn mp : ℝ} (hL : 0 < L) (hmn : 0 < mn)
    (hmnp : mn < mp) (hcm : c = mn + mp)
    (hQd : ∀ t, 0 ≤ t → HasDerivAt Q (2 * G t - 2 * c * √(Q t)) t)
    (hGh : ∀ t ∈ Icc 0 L, G t = (L - t) * h t) (hh : ContinuousAt h L) (hhL : h L = mn * mp)
    (hQpos : ∀ t ∈ Ioo 0 L, 0 < Q t) (hbar : ∀ t ∈ Icc 0 L, Q t ≤ (c / 2) ^ 2 * (L - t) ^ 2) :
    Tendsto (fun t => √(Q t) / (L - t)) (𝓝[<] L) (𝓝 mn) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set p := (max a 0 + mn) / 2 with hp
    have hp0 : 0 < p := by have := le_max_right a 0; rw [hp]; linarith
    have hpm : p < mn := by have := max_lt ha hmn; rw [hp]; linarith
    have hap : a < p := by
      have := le_max_left a 0; have := max_lt ha hmn; rw [hp]; linarith
    filter_upwards [seg_node_lower hL hmnp hcm hp0 hpm hQd hGh hh hhL hQpos,
      Ioo_mem_nhdsLT hL] with t h1 ht
    exact lt_of_lt_of_le hap (le_sqrt_div_of_le (by linarith [ht.2]) h1)
  · set p := min ((mn + a) / 2) (c / 2) with hp
    have hp1 : mn < p := lt_min (by linarith) (by rw [hcm]; linarith)
    have hp2 : p ≤ c / 2 := min_le_right _ _
    have hpa : p < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [seg_node_upper hL hmn hcm hp1 hp2 hQd hGh hh hhL hQpos hbar,
      Ioo_mem_nhdsLT hL] with t h1 ht
    exact lt_of_le_of_lt (sqrt_div_le_of_le (by linarith) (by linarith [ht.2]) h1) hpa

private lemma exists_saddle_root {c g : ℝ} (hc : 0 < c) (hg : 0 < g) :
    ∃ m, 0 < m ∧ g = m ^ 2 + c * m := by
  have h := Real.sq_sqrt (show 0 ≤ c ^ 2 + 4 * g by positivity)
  have hlt : c < √(c ^ 2 + 4 * g) := by rw [Real.lt_sqrt hc.le]; linarith
  exact ⟨(-c + √(c ^ 2 + 4 * g)) / 2, by linarith, by linear_combination (-1 / 4 : ℝ) * h⟩

private lemma exists_node_roots {c f : ℝ} (hc : 0 < c) (hf : 0 < f) (hfc : f < c ^ 2 / 4) :
    ∃ mn mp, 0 < mn ∧ mn < mp ∧ c = mn + mp ∧ f = mn * mp := by
  have hS2 : √(c ^ 2 - 4 * f) ^ 2 = c ^ 2 - 4 * f := Real.sq_sqrt (by linarith)
  have hS0 : 0 < √(c ^ 2 - 4 * f) := Real.sqrt_pos.2 (by linarith)
  have hSc : √(c ^ 2 - 4 * f) < c := by rw [Real.sqrt_lt' hc]; linarith
  exact ⟨(c - √(c ^ 2 - 4 * f)) / 2, (c + √(c ^ 2 - 4 * f)) / 2, by linarith, by linarith,
    by ring, by linear_combination (1 / 4 : ℝ) * hS2⟩

/-! ### Gluing the three segments -/

/-- If `Q` has derivative `2 A - 2 c √(Q t)` at `t` and `Q t > 0`, then `√Q` has derivative
`A / √(Q t) - c` at `t`. -/
private lemma hasDerivAt_sqrt_sol {Q : ℝ → ℝ} {A c t : ℝ}
    (hQ : HasDerivAt Q (2 * A - 2 * c * √(Q t)) t) (hpos : 0 < Q t) :
    HasDerivAt (fun s => √(Q s)) (A / √(Q t) - c) t :=
  (hQ.sqrt hpos.ne').congr_deriv (by have := Real.sqrt_pos.2 hpos; field_simp)

/-- A quotient `q = P / ((u - a) e(u))` near a simple zero `a` of the denominator is continuous
at `a` when `P a = 0`, `P` has derivative `p` at `a`, `e` is continuous at `a` with `e a ≠ 0`,
and `q a = p / e a`. -/
private lemma continuousAt_div_simple_zero {P q e : ℝ → ℝ} {a p : ℝ} (hP : HasDerivAt P p a)
    (hPa : P a = 0) (he : ContinuousAt e a) (he0 : e a ≠ 0) (hq : q a = p / e a)
    (hqe : ∀ᶠ u in 𝓝[≠] a, q u = P u / ((u - a) * e u)) : ContinuousAt q a := by
  rw [continuousAt_iff_punctured_nhds, hq]
  refine ((hasDerivAt_iff_tendsto_slope.1 hP).div (he.tendsto.mono_left nhdsWithin_le_nhds)
    he0).congr' ?_
  filter_upwards [hqe] with u hu
  rw [Pi.div_apply, hu, slope_def_field, hPa, sub_zero, div_div]

private lemma mul_div_eq_of_root {s c d R : ℝ} (hd : d ≠ 0) (h : s * s = -c * s - R * d) :
    s * (s / d) = -c * (s / d) - R := by
  field_simp
  linear_combination h

private lemma div_le_div_mul {s D d k r : ℝ} (hd : 0 < d) (hD : d ≤ D) (hkr : 0 ≤ k * r)
    (hs : s ≤ k * r) : s / D ≤ k / d * r :=
  (div_le_div₀ hkr hs hd hD).trans_eq (by ring)

private lemma wave_of_segments {Di Dg lambda c E α β K m mC mn mp : ℝ} {F QA QB QC : ℝ → ℝ}
    (hc0 : 0 < c) (hE0 : 0 < E) (hα0 : 0 < α) (hαβ : α < β) (hβ1 : β < 1)
    (hD : ∀ u, diffusivity Di Dg u = 3 * E * (u - α) * (u - β)) (hK : K = 3 * lambda * E)
    (hFDR : ∀ u, F u = diffusivity Di Dg u * reaction lambda u)
    (hm0 : 0 < m) (hm : K * (β - α) * α * (1 - α) = m ^ 2 + c * m)
    (hmn0 : 0 < mn) (hcm : c = mn + mp) (hf : K * (β - α) * β * (1 - β) = mn * mp)
    (hQA0 : QA 0 = 0) (hQApos : ∀ t ∈ Ioo 0 α, 0 < QA t)
    (hQAd : ∀ t, 0 ≤ t → HasDerivAt QA (2 * F (α - max t 0) - 2 * c * √(QA t)) t)
    (hQAbar : ∀ t ∈ Icc 0 α, QA t ≤ (c / 2) ^ 2 * (α - t) ^ 2)
    (hQAs : Tendsto (fun t => √(QA t) / t) (𝓝[>] 0) (𝓝 m))
    (hQBL : QB (β - α) = 0) (hQBpos : ∀ t ∈ Ioo 0 (β - α), 0 < QB t)
    (hQBd : ∀ t, 0 ≤ t → HasDerivAt QB (2 * -F (α + max t 0) - 2 * c * √(QB t)) t)
    (hQBs : Tendsto (fun t => √(QB t) / t) (𝓝[>] 0) (𝓝 m))
    (hQBn : Tendsto (fun t => √(QB t) / (β - α - t)) (𝓝[<] (β - α)) (𝓝 mn))
    (hQCpos : ∀ t ∈ Ioo 0 (1 - β), 0 < QC t)
    (hQCd : ∀ t, 0 ≤ t → HasDerivAt QC (2 * F (1 - max t 0) - 2 * c * √(QC t)) t)
    (hmC0 : 0 < mC) (hQCs : Tendsto (fun t => √(QC t) / t) (𝓝[>] 0) (𝓝 mC))
    (hQCn : Tendsto (fun t => √(QC t) / (1 - β - t)) (𝓝[<] (1 - β)) (𝓝 mn)) :
    ∃ u : ℝ → ℝ, IsSmoothWaveProfile Di Dg lambda c u ∧ Antitone u ∧
      (∀ z : ℝ, 0 ≤ u z) ∧ Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0) := by
  have hDc : Continuous (diffusivity Di Dg) := by unfold diffusivity; fun_prop
  -- the flux `P = D(u) u'` as a function of `u`
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun u => if u ≤ α then -√(QA (α - u))
      else if u ≤ β then √(QB (u - α)) else -√(QC (1 - u)) := ⟨_, rfl⟩
  have hPA : ∀ u, u ≤ α → P u = -√(QA (α - u)) := fun u hu => by
    rw [hP]; simp [hu]
  have hPB : ∀ u, α < u → u ≤ β → P u = √(QB (u - α)) := fun u h1 h2 => by
    rw [hP]; simp [not_le.2 h1, h2]
  have hPC : ∀ u, β < u → P u = -√(QC (1 - u)) := fun u hu => by
    rw [hP]; simp [not_le.2 (hαβ.trans hu), not_le.2 hu]
  have hPα : P α = 0 := by rw [hPA α le_rfl, sub_self, hQA0, Real.sqrt_zero, neg_zero]
  have hPβ : P β = 0 := by rw [hPB β hαβ le_rfl, hQBL, Real.sqrt_zero]
  have hPneg1 : ∀ u ∈ Ioo 0 α, P u < 0 := fun u hu => by
    rw [hPA u hu.2.le]
    exact neg_neg_of_pos (Real.sqrt_pos.2 (hQApos _ ⟨by linarith [hu.2], by linarith [hu.1]⟩))
  have hPpos2 : ∀ u ∈ Ioo α β, 0 < P u := fun u hu => by
    rw [hPB u hu.1 hu.2.le]
    exact Real.sqrt_pos.2 (hQBpos _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hPneg3 : ∀ u ∈ Ioo β 1, P u < 0 := fun u hu => by
    rw [hPC u hu.1]
    exact neg_neg_of_pos (Real.sqrt_pos.2 (hQCpos _ ⟨by linarith [hu.2], by linarith [hu.1]⟩))
  obtain ⟨P', hP'⟩ : ∃ P' : ℝ → ℝ, P' = fun u => if u = α then m else if u = β then -mn
      else -c - F u / P u := ⟨_, rfl⟩
  have hP'α : P' α = m := by rw [hP']; simp
  have hP'β : P' β = -mn := by rw [hP']; simp [hαβ.ne']
  have hP'o : ∀ u, u ≠ α → u ≠ β → P' u = -c - F u / P u := fun u h1 h2 => by
    rw [hP']; simp [h1, h2]
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = fun u => if u = α then m / (3 * E * (α - β))
      else if u = β then -mn / (3 * E * (β - α)) else P u / diffusivity Di Dg u := ⟨_, rfl⟩
  have hqα : q α = m / (3 * E * (α - β)) := by rw [hq]; simp
  have hqβ : q β = -mn / (3 * E * (β - α)) := by
    rw [hq]; simp [hαβ.ne']
  have hqo : ∀ u, u ≠ α → u ≠ β → q u = P u / diffusivity Di Dg u := fun u h1 h2 => by
    rw [hq]; simp [h1, h2]
  have hDne : ∀ u, u ≠ α → u ≠ β → diffusivity Di Dg u ≠ 0 := fun u h1 h2 => by
    rw [hD]; exact mul_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.2 h1)) (sub_ne_zero.2 h2)
  -- derivative of the flux
  have hPd1 : ∀ v ∈ Ioo 0 α, HasDerivAt P (P' v) v := by
    intro v hv
    have h := hasDerivAt_sqrt_sol (hQAd (α - v) (by linarith [hv.2]))
      (hQApos _ ⟨by linarith [hv.2], by linarith [hv.1]⟩)
    rw [max_eq_left (by linarith [hv.2]), sub_sub_cancel] at h
    refine ((h.comp v ((hasDerivAt_id' v).const_sub α)).neg.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds hv.2] with y hy using hPA y (le_of_lt hy)
    · rw [hP'o v (ne_of_lt hv.2) (ne_of_lt (hv.2.trans hαβ)), hPA v hv.2.le]
      ring
  have hPd2 : ∀ v ∈ Ioo α β, HasDerivAt P (P' v) v := by
    intro v hv
    have h := hasDerivAt_sqrt_sol (hQBd (v - α) (by linarith [hv.1]))
      (hQBpos _ ⟨by linarith [hv.1], by linarith [hv.2]⟩)
    rw [max_eq_left (by linarith [hv.1]), add_sub_cancel] at h
    refine ((h.comp v ((hasDerivAt_id' v).sub_const α)).congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hv.1 hv.2] with y hy using hPB y hy.1 hy.2.le
    · rw [hP'o v (ne_of_gt hv.1) (ne_of_lt hv.2), hPB v hv.1 hv.2.le]
      ring
  have hPd3 : ∀ v ∈ Ioo β 1, HasDerivAt P (P' v) v := by
    intro v hv
    have h := hasDerivAt_sqrt_sol (hQCd (1 - v) (by linarith [hv.2]))
      (hQCpos _ ⟨by linarith [hv.2], by linarith [hv.1]⟩)
    rw [max_eq_left (by linarith [hv.2]), sub_sub_cancel] at h
    refine ((h.comp v ((hasDerivAt_id' v).const_sub 1)).neg.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hv.1] with y hy using hPC y hy
    · rw [hP'o v (ne_of_gt (hαβ.trans hv.1)) (ne_of_gt hv.1), hPC v hv.1]
      ring
  have hPdα : HasDerivAt P m α := by
    rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT]
    refine Tendsto.sup ?_ ?_
    · refine (hQAs.comp (tendsto_const_sub_nhdsLT α)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u (hu : u < α)
      rw [Function.comp_apply, slope_def_field, hPα, hPA u hu.le,
        div_eq_div_iff (sub_ne_zero.2 hu.ne') (sub_ne_zero.2 hu.ne)]
      ring
    · refine (hQBs.comp (tendsto_sub_const_nhdsGT α)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hαβ] with u hu
      rw [Function.comp_apply, slope_def_field, hPα, hPB u hu.1 hu.2.le, sub_zero]
  have hPdβ : HasDerivAt P (-mn) β := by
    rw [hasDerivAt_iff_tendsto_slope, ← nhdsLT_sup_nhdsGT]
    refine Tendsto.sup ?_ ?_
    · refine (hQBn.comp (tendsto_sub_const_nhdsLT α β)).neg.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hαβ] with u hu
      change -(√(QB (u - α)) / (β - α - (u - α))) = slope P β u
      rw [slope_def_field, hPβ, hPB u hu.1 hu.2.le, sub_zero, ← neg_div,
        div_eq_div_iff (by linarith [hu.2]) (sub_ne_zero.2 hu.2.ne)]
      ring
    · refine (hQCn.comp (tendsto_const_sub_nhdsGT 1 β)).neg.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hβ1] with u hu
      change -(√(QC (1 - u)) / (1 - β - (1 - u))) = slope P β u
      rw [slope_def_field, hPβ, hPC u hu.1, sub_zero, show 1 - β - (1 - u) = u - β by ring,
        neg_div]
  have hPd : ∀ v ∈ Ioo (0 : ℝ) 1, HasDerivAt P (P' v) v := by
    intro v hv
    rcases lt_trichotomy v α with h | h | h
    · exact hPd1 v ⟨hv.1, h⟩
    · rw [h, hP'α]; exact hPdα
    · rcases lt_trichotomy v β with h' | h' | h'
      · exact hPd2 v ⟨h, h'⟩
      · rw [h', hP'β]; exact hPdβ
      · exact hPd3 v ⟨h', hv.2⟩
  -- the slope `q = u'` as a function of `u`
  have hqneg : ∀ v ∈ Ioo (0 : ℝ) 1, q v < 0 := by
    intro v hv
    rcases lt_trichotomy v α with h | h | h
    · rw [hqo v h.ne (h.trans hαβ).ne, hD]
      exact div_neg_of_neg_of_pos (hPneg1 v ⟨hv.1, h⟩) (mul_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by linarith))
    · rw [h, hqα]
      exact div_neg_of_pos_of_neg hm0 (mul_neg_of_pos_of_neg (by positivity) (by linarith))
    · rcases lt_trichotomy v β with h' | h' | h'
      · rw [hqo v h.ne' h'.ne, hD]
        exact div_neg_of_pos_of_neg (hPpos2 v ⟨h, h'⟩)
          (mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith)) (by linarith))
      · rw [h', hqβ]
        exact div_neg_of_neg_of_pos (neg_neg_of_pos hmn0) (mul_pos (by positivity) (by linarith))
      · rw [hqo v (hαβ.trans h').ne' h'.ne', hD]
        exact div_neg_of_neg_of_pos (hPneg3 v ⟨h', hv.2⟩)
          (mul_pos (mul_pos (by positivity) (by linarith)) (by linarith))
  have hflux : ∀ v ∈ Ioo (0 : ℝ) 1, diffusivity Di Dg v * q v = P v := by
    intro v _
    by_cases h1 : v = α
    · rw [h1, hD, hPα]; ring
    by_cases h2 : v = β
    · rw [h2, hD, hPβ]; ring
    rw [hqo v h1 h2]
    field_simp [hDne v h1 h2]
  have hode : ∀ v ∈ Ioo (0 : ℝ) 1, P' v * q v = -c * q v - reaction lambda v := by
    intro v hv
    by_cases h1 : v = α
    · rw [h1, hP'α, hqα]
      refine mul_div_eq_of_root (mul_ne_zero (by positivity) (sub_ne_zero.2 hαβ.ne)) ?_
      simp only [reaction]
      linear_combination -hm + (β - α) * α * (1 - α) * hK
    by_cases h2 : v = β
    · rw [h2, hP'β, hqβ]
      refine mul_div_eq_of_root (mul_ne_zero (by positivity) (sub_ne_zero.2 hαβ.ne')) ?_
      simp only [reaction]
      rw [hcm]
      linear_combination hf - (β - α) * β * (1 - β) * hK
    have hPne : P v ≠ 0 := by
      rcases lt_or_gt_of_ne h1 with h | h
      · exact (hPneg1 v ⟨hv.1, h⟩).ne
      rcases lt_or_gt_of_ne h2 with h' | h'
      · exact (hPpos2 v ⟨h, h'⟩).ne'
      · exact (hPneg3 v ⟨h', hv.2⟩).ne
    rw [hP'o v h1 h2, hqo v h1 h2, hFDR]
    have := hDne v h1 h2
    field_simp
  have hqc : ∀ v ∈ Ioo (0 : ℝ) 1, ContinuousAt q v := by
    intro v hv
    by_cases h1 : v = α
    · rw [h1]
      refine continuousAt_div_simple_zero (e := fun u => 3 * E * (u - β)) hPdα hPα (by fun_prop)
        (mul_ne_zero (by positivity) (sub_ne_zero.2 hαβ.ne)) hqα ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (compl_singleton_mem_nhds hαβ.ne)] with u (hu1 : u ≠ α) (hu2 : u ≠ β)
      rw [hqo u hu1 hu2, hD]
      ring
    by_cases h2 : v = β
    · rw [h2]
      refine continuousAt_div_simple_zero (e := fun u => 3 * E * (u - α)) hPdβ hPβ (by fun_prop)
        (mul_ne_zero (by positivity) (sub_ne_zero.2 hαβ.ne')) hqβ ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (compl_singleton_mem_nhds hαβ.ne')] with u (hu1 : u ≠ β) (hu2 : u ≠ α)
      rw [hqo u hu2 hu1, hD]
      ring
    have hev : q =ᶠ[𝓝 v] fun u => P u / diffusivity Di Dg u := by
      filter_upwards [compl_singleton_mem_nhds h1, compl_singleton_mem_nhds h2] with u hu1 hu2
        using hqo u hu1 hu2
    exact ((hPd v hv).continuousAt.div hDc.continuousAt (hDne v h1 h2)).congr hev.symm
  -- linear bounds on `-q` near the two ends
  obtain ⟨Dm, hDm⟩ : ∃ x : ℝ, x = 3 * E * (α / 2) * (β - α / 2) := ⟨_, rfl⟩
  have hDm0 : 0 < Dm := by
    rw [hDm]; exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have h0 : ∀ v ∈ Ioc 0 (α / 2), -q v ≤ c / 2 / Dm * v := by
    intro v hv
    have hvα : v < α := by linarith [hv.2]
    have hkv : 0 ≤ c / 2 * v := mul_nonneg (by positivity) hv.1.le
    have hsq : √(QA (α - v)) ≤ c / 2 * v := Real.sqrt_le_iff.2 ⟨hkv, by
      simpa [mul_pow] using hQAbar (α - v) ⟨by linarith, by linarith [hv.1]⟩⟩
    have hDv : Dm ≤ diffusivity Di Dg v := by
      rw [hD, hDm]
      calc 3 * E * (α / 2) * (β - α / 2) ≤ 3 * E * (α - v) * (β - v) := by
            gcongr <;> linarith [hv.2]
        _ = 3 * E * (v - α) * (v - β) := by ring
    rw [hqo v hvα.ne (hvα.trans hαβ).ne, hPA v hvα.le, neg_div, neg_neg]
    exact div_le_div_mul hDm0 hDv hkv hsq
  obtain ⟨δ, hδ, hδs⟩ : ∃ δ > 0, ∀ t ∈ Ioo 0 δ, √(QC t) / t < mC + 1 := by
    obtain ⟨δ, hδ, hsub⟩ :=
      mem_nhdsGT_iff_exists_Ioo_subset.1 (hQCs.eventually (gt_mem_nhds (lt_add_one mC)))
    exact ⟨δ, hδ, fun t ht => hsub ht⟩
  obtain ⟨b, hb⟩ : ∃ x : ℝ, x = max (1 - δ / 2) ((1 + β) / 2) := ⟨_, rfl⟩
  have hb1 : b < 1 := by rw [hb]; exact max_lt (by linarith) (by linarith)
  have hbβ : (1 + β) / 2 ≤ b := by rw [hb]; exact le_max_right _ _
  have hbδ : 1 - δ / 2 ≤ b := by rw [hb]; exact le_max_left _ _
  obtain ⟨Dm', hDm'⟩ : ∃ x : ℝ, x = 3 * E * ((1 + β) / 2 - α) * ((1 + β) / 2 - β) :=
    ⟨_, rfl⟩
  have hDm'0 : 0 < Dm' := by
    rw [hDm']; exact mul_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  have h1 : ∀ v ∈ Ico b 1, -q v ≤ (mC + 1) / Dm' * (1 - v) := by
    intro v hv
    have hvβ : β < v := by linarith [hv.1]
    have ht : 1 - v ∈ Ioo 0 δ := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hsq : √(QC (1 - v)) ≤ (mC + 1) * (1 - v) := by
      have := hδs _ ht
      rw [div_lt_iff₀ ht.1] at this
      exact this.le
    have hDv : Dm' ≤ diffusivity Di Dg v := by
      rw [hD, hDm']
      have hvα : 0 ≤ v - α := by linarith
      gcongr <;> linarith [hv.1]
    rw [hqo v (hαβ.trans hvβ).ne' hvβ.ne', hPC v hvβ, neg_div, neg_neg]
    exact div_le_div_mul hDm'0 hDv (mul_nonneg (by linarith) ht.1.le) hsq
  exact wave_of_slope hqneg hqc hPd hflux hode ⟨by linarith, by linarith⟩ (by positivity) h0
    ⟨by linarith, hb1⟩ (div_pos (by linarith) hDm'0) h1

/-- **Smooth monotone travelling waves with sign-changing diffusivity.**
For `lambda > 0` and `Di > 4*Dg > 0`, every speed `c ≥ 2*sqrt(lambda*Di)` admits a smooth,
nonincreasing, nonnegative profile tending to `1` at negative infinity and `0` at positive
infinity. The wave `U(x,t) = u(x - c*t)` solves
`U_t = (D(U) U_x)_x + lambda*U*(1-U)`, with `D = diffusivity Di Dg`.
Here "smooth" means a classical, non-shock-fronted wave: the profile is `C¹` and its flux
has the specified derivative at every real point, including where the diffusivity vanishes.

Source: Y. Li, P. van Heijster, R. Marangell and M. J. Simpson,
"Travelling wave solutions in a negative nonlinear diffusion-reaction model",
Journal of Mathematical Biology 81 (2020), 1495–1522, Theorem 1,
https://doi.org/10.1007/s00285-020-01547-1. -/
public theorem exists_smooth_monotone_wave
    (Di Dg lambda c : ℝ) (hlambda : 0 < lambda) (hDg : 0 < Dg) (hDi : 4 * Dg < Di)
    (hc : 2 * Real.sqrt (lambda * Di) ≤ c) :
    ∃ u : ℝ → ℝ, IsSmoothWaveProfile Di Dg lambda c u ∧ Antitone u ∧
      (∀ z : ℝ, 0 ≤ u z) ∧ Tendsto u atBot (𝓝 1) ∧ Tendsto u atTop (𝓝 0)
    := by
  have hDi0 : 0 < Di := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Di - Dg := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; linarith
  have hEDi : E < Di := by rw [hE]; linarith
  have hsq : 0 < √(lambda * Di) := Real.sqrt_pos.2 (by positivity)
  have hc0 : 0 < c := by linarith
  have hc2 : lambda * Di ≤ c ^ 2 / 4 := by
    have h1 := Real.sq_sqrt (show 0 ≤ lambda * Di by positivity)
    nlinarith
  -- the zeros `α < β` of the diffusivity
  obtain ⟨α, β, hα0, hαβ, hβ1, hD⟩ : ∃ α β : ℝ, 0 < α ∧ α < β ∧ β < 1 ∧
      ∀ u, diffusivity Di Dg u = 3 * E * (u - α) * (u - β) := by
    obtain ⟨s, hs⟩ : ∃ s, s = √((Di - 4 * Dg) / E) := ⟨_, rfl⟩
    have hs2 : s ^ 2 = (Di - 4 * Dg) / E := by
      rw [hs]; exact Real.sq_sqrt (div_nonneg (by linarith) hE0.le)
    have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.2 (div_pos (by linarith) hE0)
    have hs1 : s < 1 := by
      rw [hs, Real.sqrt_lt' one_pos, one_pow, div_lt_one hE0, hE]; linarith
    refine ⟨(2 - s) / 3, (2 + s) / 3, by linarith, by linarith, by linarith, fun u => ?_⟩
    have hsE : s ^ 2 * E = Di - 4 * Dg := by rw [hs2]; field_simp
    simp only [diffusivity]
    linear_combination (-(3 * u ^ 2 - 4 * u + 4 / 3)) * hE + (1 / 3 : ℝ) * hsE
  obtain ⟨K, hK⟩ : ∃ K, K = 3 * lambda * E := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun u => K * (u - α) * (u - β) * u * (1 - u) := ⟨_, rfl⟩
  have hFDR : ∀ u, F u = diffusivity Di Dg u * reaction lambda u := by
    intro u; rw [hD, hF, hK]; simp only [reaction]; ring
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hbound : ∀ u ∈ Icc α 1, K * (u - α) * u * (1 - u) < c ^ 2 / 4 := by
    intro u hu
    have h1 : (u - α) * (u * (1 - u)) ≤ 1 * (1 / 4) :=
      mul_le_mul (by linarith [hu.2]) (by nlinarith [sq_nonneg (u - 1 / 2)])
        (mul_nonneg (by linarith [hu.1]) (by linarith [hu.2])) (by norm_num)
    have h2 : K * (u - α) * u * (1 - u) ≤ K / 4 := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hK0.le]
    have h3 : K / 4 < lambda * Di := by
      rw [hK]; nlinarith [mul_lt_mul_of_pos_left hEDi hlambda]
    linarith
  -- characteristic slopes
  obtain ⟨m, hm0, hm⟩ := exists_saddle_root hc0 (show 0 < K * (β - α) * α * (1 - α) from
    mul_pos (mul_pos (mul_pos hK0 (by linarith)) hα0) (by linarith))
  obtain ⟨mC, hmC0, hmC⟩ := exists_saddle_root hc0 (show 0 < K * (1 - α) * (1 - β) from
    mul_pos (mul_pos hK0 (by linarith)) (by linarith))
  have hf0 : 0 < K * (β - α) * β * (1 - β) :=
    mul_pos (mul_pos (mul_pos hK0 (by linarith)) (by linarith)) (by linarith)
  obtain ⟨mn, mp, hmn0, hmnp, hcm, hf⟩ :=
    exists_node_roots hc0 hf0 (hbound β ⟨hαβ.le, hβ1.le⟩)
  -- segment `(0, α)`
  obtain ⟨QA, hQA0, -, hQApos, hQAd, hQAbar, hQAs⟩ := exists_segment
    (G := fun t => F (α - max t 0)) (g := fun t => K * (β - α + t) * (α - t) * (1 - α + t))
    (h := fun t => K * t * (β - α + t) * (1 - α + t)) (L := α) (m := m) hc0 hα0 hm0
    (by fun_prop) (fun t ht => by simp [max_eq_right ht, hF])
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring)
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
    (by simp only [add_zero, sub_zero]; exact hm)
    (fun t ht => by
      simp only [max_eq_left ht.1.le, hF]
      have e : K * (α - t - α) * (α - t - β) * (α - t) * (1 - (α - t)) =
          K * t * (β - α + t) * (α - t) * (1 - α + t) := by ring
      rw [e]
      exact mul_pos (mul_pos (mul_pos (mul_pos hK0 ht.1) (by linarith [ht.1]))
        (by linarith [ht.2])) (by linarith [ht.1]))
    (fun t ht => by
      have hv0 : 0 < α - t := by linarith [ht.2]
      have e : K * t * (β - α + t) * (1 - α + t) =
          lambda * diffusivity Di Dg (α - t) * (1 - (α - t)) := by rw [hD, hK]; ring
      have hDv : diffusivity Di Dg (α - t) < Di := by
        simp only [diffusivity]
        nlinarith [mul_pos (mul_pos (show 0 < Di - Dg by linarith) hv0)
          (show 0 < 4 - 3 * (α - t) by linarith [ht.1])]
      have hDv0 : 0 ≤ diffusivity Di Dg (α - t) := by
        rw [hD]
        have e2 : 3 * E * (α - t - α) * (α - t - β) = 3 * E * t * (β - α + t) := by ring
        rw [e2]
        exact mul_nonneg (mul_nonneg (by positivity) ht.1) (by linarith [ht.1])
      rw [e]
      have h1 : lambda * diffusivity Di Dg (α - t) * (1 - (α - t)) ≤
          lambda * diffusivity Di Dg (α - t) := by
        nlinarith [mul_nonneg hlambda.le hDv0, ht.1]
      have h2 := mul_lt_mul_of_pos_left hDv hlambda
      linarith)
  -- segment `(α, β)`
  obtain ⟨QB, -, hQBL, hQBpos, hQBd, hQBbar, hQBs⟩ := exists_segment
    (G := fun t => -F (α + max t 0)) (g := fun t => K * (β - α - t) * (α + t) * (1 - α - t))
    (h := fun t => K * t * (α + t) * (1 - α - t)) (L := β - α) (m := m) hc0
    (by linarith) hm0 (by fun_prop) (fun t ht => by simp [max_eq_right ht, hF])
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring)
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
    (by simp only [add_zero, sub_zero]; exact hm)
    (fun t ht => by
      simp only [max_eq_left ht.1.le, hF]
      have e : -(K * (α + t - α) * (α + t - β) * (α + t) * (1 - (α + t))) =
          K * t * (β - α - t) * (α + t) * (1 - α - t) := by ring
      rw [e]
      exact mul_pos (mul_pos (mul_pos (mul_pos hK0 ht.1) (by linarith [ht.2]))
        (by linarith [ht.1])) (by linarith [ht.2]))
    (fun t ht => by
      have e : K * t * (α + t) * (1 - α - t) = K * (α + t - α) * (α + t) * (1 - (α + t)) := by
        ring
      rw [e]
      exact hbound _ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  -- segment `(β, 1)`
  obtain ⟨QC, -, hQCL, hQCpos, hQCd, hQCbar, hQCs⟩ := exists_segment
    (G := fun t => F (1 - max t 0)) (g := fun t => K * (1 - α - t) * (1 - β - t) * (1 - t))
    (h := fun t => K * t * (1 - α - t) * (1 - t)) (L := 1 - β) (m := mC) hc0
    (by linarith) hmC0 (by fun_prop) (fun t ht => by simp [max_eq_right ht, hF])
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring)
    (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
    (by simp only [sub_zero, mul_one]; exact hmC)
    (fun t ht => by
      simp only [max_eq_left ht.1.le, hF]
      have e : K * (1 - t - α) * (1 - t - β) * (1 - t) * (1 - (1 - t)) =
          K * t * (1 - α - t) * (1 - β - t) * (1 - t) := by ring
      rw [e]
      exact mul_pos (mul_pos (mul_pos (mul_pos hK0 ht.1) (by linarith [ht.2]))
        (by linarith [ht.2])) (by linarith [ht.2]))
    (fun t ht => by
      have e : K * t * (1 - α - t) * (1 - t) = K * (1 - t - α) * (1 - t) * (1 - (1 - t)) := by
        ring
      rw [e]
      exact hbound _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  -- slow approach to the node `β` from both sides
  have hQBn : Tendsto (fun t => √(QB t) / (β - α - t)) (𝓝[<] (β - α)) (𝓝 mn) :=
    seg_node (h := fun t => K * t * (α + t) * (1 - α - t)) (by linarith) hmn0 hmnp hcm hQBd
      (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
      (by rw [← hf]; ring) hQBpos hQBbar
  have hQCn : Tendsto (fun t => √(QC t) / (1 - β - t)) (𝓝[<] (1 - β)) (𝓝 mn) :=
    seg_node (h := fun t => K * t * (1 - α - t) * (1 - t)) (by linarith) hmn0 hmnp hcm hQCd
      (fun t ht => by simp only [max_eq_left ht.1, hF]; ring) (by fun_prop)
      (by rw [← hf]; ring) hQCpos hQCbar
  exact wave_of_segments hc0 hE0 hα0 hαβ hβ1 hD hK hFDR hm0 hm hmn0 hcm hf hQA0 hQApos hQAd
    hQAbar hQAs hQBL hQBpos hQBd hQBs hQBn hQCpos hQCd hmC0 hQCs hQCn

end WantedExt.Biology.SignChangingDiffusionWanted
