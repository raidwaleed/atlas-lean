/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Calculus.StrictSecondDerivativeTest
import MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrix
import MathlibExt.Probability.Process.ContinuousOptionalStopping
import MathlibExt.Probability.Process.HittingTimeClosed

/-!
# Weak-selection fixation in a competitive Lotka–Volterra diffusion

For fixed `0 ≤ γ < β`, `M > 0`, and `d > 0`, the size equation has a `C²` solution on `(0, ∞)`
tending to zero at zero and equivalent to `log` at infinity. For any such solution and positive
inverse competition strengths `a, b, c`, if `s = 1 - d/b` is eventually nonzero and tends to zero
and `s (2 - d/c - d/b)`, `s (1 + d/a - 2d/b)`, and `s (1/p* - 2)` are `O(s²)` along the filter
(`p*` is the coexistence frequency), the fixation formula has error `O(s²)` for every martingale
solution under a probability measure started almost surely at `(p z, (1 - p) z)`, `p ∈ [0, 1]`
and `z > 0`.

## References

* [P. Czuppon and A. Traulsen, *Fixation probabilities in populations under demographic
  fluctuations* (Theorem 1, Eqs. (9)–(10), Appendices D–E)][czuppon2018fixation].
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterraWanted

section SizeConstruction

open MeasureTheory Filter Topology Set Asymptotics
open scoped NNReal ContDiff
open Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra
open MathlibExt.Analysis.ODE.LinearSystemFundamentalMatrixWanted

/-! ### The size equation as a linear initial-value problem in log size -/

private theorem system_exists (a b c e : ℝ → ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (he : Continuous e) (t₀ u₀ v₀ : ℝ) :
    ∃ u v : ℝ → ℝ,
      u t₀ = u₀ ∧
        v t₀ = v₀ ∧
          (∀ t, HasDerivAt u (a t * v t) t) ∧
            (∀ t, HasDerivAt v (b t * u t + c t * v t + e t) t) := by
  let A : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t => !![0, a t, 0; b t, c t, e t; 0, 0, 0]
  have hA : Continuous A := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      first
      | exact ha
      | exact hb
      | exact hc
      | exact he
      | exact continuous_const
  obtain ⟨_, _, _, _, h⟩ := fundamental_matrix_linear_system A t₀ hA
  obtain ⟨Y, hY₀, hY, _, _⟩ := h ![u₀, v₀, 1]
  have h₂ (t : ℝ) : HasDerivAt (fun t => Y t 2) 0 t := by
    simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hasDerivAt_pi.mp (hY t) 2
  have hconst (t : ℝ) : Y t 2 = 1 := by
    simpa [hY₀] using
      is_const_of_deriv_eq_zero (fun x => (h₂ x).differentiableAt) (fun x => (h₂ x).deriv) t t₀
  refine ⟨fun t => Y t 0, fun t => Y t 1, ?_, ?_, ?_, ?_⟩
  · simp [hY₀]
  · simp [hY₀]
  · intro t
    simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hasDerivAt_pi.mp (hY t) 0
  · intro t
    simpa [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hconst, add_assoc] using
      hasDerivAt_pi.mp (hY t) 1

private theorem sizeODE_ivp {β γ M d : ℝ} (hγ : 0 ≤ γ) (hβ : γ < β) (hM : 0 < M) (hd : 0 < d)
    {z₀ : ℝ} (hz₀ : 0 < z₀) (U V : ℝ) :
    ∃ ψ : ℝ → ℝ,
      ψ z₀ = U ∧
        deriv ψ z₀ = V ∧
          ContDiffOn ℝ 2 ψ (Ioi 0) ∧ ∀ z, 0 < z → sizeFactorEquation β γ M d ψ z = 0 := by
  let k := (β + γ) * d
  let r := (β - γ) * d
  have hk : 0 < k := mul_pos (by linarith) hd
  have hkz (t : ℝ) : k + Real.exp t ≠ 0 := (add_pos hk (Real.exp_pos t)).ne'
  obtain ⟨u, v, hu₀, hv₀, hu, hv⟩ :=
    system_exists Real.exp (fun t => 6 / Real.exp t)
      (fun t => -2 * M * Real.exp t * (r - Real.exp t) / (k + Real.exp t))
      (fun t => -2 * (M * Real.exp t + 1) / (k + Real.exp t)) Real.continuous_exp
      (continuous_const.div Real.continuous_exp Real.exp_ne_zero)
      (by fun_prop (disch := exact hkz)) (by fun_prop (disch := exact hkz)) (Real.log z₀) U V
  let ψ := u ∘ Real.log
  let w := v ∘ Real.log
  let g := fun z =>
    (6 / z * ψ z + -2 * M * z * (r - z) / (k + z) * w z + -2 * (M * z + 1) / (k + z)) * z⁻¹
  have hψ (z : ℝ) (hz : 0 < z) : HasDerivAt ψ (w z) z := by
    convert (hu (Real.log z)).comp z (Real.hasDerivAt_log hz.ne') using 1
    dsimp [w]
    rw [Real.exp_log hz]
    field_simp
  have hw (z : ℝ) (hz : 0 < z) : HasDerivAt w (g z) z := by
    simpa [w, ψ, g, Real.exp_log hz, Function.comp_def] using
      (hv (Real.log z)).comp z (Real.hasDerivAt_log hz.ne')
  have hψw (z : ℝ) (hz : 0 < z) : HasDerivAt (deriv ψ) (g z) z := by
    refine (hw z hz).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hz] with x hx using (hψ x hx).deriv
  refine ⟨ψ, hu₀, (hψ z₀ hz₀).deriv.trans hv₀, ?_, ?_⟩
  · have cψ : ContinuousOn ψ (Ioi 0) := fun z hz => (hψ z hz).continuousAt.continuousWithinAt
    have cw : ContinuousOn w (Ioi 0) := fun z hz => (hw z hz).continuousAt.continuousWithinAt
    have cg : ContinuousOn g (Ioi 0) := by
      dsimp only [g]
      have h₁ (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : x ≠ 0 := ne_of_gt hx
      have h₂ (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : k + x ≠ 0 := (add_pos hk hx).ne'
      fun_prop (disch := solve_by_elim)
    rw [show (2 : ℕ∞ω) = 1 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun z hz => (hψ z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : ℕ∞ω) = 0 + 1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun z hz => (hψw z hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact contDiffOn_zero.mpr (cg.congr fun z hz => (hψw z hz).deriv)
  · intro z hz
    have hden : k + z ≠ 0 := (add_pos hk hz).ne'
    change
      z + 1 / M + z * (r - z) * deriv ψ z - 3 / (z * M) * (k + z) * ψ z +
          z / (2 * M) * (k + z) * deriv (deriv ψ) z =
        0
    rw [(hψ z hz).deriv, (hψw z hz).deriv]
    dsimp only [g]
    field_simp [hM.ne', hz.ne', hden]
    ring

/-! ### Comparison and shooting on compact intervals -/

private noncomputable def op (b : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - b x * deriv f x - x ^ 2 / 6 * iteratedDeriv 2 f x

private abbrev reg (f : ℝ → ℝ) :=
  ContDiffOn ℝ 2 f (Ioi 0)

private lemma op_sub {f g : ℝ → ℝ} (hf : reg f) (hg : reg g) (b : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    op b (fun t => f t - g t) x = op b f x - op b g x := by
  have h₁ := (hf x hx).contDiffAt (Ioi_mem_nhds hx)
  have h₂ := (hg x hx).contDiffAt (Ioi_mem_nhds hx)
  simp only [op, iteratedDeriv_fun_sub h₁ h₂,
    deriv_fun_sub (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide))]
  ring

private lemma op_add {f g : ℝ → ℝ} (hf : reg f) (hg : reg g) (b : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    op b (fun t => f t + g t) x = op b f x + op b g x := by
  have h₁ := (hf x hx).contDiffAt (Ioi_mem_nhds hx)
  have h₂ := (hg x hx).contDiffAt (Ioi_mem_nhds hx)
  simp only [op, iteratedDeriv_fun_add h₁ h₂,
    deriv_fun_add (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide))]
  ring

private lemma op_scale (b f : ℝ → ℝ) (a x : ℝ) : op b (fun t => a * f t) x = a * op b f x := by
  simp only [op, deriv_const_mul_field, iteratedDeriv_const_mul_field]
  ring

private lemma minimumNonneg {f b : ℝ → ℝ} {l r x : ℝ} (hf : ContinuousOn f (Icc l r))
    (hl : 0 ≤ f l) (hr : 0 ≤ f r) (h : ∀ t ∈ Ioo l r, 0 ≤ op b f t) (hx : x ∈ Icc l r) :
    0 ≤ f x := by
  by_contra! hneg
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨x, hx⟩ hf
  have hm' : f m < 0 := (hmin hx).trans_lt hneg
  have hi : m ∈ Ioo l r := by
    refine ⟨lt_of_le_of_ne hm.1 ?_, lt_of_le_of_ne hm.2 ?_⟩ <;> rintro rfl <;> linarith
  have hn := Icc_mem_nhds hi.1 hi.2
  have hloc := hmin.isLocalMin hn
  have hh := h m hi
  simp only [op, hloc.deriv_eq_zero, iteratedDeriv_eq_iterate (n := 2), Nat.iterate] at hh
  have hdd : 0 ≤ deriv (deriv f) m := by
    by_contra! hdd
    have hmax := isStrictLocalMax_of_deriv_deriv_neg hdd hloc.deriv_eq_zero (hf.continuousAt hn)
    have hv : ∀ᶠ y in 𝓝[≠] m, f m ≤ f y := nhdsWithin_le_nhds hloc
    obtain ⟨_, ha, hb⟩ := (hv.and hmax).exists
    exact (not_lt_of_ge ha) hb
  nlinarith [mul_nonneg (sq_nonneg m) hdd]

private lemma compareODE {b f g : ℝ → ℝ} {l r x : ℝ} (hl : 0 < l) (hf : reg f) (hg : reg g)
    (h₁ : f l ≤ g l) (h₂ : f r ≤ g r) (h : ∀ t ∈ Ioo l r, op b f t ≤ op b g t)
    (hx : x ∈ Icc l r) : f x ≤ g x := by
  apply
    sub_nonneg.mp
      (minimumNonneg (f := fun t => g t - f t) (b := b)
        ((hg.sub hf).continuousOn.mono fun _ ht => hl.trans_le ht.1) (sub_nonneg.mpr h₁)
        (sub_nonneg.mpr h₂) _ hx)
  intro t ht
  rw [op_sub hg hf b (hl.trans ht.1)]
  exact sub_nonneg.mpr (h t ht)

private noncomputable def drift (M k r x : ℝ) :=
  M * x ^ 2 * (r - x) / (3 * (k + x))
private noncomputable def force (M k x : ℝ) :=
  x * (M * x + 1) / (3 * (k + x))

private lemma normalized {β γ M d x : ℝ} (hM : 0 < M) (hk : 0 < (β + γ) * d) (hx : 0 < x)
    (f : ℝ → ℝ) :
    sizeFactorEquation β γ M d f x = 0 ↔
      op (drift M ((β + γ) * d) ((β - γ) * d)) f x = force M ((β + γ) * d) x := by
  have hden : (β + γ) * d + x ≠ 0 := (add_pos hk hx).ne'
  have he :
    sizeFactorEquation β γ M d f x =
      3 * ((β + γ) * d + x) / (M * x) *
        (force M ((β + γ) * d) x - op (drift M ((β + γ) * d) ((β - γ) * d)) f x) := by
    simp only [sizeFactorEquation, op, drift, force, iteratedDeriv_eq_iterate (n := 2), Nat.iterate]
    generalize (β + γ) * d + x = K at hden ⊢
    field_simp [hM.ne', hx.ne', hden]
    ring
  rw [he, mul_eq_zero,
    or_iff_right (div_ne_zero (mul_ne_zero (by norm_num) hden) (mul_ne_zero hM.ne' hx.ne')),
    sub_eq_zero, eq_comm]

private abbrev sol (b F f : ℝ → ℝ) :=
  reg f ∧ ∀ x, 0 < x → op b f x = F x

private noncomputable def lin (u v : ℝ → ℝ) (q : ℝ × ℝ) (z : ℝ) :=
  q.1 * u z + q.2 * v z

private theorem lin_sol {u v b : ℝ → ℝ} (hu : sol b 0 u) (hv : sol b 0 v) (q : ℝ × ℝ) :
    sol b 0 (lin u v q) := by
  have h₁ : reg (fun t => q.1 * u t) := contDiffOn_const.mul hu.1
  have h₂ : reg (fun t => q.2 * v t) := contDiffOn_const.mul hv.1
  refine ⟨h₁.add h₂, fun x hx => ?_⟩
  unfold lin
  rw [op_add h₁ h₂ b hx, op_scale, op_scale, hu.2 x hx, hv.2 x hx]
  simp

private theorem affine_sol {u v f b F : ℝ → ℝ} (hf : sol b F f) (hu : sol b 0 u)
    (hv : sol b 0 v) (q : ℝ × ℝ) : sol b F (fun x => f x + lin u v q x) := by
  have h := lin_sol hu hv q
  exact ⟨hf.1.add h.1, fun x hx => by rw [op_add hf.1 h.1 b hx, hf.2 x hx, h.2 x hx]; simp⟩

private lemma ode_basis {β γ M d : ℝ} (hγ : 0 ≤ γ) (hβ : γ < β) (hM : 0 < M) (hd : 0 < d) :
    let b := drift M ((β + γ) * d) ((β - γ) * d)
    let F := force M ((β + γ) * d)
    ∃ f u v : ℝ → ℝ,
      sol b F f ∧ sol b 0 u ∧ sol b 0 v ∧ u 1 = 1 ∧ v 1 = 0 ∧ deriv u 1 = 0 ∧ deriv v 1 = 1 := by
  intro b F
  have hk : 0 < (β + γ) * d := mul_pos (by linarith) hd
  have ivp (a c : ℝ) : ∃ y, y 1 = a ∧ deriv y 1 = c ∧ sol b F y := by
    obtain ⟨y, hy, hy', hreg, h⟩ := sizeODE_ivp hγ hβ hM hd one_pos a c
    exact ⟨y, hy, hy', hreg, fun x hx => (normalized hM hk hx y).mp (h x hx)⟩
  obtain ⟨f, hf₀, hf₁, hf⟩ := ivp 0 0
  obtain ⟨g, hg₀, hg₁, hg⟩ := ivp 1 0
  obtain ⟨h, hh₀, hh₁, hh⟩ := ivp 0 1
  have subsol {y : ℝ → ℝ} (hy : sol b F y) : sol b 0 (fun z => y z - f z) :=
    ⟨hy.1.sub hf.1, fun x hx => by rw [op_sub hy.1 hf.1 b hx, hy.2 x hx, hf.2 x hx]; simp⟩
  have df {y : ℝ → ℝ} (hy : reg y) : DifferentiableAt ℝ y 1 :=
    ((hy 1 one_pos).contDiffAt (Ioi_mem_nhds one_pos)).differentiableAt (by decide)
  exact
    ⟨f, _, _, hf, subsol hg, subsol hh, by simp [hg₀, hf₀], by simp [hh₀, hf₀], by
      rw [deriv_fun_sub (df hg.1) (df hf.1), hg₁, hf₁]; norm_num, by
      rw [deriv_fun_sub (df hh.1) (df hf.1), hh₁, hf₁]; norm_num⟩

private lemma endpointEquiv {u v b : ℝ → ℝ} (hu : sol b 0 u) (hv : sol b 0 v) (hu₀ : u 1 = 1)
    (hv₀ : v 1 = 0) (hu₁ : deriv u 1 = 0) (hv₁ : deriv v 1 = 1) {l r : ℝ} (hl : 0 < l)
    (hl₁ : l < 1) (hr : 1 < r) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ q, e q = (lin u v q l, lin u v q r) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun q => (lin u v q l, lin u v q r)
      map_add' := by intro x y; ext <;> simp [lin] <;> ring
      map_smul' := by intro a x; ext <;> simp [lin] <;> ring }
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro q hq
    have he₁ := congrArg Prod.fst hq
    have he₂ := congrArg Prod.snd hq
    change lin u v q l = 0 at he₁
    change lin u v q r = 0 at he₂
    have hs := lin_sol hu hv q
    have hop (x : ℝ) : op b (fun _ => 0) x = 0 := by simp [op]
    have hzero {x} (hx : x ∈ Icc l r) : lin u v q x = 0 := by
      apply le_antisymm
      · exact
          compareODE hl hs.1 contDiffOn_const he₁.le he₂.le
            (fun z hz => by rw [hs.2 z (hl.trans hz.1), hop]; rfl) hx
      · exact
          compareODE hl contDiffOn_const hs.1 he₁.ge he₂.ge
            (fun z hz => by rw [hs.2 z (hl.trans hz.1), hop]; rfl) hx
    have hloc : lin u v q =ᶠ[𝓝 1] fun _ => 0 := by
      filter_upwards [Icc_mem_nhds hl₁ hr] with x hx using hzero hx
    have h₀ := hloc.eq_of_nhds
    have h₁ := hloc.deriv_eq
    have df {y : ℝ → ℝ} (hy : reg y) : DifferentiableAt ℝ y 1 :=
      ((hy 1 one_pos).contDiffAt (Ioi_mem_nhds one_pos)).differentiableAt (by decide)
    ext
    · simpa [lin, hu₀, hv₀] using h₀
    · change deriv (fun t => q.1 * u t + q.2 * v t) 1 = deriv (fun _ : ℝ => (0 : ℝ)) 1 at h₁
      simpa [deriv_fun_add ((df hu.1).const_mul q.1) ((df hv.1).const_mul q.2),
        deriv_const_mul_field, hu₁, hv₁] using h₁
  exact
    ⟨(LinearEquiv.ofBijective L
          ⟨hinj, (LinearMap.injective_iff_surjective.mp hinj)⟩).toContinuousLinearEquiv,
      fun _ => rfl⟩

/-! ### Barriers for the singular boundary-value problem -/

private noncomputable def wall (δ x : ℝ) :=
  x /
    (δ + x)
-- The logarithmic correction cancels the unbounded part of the normalized residual.
private noncomputable def model (M x : ℝ) :=
  Real.log (1 + x) * (1 + (3 / M) / (1 + x))

private lemma wall_estimate {M k r δ : ℝ} (hM : 0 < M) (hk : 0 < k) (hδ : 0 < δ)
    (hδk : M * r * δ ≤ k) {x : ℝ} (hx : 0 < x) : wall δ x / 2 ≤ op (drift M k r) (wall δ) x := by
  have hp (z : ℝ) (hz : 0 < z) : HasDerivAt (wall δ) (δ / (δ + z) ^ 2) z := by
    convert (hasDerivAt_id z).div ((hasDerivAt_id z).const_add δ) (add_pos hδ hz).ne' using 1
    · rfl
    · dsimp; ring
  have hw' := (hasDerivAt_const x δ).fun_div (((hasDerivAt_id x).const_add δ).pow 2)
    (pow_ne_zero _ (add_pos hδ hx).ne')
  have hdd : deriv (deriv (wall δ)) x = -2 * δ / (δ + x) ^ 3 := by
    have heq : deriv (wall δ) =ᶠ[𝓝 x] fun t => δ / (δ + t) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using (hp t ht).deriv
    simp only [Pi.pow_apply, id_eq] at hw'
    rw [heq.deriv_eq, hw'.deriv]
    field_simp; ring
  simp only [op, iteratedDeriv_eq_iterate (n := 2), Nat.iterate, hdd, (hp x hx).deriv]
  have hb : drift M k r x * (δ / (δ + x) ^ 2) ≤ wall δ x / 2 := by
    have hc : M * (r - x) * δ ≤ k + x := by nlinarith [mul_pos (mul_pos hM hx) hδ]
    unfold drift wall
    calc
      _ = (M * (r - x) * δ / (k + x)) * (x / (δ + x)) ^ 2 / 3 := by field_simp
      _ ≤ 1 * (x / (δ + x)) ^ 2 / 3 := by gcongr; exact (div_le_one (add_pos hk hx)).mpr hc
      _ ≤ x / (δ + x) / 2 := by
        have h₁ : x / (δ + x) ≤ 1 := (div_le_one (add_pos hδ hx)).mpr (by linarith)
        have h₂ : 0 ≤ x / (δ + x) := by positivity
        nlinarith [mul_nonneg h₂ (sub_nonneg.mpr h₁)]
  have hn : x ^ 2 / 6 * (-2 * δ / (δ + x) ^ 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hδ.le)
        (by positivity))
  linarith only [hb, hn]

private lemma model_jets {M x : ℝ} (hx : 0 < x) :
    let q := 3 / M
    let L := Real.log (1 + x)
    deriv (model M) x = 1 / (1 + x) + q / (1 + x) ^ 2 - q * L / (1 + x) ^ 2 ∧
      iteratedDeriv 2 (model M) x =
        -1 / (1 + x) ^ 2 - 3 * q / (1 + x) ^ 3 + 2 * q * L / (1 + x) ^ 3 := by
  intro q L
  have h1 (y : ℝ) (hy : 0 < y) :
    HasDerivAt (model M) (1 / (1 + y) + q / (1 + y) ^ 2 - q * Real.log (1 + y) / (1 + y) ^ 2)
      y := by
    have a := (hasDerivAt_id y).const_add 1
    have hq := (hasDerivAt_const y q).fun_div a (by dsimp; positivity)
    have h := (a.log (by dsimp; positivity)).mul (hq.const_add 1)
    convert h using 1
    · rfl
    · dsimp; field_simp; ring
  refine ⟨(h1 x hx).deriv, ?_⟩
  have he :
    deriv (model M) =ᶠ[𝓝 x] fun t =>
      1 / (1 + t) + q / (1 + t) ^ 2 - q * Real.log (1 + t) / (1 + t) ^ 2 :=
    by filter_upwards [Ioi_mem_nhds hx] with t ht using (h1 t ht).deriv
  have a := (hasDerivAt_id x).const_add 1
  have a' := a.pow 2
  have hx₁ : 1 + id x ≠ 0 := (add_pos one_pos hx).ne'
  have h :=
    (((hasDerivAt_const x 1).fun_div a hx₁).add
      ((hasDerivAt_const x q).fun_div a' (pow_ne_zero _ hx₁))).sub
      (((a.log hx₁).const_mul q).div a' (pow_ne_zero _ hx₁))
  simp only [id_eq, Pi.pow_apply] at h
  simp only [iteratedDeriv_eq_iterate (n := 2), Nat.iterate, he.deriv_eq]
  convert h.deriv using 1
  dsimp [L]; field_simp
  ring

-- In the coordinates `(1/(1+x), log(1+x)/x)`, the residual divided by the wall is bounded on a
-- compact square.
private lemma residual_bound {M k δ : ℝ} (r : ℝ) (hM : 0 < M) (hk : 0 < k) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0, |op (drift M k r) (model M) x - force M k x| ≤ C * wall δ x := by
  let e : ℝ × ℝ → ℝ := fun p =>
    let T := p.1
    let H := p.2
    let P := 1 - T
    let K := k * T + P
    let q := 3 / M
    (δ * T + P) *
      (H * (q + (k + P * (1 + P) + P ^ 2 * r) / K) -
          (M * P * (r + 1 + q * (r * T - P)) + 1) / (3 * K) +
        P / 6 * (1 + 3 * q * T - 2 * q * P * H))
  let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hden (p : ℝ × ℝ) (hp : p ∈ S) : k * p.1 + (1 - p.1) ≠ 0 := by
    have ht := hp.1
    rcases eq_or_lt_of_le ht.1 with ht₀ | ht₀
    · simp [← ht₀]
    · exact (add_pos_of_pos_of_nonneg (mul_pos hk ht₀) (sub_nonneg.mpr ht.2)).ne'
  have he : ContinuousOn e S := by
    have h3 (p : ℝ × ℝ) (hp : p ∈ S) : 3 * (k * p.1 + (1 - p.1)) ≠ 0 :=
      mul_ne_zero (by norm_num) (hden p hp)
    dsimp [e]; fun_prop (disch := solve_by_elim)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn he
  refine ⟨max 0 C, le_max_left _ _, fun x hx => ?_⟩
  have hx1 : 0 < 1 + x := by positivity
  let p : ℝ × ℝ := (1 / (1 + x), Real.log (1 + x) / x)
  have hp : p ∈ S := by
    refine ⟨⟨by dsimp [p]; positivity, (div_le_one hx1).mpr (by linarith)⟩, ?_⟩
    exact
      ⟨div_nonneg (Real.log_nonneg (by linarith)) hx.le,
        (div_le_one hx).mpr (by linarith [Real.log_le_sub_one_of_pos hx1])⟩
  have hP : 1 - 1 / (1 + x) = x / (1 + x) := by field_simp; ring
  have hK : k * (1 / (1 + x)) + x / (1 + x) = (k + x) / (1 + x) := by ring
  have hval : op (drift M k r) (model M) x - force M k x = e p * wall δ x := by
    rw [op, (model_jets (M := M) hx).1, (model_jets (M := M) hx).2]
    dsimp only [drift, force, e, p, wall, model]
    rw [hP, hK]
    have hd : (k + x) / (1 + x) ≠ 0 := div_ne_zero (add_pos hk hx).ne' hx1.ne'
    field_simp [hx.ne', hM.ne', (add_pos hk hx).ne', hx1.ne', (add_pos hδ hx).ne', hd]
    ring
  have hw : 0 ≤ wall δ x := by unfold wall; positivity
  rw [hval, abs_mul, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right ((hC p hp).trans (le_max_right _ _)) hw

/-! ### Compact exhaustion of the positive half-line -/

private lemma exhaust {b F f u v lo hi : ℝ → ℝ} (hf : sol b F f) (hu : sol b 0 u)
    (hv : sol b 0 v) (hu₀ : u 1 = 1) (hv₀ : v 1 = 0) (hu₁ : deriv u 1 = 0) (hv₁ : deriv v 1 = 1)
    (hlo : reg lo) (hhi : reg hi) (hh : ∀ z > 0, lo z ≤ hi z) (hlop : ∀ z > 0, op b lo z ≤ F z)
    (hhip : ∀ z > 0, F z ≤ op b hi z) : ∃ y, sol b F y ∧ ∀ z > 0, y z ∈ Icc (lo z) (hi z) := by
  let L (n : ℕ) := 1 / ((n : ℝ) + 3)
  let R (n : ℕ) := (n : ℝ) + 3
  let Y (q : ℝ × ℝ) (z : ℝ) := f z + lin u v q z
  have Ysol (q) : sol b F (Y q) := affine_sol hf hu hv q
  have hL (n) : 0 < L n := by dsimp [L]; positivity
  have left (n) : L n ≤ 1 / 2 := by
    unfold L
    gcongr
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have right (n) : 2 ≤ R n := by dsimp [R]; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have exists_q (n : ℕ) : ∃ q, ∀ z ∈ Icc (L n) (R n), Y q z ∈ Icc (lo z) (hi z) := by
    obtain ⟨e, he⟩ :=
      endpointEquiv hu hv hu₀ hv₀ hu₁ hv₁ (hL n) ((left n).trans_lt (by norm_num))
        ((by norm_num : (1 : ℝ) < 2).trans_le (right n))
    let q := e.symm (lo (L n) - f (L n), lo (R n) - f (R n))
    have eqn := (he q).symm.trans (e.apply_symm_apply _)
    have qL : Y q (L n) = lo (L n) := by dsimp [Y]; linarith only [congrArg Prod.fst eqn]
    have qR : Y q (R n) = lo (R n) := by dsimp [Y]; linarith only [congrArg Prod.snd eqn]
    refine ⟨q, fun z hz => ⟨?_, ?_⟩⟩
    · apply compareODE (b := b) (hL n) hlo (Ysol q).1 qL.ge qR.ge _ hz
      intro t ht; rw [(Ysol q).2 t ((hL n).trans ht.1)]; exact hlop t ((hL n).trans ht.1)
    · apply
        compareODE (b := b) (hL n) (Ysol q).1 hhi (qL.le.trans (hh _ (hL n)))
          (qR.le.trans (hh _ (by linarith [right n]))) _ hz
      intro t ht; rw [(Ysol q).2 t ((hL n).trans ht.1)]; exact hhip t ((hL n).trans ht.1)
  choose q hq using exists_q
  obtain ⟨e, he⟩ :=
    endpointEquiv hu hv hu₀ hv₀ hu₁ hv₁ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      (by norm_num : (1 : ℝ) < 2)
  let S :=
    Icc (lo (1 / 2) - f (1 / 2)) (hi (1 / 2) - f (1 / 2)) ×ˢ Icc (lo 2 - f 2) (hi 2 - f 2)
  have hbnd (n : ℕ) : e (q n) ∈ S := by
    rw [he]
    have h₁ := hq n (1 / 2) ⟨left n, (by norm_num : (1 : ℝ) / 2 ≤ 2).trans (right n)⟩
    have h₂ := hq n 2 ⟨(left n).trans (by norm_num), right n⟩
    dsimp only [S, Y, mem_prod, mem_Icc] at *
    exact ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ⟨by linarith [h₂.1], by linarith [h₂.2]⟩⟩
  obtain ⟨Q, _, σ, hσ, hQ⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hbnd
  have ht : Tendsto (q ∘ σ) atTop (𝓝 (e.symm Q)) := by
    simpa only [Function.comp_def, e.symm_apply_apply] using
      e.symm.continuous.continuousAt.tendsto.comp hQ
  refine ⟨Y (e.symm Q), Ysol _, fun z hz => ?_⟩
  have hzc : Continuous (fun p : ℝ × ℝ => Y p z) := by dsimp [Y, lin]; fun_prop
  apply isClosed_Icc.mem_of_tendsto ((hzc.tendsto _).comp ht)
  obtain ⟨N, hN⟩ := exists_nat_gt (max z (1 / z))
  apply hσ.tendsto_atTop.eventually (p := fun n => Y (q n) z ∈ Icc (lo z) (hi z))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  apply hq n z
  constructor
  · dsimp [L]; rw [div_le_iff₀ (by positivity)]
    have ha := (div_lt_iff₀ hz).mp ((le_max_right _ _).trans_lt hN)
    nlinarith [mul_le_mul_of_nonneg_right hn' hz.le]
  · dsimp [R]; linarith [(le_max_left z (1 / z)).trans_lt hN]

private theorem sizeFactor_exists {β γ M d : ℝ} (hγ : 0 ≤ γ) (hβ : γ < β) (hM : 0 < M)
    (hd : 0 < d) : ∃ ψ, IsSizeFactor β γ M d ψ := by
  let k := (β + γ) * d
  let r := (β - γ) * d
  let b := drift M k r
  let F := force M k
  have hk : 0 < k := mul_pos (by linarith) hd
  have hr : 0 < r := mul_pos (sub_pos.mpr hβ) hd
  let δ := k / (1 + M * r)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδk : M * r * δ ≤ k := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨C, hC, hbound⟩ := residual_bound r hM hk hδ
  obtain ⟨f, u, v, hf, hu, hv, hu₀, hv₀, hu₁, hv₁⟩ := ode_basis hγ hβ hM hd
  let w := fun x => (2 * C) * wall δ x
  let s := fun x => model M x
  have h₁ (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : 1 + x ≠ 0 := (add_pos one_pos hx).ne'
  have h₂ (x : ℝ) (hx : x ∈ Ioi (0 : ℝ)) : δ + x ≠ 0 := (add_pos hδ hx).ne'
  have hs : reg s := by dsimp [reg, s, model]; fun_prop (disch := solve_by_elim)
  have hw : reg w := by dsimp [reg, w, wall]; fun_prop (disch := solve_by_elim)
  have hw₀ (z : ℝ) (hz : 0 < z) : 0 ≤ w z := by dsimp [w, wall]; positivity
  have how (z : ℝ) (hz : 0 < z) : C * wall δ z ≤ op b w z := by
    dsimp only [w]; rw [op_scale]
    have :=
      mul_le_mul_of_nonneg_left (wall_estimate hM hk hδ hδk hz) (show 0 ≤ 2 * C by positivity)
    linarith only [this]
  obtain ⟨y, hy, hys⟩ :=
    exhaust hf hu hv hu₀ hv₀ hu₁ hv₁ (hs.sub hw) (hs.add hw)
      (fun z hz => by change s z - w z ≤ s z + w z; linarith only [hw₀ z hz])
      (fun z hz => by
        rw [op_sub hs hw b hz]
        linarith only [(abs_le.mp (hbound z hz)).2, how z hz])
      (fun z hz => by
        rw [op_add hs hw b hz]
        linarith only [(abs_le.mp (hbound z hz)).1, how z hz])
  refine ⟨y, hy.1, fun z hz => (normalized hM hk hz y).mpr (hy.2 z hz), ?_, ?_⟩
  · have hs0 : ContinuousAt s 0 := by dsimp [s, model]; fun_prop (disch := norm_num)
    have hw0 : ContinuousAt w 0 := by dsimp [w, wall]; fun_prop (disch := simpa using hδ.ne')
    have hs' : Tendsto s (𝓝[>] 0) (𝓝 0) := by
      simpa [s, model] using hs0.tendsto.mono_left nhdsWithin_le_nhds
    have hw' : Tendsto w (𝓝[>] 0) (𝓝 0) := by
      simpa [w, wall] using hw0.tendsto.mono_left nhdsWithin_le_nhds
    apply
      tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hs'.sub hw')
        (by simpa using hs'.add hw')
    · filter_upwards [self_mem_nhdsWithin] with z hz using (hys z hz).1
    · filter_upwards [self_mem_nhdsWithin] with z hz using (hys z hz).2
  · apply IsLittleO.isEquivalent
    refine IsBigO.trans_isLittleO ?_ (Real.isLittleO_const_log_atTop (c := 1))
    refine IsBigO.of_bound (2 * C + (1 + 3 / M)) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
    have hz₀ : 0 < z := one_pos.trans hz
    have hw₁ : wall δ z ≤ 1 := (div_le_one (add_pos hδ hz₀)).mpr (by linarith)
    have hwle : w z ≤ 2 * C := by
      dsimp [w]
      simpa using mul_le_mul_of_nonneg_left hw₁ (show 0 ≤ 2 * C by positivity)
    have hlog : 0 ≤ Real.log (1 + z) := Real.log_nonneg (by linarith)
    have hlog' := Real.log_le_sub_one_of_pos (add_pos one_pos hz₀)
    have hfrac : Real.log (1 + z) / (1 + z) ≤ 1 :=
      (div_le_one (add_pos one_pos hz₀)).mpr (by linarith)
    have hdif : Real.log (1 + z) - Real.log z ≤ 1 := by
      rw [← Real.log_div (add_pos one_pos hz₀).ne' hz₀.ne']
      have hratio : (1 + z) / z ≤ 2 := (div_le_iff₀ hz₀).mpr (by linarith)
      linarith [Real.log_le_sub_one_of_pos (div_pos (add_pos one_pos hz₀) hz₀)]
    have hmono : Real.log z ≤ Real.log (1 + z) := Real.log_le_log hz₀ (by linarith)
    have hsval : s z = Real.log (1 + z) + (3 / M) * (Real.log (1 + z) / (1 + z)) := by
      dsimp [s, model]; ring
    have hbnd := hys z hz₀
    have hq : 0 ≤ 3 / M := by positivity
    have hm := mul_le_mul_of_nonneg_left hfrac hq
    have hn := mul_nonneg hq (div_nonneg hlog (add_pos one_pos hz₀).le)
    change ‖y z - Real.log z‖ ≤ _ * ‖(1 : ℝ)‖
    rw [norm_one, mul_one, Real.norm_eq_abs, abs_le]
    change s z - w z ≤ y z ∧ y z ≤ s z + w z at hbnd
    rw [hsval] at hbnd
    constructor <;> linarith [hbnd.1, hbnd.2]

end SizeConstruction

open MeasureTheory Filter Topology Set Asymptotics
open scoped NNReal
open Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra

/-! ### Changing coordinates from densities to frequency and size -/

private theorem fixation_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → ℝ × ℝ} {z : ℝ} (hz : 0 < z)
    (hX : ∀ᵐ ω ∂μ, X 0 ω = ((1 : ℝ) * z, (1 - 1) * z)) : μ.real (fixation X) = 1 := by
  have heq : fixation X =ᵐ[μ] univ := by
    filter_upwards [hX] with ω h
    exact ⟨fun _ => mem_univ _, fun _ => ⟨0, by simp [h], by simpa [h] using hz⟩⟩
  simpa using measureReal_congr heq

private noncomputable def freq (q : ℝ × ℝ) :=
  q.1 / (q.1 + q.2)
private noncomputable def size (q : ℝ × ℝ) :=
  q.1 + q.2

private lemma freq_axis_jets (x y : ℝ) (hxy : 0 < x + y) :
    (deriv (fun t => freq (t, y)) x = y / (x + y) ^ 2 ∧
        deriv (deriv fun t => freq (t, y)) x = -2 * y / (x + y) ^ 3) ∧
      (deriv (fun t => freq (x, t)) y = -x / (x + y) ^ 2 ∧
        deriv (deriv fun t => freq (x, t)) y = 2 * x / (x + y) ^ 3) := by
  have dx (s : ℝ) (hs : 0 < s + y) : HasDerivAt (fun t => freq (t, y)) (y / (s + y) ^ 2) s := by
    convert (hasDerivAt_id s).fun_div ((hasDerivAt_id s).add_const y) hs.ne' using 1
    · rfl
    · dsimp; ring
  have dy (s : ℝ) (hs : 0 < x + s) : HasDerivAt (fun t => freq (x, t)) (-x / (x + s) ^ 2) s := by
    convert (hasDerivAt_const s x).fun_div ((hasDerivAt_id s).const_add x) hs.ne' using 1
    · rfl
    · dsimp; ring
  refine ⟨⟨(dx x hxy).deriv, ?_⟩, ⟨(dy y hxy).deriv, ?_⟩⟩
  · have he : deriv (fun t => freq (t, y)) =ᶠ[𝓝 x] fun t => y / (t + y) ^ 2 := by
      filter_upwards [Ioi_mem_nhds (show -y < x by linarith)] with t ht using
        (dx t (by change -y < t at ht; linarith)).deriv
    have h :=
      (hasDerivAt_const x y).fun_div (((hasDerivAt_id x).add_const y).pow 2)
        (pow_ne_zero _ hxy.ne')
    simp only [Pi.pow_apply, id_eq] at h
    rw [he.deriv_eq, h.deriv]; field_simp; ring
  · have he : deriv (fun t => freq (x, t)) =ᶠ[𝓝 y] fun t => -x / (x + t) ^ 2 := by
      filter_upwards [Ioi_mem_nhds (show -x < y by linarith)] with t ht using
        (dy t (by change -x < t at ht; linarith)).deriv
    have h :=
      (hasDerivAt_const y (-x)).fun_div (((hasDerivAt_id y).const_add x).pow 2)
        (pow_ne_zero _ hxy.ne')
    simp only [Pi.pow_apply, id_eq] at h
    rw [he.deriv_eq, h.deriv]; field_simp; ring

private theorem generator_freq {β γ M a b c d p z : ℝ} (hz : 0 < z) (hM : M ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (hbd : b ≠ d) :
    generator β γ M a b c d freq (p * z, (1 - p) * z) =
      p * (1 - p) * (1 - p / coexistenceFrequency a b c d) * (1 - d / b) * (z + 1 / M) / d := by
  have he : p * z + (1 - p) * z = z := by ring
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := freq_axis_jets (p * z) ((1 - p) * z) (he.symm ▸ hz)
  simp only [generator, h₁, h₂, h₃, h₄, he]
  rw [div_eq_mul_one_div p, one_div_coexistenceFrequency ha hc hbd]
  field_simp [ha, hb, hc, hd, hM, hz.ne', sub_ne_zero.mpr hbd]; ring

private noncomputable abbrev D₂ (f : ℝ → ℝ) :=
  deriv (deriv f)

private theorem sep_jet {P ψ t s : ℝ → ℝ} {a : ℝ} (ht : ContDiffAt ℝ 2 t a)
    (hs : ContDiffAt ℝ 2 s a) (hP : ContDiffAt ℝ 2 P (t a)) (hψ : ContDiffAt ℝ 2 ψ (s a))
    (hs₁ : deriv s a = 1) (hs₂ : D₂ s a = 0) :
    let f := fun y => P (t y) * ψ (s y)
    deriv f a = deriv P (t a) * deriv t a * ψ (s a) + P (t a) * deriv ψ (s a) ∧
      D₂ f a =
        D₂ P (t a) * (deriv t a) ^ 2 * ψ (s a) + deriv P (t a) * D₂ t a * ψ (s a) +
            2 * deriv P (t a) * deriv t a * deriv ψ (s a) +
          P (t a) * D₂ ψ (s a) := by
  intro f
  have h₁ := hP.comp a ht
  have h₂ := hψ.comp a hs
  have der {g h : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (h a)) (hh : ContDiffAt ℝ 2 h a) :
    deriv (g ∘ h) a = deriv g (h a) * deriv h a :=
    deriv_comp a (hg.differentiableAt (by decide)) (hh.differentiableAt (by decide))
  change deriv ((P ∘ t) * (ψ ∘ s)) a = _ ∧ deriv^[2] ((P ∘ t) * (ψ ∘ s)) a = _
  constructor
  · rw [deriv_mul (h₁.differentiableAt (by decide)) (h₂.differentiableAt (by decide)),
      der hP ht, der hψ hs, hs₁]
    simp
  · have hs'' : iteratedDeriv 2 s a = 0 := by
      simpa only [iteratedDeriv_eq_iterate (n := 2), Nat.iterate] using hs₂
    rw [← iteratedDeriv_eq_iterate (n := 2), iteratedDeriv_mul h₁ h₂]
    simp [Finset.sum_range_succ, Nat.choose, der hP ht, der hψ hs, iteratedDeriv_comp_two hP ht,
      iteratedDeriv_comp_two hψ hs, hs₁, hs'', D₂]
    simp only [iteratedDeriv_eq_iterate (n := 2), Nat.iterate]
    ring

private noncomputable def profile (P ψ : ℝ → ℝ) (q : ℝ × ℝ) :=
  P (freq q) * ψ (size q)

private lemma neutral_separation {P ψ : ℝ → ℝ} {p z β γ M d : ℝ} (hz : 0 < z) (hM : M ≠ 0)
    (hd : d ≠ 0) (hP : ContDiffAt ℝ 2 P p) (hψ : ContDiffAt ℝ 2 ψ z) :
    generator β γ M d d d d (profile P ψ) (p * z, (1 - p) * z) =
      z * (β - γ - z / d) * P p * deriv ψ z +
        (β + γ + z / d) / (2 * M) * (z * P p * D₂ ψ z + p * (1 - p) / z * D₂ P p * ψ z) := by
  let x := p * z
  let y := (1 - p) * z
  have hxy : x + y = z := by dsimp [x, y]; ring
  have hxy₀ : x + y ≠ 0 := hxy ▸ hz.ne'
  have hfq : freq (x, y) = p := by rw [freq, hxy]; dsimp [x]; field_simp
  have hsz : size (x, y) = z := hxy
  obtain ⟨⟨j₁, j₂⟩, j₃, j₄⟩ := freq_axis_jets x y (hxy ▸ hz)
  have c₁ : ContDiffAt ℝ 2 (fun t => freq (t, y)) x := by
    dsimp [freq]
    fun_prop (disch := exact hxy₀)
  have c₂ : ContDiffAt ℝ 2 (fun t => freq (x, t)) y := by
    dsimp [freq]
    fun_prop (disch := exact hxy₀)
  have ax :=
    sep_jet (s := fun t => t + y) c₁ (by fun_prop) (hfq ▸ hP) (hxy ▸ hψ) (by simp)
      (by rw [D₂]; simp)
  have ay :=
    sep_jet (s := fun t => x + t) c₂ (by fun_prop) (hfq ▸ hP) (hxy ▸ hψ) (by simp)
      (by rw [D₂]; simp)
  change
    deriv (fun t => profile P ψ (t, y)) x = _ ∧ D₂ (fun t => profile P ψ (t, y)) x = _ at ax
  change
    deriv (fun t => profile P ψ (x, t)) y = _ ∧ D₂ (fun t => profile P ψ (x, t)) y = _ at ay
  simp only [D₂] at ax ay ⊢
  change generator β γ M d d d d (profile P ψ) (x, y) = _
  simp only [generator, ax.1, ax.2, ay.1, ay.2, j₁, j₂, j₃, j₄, hfq, hxy]
  dsimp [x, y]; field_simp [hz.ne', hM, hd]; ring

private noncomputable def shape (p : ℝ) :=
  p * (1 - p) * (1 - 2 * p)
private noncomputable def skew (p : ℝ) :=
  p ^ 2 * (1 - p)

private lemma neutral_cancel {β γ M d p z : ℝ} {ψ : ℝ → ℝ} (hM : M ≠ 0) (hd : d ≠ 0)
    (hψ : IsSizeFactor β γ M d ψ) (hz : 0 < z) :
    generator β γ M d d d d (profile shape ψ) (p * z, (1 - p) * z) =
      -shape p * (z + 1 / M) / d := by
  have h₁ (y : ℝ) : HasDerivAt shape (1 - 6 * y + 6 * y ^ 2) y := by
    have a := hasDerivAt_id y
    convert (a.mul (a.const_sub 1)).mul ((a.const_mul 2).const_sub 1) using 1
    · rfl
    · dsimp; ring
  have h₂ : D₂ shape p = -6 + 12 * p := by
    rw [D₂, show deriv shape = _ from funext fun y => (h₁ y).deriv]
    have h :=
      (((hasDerivAt_id p).const_mul 6).const_sub 1).add (((hasDerivAt_id p).pow 2).const_mul 6)
    convert h.deriv using 1
    · rfl
    · dsimp; ring
  rw [neutral_separation hz hM hd (by unfold shape; fun_prop)
      ((hψ.contDiffOn z hz).contDiffAt (Ioi_mem_nhds hz)),
    h₂, D₂]
  have he := hψ.equation z hz
  unfold sizeFactorEquation at he
  unfold shape
  field_simp [hz.ne', hM, hd] at he ⊢
  linear_combination p * (1 - p) * (1 - 2 * p) * he

private lemma gen_add_scaled {β γ M a b c d x y : ℝ} {f g : ℝ × ℝ → ℝ} (s : ℝ)
    (hf : ContDiffAt ℝ 2 f (x, y)) (hg : ContDiffAt ℝ 2 g (x, y)) :
    generator β γ M a b c d (fun t => f t + s * g t) (x, y) =
      generator β γ M a b c d f (x, y) + s * generator β γ M a b c d g (x, y) := by
  have jets (A B : ℝ → ℝ) {t : ℝ} (hA : ContDiffAt ℝ 2 A t) (hB : ContDiffAt ℝ 2 B t) :
    deriv (fun w => A w + s * B w) t = deriv A t + s * deriv B t ∧
      deriv (deriv fun w => A w + s * B w) t = deriv (deriv A) t + s * deriv (deriv B) t := by
    have hs := (contDiffAt_const (c := s)).mul hB
    constructor
    · rw [deriv_fun_add (hA.differentiableAt (by decide)) (hs.differentiableAt (by decide)),
        deriv_const_mul_field]
    · have hj := iteratedDeriv_fun_add hA hs
      rw [iteratedDeriv_const_mul_field] at hj
      simpa only [iteratedDeriv_eq_iterate (n := 2), Nat.iterate] using hj
  have ax :=
    jets (fun t => f (t, y)) (fun t => g (t, y))
      (hf.comp x (by fun_prop : ContDiffAt ℝ 2 (fun t => (t, y)) x)) (hg.comp x (by fun_prop))
  have ay :=
    jets (fun t => f (x, t)) (fun t => g (x, t))
      (hf.comp y (by fun_prop : ContDiffAt ℝ 2 (fun t => (x, t)) y)) (hg.comp y (by fun_prop))
  simp only [generator, ax.1, ax.2, ay.1, ay.2]; ring

private lemma full_separation {P ψ : ℝ → ℝ} {p z β γ M a b c d : ℝ} (hz : 0 < z) (hM : M ≠ 0)
    (hP : ContDiffAt ℝ 2 P p) (hψ : ContDiffAt ℝ 2 ψ z) :
    let X := p / a + (1 - p) / b
    let Y := p / c + (1 - p) / d
    let v := p * (1 - p)
    let T := p * X + (1 - p) * Y
    let S := (1 - p) * X + p * Y
    generator β γ M a b c d (profile P ψ) (p * z, (1 - p) * z) =
      v * (Y - X) * (z + 1 / M) * deriv P p * ψ z + z * (β - γ - z * T) * P p * deriv ψ z +
            v / (2 * M * z) * (β + γ + z * S) * D₂ P p * ψ z +
          z / (2 * M) * (β + γ + z * T) * P p * D₂ ψ z -
        v * z / M * (Y - X) * deriv P p * deriv ψ z := by
  intro X Y v T S
  let x := p * z
  let y := (1 - p) * z
  have hxy : x + y = z := by dsimp [x, y]; ring
  have hxy₀ : x + y ≠ 0 := hxy ▸ hz.ne'
  have hfq : freq (x, y) = p := by rw [freq, hxy]; dsimp [x]; field_simp
  obtain ⟨⟨j₁, j₂⟩, j₃, j₄⟩ := freq_axis_jets x y (hxy ▸ hz)
  have c₁ : ContDiffAt ℝ 2 (fun t => freq (t, y)) x := by
    dsimp [freq]
    fun_prop (disch := exact hxy₀)
  have c₂ : ContDiffAt ℝ 2 (fun t => freq (x, t)) y := by
    dsimp [freq]
    fun_prop (disch := exact hxy₀)
  have ax :=
    sep_jet (s := fun t => t + y) c₁ (by fun_prop) (hfq ▸ hP) (hxy ▸ hψ) (by simp)
      (by rw [D₂]; simp)
  have ay :=
    sep_jet (s := fun t => x + t) c₂ (by fun_prop) (hfq ▸ hP) (hxy ▸ hψ) (by simp)
      (by rw [D₂]; simp)
  change
    deriv (fun t => profile P ψ (t, y)) x = _ ∧ D₂ (fun t => profile P ψ (t, y)) x = _ at ax
  change
    deriv (fun t => profile P ψ (x, t)) y = _ ∧ D₂ (fun t => profile P ψ (x, t)) y = _ at ay
  simp only [D₂] at ax ay ⊢
  change generator β γ M a b c d (profile P ψ) (x, y) = _
  simp only [generator, ax.1, ax.2, ay.1, ay.2, j₁, j₂, j₃, j₄, hfq, hxy]
  dsimp only [x, y, X, Y, v, T, S]; field_simp [hz.ne', hM]; simp only [div_eq_mul_inv]; ring

private lemma shape_jets (p : ℝ) :
    deriv shape p = 1 - 6 * (p * (1 - p)) ∧ D₂ shape p = -6 * (1 - 2 * p) := by
  have d (t : ℝ) : HasDerivAt shape (1 - 6 * (t * (1 - t))) t := by
    have a := hasDerivAt_id t
    convert (a.mul (a.const_sub 1)).mul ((a.const_mul 2).const_sub 1) using 1
    · rfl
    · dsimp; ring
  refine ⟨(d p).deriv, ?_⟩
  rw [D₂, show deriv shape = _ from funext fun y => (d y).deriv]
  have a := hasDerivAt_id p
  have h := (((a.mul (a.const_sub 1)).const_mul 6).const_sub 1)
  convert h.deriv using 1
  · rfl
  · dsimp; ring

/-! ### A Lyapunov bound uniform in the competition rates -/

private noncomputable def het (p : ℝ) :=
  p * (1 - p)
private noncomputable def lyap (A : ℝ) :=
  profile het (fun z => A + z)

private lemma barrier_formula {a b c d β γ M p z : ℝ} (hM : 0 < M) (hz : 0 < z) (A : ℝ) :
    let X := p / a + (1 - p) / b
    let Y := p / c + (1 - p) / d
    let T := p * X + (1 - p) * Y
    let S := (1 - p) * X + p * Y
    generator β γ M a b c d (lyap A) (p * z, (1 - p) * z) =
      p * (1 - p) *
        ((Y - X) * (1 - 2 * p) * (z ^ 2 + A * z + A / M) + z * (β - γ - z * T) -
          (β + γ + z * S) / (M * z) * (A + z)) := by
  intro X Y T S
  have h₁ (t : ℝ) : HasDerivAt het (1 - 2 * t) t := by
    convert (hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1) using 1
    · rfl
    · dsimp; ring
  have h₂ : D₂ het p = -2 := by
    rw [D₂, show deriv het = _ from funext fun y => (h₁ y).deriv]
    simp
  rw [lyap, full_separation hz hM.ne' (by unfold het; fun_prop) (by fun_prop), h₂, (h₁ p).deriv,
    D₂]
  simp [het]; dsimp [X, Y, T, S]; field_simp [hM.ne', hz.ne']; simp only [div_eq_mul_inv]; ring

private lemma barrier_coefficients {M k r t : ℝ} (hM : 0 < M) (hk : 0 < k) (hr : 0 < r)
    (ht : 0 < t) :
    ∃ A > 0,
      ∃ ε > 0,
        ∃ c > 0,
          ∀ E T S p z : ℝ,
            |E| ≤ ε →
              t ≤ T →
                t ≤ S →
                  p ∈ Icc (0 : ℝ) 1 →
                    0 < z →
                      E * (1 - 2 * p) * (z ^ 2 + A * z + A / M) + z * (r - z * T) -
                          (k + z * S) / (M * z) * (A + z) ≤
                        -c * (1 + z ^ 2 + 1 / z) := by
  let A := (2 * M / t) * (1 + (r + 1) ^ 2 / t)
  have hA : 0 < A := by dsimp [A]; positivity
  let ε := min (t / 4) (1 / A)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  let c := min 1 (min (t / 4) (k * A / M))
  have hc : 0 < c := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨A, hA, ε, hε, c, hc, fun E T S p z hE hT hS hp hz => ?_⟩
  have hW : 0 ≤ z ^ 2 + A * z + A / M := by positivity
  have hbound : E * (1 - 2 * p) ≤ ε :=
    calc
      _ ≤ |E * (1 - 2 * p)| := le_abs_self _
      _ = |E| * |1 - 2 * p| := (abs_mul _ _)
      _ ≤ ε * 1 :=
        (mul_le_mul hE (abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩) (abs_nonneg _)
          hε.le)
      _ = ε := mul_one _
  have hsel := mul_le_mul_of_nonneg_right hbound hW
  have hε₁ : ε ≤ t / 4 := min_le_left _ _
  have hεA : ε * A ≤ 1 := (le_div_iff₀ hA).mp (min_le_right (t / 4) (1 / A))
  have hcomp : A * k / (M * z) + A * t / M ≤ (k + z * S) / (M * z) * (A + z) := by
    have hzz : 0 ≤ z * z * S := mul_nonneg (mul_nonneg hz.le hz.le) (ht.le.trans hS)
    have := mul_le_mul_of_nonneg_left hS (mul_pos hA hz).le
    field_simp; nlinarith [mul_pos hk hz]
  have hsquare : (r + 1) * z ≤ t * z ^ 2 / 2 + (r + 1) ^ 2 / t := by
    field_simp
    nlinarith [sq_nonneg (t * z - (r + 1)), sq_nonneg (r + 1)]
  have hbudget : A * t / (2 * M) = 1 + (r + 1) ^ 2 / t := by dsimp [A]; field_simp
  have hc₀ : c ≤ 1 := min_le_left _ _
  have hc₁ : c ≤ t / 4 := (min_le_right ..).trans (min_le_left ..)
  have hc₂ : c ≤ k * A / M := (min_le_right ..).trans (min_le_right ..)
  have hcost : c * (1 / z) ≤ A * k / (M * z) := by
    calc
      _ ≤ (k * A / M) * (1 / z) := mul_le_mul_of_nonneg_right hc₂ (by positivity)
      _ = _ := by ring_nf
  have hsel₀ : ε * (A / M) ≤ A * t / (2 * M) := by
    calc
      _ ≤ (t / 2) * (A / M) :=
        mul_le_mul_of_nonneg_right (by linarith only [hε₁, ht]) (by positivity)
      _ = _ := by ring
  have hsplit : A * t / M = 2 * (A * t / (2 * M)) := by field_simp
  nlinarith only [hsplit, hsel, hcomp, hsquare, hbudget, hc₀, hcost, hsel₀,
    mul_le_mul_of_nonneg_right hc₁ (sq_nonneg z), mul_le_mul_of_nonneg_right hε₁ (sq_nonneg z),
    mul_le_mul_of_nonneg_right hεA hz.le, mul_le_mul_of_nonneg_right hT (sq_nonneg z)]

private lemma rate_defects {ι : Type} {l : Filter ι} {a b c : ι → ℝ} {d : ℝ} (hd : 0 < d)
    (hne : ∀ᶠ i in l, 1 - d / b i ≠ 0)
    (h₁ : (fun i => (1 - d / b i) * (2 - d / c i - d / b i)) =O[l] fun i => (1 - d / b i) ^ 2)
    (h₂ :
      (fun i => (1 - d / b i) * (1 + d / a i - 2 * d / b i)) =O[l] fun i => (1 - d / b i) ^ 2) :
    let s := fun i => 1 - d / b i
    (fun i => 1 / a i - 1 / d) =O[l] s ∧
      (fun i => 1 / b i - 1 / d) =O[l] s ∧ (fun i => 1 / c i - 1 / d) =O[l] s := by
  intro s
  have sqb := isBigO_refl (fun i => (s i) ^ 2) l
  have cancel (g : ι → ℝ) (h : (fun i => s i * (d / g i - 1)) =O[l] fun i => (s i) ^ 2) :
    (fun i => 1 / g i - 1 / d) =O[l] s := by
    have hh : (fun i => d / g i - 1) =O[l] s :=
      ((isBigO_mul_iff_isBigO_div hne).mp h).congr_right fun i => by
        change (s i) ^ 2 / s i = s i; by_cases h' : s i = 0 <;> simp [h', pow_two]
    exact (hh.const_mul_left (1 / d)).congr_left fun i => by field_simp
  refine
    ⟨cancel a ((h₂.sub (sqb.const_mul_left 2)).congr_left fun i => by dsimp [s]; ring),
      cancel b ((sqb.const_mul_left (-1)).congr_left fun i => by dsimp [s]; ring),
      cancel c ((sqb.sub h₁).congr_left fun i => by dsimp [s]; ring)⟩

private theorem eventual_quadratic_barrier {β γ M d : ℝ} (hγ : 0 ≤ γ) (hβ : γ < β) (hM : 0 < M)
    (hd : 0 < d) {ι : Type} {l : Filter ι} {a b c : ι → ℝ} (hne : ∀ᶠ i in l, 1 - d / b i ≠ 0)
    (ht : Tendsto (fun i => 1 - d / b i) l (𝓝 0))
    (h₁ : (fun i => (1 - d / b i) * (2 - d / c i - d / b i)) =O[l] fun i => (1 - d / b i) ^ 2)
    (h₂ :
      (fun i => (1 - d / b i) * (1 + d / a i - 2 * d / b i)) =O[l] fun i => (1 - d / b i) ^ 2) :
    ∃ A > 0,
      ∃ K > 0,
        ∀ᶠ i in l,
          ∀ p ∈ Icc (0 : ℝ) 1,
            ∀ z > 0,
              generator β γ M (a i) (b i) (c i) d (lyap A) (p * z, (1 - p) * z) ≤
                -(p * (1 - p)) * K * (1 + z ^ 2 + 1 / z) := by
  let m := 1 / d
  have hm : 0 < m := by dsimp [m]; positivity
  let t := m / 2
  have ht' : 0 < t := by dsimp [t]; positivity
  obtain ⟨A, hA, ε, hε, K, hK, h⟩ :=
    barrier_coefficients hM (show 0 < β + γ by linarith) (sub_pos.mpr hβ) ht'
  obtain ⟨ha, hb, hc⟩ := rate_defects hd hne h₁ h₂
  let η := min t (ε / 2)
  have hη : 0 < η := lt_min ht' (by positivity)
  have near (g : ι → ℝ) (hg : (fun i => 1 / g i - m) =O[l] (fun i => 1 - d / b i)) :
    ∀ᶠ i in l, 1 / g i ∈ Icc (m - η) (m + η) := by
    have hn :=
      (hg.trans_tendsto ht).abs.eventually (gt_mem_nhds (by simpa using hη : |(0 : ℝ)| < η))
    filter_upwards [hn] with i hi
    change |1 / g i - m| < η at hi
    exact ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩
  refine ⟨A, hA, K, hK, ?_⟩
  filter_upwards [near _ ha, near _ hb, near _ hc] with i ia ib ic
  intro p hp z hz
  have h₁p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  have combine {x y : ℝ} (hx : x ∈ Icc (m - η) (m + η)) (hy : y ∈ Icc (m - η) (m + η)) :
    p * x + (1 - p) * y ∈ Icc (m - η) (m + η) := by
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hx.1 hp.1, mul_le_mul_of_nonneg_left hy.1 h₁p]
    · nlinarith only [mul_le_mul_of_nonneg_left hx.2 hp.1, mul_le_mul_of_nonneg_left hy.2 h₁p]
  let X := p / a i + (1 - p) / b i
  let Y := p / c i + (1 - p) / d
  have hX : X ∈ Icc (m - η) (m + η) := by simpa [X, div_eq_mul_inv] using combine ia ib
  have hY : Y ∈ Icc (m - η) (m + η) := by
    simpa [Y, div_eq_mul_inv, m] using
      combine ic (show m ∈ Icc (m - η) (m + η) from ⟨by linarith, by linarith⟩)
  have hXY : |Y - X| ≤ ε :=
    abs_le.mpr
      ⟨by linarith [hY.1, hX.2, min_le_right t (ε / 2)], by
        linarith [hY.2, hX.1, min_le_right t (ε / 2)]⟩
  have hlow : t ≤ m - η := by dsimp [t, η]; linarith [min_le_left (m / 2) (ε / 2)]
  have hL :=
    h (Y - X) (p * X + (1 - p) * Y) ((1 - p) * X + p * Y) p z hXY (hlow.trans (combine hX hY).1)
      (by simpa only [add_comm (p * Y) ((1 - p) * X)] using hlow.trans (combine hY hX).1) hp hz
  rw [barrier_formula hM hz A]
  exact (mul_le_mul_of_nonneg_left hL (mul_nonneg hp.1 h₁p)).trans_eq (by ring)

open MeasureTheory Filter Topology Set Asymptotics
open Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra

/-! ### Derivative estimates for arbitrary size factors -/

private lemma value_bound {β γ M d : ℝ} {ψ : ℝ → ℝ} (hψ : IsSizeFactor β γ M d ψ) :
    ∃ C > 0, ∀ z > 0, |ψ z| ≤ C * (1 + z) := by
  have hsmall : ∀ᶠ z in 𝓝[>] (0 : ℝ), |ψ z| < 1 :=
    hψ.tendsto_zero.abs.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨η, hη, h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hsmall
  have hv :=
    (hψ.isEquivalent_log.isBigO.trans_isLittleO Real.isLittleO_log_id_atTop).bound one_pos
  obtain ⟨R, hR⟩ := eventually_atTop.mp hv
  have hcont :=
    hψ.contDiffOn.continuousOn.mono
      (show Icc η R ⊆ Ioi (0 : ℝ) from fun _ hx => hη.trans_le hx.1)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let C := max 1 B
  have h1 : 1 ≤ C := le_max_left ..
  have hpos : 0 < C := one_pos.trans_le h1
  refine ⟨C, hpos, fun z hz => ?_⟩
  by_cases hηz : z < η
  · exact (h ⟨hz, hηz⟩).le.trans (by nlinarith [mul_pos hpos hz])
  by_cases hRz : z ≤ R
  · exact
      (hB z ⟨le_of_not_gt hηz, hRz⟩).trans
        ((le_max_right 1 B).trans (by nlinarith [mul_pos hpos hz]))
  · have h' := hR z (le_of_not_ge hRz)
    simp only [Real.norm_eq_abs, id_eq, abs_of_pos hz, one_mul] at h'
    nlinarith [mul_le_mul_of_nonneg_right h1 hz.le]

private lemma derivative_estimate {ψ b h : ℝ → ℝ} {C D B r : ℝ} (hC : 0 < C) (hD : 0 < D)
    (hB : 0 < B) (hr : 0 < r) (hb : Continuous b) (hbl : ∀ z > 0, -B ≤ b z)
    (hbpos : ∀ z ≥ r, 0 ≤ b z) (hy : ContDiffOn ℝ 2 ψ (Ioi 0))
    (hval : ∀ z > 0, |ψ z| ≤ C * (1 + z)) (hh : ∀ z > 0, |h z| ≤ D * (1 + z) / z ^ 2)
    (hde : ∀ z > 0, HasDerivAt (deriv ψ) (b z * deriv ψ z + h z) z) :
    ∃ F > 0, ∀ z > 0, |deriv ψ z| ≤ F * (1 + z) / z := by
  let F := Real.exp (B * r)
  have hF : 0 < F := Real.exp_pos _
  refine ⟨F * (3 * C + 2 * D), by positivity, fun z hz => ?_⟩
  have hz₂ : z < 2 * z := by linarith
  let E (t : ℝ) := Real.exp (-(∫ u in z..t, b u))
  have hE (t : ℝ) : HasDerivAt E (-b t * E t) t := by
    convert (hb.integral_hasStrictDerivAt z t).hasDerivAt.fun_neg.exp using 1
    dsimp [E]; ring
  have hE₁ : E z = 1 := by simp [E]
  have hEF (t : ℝ) (ht : t ∈ Icc z (2 * z)) : E t ≤ F := by
    apply Real.exp_le_exp.mpr
    by_cases hzr : r ≤ z
    · have hI : 0 ≤ ∫ u in z..t, b u :=
        intervalIntegral.integral_nonneg ht.1 (fun u hu => hbpos _ (hzr.trans hu.1))
      nlinarith [mul_pos hB hr]
    · have hI :=
        intervalIntegral.integral_mono_on (μ := volume) ht.1
          (intervalIntegrable_const (c := -B)) (hb.intervalIntegrable z t)
          (fun u hu => hbl _ (hz.trans_le hu.1))
      simp only [intervalIntegral.integral_const, smul_eq_mul] at hI
      nlinarith [mul_le_mul_of_nonneg_left ht.2 hB.le,
        mul_le_mul_of_nonneg_left (le_of_not_ge hzr) hB.le]
  obtain ⟨v, hv, hdv⟩ :=
    exists_deriv_eq_slope ψ hz₂ (hy.continuousOn.mono (fun t ht => hz.trans_le ht.1))
      ((hy.differentiableOn (by decide)).mono (fun t ht => hz.trans ht.1))
  have hvb : |deriv ψ v| ≤ 3 * C * (1 + z) / z := by
    rw [hdv, show 2 * z - z = z by ring, abs_div, abs_of_pos hz, div_le_div_iff_of_pos_right hz]
    apply (abs_sub _ _).trans
    nlinarith [hval (2 * z) (by positivity), hval z hz]
  let w := fun t => E t * deriv ψ t
  have hw (t : ℝ) (ht : 0 < t) : HasDerivAt w (E t * h t) t := by
    convert (hE t).mul (hde t ht) using 1; ring
  have hsub {t} (ht : t ∈ Icc z v) : 0 < t := hz.trans_le ht.1
  obtain ⟨u, hu, hdu⟩ :=
    exists_deriv_eq_slope w hv.1 (fun t ht => (hw t (hsub ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hw t (hz.trans ht.1)).differentiableAt.differentiableWithinAt)
  rw [(hw u (hz.trans hu.1)).deriv, eq_div_iff (sub_pos.mpr hv.1).ne'] at hdu
  have he (t : ℝ) : 0 < E t := Real.exp_pos _
  have huU : u ∈ Icc z (2 * z) := ⟨hu.1.le, (hu.2.trans hv.2).le⟩
  have hbnd : |h u| ≤ D * (1 + 2 * z) / z ^ 2 := by
    apply (hh u (hz.trans hu.1)).trans
    gcongr
    · exact huU.2
    · exact huU.1
  have huE := mul_le_mul (hEF u huU) hbnd (abs_nonneg _) hF.le
  have hav := mul_le_mul (hEF v (Ioo_subset_Icc_self hv)) hvb (abs_nonneg _) hF.le
  have ham : |E u * h u * (v - z)| ≤ F * (D * (1 + 2 * z) / z ^ 2) * z := by
    rw [abs_mul, abs_mul, abs_of_pos (he _), abs_of_pos (sub_pos.mpr hv.1)]
    exact mul_le_mul huE (by linarith [hv.2]) (sub_pos.mpr hv.1).le (by positivity)
  have hew : deriv ψ z = E v * deriv ψ v - E u * h u * (v - z) := by
    dsimp [w] at hdu
    rw [hE₁, one_mul] at hdu; linarith
  rw [hew]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (he _)]
  apply (add_le_add hav ham).trans
  field_simp; nlinarith [mul_pos hF hD]

private lemma size_jet_bound {β γ M d : ℝ} (hγ : 0 ≤ γ) (hβ : γ < β) (hM : 0 < M) (hd : 0 < d)
    {ψ : ℝ → ℝ} (hψ : IsSizeFactor β γ M d ψ) :
    ∃ H > 0,
      ∀ z > 0,
        |ψ z| ≤ H * (1 + z) ∧
          |deriv ψ z| ≤ H * (1 + z) / z ∧ |deriv (deriv ψ) z| ≤ H * (1 + z) ^ 2 / z ^ 2 := by
  let k := (β + γ) * d
  let r := (β - γ) * d
  have hk : 0 < k := mul_pos (by linarith) hd
  have hr : 0 < r := mul_pos (sub_pos.mpr hβ) hd
  let b (t : ℝ) := 2 * M * (max t 0 - r) / (k + max t 0)
  let h (t : ℝ) := 6 * ψ t / t ^ 2 - 2 * (M * t + 1) / (t * (k + t))
  let B := 2 * M * (1 + r / k)
  have hB : 0 < B := by dsimp [B]; positivity
  have hb : Continuous b := by
    dsimp [b]
    fun_prop (disch := exact fun x => (add_pos_of_pos_of_nonneg hk (le_max_right x 0)).ne')
  have hbnd (z : ℝ) (hz : 0 < z) : |b z| ≤ B := by
    dsimp [b, B]
    rw [max_eq_left hz.le, abs_div, abs_of_pos (add_pos hk hz), abs_mul,
      abs_of_pos (by positivity : 0 < 2 * M)]
    rw [div_le_iff₀ (add_pos hk hz)]
    have h₁ : |z - r| ≤ z + r := (abs_sub _ _).trans_eq (by rw [abs_of_pos hr, abs_of_pos hz])
    apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * M)).trans
    field_simp; nlinarith [mul_pos (mul_pos hM hr) hz, mul_pos hM (sq_pos_of_pos hk)]
  obtain ⟨C, hC, hval⟩ := value_bound hψ
  let D := 6 * C + 2 * (M + 1)
  have hD : 0 < D := by dsimp [D]; positivity
  have hh (z : ℝ) (hz : 0 < z) : |h z| ≤ D * (1 + z) / z ^ 2 := by
    apply (abs_sub _ _).trans
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos (sq_pos_of_pos hz),
      abs_of_pos (by positivity : 0 < 2 * (M * z + 1) / (z * (k + z)))]
    have hden := add_pos hk hz
    have hterm : 2 * (M * z + 1) / (z * (k + z)) ≤ (2 * (M + 1)) * (1 + z) / z ^ 2 := by
      field_simp
      nlinarith [mul_pos (mul_pos hM hk) hz, mul_pos (mul_pos hM hk) (sq_pos_of_pos hz),
        sq_nonneg z, mul_pos hM (sq_pos_of_pos hz), mul_pos hM (pow_pos hz 3), pow_pos hz 3,
        mul_pos hk hz, mul_pos hk (sq_pos_of_pos hz)]
    dsimp [D]; rw [add_mul, add_div]
    exact
      add_le_add
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hval z hz) (by norm_num))
            (sq_nonneg z) |>.trans_eq
          (by ring))
        hterm
  have hde (z : ℝ) (hz : 0 < z) : HasDerivAt (deriv ψ) (b z * deriv ψ z + h z) z := by
    have hw : ContDiffOn ℝ 1 (deriv ψ) (Ioi 0) :=
      hψ.contDiffOn.deriv_of_isOpen isOpen_Ioi (by decide)
    have h' :=
      (((hw z hz).contDiffAt (Ioi_mem_nhds hz)).differentiableAt (by decide)).hasDerivAt
    convert h' using 1
    have he := hψ.equation z hz
    change
      z + 1 / M + z * (r - z) * deriv ψ z - 3 / (z * M) * (k + z) * ψ z +
          z / (2 * M) * (k + z) * deriv (deriv ψ) z =
        0 at he
    dsimp [b, h]; rw [max_eq_left hz.le]
    have hK : k + z ≠ 0 := (add_pos hk hz).ne'
    generalize k + z = K at hK he ⊢
    field_simp [hM.ne', hz.ne', hK] at he ⊢
    linear_combination -he
  obtain ⟨F, hF, hj⟩ :=
    derivative_estimate hC hD hB hr hb (fun x hx => (abs_le.mp (hbnd x hx)).1)
      (fun x hx => by
        dsimp [b]
        rw [max_eq_left (hr.trans_le hx).le]
        exact
          div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hx))
            (add_pos hk (hr.trans_le hx)).le)
      hψ.contDiffOn hval hh hde
  let H := C + F + B * F + D
  have hH : 0 < H := by dsimp [H]; positivity
  refine ⟨H, hH, fun z hz => ?_⟩
  have hCH : C ≤ H := by dsimp [H]; nlinarith [mul_pos hB hF]
  have hFH : F ≤ H := by dsimp [H]; nlinarith [mul_pos hB hF]
  refine ⟨(hval z hz).trans (by gcongr), (hj z hz).trans (by gcongr), ?_⟩
  rw [(hde z hz).deriv]
  apply (abs_add_le ..).trans; rw [abs_mul]
  apply (add_le_add (mul_le_mul (hbnd z hz) (hj z hz) (abs_nonneg _) hB.le) (hh z hz)).trans
  dsimp [H]; field_simp
  nlinarith [mul_pos hB hF, mul_pos (mul_pos hB hF) hz, mul_pos hD hz,
    mul_pos hD (sq_pos_of_pos hz), mul_pos hC hz, mul_pos hC (sq_pos_of_pos hz), mul_pos hF hz,
    mul_pos hF (sq_pos_of_pos hz)]

open MeasureTheory Filter Topology Set Asymptotics
open scoped NNReal
open Domains.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterra
open MathlibExt.Probability.ContinuousOptionalStoppingWanted.Martingale

/-! ### Optional stopping on compact subsets -/

private noncomputable def Dx (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  deriv (fun t => f (t, q.2)) q.1
private noncomputable def Dy (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :=
  deriv (fun t => f (q.1, t)) q.2

private lemma smoothDx {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (Dx f) := by
  have h₁ : Dx f = fun q => fderiv ℝ f q (1, 0) := by
    funext q
    have h : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact
      ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.1 h).deriv
  rw [h₁]; exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma smoothDy {n : ℕ} {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (Dy f) := by
  have h₁ : Dy f = fun q => fderiv ℝ f q (0, 1) := by
    funext q
    have h : HasDerivAt (fun t : ℝ => (q.1, t)) (0, 1) q.2 :=
      (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
    exact
      ((hf.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt q.2 h).deriv
  rw [h₁]; exact (hf.fderiv_right (by norm_cast)).clm_apply contDiff_const

private lemma continuous_generator {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (β γ M a b c d : ℝ) :
    Continuous (generator β γ M a b c d f) := by
  have hx : ContDiff ℝ 1 (Dx f) := smoothDx (n := 1) hf
  have hy : ContDiff ℝ 1 (Dy f) := smoothDy (n := 1) hf
  have hxx := (smoothDx (n := 0) hx).continuous
  have hyy := (smoothDy (n := 0) hy).continuous
  have cx := hx.continuous; have cy := hy.continuous
  change
    Continuous fun q : ℝ × ℝ =>
      q.1 * (β - γ - q.1 / a - q.2 / b) * Dx f q + q.2 * (β - γ - q.1 / c - q.2 / d) * Dy f q +
          q.1 / (2 * M) * (β + γ + q.1 / a + q.2 / b) * Dx (Dx f) q +
        q.2 / (2 * M) * (β + γ + q.1 / c + q.2 / d) * Dy (Dy f) q
  fun_prop

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ × ℝ}

private lemma stopped_dynkin {β γ M a b c d : ℝ} (hX : IsSolution β γ M a b c d ℱ μ X)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) {τ : Ω → ℝ≥0}
    (ht : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) {T : ℝ≥0} (hT : ∀ ω, τ ω ≤ T) :
    let D := fun ω =>
      f (X (τ ω) ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(τ ω : ℝ), generator β γ M a b c d f (X s.toNNReal ω)
    Integrable D μ ∧ ∫ ω, D ω ∂μ = 0 := by
  intro D
  let Y := fun (t : ℝ≥0) ω =>
    f (X t ω) - f (X 0 ω) - ∫ s in (0 : ℝ)..(t : ℝ), generator β γ M a b c d f (X s.toNNReal ω)
  have hy : Martingale Y ℱ μ := hX.2.2.2 f hf hc
  have cy (ω : Ω) : Continuous fun t => Y t ω := by
    have hc :=
      (continuous_generator hf β γ M a b c d).comp ((hX.2.1 ω).comp continuous_real_toNNReal)
    have hj :
      Continuous (fun t : ℝ => ∫ s in (0 : ℝ)..t, generator β γ M a b c d f (X s.toNNReal ω)) :=
      continuous_iff_continuousAt.mpr fun t =>
        (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt
    exact
      ((hf.continuous.comp (hX.2.1 ω)).sub continuous_const).sub (hj.comp NNReal.continuous_coe)
  have htT : ∀ ω, (τ ω : WithTop ℝ≥0) ≤ T := fun ω => mod_cast hT ω
  have tT := isStoppingTime_const ℱ T
  have h1 :=
    stoppedValue_ae_eq_condExp_of_le_of_continuous hy cy ht tT htT (n := T) (fun _ => le_rfl)
  have h2 :=
    stoppedValue_ae_eq_condExp_of_le_of_continuous hy cy (isStoppingTime_const ℱ (0 : ℝ≥0)) ht
      (fun ω => WithTop.coe_le_coe.mpr (show 0 ≤ τ ω from bot_le)) htT
  have hD : stoppedValue Y (fun ω => (τ ω : WithTop ℝ≥0)) = D := by funext ω; rfl
  rw [hD, stoppedValue_const] at h1
  rw [hD, stoppedValue_const] at h2
  refine ⟨integrable_condExp.congr h1.symm, ?_⟩
  have he := integral_congr_ae h2
  rw [integral_condExp (isStoppingTime_const ℱ (0 : ℝ≥0)).measurableSpace_le] at he
  simpa [Y] using he.symm

open scoped Manifold
open Metric

private lemma compact_extension {K U : Set (ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) :
    ∃ g, ContDiff ℝ 2 g ∧ HasCompactSupport g ∧ ∀ q ∈ K, g =ᶠ[𝓝 q] f := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  let V := U ∩ ball 0 R
  have hV : IsOpen V := hU.inter isOpen_ball
  have hKV : K ⊆ V := subset_inter hKU hR
  obtain ⟨w, hw₀, hw₁, _⟩ :=
    exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓘(ℝ, ℝ × ℝ)) (n := 2) hV.isClosed_compl
      hK.isClosed (disjoint_compl_left_iff_subset.mpr hKV)
  let g := fun q => w q * f q
  have hzero {q : ℝ × ℝ} (hq : q ∉ V) : g =ᶠ[𝓝 q] (0 : ℝ × ℝ → ℝ) := by
    filter_upwards [hw₀.filter_mono (nhds_le_nhdsSet (show q ∈ Vᶜ from hq))] with u hu
    simp [g, hu]
  refine ⟨g, contDiff_iff_contDiffAt.mpr (fun q => ?_), ?_, fun q hq => ?_⟩
  · by_cases hq : q ∈ V
    · exact w.contMDiff.contDiff.contDiffAt.mul ((hf q hq.1).contDiffAt (hU.mem_nhds hq.1))
    · exact contDiffAt_const.congr_of_eventuallyEq (hzero hq)
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) ?_
    intro q hq; by_contra hn
    exact hq (hzero (fun h => hn (ball_subset_closedBall h.2))).eq_of_nhds
  · filter_upwards [hw₁.filter_mono (nhds_le_nhdsSet hq)] with t ht
    simp [g, ht]

private lemma generator_eq_germ {x y : ℝ} {f g : ℝ × ℝ → ℝ} (h : f =ᶠ[𝓝 (x, y)] g)
    (β γ M a b c d : ℝ) : generator β γ M a b c d f (x, y) = generator β γ M a b c d g (x, y) := by
  have hx : (fun t => f (t, y)) =ᶠ[𝓝 x] (fun t => g (t, y)) :=
    h.comp_tendsto (continuousAt_id.prodMk continuousAt_const)
  have hy : (fun t => f (x, t)) =ᶠ[𝓝 y] (fun t => g (x, t)) :=
    h.comp_tendsto (continuousAt_const.prodMk continuousAt_id)
  simp only [generator, hx.deriv_eq, hy.deriv_eq, hx.deriv.deriv_eq, hy.deriv.deriv_eq]

private theorem local_stopped_comparison {β γ M a b c d : ℝ}
    (hX : IsSolution β γ M a b c d ℱ μ X) {K U : Set (ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {q₀ : ℝ × ℝ}
    (hinit : ∀ᵐ ω ∂μ, X 0 ω = q₀) {τ : Ω → ℝ≥0}
    (ht : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) {T : ℝ≥0} (hT : ∀ ω, τ ω ≤ T)
    (hpath : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, X t ω ∈ K) (hsign : ∀ q ∈ K, generator β γ M a b c d f q ≤ 0) :
    Integrable (fun ω => f (X (τ ω) ω)) μ ∧ ∫ ω, f (X (τ ω) ω) ∂μ ≤ f q₀ := by
  obtain ⟨g, hg, hcg, heq⟩ := compact_extension hK hU hKU hf
  obtain ⟨hint, hmean⟩ := stopped_dynkin hX hg hcg ht hT
  let S := fun ω => X (τ ω) ω
  have hSm : Measurable S :=
    (measurable_stoppedValue (hX.2.2.1.isStronglyProgressive_of_continuous hX.2.1) ht).mono
      ht.measurableSpace_le le_rfl
  have hfg : (g ∘ S) =ᵐ[μ] (f ∘ S) := hpath.mono fun ω hω => (heq _ (hω _ le_rfl)).eq_of_nhds
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  have hi : Integrable (g ∘ S) μ :=
    Integrable.of_bound (hg.continuous.measurable.comp hSm).aestronglyMeasurable B
      (hpath.mono fun ω hω => hB _ (hω _ le_rfl))
  refine ⟨hi.congr hfg, ?_⟩
  have hle :
    (fun ω => (g ∘ S) ω - f q₀) ≤ᵐ[μ]
      (fun ω =>
        g (X (τ ω) ω) - g (X 0 ω) -
          ∫ s in (0 : ℝ)..(τ ω : ℝ), generator β γ M a b c d g (X s.toNNReal ω)) := by
    filter_upwards [hpath, hinit] with ω hω h₀
    have h0 : g (X 0 ω) = f q₀ := (heq _ (hω _ bot_le)).eq_of_nhds.trans (congrArg f h₀)
    have hneg : (∫ s in (0 : ℝ)..(τ ω : ℝ), generator β γ M a b c d g (X s.toNNReal ω)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le (a := (0 : ℝ)) (b := (τ ω : ℝ)) (f := fun s : ℝ =>
          generator β γ M a b c d g (X s.toNNReal ω)) (μ := volume) (τ ω).coe_nonneg]
      apply setIntegral_nonpos measurableSet_Ioc
      intro s hs
      have hle : s.toNNReal ≤ τ ω := by
        exact_mod_cast
          (show (s.toNNReal : ℝ) ≤ τ ω by rw [Real.coe_toNNReal _ hs.1.le]; exact hs.2)
      have hx := hω _ hle
      exact (generator_eq_germ (heq _ hx) ..).le.trans (hsign _ hx)
    dsimp only [Function.comp_apply, S]; rw [h0]; linarith only [hneg]
  have := integral_mono_ae (hi.sub (integrable_const (f q₀))) hint hle
  simp only [Pi.sub_apply] at this
  rw [integral_sub hi (integrable_const (f q₀)), integral_const, hmean] at this
  change ∫ ω, (f ∘ S) ω ∂μ ≤ f q₀
  rw [← integral_congr_ae hfg]
  simpa using this

private theorem local_occupation_bound {β γ M a b c d : ℝ} (hX : IsSolution β γ M a b c d ℱ μ X)
    {K U : Set (ℝ × ℝ)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {f L : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) (hf₀ : ∀ q ∈ K, 0 ≤ f q) (hLm : Measurable L)
    (hLc : ContinuousOn L K) {q₀ : ℝ × ℝ} (hinit : ∀ᵐ ω ∂μ, X 0 ω = q₀) {τ : Ω → ℝ≥0}
    (ht : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) {T : ℝ≥0} (hT : ∀ ω, τ ω ≤ T)
    (hpath : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, X t ω ∈ K) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgen : ∀ q ∈ K, generator β γ M a b c d f q ≤ -c₀ * L q) :
    let J := fun ω => ∫ s in (0 : ℝ)..(τ ω : ℝ), L (X s.toNNReal ω)
    Integrable J μ ∧ ∫ ω, J ω ∂μ ≤ f q₀ / c₀ := by
  intro J
  have hmX : Measurable (Function.uncurry X) :=
    measurable_uncurry_of_continuous_of_measurable hX.2.1
      (fun t => ((hX.2.2.1 t).mono (ℱ.le t)).measurable)
  have hmτ : Measurable τ := ht.measurable'.untopA
  let V : Set (Ω × ℝ) := {q | 0 < q.2 ∧ q.2 ≤ τ q.1}
  have hVm : MeasurableSet V :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hmτ.coe_nnreal_real.comp measurable_fst))
  let H (q : Ω × ℝ) := L (X q.2.toNNReal q.1)
  have hHm : Measurable H :=
    hLm.comp
      (hmX.comp
        ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst))
  have hJ (ω : Ω) : (∫ s : ℝ, V.indicator H (ω, s)) = J ω := by
    rw [show
        (fun s : ℝ => V.indicator H (ω, s)) =
          (Ioc (0 : ℝ) (τ ω : ℝ)).indicator (fun s => L (X s.toNNReal ω))
        by funext s; rfl,
      integral_indicator measurableSet_Ioc]
    exact
      (intervalIntegral.integral_of_le (f := fun s : ℝ => L (X s.toNNReal ω))
          (τ ω).coe_nonneg).symm
  have hmJ : StronglyMeasurable J :=
    (funext hJ) ▸ (hHm.indicator hVm).stronglyMeasurable.integral_prod_right'
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hLc
  have jInt : Integrable J μ := by
    refine Integrable.of_bound hmJ.aestronglyMeasurable (|B| * T) ?_
    filter_upwards [hpath] with ω hω
    have hloc (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) (τ ω : ℝ)) : ‖L (X s.toNNReal ω)‖ ≤ |B| := by
      rw [uIoc_of_le (τ ω).coe_nonneg] at hs
      exact
        (hB _
              (hω _
                (by
                  exact_mod_cast
                    (show (s.toNNReal : ℝ) ≤ τ ω by
                      rw [Real.coe_toNNReal _ hs.1.le]
                      exact hs.2)))).trans
          (le_abs_self _)
    apply (intervalIntegral.norm_integral_le_of_norm_le_const hloc).trans
    simpa using
      mul_le_mul_of_nonneg_left (show (τ ω : ℝ) ≤ T by exact_mod_cast hT ω) (abs_nonneg B)
  obtain ⟨g, hg, hcg, heq⟩ := compact_extension hK hU hKU hf
  obtain ⟨hint, hmean⟩ := stopped_dynkin hX hg hcg ht hT
  have hle :
    (fun ω => c₀ * J ω - f q₀) ≤ᵐ[μ]
      (fun ω =>
        g (X (τ ω) ω) - g (X 0 ω) -
          ∫ s in (0 : ℝ)..(τ ω : ℝ), generator β γ M a b c d g (X s.toNNReal ω)) := by
    filter_upwards [hpath, hinit] with ω hω h₀
    have hinitg : g (X 0 ω) = f q₀ := (heq _ (hω 0 bot_le)).eq_of_nhds.trans (congrArg f h₀)
    have hend : 0 ≤ g (X (τ ω) ω) := (heq _ (hω _ le_rfl)).eq_of_nhds ▸ hf₀ _ (hω _ le_rfl)
    have hK' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (τ ω : ℝ)) : X s.toNNReal ω ∈ K :=
      hω _
        (by
          exact_mod_cast
            (show (s.toNNReal : ℝ) ≤ τ ω by rw [Real.coe_toNNReal _ hs.1]; exact hs.2))
    have hcontX := (hX.2.1 ω).comp continuous_real_toNNReal
    have hcontG := (continuous_generator hg β γ M a b c d).comp hcontX
    have hcontL : ContinuousOn (fun s : ℝ => -c₀ * L (X s.toNNReal ω)) (Icc 0 (τ ω : ℝ)) :=
      continuousOn_const.mul (hLc.comp hcontX.continuousOn hK')
    have hineq :=
      intervalIntegral.integral_mono_on (μ := volume) (τ ω).coe_nonneg
        (hcontG.intervalIntegrable 0 _) (hcontL.intervalIntegrable_of_Icc (τ ω).coe_nonneg)
        (fun s hs => (generator_eq_germ (heq _ (hK' s hs)) ..).le.trans (hgen _ (hK' s hs)))
    rw [intervalIntegral.integral_const_mul] at hineq
    simp only [Function.comp_apply, neg_mul] at hineq
    dsimp only [J]; rw [hinitg]; linarith only [hineq, hend]
  have he := integral_mono_ae ((jInt.const_mul c₀).sub (integrable_const (f q₀))) hint hle
  simp only [Pi.sub_apply] at he
  rw [integral_sub (jInt.const_mul c₀) (integrable_const (f q₀)), integral_const_mul,
    integral_const, hmean] at he
  refine ⟨jInt, (le_div_iff₀ hc₀).mpr ?_⟩
  simpa [mul_comm, sub_nonpos] using he

/-! ### A state-uniform quadratic bound for the generator residual -/

private lemma skew_jets (p : ℝ) : deriv skew p = 2 * p - 3 * p ^ 2 ∧ D₂ skew p = 2 - 6 * p := by
  have h (t : ℝ) : HasDerivAt skew (2 * t - 3 * t ^ 2) t := by
    have a := hasDerivAt_id t
    convert (a.pow 2).mul (a.const_sub 1) using 1
    · rfl
    · dsimp; ring
  refine ⟨(h p).deriv, ?_⟩
  rw [D₂, show deriv skew = _ from funext fun t => (h t).deriv]
  have a := hasDerivAt_id p
  convert ((a.const_mul 2).sub ((a.pow 2).const_mul 3)).deriv using 1
  · rfl
  · dsimp; ring

private noncomputable def perturbPoly (M : ℝ) (p u t h j n e a b : ℝ) :=
  e * u * (u + t / M) * (1 - 6 * p * (1 - p)) * h - a * u ^ 2 * (1 - 2 * p) * j +
        b / (2 * M) * (-6 * (1 - 2 * p)) * u * t * h +
      a / (2 * M) * (1 - 2 * p) * u * n -
    e / M * (1 - 6 * p * (1 - p)) * u * t * j

private noncomputable def skewPoly (M β γ m : ℝ) (p u t h j n E T S : ℝ) :=
  p * m * u * t * (u + t / M) + E * u * (u + t / M) * (2 * p - 3 * p ^ 2) * h +
          u * ((β - γ) * t - u * T) * p * j +
        t * ((β + γ) * t + u * S) / (2 * M) * (2 - 6 * p) * h +
      ((β + γ) * t + u * T) / (2 * M) * p * n -
    E / M * (2 * p - 3 * p ^ 2) * u * t * j

private lemma normalized_shape_delta {β γ M a b c d p z s e t₁ t₂ : ℝ} {ψ : ℝ → ℝ} (hd : d ≠ 0)
    (hM : M ≠ 0) (hz : 0 < z) (hreg : ContDiffAt ℝ 2 ψ z)
    (he : p / c + (1 - p) / d - (p / a + (1 - p) / b) = s * e)
    (hT : p * (p / a + (1 - p) / b) + (1 - p) * (p / c + (1 - p) / d) = 1 / d + s * t₁)
    (hS : (1 - p) * (p / a + (1 - p) / b) + p * (p / c + (1 - p) / d) = 1 / d + s * t₂) :
    let u := z / (1 + z)
    let t := 1 / (1 + z)
    let Q := (p * z, (1 - p) * z)
    u * t ^ 2 *
        (generator β γ M a b c d (profile shape ψ) Q -
          generator β γ M d d d d (profile shape ψ) Q) =
      s * (p * (1 - p)) *
        perturbPoly M p u t (t * ψ z) (u * deriv ψ z) (u ^ 2 * D₂ ψ z) e t₁ t₂ := by
  intro u t Q
  have hs : ContDiffAt ℝ 2 shape p := by unfold shape; fun_prop
  dsimp only [Q]
  rw [full_separation hz hM hs hreg, neutral_separation hz hM (by assumption) hs hreg, he, hT,
    hS, (shape_jets p).1, (shape_jets p).2]
  unfold perturbPoly shape
  dsimp only [u, t]; field_simp [hz.ne', hM, hd, show 1 + z ≠ 0 from (add_pos one_pos hz).ne']
  ring

private lemma normalized_skew_gen {β γ M a b c d p z E T S : ℝ} {ψ : ℝ → ℝ} (hM : M ≠ 0)
    (hz : 0 < z) (hreg : ContDiffAt ℝ 2 ψ z)
    (he : p / c + (1 - p) / d - (p / a + (1 - p) / b) = E)
    (hT : p * (p / a + (1 - p) / b) + (1 - p) * (p / c + (1 - p) / d) = T)
    (hS : (1 - p) * (p / a + (1 - p) / b) + p * (p / c + (1 - p) / d) = S) :
    let u := z / (1 + z)
    let t := 1 / (1 + z)
    u * t ^ 2 *
        (skew p * ((z + 1 / M) / d) +
          generator β γ M a b c d (profile skew ψ) (p * z, (1 - p) * z)) =
      (p * (1 - p)) *
        skewPoly M β γ (1 / d) p u t (t * ψ z) (u * deriv ψ z) (u ^ 2 * D₂ ψ z) E T S := by
  intro u t
  rw [full_separation hz hM (by unfold skew; fun_prop) hreg, he, hT, hS, (skew_jets p).1,
    (skew_jets p).2]
  unfold skewPoly skew
  dsimp only [u, t]; field_simp [hz.ne', hM, show 1 + z ≠ 0 from (add_pos one_pos hz).ne']
  simp only [div_eq_mul_inv]
  ring

-- The normalized residual is continuous on a finite box of rescaled state variables and rate
-- defects.
private noncomputable def boxedResidual (β γ M d : ℝ) (q : Fin 11 → ℝ) :=
  let p := q 0
  let s := q 10
  let x := p * q 6 + (1 - p) * q 7
  let y := p * q 8
  let e := y - x
  let a := p * x + (1 - p) * y
  let b := (1 - p) * x + p * y
  perturbPoly M p (q 1) (q 2) (q 3) (q 4) (q 5) e a b -
    q 9 *
      skewPoly M β γ (1 / d) p (q 1) (q 2) (q 3) (q 4) (q 5) (s * e) (1 / d + s * a)
        (1 / d + s * b)

private noncomputable def approxF (a b c d : ℝ) (ψ : ℝ → ℝ) (q : ℝ × ℝ) :=
  weakSelectionApprox a b c d ψ (freq q) (size q)

private lemma residual_exact {β γ M d a b c p z : ℝ} {ψ : ℝ → ℝ} (hψ : IsSizeFactor β γ M d ψ)
    (hM : 0 < M) (hd : 0 < d) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hz : 0 < z)
    (hs : 1 - d / b ≠ 0) :
    let s := 1 - d / b
    let k := 1 / coexistenceFrequency a b c d
    let u := z / (1 + z)
    let t := 1 / (1 + z)
    let q : Fin 11 → ℝ :=
      ![p, u, t, t * ψ z, u * deriv ψ z, u ^ 2 * D₂ ψ z, (1 / a - 1 / d) / s,
        (1 / b - 1 / d) / s, (1 / c - 1 / d) / s, (k - 2) / s, s]
    u * t ^ 2 * generator β γ M a b c d (approxF a b c d ψ) (p * z, (1 - p) * z) =
      s ^ 2 * (p * (1 - p)) * boxedResidual β γ M d q := by
  intro s k u t q
  let Q := (p * z, (1 - p) * z)
  let G (f : ℝ × ℝ → ℝ) := generator β γ M a b c d f Q
  let G₀ (f : ℝ × ℝ → ℝ) := generator β γ M d d d d f Q
  let V := profile shape ψ
  let W := profile skew ψ
  let A := (z + 1 / M) / d
  have hq : size Q = z := by dsimp [Q, size]; ring
  have hreg := (hψ.contDiffOn z hz).contDiffAt (Ioi_mem_nhds hz)
  have cψ : ContDiffAt ℝ 2 ψ (size Q) := hq ▸ hreg
  have cf : ContDiffAt ℝ 2 freq Q := by
    unfold freq
    fun_prop (disch := exact hq.trans_ne hz.ne')
  have cs : ContDiffAt ℝ 2 (ψ ∘ size) Q := cψ.comp Q (by unfold size; fun_prop)
  have cv (P : ℝ → ℝ) (hP : ContDiff ℝ 2 P) : ContDiffAt ℝ 2 (profile P ψ) Q :=
    (hP.contDiffAt.comp Q cf).mul cs
  have cV := cv shape (by unfold shape; fun_prop)
  have cW := cv skew (by unfold skew; fun_prop)
  have hbd : b ≠ d := by intro h; exact hs (by rw [h, div_self hd.ne', sub_self])
  have h0 : G₀ V = -shape p * A := by
    dsimp only [G₀, V, A, Q]
    rw [neutral_cancel hM.ne' hd.ne' hψ hz]; ring
  have hr : G (approxF a b c d ψ) = s * (G V - G₀ V) - s * (k - 2) * (skew p * A + G W) := by
    have he : approxF a b c d ψ = fun q => (freq q + s * V q) + (-(s * (k - 2))) * W q := by
      funext q; dsimp [approxF, weakSelectionApprox, s, k, V, W, profile, shape, skew]
      simp only [div_eq_mul_inv]; ring
    rw [he, h0]; dsimp only [G, Q]
    rw [gen_add_scaled _ (cf.add (contDiffAt_const.mul cV)) cW, gen_add_scaled _ cf cV,
      generator_freq hz hM.ne' ha.ne' hb.ne' hc.ne' hd.ne' hbd]
    dsimp only [s, k, shape, skew, A]; simp only [div_eq_mul_inv]; ring
  let X := p * q 6 + (1 - p) * q 7
  let Y := p * q 8
  let E := Y - X
  let T := p * X + (1 - p) * Y
  let S := (1 - p) * X + p * Y
  have hx : p / a + (1 - p) / b = 1 / d + s * X := by
    change
      p / a + (1 - p) / b =
        1 / d + s * (p * ((1 / a - 1 / d) / s) + (1 - p) * ((1 / b - 1 / d) / s))
    field_simp [ha.ne', hb.ne', hd.ne', show s ≠ 0 from hs]; ring
  have hy : p / c + (1 - p) / d = 1 / d + s * Y := by
    change p / c + (1 - p) / d = 1 / d + s * (p * ((1 / c - 1 / d) / s))
    field_simp [hc.ne', hd.ne', show s ≠ 0 from hs]; ring
  have he : p / c + (1 - p) / d - (p / a + (1 - p) / b) = s * E := by
    rw [hx, hy]
    dsimp [E]
    ring
  have hT : p * (p / a + (1 - p) / b) + (1 - p) * (p / c + (1 - p) / d) = 1 / d + s * T := by
    rw [hx, hy]; dsimp [T]; ring
  have hS : (1 - p) * (p / a + (1 - p) / b) + p * (p / c + (1 - p) / d) = 1 / d + s * S := by
    rw [hx, hy]; dsimp [S]; ring
  have hδ := normalized_shape_delta (β := β) (γ := γ) hd.ne' hM.ne' hz hreg he hT hS
  have hW := normalized_skew_gen (β := β) (γ := γ) hM.ne' hz hreg he hT hS
  change u * t ^ 2 * (G V - G₀ V) = s * (p * (1 - p)) * _ at hδ
  change u * t ^ 2 * (skew p * A + G W) = (p * (1 - p)) * _ at hW
  change u * t ^ 2 * G (approxF a b c d ψ) = _
  rw [hr]
  calc
    _ = s * (u * t ^ 2 * (G V - G₀ V)) - s * (k - 2) * (u * t ^ 2 * (skew p * A + G W)) := by
      ring
    _ = _ := by
      rw [hδ, hW]
      change
        s * (s * (p * (1 - p)) * _) - s * (k - 2) * ((p * (1 - p)) * _) =
          s ^ 2 * (p * (1 - p)) *
            (perturbPoly M p u t (t * ψ z) (u * deriv ψ z) (u ^ 2 * D₂ ψ z) E T S -
              ((k - 2) / s) *
                skewPoly M β γ (1 / d) p u t (t * ψ z) (u * deriv ψ z) (u ^ 2 * D₂ ψ z) (s * E)
                  (1 / d + s * T) (1 / d + s * S))
      dsimp only [u, t]; field_simp [show s ≠ 0 from hs]

private theorem quadratic_residual {β γ M d : ℝ} {ψ : ℝ → ℝ} (hγ : 0 ≤ γ) (hβ : γ < β)
    (hM : 0 < M) (hd : 0 < d) (hψ : IsSizeFactor β γ M d ψ) {ι : Type} {l : Filter ι}
    {a b c : ι → ℝ} (hp : ∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i) (hne : ∀ᶠ i in l, 1 - d / b i ≠ 0)
    (ht : Tendsto (fun i => 1 - d / b i) l (𝓝 0))
    (h₁ : (fun i => (1 - d / b i) * (2 - d / c i - d / b i)) =O[l] fun i => (1 - d / b i) ^ 2)
    (h₂ :
      (fun i => (1 - d / b i) * (1 + d / a i - 2 * d / b i)) =O[l] fun i => (1 - d / b i) ^ 2)
    (h₃ :
      (fun i => (1 - d / b i) * (1 / coexistenceFrequency (a i) (b i) (c i) d - 2)) =O[l]
        fun i => (1 - d / b i) ^ 2) :
    ∃ C > 0,
      ∀ᶠ i in l,
        ∀ p ∈ Icc (0 : ℝ) 1,
          ∀ z > 0,
            |generator β γ M (a i) (b i) (c i) d (approxF (a i) (b i) (c i) d ψ)
                  (p * z, (1 - p) * z)| ≤
              C * (1 - d / b i) ^ 2 * (p * (1 - p)) * (1 + z ^ 2 + 1 / z) := by
  let s i := 1 - d / b i
  let k i := 1 / coexistenceFrequency (a i) (b i) (c i) d
  have hk : (fun i => k i - 2) =O[l] s :=
    ((isBigO_mul_iff_isBigO_div hne).mp h₃).congr_right fun i => by
      change (s i) ^ 2 / s i = s i; by_cases hz : s i = 0 <;> simp [hz, pow_two]
  obtain ⟨ha, hb, hc⟩ := rate_defects hd hne h₁ h₂
  have bnd (f : ι → ℝ) (h : f =O[l] s) : ∃ B > 0, ∀ᶠ i in l, |f i / s i| ≤ B := by
    obtain ⟨B, hB, H⟩ := h.exists_pos
    refine ⟨B, hB, ?_⟩
    filter_upwards [H.bound, hne] with i hi hn
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hn)]; exact hi
  obtain ⟨A, hA, iA⟩ := bnd _ ha; obtain ⟨B, hB, iB⟩ := bnd _ hb
  obtain ⟨C, hC, iC⟩ := bnd _ hc; obtain ⟨K, hK, iK⟩ := bnd _ hk
  obtain ⟨H, hH, jets⟩ := size_jet_bound hγ hβ hM hd hψ
  let N := 1 + A + B + C + K + H
  let box : Set (Fin 11 → ℝ) := Icc (fun _ => -N) (fun _ => N)
  have hP : Continuous (boxedResidual β γ M d) := by
    unfold boxedResidual perturbPoly skewPoly
    fun_prop
  obtain ⟨D, hD⟩ :=
    (isCompact_Icc (a := fun _ : Fin 11 => -N) (b := fun _ => N)).exists_bound_of_continuousOn
      hP.continuousOn
  let D' := max 1 D
  have hD' : 0 < D' := one_pos.trans_le (le_max_left ..)
  refine ⟨8 * D', by positivity, ?_⟩
  filter_upwards [iA, iB, iC, iK, hne,
    ht.abs.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 1))] with i Ia Ib Ic Ik hn Is
  intro p hp' z hz
  let u := z / (1 + z); let t := 1 / (1 + z)
  let g :=
    generator β γ M (a i) (b i) (c i) d (approxF (a i) (b i) (c i) d ψ) (p * z, (1 - p) * z)
  let q : Fin 11 → ℝ :=
    ![p, u, t, t * ψ z, u * deriv ψ z, u ^ 2 * D₂ ψ z, (1 / a i - 1 / d) / s i,
      (1 / b i - 1 / d) / s i, (1 / c i - 1 / d) / s i, (k i - 2) / s i, s i]
  have hu : 0 < u := by dsimp [u]; positivity
  have ht' : 0 < t := by dsimp [t]; positivity
  have hu1 : |u| ≤ 1 := by
    rw [abs_of_pos hu]
    exact (div_le_one (by positivity)).mpr (by linarith)
  have ht1 : |t| ≤ 1 := by
    rw [abs_of_pos ht']
    exact (div_le_one (by positivity)).mpr (by linarith)
  have j := jets z hz
  have j0 : |t * ψ z| ≤ H := by
    rw [abs_mul, abs_of_pos ht']; apply (mul_le_mul_of_nonneg_left j.1 ht'.le).trans_eq
    dsimp [t]; field_simp
  have j1 : |u * deriv ψ z| ≤ H := by
    rw [abs_mul, abs_of_pos hu]; apply (mul_le_mul_of_nonneg_left j.2.1 hu.le).trans_eq
    dsimp [u]; field_simp
  have j2 : |u ^ 2 * D₂ ψ z| ≤ H := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), D₂]
    apply (mul_le_mul_of_nonneg_left j.2.2 (sq_nonneg u)).trans_eq
    dsimp [u]; field_simp
  have hp0 : |p| ≤ 1 := (abs_of_nonneg hp'.1).trans_le hp'.2
  have hq' (k' : Fin 11) : |q k'| ≤ N := by
    dsimp [N]
    fin_cases k' <;> simp only [q] <;>
      first
      | exact hp0.trans (by linarith)
      | exact hu1.trans (by linarith)
      | exact ht1.trans (by linarith)
      | exact j0.trans (by linarith)
      | exact j1.trans (by linarith)
      | exact j2.trans (by linarith)
      | exact Ia.trans (by linarith)
      | exact Ib.trans (by linarith)
      | exact Ic.trans (by linarith)
      | exact Ik.trans (by linarith)
      | exact Is.le.trans (by linarith)
  have hq : q ∈ box := ⟨fun n => (abs_le.mp (hq' n)).1, fun n => (abs_le.mp (hq' n)).2⟩
  have hnorm : |boxedResidual β γ M d q| ≤ D' := (hD q hq).trans (le_max_right ..)
  have hv : 0 ≤ p * (1 - p) := mul_nonneg hp'.1 (sub_nonneg.mpr hp'.2)
  have hE : u * t ^ 2 * g = (s i) ^ 2 * (p * (1 - p)) * boxedResidual β γ M d q :=
    residual_exact hψ hM hd (hp i).1 (hp i).2.1 (hp i).2.2 hz hn
  have hab := congrArg abs hE
  rw [abs_mul, abs_of_pos (mul_pos hu (sq_pos_of_pos ht')), abs_mul,
    abs_of_nonneg (mul_nonneg (sq_nonneg _) hv)] at hab
  have hscaled := hab.trans_le (mul_le_mul_of_nonneg_left hnorm (mul_nonneg (sq_nonneg _) hv))
  have hbound : |g| ≤ (s i) ^ 2 * (p * (1 - p)) * D' * ((1 + z) ^ 3 / z) := by
    apply (le_of_mul_le_mul_left _ (mul_pos hu (sq_pos_of_pos ht')))
    apply hscaled.trans_eq; dsimp [u, t]; field_simp
  have hw : (1 + z) ^ 3 / z ≤ 8 * (1 + z ^ 2 + 1 / z) := by
    field_simp
    nlinarith [sq_nonneg (z - 1), mul_nonneg hz.le (sq_nonneg (z - 1)), pow_pos hz 3]
  apply hbound.trans
  calc
    _ ≤ (s i) ^ 2 * (p * (1 - p)) * D' * (8 * (1 + z ^ 2 + 1 / z)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = _ := by dsimp [s]; ring

private noncomputable def admissible :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ 0 < size q}

private lemma coords {q : ℝ × ℝ} (hq : q ∈ admissible) :
    freq q ∈ Icc (0 : ℝ) 1 ∧ (freq q * size q, (1 - freq q) * size q) = q := by
  have H : 0 < q.1 + q.2 := hq.2.2
  refine ⟨⟨div_nonneg hq.1 H.le, (div_le_one H).mpr (by linarith [hq.2.1])⟩, ?_⟩
  ext <;> dsimp [freq, size] <;> field_simp
  ring

private lemma approx_smooth {β γ M d : ℝ} {ψ : ℝ → ℝ} (hψ : IsSizeFactor β γ M d ψ)
    (a b c : ℝ) : ContDiffOn ℝ 2 (approxF a b c d ψ) {q | 0 < size q} := by
  have hsz : ContDiff ℝ 2 size := by unfold size; fun_prop
  have hfr : ContDiffOn ℝ 2 freq {q | 0 < size q} := by
    unfold freq
    fun_prop (disch := exact fun q (hq : 0 < size q) => (show 0 < q.1 + q.2 from hq).ne')
  have h :=
    hψ.contDiffOn.comp hsz.contDiffOn
      (show MapsTo size {q | 0 < size q} (Ioi 0) from fun _ hx => hx)
  change
    ContDiffOn ℝ 2
      (fun q =>
        freq q +
          freq q * (1 - freq q) * (1 - freq q / coexistenceFrequency a b c d) * (1 - d / b) *
            (ψ ∘ size) q)
      _
  apply hfr.add
  apply ContDiffOn.mul _ h
  fun_prop

/-! ### Finite exit and avoidance of simultaneous extinction -/

private noncomputable def angular (p : ℝ) :=
  1 / 8 + Real.binEntropy p
private noncomputable def singular (z : ℝ) :=
  z ^
    (-(1 / 2 : ℝ))
-- The positive angular shift ensures divergence at zero size even when the frequency tends to
-- an endpoint.
private noncomputable def escape (A : ℝ) (q : ℝ × ℝ) :=
  profile angular (fun z => A + singular z) q + 1 * size q

private lemma entropy_jets {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 2 angular p ∧
      angular p ∈ Icc (1 / 8 : ℝ) (9 / 8) ∧
        |p * (1 - p) * deriv angular p| ≤ 1 ∧ p * (1 - p) * D₂ angular p = -1 := by
  have he : 0 < 1 - p := sub_pos.mpr hp.2
  have hE : ContDiffAt ℝ 2 angular p := by
    unfold angular
    simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_eq_neg]
    fun_prop (disch :=
      first
      | exact hp.1.ne'
      | exact he.ne'
      | positivity
      | exact inv_ne_zero he.ne'
      | exact inv_ne_zero hp.1.ne')
  have hd : deriv angular = deriv Real.binEntropy := by
    funext t
    unfold angular
    exact deriv_const_add _
  have h := Real.negMulLog_le_one_sub_self hp.1.le
  have h' := Real.negMulLog_le_one_sub_self he.le
  simp only [Real.negMulLog_eq_neg] at h h'
  have hv := mul_pos hp.1 he
  refine
    ⟨hE,
      ⟨by dsimp [angular]; linarith [Real.binEntropy_nonneg hp.1.le hp.2.le], by
        dsimp [angular]
        linarith [Real.binEntropy_le_log_two (p := p),
          Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]⟩,
      ?_, ?_⟩
  · rw [hd, Real.deriv_binEntropy, abs_mul, abs_of_pos hv]
    have hlg := abs_sub (Real.log (1 - p)) (Real.log p)
    rw [abs_of_nonpos (Real.log_nonpos he.le (by linarith [hp.1])),
      abs_of_nonpos (Real.log_nonpos hp.1.le hp.2.le)] at hlg
    apply (mul_le_mul_of_nonneg_left hlg hv.le).trans
    nlinarith only [mul_le_mul_of_nonneg_left h he.le, mul_le_mul_of_nonneg_left h' hp.1.le,
      mul_nonneg hp.1.le he.le]
  · rw [D₂, hd]; change p * (1 - p) * (deriv^[2] Real.binEntropy p) = -1
    rw [Real.deriv2_binEntropy]; field_simp [hp.1.ne', he.ne']

private lemma singular_jets {z : ℝ} (hz : 0 < z) (A : ℝ) :
    ContDiffAt ℝ 2 (fun t => A + singular t) z ∧
      deriv (fun t => A + singular t) z = -(singular z) / (2 * z) ∧
        D₂ (fun t => A + singular t) z = 3 * (singular z) / (4 * z ^ 2) := by
  let j := -(1 / 2 : ℝ)
  have h (x : ℝ) (hx : 0 < x) : HasDerivAt (fun t => A + singular t) (j * x ^ (j - 1)) x :=
    (Real.hasDerivAt_rpow_const (p := j) (.inl hx.ne')).const_add A
  have he : deriv (fun t => A + singular t) =ᶠ[𝓝 z] fun x => j * x ^ (j - 1) := by
    filter_upwards [Ioi_mem_nhds hz] with x hx using (h x hx).deriv
  have h₂ := ((Real.hasDerivAt_rpow_const (p := j - 1) (.inl hz.ne')).const_mul j).deriv
  refine ⟨by dsimp [singular]; fun_prop (disch := exact hz.ne'), ?_, ?_⟩
  · rw [(h z hz).deriv, Real.rpow_sub hz, Real.rpow_one]; dsimp [singular, j]; ring
  · rw [D₂, he.deriv_eq, h₂, show j - 1 - 1 = j - 2 by ring, Real.rpow_sub hz, Real.rpow_two]
    dsimp [singular, j]; field_simp; ring

private noncomputable def escL (k r M z h j E T S : ℝ) :=
  j * E * (z + 3 / (2 * M)) + h * ((-1 / 2) * (r - z * T)) - (k + z * S) / (2 * M * z) +
    3 * h * (k + z * T) / (8 * M * z)

private lemma escape_formula {β γ M a b c d p z : ℝ} (hM : 0 < M) (hz : 0 < z)
    (hp : p ∈ Ioo (0 : ℝ) 1) (A : ℝ) :
    let X := p / a + (1 - p) / b
    let Y := p / c + (1 - p) / d
    let T := p * X + (1 - p) * Y
    let S := (1 - p) * X + p * Y
    let j := p * (1 - p) * deriv angular p
    generator β γ M a b c d (escape A) (p * z, (1 - p) * z) =
      singular z * escL (β + γ) (β - γ) M z (angular p) j (Y - X) T S +
          A * (j * (Y - X) * (z + 1 / M) - (β + γ + z * S) / (2 * M * z)) +
        z * (β - γ - z * T) := by
  intro X Y T S j
  let Q := (p * z, (1 - p) * z)
  have hq : size Q = z := by dsimp [size, Q]; ring
  have hfr : freq Q = p := by change (p * z) / size Q = p; rw [hq]; field_simp
  have cfr : ContDiffAt ℝ 2 freq Q := by
    unfold freq
    fun_prop (disch := exact hq.trans_ne hz.ne')
  obtain ⟨ch, _, _, h₂⟩ := entropy_jets hp
  obtain ⟨cw, hw', hw''⟩ := singular_jets hz A
  have cs : ContDiffAt ℝ 2 size Q := by unfold size; fun_prop
  have cw' : ContDiffAt ℝ 2 (fun t => A + singular t) (size Q) := hq ▸ cw
  have cg : ContDiffAt ℝ 2 (profile angular (fun z => A + singular z)) Q :=
    ((hfr ▸ ch : ContDiffAt ℝ 2 angular (freq Q)).comp Q cfr).mul (cw'.comp Q cs)
  have hgs : generator β γ M a b c d size Q = z * (β - γ - z * T) := by
    simp [generator, size, Q, T, X, Y]; ring
  change
    generator β γ M a b c d (fun q => profile angular (fun z => A + singular z) q + 1 * size q)
        (p * z, (1 - p) * z) =
      _
  rw [gen_add_scaled 1 cg cs,
    show generator β γ M a b c d size (p * z, (1 - p) * z) = _ from hgs,
    full_separation hz hM.ne' ch cw, hw', hw'']
  have h₂val : D₂ angular p = -1 / (p * (1 - p)) := by
    rw [eq_div_iff (mul_pos hp.1 (sub_pos.mpr hp.2)).ne', mul_comm]; exact h₂
  rw [h₂val]
  change
    (p * (1 - p) * (Y - X) * (z + 1 / M) * deriv angular p * (A + singular z) +
                z * (β - γ - z * T) * angular p * (-singular z / (2 * z)) +
              p * (1 - p) / (2 * M * z) * (β + γ + z * S) * (-1 / (p * (1 - p))) *
                (A + singular z) +
            z / (2 * M) * (β + γ + z * T) * angular p * (3 * singular z / (4 * z ^ 2)) -
          p * (1 - p) * z / M * (Y - X) * deriv angular p * (-singular z / (2 * z))) +
        1 * (z * (β - γ - z * T)) =
      _
  dsimp only [j, escL]; field_simp [hz.ne', hM.ne', hp.1.ne', (sub_pos.mpr hp.2).ne']; ring

private lemma escape_coefficients {k r M t : ℝ} (hk : 0 < k) (hr : 0 < r) (hM : 0 < M)
    (ht : 0 < t) :
    ∃ A > 0,
      ∃ ε > 0,
        ∀ z > 0,
          ∀ h ∈ Icc (1 / 8 : ℝ) (9 / 8),
            ∀ j : ℝ,
              |j| ≤ 1 →
                ∀ E T S : ℝ,
                  |E| ≤ ε →
                    T ∈ Icc t (3 * t) →
                      t ≤ S →
                        singular z * escL k r M z h j E T S +
                              A * (j * E * (z + 1 / M) - (k + z * S) / (2 * M * z)) +
                            z * (r - z * T) ≤
                          -1 := by
  let C := 3 + 3 / M + 3 * t / M + 3 * t
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := min 1 (k / (32 * M * C))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  let F := singular δ * C
  have hsing (z : ℝ) (hz : 0 < z) : 0 < singular z := Real.rpow_pos_of_pos hz _
  have hF : 0 < F := mul_pos (hsing _ hδ) hC
  let A := (2 * M / t) * (F + 1 / M + 1 + (F + r + 1) ^ 2 / t)
  have hA : 0 < A := by dsimp [A]; positivity
  let ε := min 1 (1 / A)
  have hε : 0 < ε := lt_min one_pos (by positivity)
  refine ⟨A, hA, ε, hε, fun z hz h hh j hj E T S hE hT hS => ?_⟩
  have hjE : j * E ≤ ε :=
    calc
      _ ≤ |j * E| := le_abs_self _
      _ = |j| * |E| := abs_mul ..
      _ ≤ 1 * ε := (mul_le_mul hj hE (abs_nonneg _) one_pos.le)
      _ = ε := one_mul _
  have h₁ : escL k r M z h j E T S ≤ C * (1 + z) - k / (16 * M * z) := by
    have hJE1 :=
      mul_le_mul_of_nonneg_right (hjE.trans (min_le_left ..))
        (show 0 ≤ z + 3 / (2 * M) by positivity)
    have h₀ : 0 ≤ h := le_trans (by norm_num) hh.1
    have hT' := mul_le_mul hh.2 hT.2 (ht.le.trans hT.1) (by norm_num : (0 : ℝ) ≤ 9 / 8)
    have hrad : h * ((-1 / 2) * (r - z * T)) ≤ (27 / 16) * t * z := by
      nlinarith only [mul_le_mul_of_nonneg_right hT' hz.le, mul_nonneg h₀ hr.le]
    have hvar :
      -(k + z * S) / (2 * M * z) + 3 * h * (k + z * T) / (8 * M * z) ≤
        2 * t / M - k / (16 * M * z) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hh.2 hk.le,
        mul_le_mul_of_nonneg_right hT' hz.le, hk, mul_nonneg hz.le (ht.le.trans hS),
        mul_pos ht hz]
    have hcap : (z + 3 / (2 * M)) + (27 / 16) * t * z + 2 * t / M ≤ C * (1 + z) := by
      dsimp [C]; field_simp
      nlinarith [mul_pos hM hz, mul_pos ht hz, mul_pos hM ht, mul_pos hM (mul_pos ht hz)]
    rw [neg_div] at hvar
    dsimp only [escL]; linarith only [hJE1, hrad, hvar, hcap]
  have h₂ : singular z * escL k r M z h j E T S ≤ F * (1 + z) := by
    rcases le_total z δ with hzδ | hδz
    · have hz1 := hzδ.trans (min_le_left .. : δ ≤ 1)
      have hz2 :=
        (le_div_iff₀ (show 0 < 32 * M * C by positivity)).mp
          (hzδ.trans (min_le_right .. : δ ≤ k / (32 * M * C)))
      have hdiv : 2 * C ≤ k / (16 * M * z) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith only [hz2])
      have hn : escL k r M z h j E T S ≤ 0 := by
        nlinarith only [h₁, hdiv, mul_le_mul_of_nonneg_left hz1 hC.le]
      exact (mul_nonpos_of_nonneg_of_nonpos (hsing _ hz).le hn).trans (by positivity)
    · have hw : singular z ≤ singular δ := Real.rpow_le_rpow_of_nonpos hδ hδz (by norm_num)
      apply (mul_le_mul_of_nonneg_left h₁ (hsing _ hz).le).trans
      calc
        _ ≤ singular z * (C * (1 + z)) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (hsing _ hz).le
        _ ≤ singular δ * (C * (1 + z)) := (mul_le_mul_of_nonneg_right hw (by positivity))
        _ = _ := by dsimp [F]; ring
  have hEA := (le_div_iff₀ hA).mp (min_le_right 1 (1 / A))
  have hez : A * (j * E * (z + 1 / M)) ≤ z + 1 / M := by
    calc
      _ ≤ A * (ε * (z + 1 / M)) := by gcongr
      _ = (ε * A) * (z + 1 / M) := by ring
      _ ≤ 1 * (z + 1 / M) := by gcongr
      _ = _ := one_mul _
  have hvar : t / (2 * M) ≤ (k + z * S) / (2 * M * z) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hS hz.le]
  have hsquare : (F + r + 1) * z ≤ t * z ^ 2 + (F + r + 1) ^ 2 / t := by
    field_simp
    nlinarith [sq_nonneg (t * z - (F + r + 1)),
      mul_pos (add_pos (add_pos hF hr) one_pos) (mul_pos hz ht)]
  have hbudget : A * (t / (2 * M)) = F + 1 / M + 1 + (F + r + 1) ^ 2 / t := by
    dsimp [A]
    field_simp
  nlinarith only [h₂, hez, mul_le_mul_of_nonneg_left hvar hA.le, hsquare, hbudget,
    mul_le_mul_of_nonneg_right hT.1 (sq_nonneg z)]

private abbrev interiorQ :=
  Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)

private lemma posCoords {q : ℝ × ℝ} (hq : q ∈ interiorQ) :
    freq q ∈ Ioo (0 : ℝ) 1 ∧ 0 < size q ∧ (freq q * size q, (1 - freq q) * size q) = q := by
  have h : 0 < q.1 + q.2 := add_pos hq.1 hq.2
  refine ⟨⟨div_pos hq.1 h, (div_lt_one h).mpr (lt_add_of_pos_right _ hq.2)⟩, h, ?_⟩
  ext <;> dsimp [freq, size] <;> field_simp
  ring

private lemma escape_smooth (A : ℝ) : ContDiffOn ℝ 2 (escape A) interiorQ := by
  intro q hq
  obtain ⟨hp, hz, _⟩ := posCoords hq
  have cf : ContDiffAt ℝ 2 freq q := by unfold freq; fun_prop (disch := exact hz.ne')
  have cs : ContDiffAt ℝ 2 size q := by unfold size; fun_prop
  have c₁ := (entropy_jets hp).1.comp q cf
  have c₂ := (singular_jets hz A).1.comp q cs
  exact ((c₁.mul c₂).add (contDiffAt_const.mul cs)).contDiffWithinAt

private lemma escape_lower {A : ℝ} (hA : 0 < A) {q : ℝ × ℝ} (hq : q ∈ interiorQ) :
    singular (size q) / 8 + size q ≤ escape A q := by
  obtain ⟨hp, hz, _⟩ := posCoords hq
  have hw : 0 < singular (size q) := Real.rpow_pos_of_pos hz _
  have hh := (entropy_jets hp).2.1.1
  dsimp only [escape, profile]
  nlinarith [mul_le_mul_of_nonneg_right hh hw.le,
    mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1 / 8) hh) hA.le]

private theorem eventual_escape {β γ M d : ℝ} (hγ : 0 ≤ γ) (hβ : γ < β) (hM : 0 < M)
    (hd : 0 < d) {ι : Type} {l : Filter ι} {a b c : ι → ℝ} (hne : ∀ᶠ i in l, 1 - d / b i ≠ 0)
    (ht : Tendsto (fun i => 1 - d / b i) l (𝓝 0))
    (h₁ : (fun i => (1 - d / b i) * (2 - d / c i - d / b i)) =O[l] fun i => (1 - d / b i) ^ 2)
    (h₂ :
      (fun i => (1 - d / b i) * (1 + d / a i - 2 * d / b i)) =O[l] fun i => (1 - d / b i) ^ 2) :
    ∃ A > 0,
      ∀ᶠ i in l, ∀ q ∈ interiorQ, generator β γ M (a i) (b i) (c i) d (escape A) q ≤ -1 := by
  let m := 1 / d
  have hm : 0 < m := by dsimp [m]; positivity
  let t := m / 2
  have ht' : 0 < t := by dsimp [t]; positivity
  obtain ⟨A, hA, ε, hε, h⟩ :=
    escape_coefficients (show 0 < β + γ by linarith) (sub_pos.mpr hβ) hM ht'
  obtain ⟨ha, hb, hc⟩ := rate_defects hd hne h₁ h₂
  let η := min t (ε / 2)
  have hη : 0 < η := lt_min ht' (by positivity)
  have near (g : ι → ℝ) (hg : (fun i => 1 / g i - m) =O[l] (fun i => 1 - d / b i)) :
    ∀ᶠ i in l, 1 / g i ∈ Icc (m - η) (m + η) := by
    have hn :=
      (hg.trans_tendsto ht).abs.eventually (gt_mem_nhds (by simpa using hη : |(0 : ℝ)| < η))
    filter_upwards [hn] with i hi
    change |1 / g i - m| < η at hi
    exact ⟨by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2]⟩
  refine ⟨A, hA, ?_⟩
  filter_upwards [near _ ha, near _ hb, near _ hc] with i ia ib ic
  intro q hq
  let p := freq q; let z := size q
  obtain ⟨hp, hz, hqeq⟩ := posCoords hq
  have h₁p : 0 ≤ 1 - p := (sub_pos.mpr hp.2).le
  have combine {x y : ℝ} (hx : x ∈ Icc (m - η) (m + η)) (hy : y ∈ Icc (m - η) (m + η)) :
    p * x + (1 - p) * y ∈ Icc (m - η) (m + η) := by
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left hx.1 hp.1.le,
        mul_le_mul_of_nonneg_left hy.1 h₁p]
    · nlinarith only [mul_le_mul_of_nonneg_left hx.2 hp.1.le,
        mul_le_mul_of_nonneg_left hy.2 h₁p]
  let X := p / a i + (1 - p) / b i; let Y := p / c i + (1 - p) / d
  have hX : X ∈ Icc (m - η) (m + η) := by simpa [X, div_eq_mul_inv] using combine ia ib
  have hY : Y ∈ Icc (m - η) (m + η) := by
    simpa [Y, div_eq_mul_inv, m] using
      combine ic (show m ∈ Icc (m - η) (m + η) from ⟨by linarith, by linarith⟩)
  have hXY : |Y - X| ≤ ε :=
    abs_le.mpr
      ⟨by linarith [hY.1, hX.2, min_le_right t (ε / 2)], by
        linarith [hY.2, hX.1, min_le_right t (ε / 2)]⟩
  have hz₀ : t ≤ m - η := by dsimp [t, η]; linarith [min_le_left (m / 2) (ε / 2)]
  have hz₁ : m + η ≤ 3 * t := by dsimp [t, η]; linarith [min_le_left (m / 2) (ε / 2)]
  have hj := entropy_jets hp
  calc
    _ = generator β γ M (a i) (b i) (c i) d (escape A) (p * z, (1 - p) * z) :=
      congrArg _ hqeq.symm
    _ ≤ -1 := by
      rw [escape_formula hM hz hp A]
      apply h _ hz _ hj.2.1 _ hj.2.2.1 _ _ _ hXY
      · exact ⟨hz₀.trans (combine hX hY).1, (combine hX hY).2.trans hz₁⟩
      · simpa only [add_comm (p * Y) ((1 - p) * X)] using
          hz₀.trans
            (combine hY hX).1

/-! ### Stopping times and absorption of an absent mutant -/

private noncomputable def exitCap (X : ℝ≥0 → Ω → ℝ × ℝ) (O : Set (ℝ × ℝ)) (T : ℝ≥0) (ω : Ω) :
    ℝ≥0 :=
  (min (hittingAfter X Oᶜ 0 ω) (T : WithTop ℝ≥0)).untopA

omit mΩ in
private lemma coe_exitCap (X : ℝ≥0 → Ω → ℝ × ℝ) (O : Set (ℝ × ℝ)) (T : ℝ≥0) (ω : Ω) :
    (exitCap X O T ω : WithTop ℝ≥0) = min (hittingAfter X Oᶜ 0 ω) (T : WithTop ℝ≥0) := by
  have hh :=
    ((min_le_right (hittingAfter X Oᶜ 0 ω) (T : WithTop ℝ≥0)).trans_lt
        (WithTop.coe_lt_top T)).ne
  simp only [exitCap, WithTop.untopA_eq_untop hh, WithTop.coe_untop]

private lemma stop_exitCap {O : Set (ℝ × ℝ)} (hO : IsOpen O) (T : ℝ≥0)
    (hA : StronglyAdapted ℱ X) (hC : ∀ ω, Continuous fun t => X t ω) :
    IsStoppingTime ℱ (fun ω => (exitCap X O T ω : WithTop ℝ≥0)) := by
  simp only [coe_exitCap]
  exact (hA.adapted.isStoppingTime_hittingAfter_of_isClosed hC hO.isClosed_compl 0).min_const T

section RawExit
omit mΩ

private lemma le_exitCap_T (O : Set (ℝ × ℝ)) (T : ℝ≥0) (ω : Ω) : exitCap X O T ω ≤ T := by
  apply WithTop.coe_le_coe.mp; rw [coe_exitCap]; exact min_le_right ..

private lemma before_exitCap {O : Set (ℝ × ℝ)} {T s : ℝ≥0} {ω : Ω} (hs : s < exitCap X O T ω) :
    X s ω ∈ O := by
  have hh := WithTop.coe_lt_coe.mpr hs; rw [coe_exitCap] at hh
  exact
    notMem_compl_iff.mp
      (notMem_of_lt_hittingAfter (lt_min_iff.mp hh).1 (show (0 : ℝ≥0) ≤ s from bot_le))

private lemma until_exitCap {O : Set (ℝ × ℝ)} {T s : ℝ≥0} {ω : Ω}
    (hC : Continuous fun t => X t ω) (h₀ : X 0 ω ∈ closure O) (hs : s ≤ exitCap X O T ω) :
    X s ω ∈ closure O := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ s from bot_le) with rfl | hpos
  · exact h₀
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
  apply
    isClosed_closure.mem_of_tendsto (b := 𝓝[<] s)
      (hC.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht using
    subset_closure (before_exitCap (lt_of_lt_of_le ht hs))

private lemma eventually_exitCap_ball {ω : Ω} (hC : Continuous fun t => X t ω) (T : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, exitCap X (ball 0 (n : ℝ)) T ω = T := by
  obtain ⟨B, hB⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn hC.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt B
  filter_upwards [eventually_ge_atTop N] with n hn
  apply WithTop.coe_injective; rw [coe_exitCap]; apply min_eq_right
  by_contra! h
  obtain ⟨j, hj, hjO⟩ := (hittingAfter_lt_iff.mp h)
  have ha : ‖X j ω‖ ≤ B := hB _ ⟨bot_le, hj.2.le⟩
  have hb : (N : ℝ) ≤ n := by exact_mod_cast hn
  exact hjO (by simpa only [mem_ball_zero_iff] using (ha.trans_lt (hN.trans_le hb)))

end RawExit

-- This bounded, nonnegative function on the quadrant is superharmonic and vanishes exactly when
-- the mutant is absent.
private noncomputable def coordinateScale (M : ℝ) (q : ℝ × ℝ) :=
  1 - Real.exp (-2 * M * q.1)

private lemma coordinateScale_nonpos {β γ M a b c d : ℝ} (hγ : 0 ≤ γ) (hM : 0 < M) (ha : 0 < a)
    (hb : 0 < b) {q : ℝ × ℝ} (hx : 0 ≤ q.1) (hy : 0 ≤ q.2) :
    generator β γ M a b c d (coordinateScale M) q ≤ 0 := by
  let x := q.1
  let y := q.2
  have he (t : ℝ) :
    HasDerivAt (fun w : ℝ => Real.exp (-2 * M * w)) (-2 * M * Real.exp (-2 * M * t)) t := by
    convert ((hasDerivAt_id t).const_mul (-2 * M)).exp using 1
    · rfl
    · simp only [id_eq]; ring
  have h₁ :
    deriv (fun t => coordinateScale M (t, y)) = fun t => 2 * M * Real.exp (-2 * M * t) := by
    funext t; convert ((he t).const_sub 1).deriv using 1
    · rfl
    · ring
  have h₂ := ((he x).const_mul (2 * M)).deriv
  have ht :
    generator β γ M a b c d (coordinateScale M) (x, y) =
      -4 * M * x * Real.exp (-2 * M * x) * (γ + x / a + y / b) := by
    simp only [generator, h₁, h₂]
    unfold coordinateScale
    simp
    field_simp [hM.ne', ha.ne', hb.ne']; ring
  rw [show q = (x, y) from rfl, ht]
  exact
    mul_nonpos_of_nonpos_of_nonneg
      (by
        apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
        nlinarith [mul_nonneg hM.le hx])
      (add_nonneg (add_nonneg hγ (div_nonneg hx ha.le)) (div_nonneg hy hb.le))

private lemma local_between_stops {β γ M a b c d : ℝ} (hX : IsSolution β γ M a b c d ℱ μ X)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 2 f) {σ τ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    (hτ : IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0))) (hst : σ ≤ τ) {T : ℝ≥0}
    (hT : ∀ ω, τ ω ≤ T) (hp : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, X t ω ∈ K)
    (hsign : ∀ q ∈ K, generator β γ M a b c d f q ≤ 0) :
    let Z := fun ω => f (X (τ ω) ω) - f (X (σ ω) ω)
    Integrable Z μ ∧ ∫ ω, Z ω ∂μ ≤ 0 := by
  intro Z
  obtain ⟨g, hg, hcg, he⟩ :=
    compact_extension hK isOpen_univ (subset_univ _) (hf.contDiffOn (s := univ))
  let L := generator β γ M a b c d g
  let D := fun (j : Ω → ℝ≥0) ω =>
    g (X (j ω) ω) - g (X 0 ω) - ∫ s in (0 : ℝ)..(j ω : ℝ), L (X s.toNNReal ω)
  obtain ⟨it, et⟩ := stopped_dynkin hX hg hcg hτ hT
  obtain ⟨is, es⟩ := stopped_dynkin hX hg hcg hσ (fun ω => (hst ω).trans (hT ω))
  change Integrable (D τ) μ at it; change Integrable (D σ) μ at is
  change ∫ ω, D τ ω ∂μ = 0 at et; change ∫ ω, D σ ω ∂μ = 0 at es
  have hi (j : Ω → ℝ≥0) (hj : IsStoppingTime ℱ (fun ω => (j ω : WithTop ℝ≥0))) (hjle : j ≤ τ) :
    Integrable (fun ω => f (X (j ω) ω)) μ := by
    have hm : Measurable (fun ω => X (j ω) ω) :=
      (measurable_stoppedValue (hX.2.2.1.isStronglyProgressive_of_continuous hX.2.1) hj).mono
        hj.measurableSpace_le le_rfl
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    exact
      Integrable.of_bound (hf.continuous.measurable.comp hm).aestronglyMeasurable B
        (hp.mono fun ω hω => hB _ (hω _ (hjle ω)))
  have hZ : Integrable Z μ := (hi τ hτ le_rfl).sub (hi σ hσ hst)
  refine ⟨hZ, ?_⟩
  have hle : Z ≤ᵐ[μ] D τ - D σ := by
    filter_upwards [hp] with ω hω
    have ha : (σ ω : ℝ) ≤ τ ω := by exact_mod_cast hst ω
    have hcont :=
      (continuous_generator hg β γ M a b c d).comp ((hX.2.1 ω).comp continuous_real_toNNReal)
    have hneg : (∫ u in (σ ω : ℝ)..(τ ω : ℝ), L (X u.toNNReal ω)) ≤ 0 := by
      rw [intervalIntegral.integral_of_le (μ := volume) (f := fun u : ℝ => L (X u.toNNReal ω))
          ha]
      apply setIntegral_nonpos measurableSet_Ioc
      intro u hu
      have hle : u.toNNReal ≤ τ ω := by
        exact_mod_cast
          (show (u.toNNReal : ℝ) ≤ τ ω by
            rw [Real.coe_toNNReal _ ((σ ω).coe_nonneg.trans hu.1.le)]; exact hu.2)
      have hx := hω _ hle; exact (generator_eq_germ (he _ hx) ..).le.trans (hsign _ hx)
    have hspt :=
      intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcont.intervalIntegrable (0 : ℝ) (σ ω)) (hcont.intervalIntegrable (σ ω) (τ ω))
    change
      (∫ u in (0 : ℝ)..(σ ω : ℝ), L (X u.toNNReal ω)) +
          (∫ u in (σ ω : ℝ)..(τ ω : ℝ), L (X u.toNNReal ω)) =
        (∫ u in (0 : ℝ)..(τ ω : ℝ), L (X u.toNNReal ω)) at hspt
    dsimp [Z, D]; rw [(he _ (hω _ le_rfl)).eq_of_nhds, (he _ (hω _ (hst ω))).eq_of_nhds]
    linarith only [hneg, hspt]
  have H := integral_mono_ae hZ (it.sub is) hle
  simpa only [Pi.sub_apply, integral_sub it is, et, es, sub_self] using H

private theorem mutant_stays_absent {β γ M a b c d : ℝ} (hγ : 0 ≤ γ) (hM : 0 < M) (ha : 0 < a)
    (hb : 0 < b) (hX : IsSolution β γ M a b c d ℱ μ X) {q₀ : ℝ × ℝ}
    (hinit : ∀ᵐ ω ∂μ, X 0 ω = q₀) : ∀ᵐ ω ∂μ, ∀ s t, s ≤ t → (X s ω).1 = 0 → (X t ω).1 = 0 := by
  let F := coordinateScale M
  have cf : ContDiff ℝ 2 F := by unfold F coordinateScale; fun_prop
  have fpos (q : ℝ × ℝ) (hq : 0 ≤ q.1) : 0 ≤ F q :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hM.le hq]))
  have fzero (q : ℝ × ℝ) : F q = 0 ↔ q.1 = 0 := by
    unfold F coordinateScale
    rw [sub_eq_zero, eq_comm, Real.exp_eq_one_iff]; simp [hM.ne']
  let Hit := {q : ℝ × ℝ | q.1 = 0}
  let ρ := hittingAfter X Hit 0
  have hHit : IsClosed Hit := isClosed_eq continuous_fst continuous_const
  have hρ := hX.2.2.1.adapted.isStoppingTime_hittingAfter_of_isClosed hX.2.1 hHit (0 : ℝ≥0)
  have fixedT (T : ℝ≥0) : ∀ᵐ ω ∂μ, ∀ s ≤ T, (X s ω).1 = 0 → (X T ω).1 = 0 := by
    have hn (n : ℕ) (hR : ‖q₀‖ < n) :
      let τ := exitCap X (ball 0 (n : ℝ)) T
      ∀ᵐ ω ∂μ, ∀ s ≤ τ ω, (X s ω).1 = 0 → (X (τ ω) ω).1 = 0 := by
      intro τ
      let σ (ω : Ω) := (min (ρ ω) (τ ω : WithTop ℝ≥0)).untopA
      have hscoe (ω : Ω) : (σ ω : WithTop ℝ≥0) = min (ρ ω) (τ ω : WithTop ℝ≥0) := by
        have hh := ((min_le_right (ρ ω) (τ ω : WithTop ℝ≥0)).trans_lt (WithTop.coe_lt_top _)).ne
        simp only [σ, WithTop.untopA_eq_untop hh, WithTop.coe_untop]
      have hτ := stop_exitCap isOpen_ball T hX.2.2.1 hX.2.1 (O := ball 0 (n : ℝ))
      have hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) := by
        simpa only [hscoe] using hρ.min hτ
      have hστ : σ ≤ τ := fun ω => WithTop.coe_le_coe.mp ((hscoe ω).trans_le (min_le_right ..))
      let K := closedBall (0 : ℝ × ℝ) n ∩ {q | 0 ≤ q.1 ∧ 0 ≤ q.2}
      have hK : IsCompact K :=
        (isCompact_closedBall ..).inter_right
          ((isClosed_le continuous_const continuous_fst).inter
            (isClosed_le continuous_const continuous_snd))
      have hpath : ∀ᵐ ω ∂μ, ∀ t ≤ τ ω, X t ω ∈ K := by
        filter_upwards [hinit] with ω hω
        intro t ht
        have h₀ : X 0 ω ∈ ball (0 : ℝ × ℝ) n := by rw [hω, mem_ball_zero_iff]; exact hR
        exact
          ⟨closure_ball_subset_closedBall (until_exitCap (hX.2.1 ω) (subset_closure h₀) ht),
            hX.1 t ω⟩
      obtain ⟨hint, hmean⟩ :=
        local_between_stops hX hK cf hσ hτ hστ (le_exitCap_T _ _) hpath
          (fun q hq => coordinateScale_nonpos hγ hM ha hb hq.2.1 hq.2.2)
      have hzero (ω) (hh : ρ ω ≤ τ ω) : (X (σ ω) ω).1 = 0 := by
        have hc := (hscoe ω).trans (min_eq_left hh)
        have htime := congrArg WithTop.untopA hc
        change σ ω = (ρ ω).untopA at htime
        rw [htime]
        exact
          hittingAfter_mem_of_isClosed (hX.2.1 ω) hHit (hh.trans_lt (WithTop.coe_lt_top _)).ne
      have hnon (ω) : 0 ≤ F (X (τ ω) ω) - F (X (σ ω) ω) := by
        by_cases hh : ρ ω ≤ τ ω
        · rw [(fzero _).mpr (hzero ω hh), sub_zero]; exact fpos _ (hX.1 _ _).1
        · have he := WithTop.coe_injective ((hscoe ω).trans (min_eq_right (le_of_not_ge hh)))
          rw [he, sub_self]
      have he :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnon) hint).mp
          (le_antisymm hmean (integral_nonneg hnon))
      filter_upwards [he] with ω heω
      intro s hs h₀
      have hρle : ρ ω ≤ τ ω :=
        (hittingAfter_le_of_mem (show (0 : ℝ≥0) ≤ s from bot_le)
              (show X s ω ∈ Hit from h₀)).trans
          (WithTop.coe_le_coe.mpr hs)
      apply (fzero _).mp
      exact (sub_eq_zero.mp heω).trans ((fzero _).mpr (hzero ω hρle))
    filter_upwards [ae_all_iff.mpr (fun n => ae_all_iff.mpr (hn n))] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_gt ‖q₀‖
    obtain ⟨n, hn₁, hn₂⟩ :=
      ((eventually_ge_atTop N).and (eventually_exitCap_ball (hX.2.1 ω) T)).exists
    simpa only [hn₂] using hω n (hN.trans_le (by exact_mod_cast hn₁))
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq ℝ≥0
  filter_upwards [ae_all_iff.mpr (fun n => fixedT (u n))] with ω hω
  intro s t hst hs
  rcases eq_or_lt_of_le hst with rfl | hst
  · exact hs
  · by_contra hn
    obtain ⟨n, hn⟩ :=
      hu.exists_mem_open ((isOpen_ne_fun (hX.2.1 ω).fst continuous_const).inter isOpen_Ioi)
        (show ({v | (X v ω).1 ≠ 0} ∩ Ioi s).Nonempty from ⟨t, hn, hst⟩)
    exact hn.1 (hω n s hn.2.le hs)

section Fatou
omit [IsProbabilityMeasure μ]

/-! ### Removing the compact and time cutoffs -/

private lemma fatou_bound {Y : ℕ → Ω → ℝ} {C : ℝ} (hm : ∀ n, Integrable (Y n) μ)
    (hp : ∀ n, 0 ≤ᵐ[μ] Y n) (hb : ∀ n, ∫ ω, Y n ω ∂μ ≤ C) :
    ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Y n ω)) atTop ∂μ ≤ ENNReal.ofReal C := by
  apply (lintegral_liminf_le' (fun n => (hm n).aemeasurable.ennreal_ofReal)).trans
  apply liminf_le_of_frequently_le' (Frequently.of_forall (fun n => ?_))
  rw [← ofReal_integral_eq_lintegral_ofReal (hm n) (hp n)]
  exact ENNReal.ofReal_le_ofReal (hb n)

private lemma ae_not_diverging {Y : ℕ → Ω → ℝ} {C : ℝ} (hm : ∀ n, Integrable (Y n) μ)
    (hp : ∀ n, 0 ≤ᵐ[μ] Y n) (hb : ∀ n, ∫ ω, Y n ω ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, ¬Tendsto (fun n => Y n ω) atTop atTop := by
  have hlo := fatou_bound hm hp hb
  have hmeas := AEMeasurable.liminf (fun n => (hm n).aemeasurable.ennreal_ofReal)
  filter_upwards [ae_lt_top' hmeas (hlo.trans_lt ENNReal.ofReal_lt_top).ne] with ω hv htop
  exact hv.ne (ENNReal.tendsto_ofReal_nhds_top.mpr htop).liminf_eq

end Fatou

private noncomputable def loBox (n : ℕ) :=
  1 / ((n : ℝ) + 1)
private noncomputable def hiBox (n : ℕ) :=
  (n : ℝ) + 1
private noncomputable def openBox (n : ℕ) :=
  let I := Ioo (loBox n) (hiBox n)
  I ×ˢ I
private noncomputable def closedBox (n : ℕ) :=
  let I := Icc (loBox n) (hiBox n)
  I ×ˢ I

private lemma box_mono : Monotone openBox := by
  intro i j hij q hq
  have hi : hiBox i ≤ hiBox j := by unfold hiBox; exact_mod_cast Nat.add_le_add_right hij 1
  have hl : loBox j ≤ loBox i := by unfold loBox; gcongr
  exact ⟨⟨hl.trans_lt hq.1.1, hq.1.2.trans_le hi⟩, ⟨hl.trans_lt hq.2.1, hq.2.2.trans_le hi⟩⟩

private lemma eventually_box {y : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (hq : q ∈ interiorQ)
    (hy : Tendsto y atTop (𝓝 q)) : ∀ᶠ n in atTop, y n ∈ openBox n := by
  have hl : Tendsto loBox atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh : Tendsto hiBox atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hfst := (continuous_fst.tendsto q).comp hy
  have hsnd := (continuous_snd.tendsto q).comp hy
  have h₁ := hl.eventually_lt hfst hq.1
  have h₂ := hl.eventually_lt hsnd hq.2
  have h₃ := hfst.eventually (gt_mem_nhds (lt_add_one q.1))
  have h₄ := hsnd.eventually (gt_mem_nhds (lt_add_one q.2))
  filter_upwards [h₁, h₂, h₃, h₄,
    hh.eventually (eventually_ge_atTop (max (q.1 + 1) (q.2 + 1)))] with n h₁ h₂ h₃ h₄ he
  exact
    ⟨⟨h₁, h₃.trans_le ((le_max_left ..).trans he)⟩,
      ⟨h₂, h₄.trans_le ((le_max_right ..).trans he)⟩⟩

-- The negative generator bounds the expected exit time, and the singular barrier excludes the
-- origin at its limit.
private theorem exhaustion_exit {β γ M a b c d A : ℝ} (hX : IsSolution β γ M a b c d ℱ μ X)
    {q₀ : ℝ × ℝ} (hinit : ∀ᵐ ω ∂μ, X 0 ω = q₀) (hq₀ : q₀ ∈ interiorQ) (hA : 0 < A)
    (he : ∀ q ∈ interiorQ, generator β γ M a b c d (escape A) q ≤ -1) :
    ∃ τ : ℕ → Ω → ℝ≥0,
      (∀ n, IsStoppingTime ℱ (fun ω => (τ n ω : WithTop ℝ≥0))) ∧
        (∀ n ω, τ n ω ≤ n) ∧
          (∀ n,
              ∃ K : Set (ℝ × ℝ),
                IsCompact K ∧ K ⊆ interiorQ ∧ ∀ᵐ ω ∂μ, ∀ t ≤ τ n ω, X t ω ∈ K) ∧
            ∀ᵐ ω ∂μ,
              ∃ t,
                Tendsto (fun n => τ n ω) atTop (𝓝 t) ∧
                  0 < size (X t ω) ∧
                    ((X t ω).1 = 0 ∨ (X t ω).2 = 0) ∧ ∀ u < t, X u ω ∈ interiorQ := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (eventually_box hq₀ (y := fun _ => q₀) tendsto_const_nhds)
  let O (n : ℕ) := openBox (n + N)
  let K (n : ℕ) := closedBox (n + N)
  let τ (n : ℕ) := exitCap X (O n) n
  have hO (n : ℕ) : IsOpen (O n) := isOpen_Ioo.prod isOpen_Ioo
  have hK (n : ℕ) : IsCompact (K n) := isCompact_Icc.prod isCompact_Icc
  have hco (n : ℕ) : closure (O n) ⊆ K n :=
    (hK n).isClosed.closure_subset_iff.mpr (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hKI (n : ℕ) : K n ⊆ interiorQ := by
    have hl : 0 < loBox (n + N) := by unfold loBox; positivity
    exact fun q hq => ⟨hl.trans_le hq.1.1, hl.trans_le hq.2.1⟩
  have ht (n) : IsStoppingTime ℱ (fun ω => (τ n ω : WithTop ℝ≥0)) :=
    stop_exitCap (hO n) n hX.2.2.1 hX.2.1
  have hT (n : ℕ) (ω : Ω) : τ n ω ≤ n := le_exitCap_T _ _ ω
  have hKp (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ τ n ω, X t ω ∈ K n := by
    filter_upwards [hinit] with ω hω t ht
    have h₀ : X 0 ω ∈ closure (O n) := hω ▸ subset_closure (hN (n + N) (Nat.le_add_left ..))
    exact hco n (until_exitCap (hX.2.1 ω) h₀ ht)
  have Wnn (q : ℝ × ℝ) (hq : q ∈ interiorQ) : 0 ≤ escape A q := by
    have hpos := (posCoords hq).2.1
    apply le_trans _ (escape_lower hA hq); unfold singular; positivity
  have hin (n : ℕ) :=
    local_stopped_comparison hX (hK n) (isOpen_Ioi.prod isOpen_Ioi) (hKI n) (escape_smooth A)
      hinit (ht n) (hT n) (hKp n) (fun q hq => (he q (hKI n hq)).trans (by norm_num))
  have htime (n : ℕ) :=
    local_occupation_bound hX (hK n) (isOpen_Ioi.prod isOpen_Ioi) (hKI n) (escape_smooth A)
      (fun q hq => Wnn q (hKI n hq)) (measurable_const (a := (1 : ℝ))) continuousOn_const hinit
      (ht n) (hT n) (hKp n) one_pos (fun q hq => by simpa only [mul_one] using he q (hKI n hq))
  have htimes (n : ℕ) :
    Integrable (fun ω => (τ n ω : ℝ)) μ ∧ ∫ ω, (τ n ω : ℝ) ∂μ ≤ escape A q₀ := by
    simpa using htime n
  have noT :=
    ae_not_diverging (fun n => (htimes n).1)
      (fun n => Eventually.of_forall (fun ω => (τ n ω).coe_nonneg)) (fun n => (htimes n).2)
  have noW :=
    ae_not_diverging (fun n => (hin n).1)
      (fun n => (hKp n).mono (fun ω hω => Wnn _ (hKI n (hω _ le_rfl)))) (fun n => (hin n).2)
  refine ⟨τ, ht, hT, fun n => ⟨K n, hK n, hKI n, hKp n⟩, ?_⟩
  filter_upwards [noT, noW, ae_all_iff.mpr hKp] with ω noT noW hKω
  have hmono : Monotone (fun n => τ n ω) := by
    intro i j hij; apply WithTop.coe_le_coe.mp; simp only [τ, coe_exitCap]
    apply
      min_le_min
        ((hittingAfter_apply_anti X 0 ω)
          (compl_subset_compl.mpr (box_mono (Nat.add_le_add_right hij N))))
    exact_mod_cast hij
  obtain htinf | ⟨t, htfin⟩ := tendsto_atTop_of_monotone hmono
  · exact False.elim (noT (NNReal.tendsto_coe_atTop.mpr htinf))
  have hy := ((hX.2.1 ω).tendsto t).comp htfin
  have hz : 0 < size (X t ω) := by
    have hnn : 0 ≤ size (X t ω) := add_nonneg (hX.1 _ _).1 (hX.1 _ _).2
    by_contra! hzero
    have hze := le_antisymm hzero hnn
    have hsz : Continuous size := by unfold size; fun_prop
    have hx := ((hsz.tendsto _).comp hy); rw [hze] at hx
    have hzpos (n : ℕ) := (posCoords (hKI n (hKω n _ le_rfl))).2.1
    have hposlim : Tendsto (fun n => size (X (τ n ω) ω)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hx, Eventually.of_forall hzpos⟩
    have hblow : Tendsto (fun n => singular (size (X (τ n ω) ω))) atTop atTop :=
      (tendsto_rpow_neg_nhdsGT_zero (by norm_num : -(1 / 2 : ℝ) < 0)).comp hposlim
    apply noW; apply tendsto_atTop_mono _ (hblow.atTop_div_const (by norm_num : (0 : ℝ) < 8))
    intro n
    exact (le_add_of_nonneg_right (hzpos n).le).trans (escape_lower hA (hKI n (hKω n _ le_rfl)))
  have hout : X t ω ∉ interiorQ := by
    intro h_int
    obtain ⟨n, hn, hb, hc⟩ :=
      ((eventually_box h_int hy).and
          ((htfin.eventually (gt_mem_nhds (lt_add_one t))).and
            (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t + 1))))).exists
    have hlt : (τ n ω : WithTop ℝ≥0) < (n : ℝ≥0) := WithTop.coe_lt_coe.mpr (hb.trans_le hc)
    rw [show (τ n ω : WithTop ℝ≥0) = _ from coe_exitCap X (O n) n ω] at hlt
    have hhit : hittingAfter X (O n)ᶜ 0 ω < (n : ℝ≥0) := by simpa using hlt
    have hco' := (coe_exitCap X (O n) n ω).trans (min_eq_left hhit.le)
    have htime := congrArg WithTop.untopA hco'
    change τ n ω = (hittingAfter X (O n)ᶜ 0 ω).untopA at htime
    apply
      hittingAfter_mem_of_isClosed (hX.2.1 ω) (hO n).isClosed_compl
        (lt_trans hhit (WithTop.coe_lt_top _)).ne
    rw [← htime]; exact box_mono (Nat.le_add_right n N) hn
  refine ⟨t, htfin, hz, ?_, fun u hu => ?_⟩
  · by_contra! h
    exact hout ⟨lt_of_le_of_ne (hX.1 _ _).1 h.1.symm, lt_of_le_of_ne (hX.1 _ _).2 h.2.symm⟩
  · obtain ⟨n, hn⟩ := (htfin.eventually (lt_mem_nhds hu)).exists
    exact hKI n (hco n (subset_closure (before_exitCap hn)))

private lemma expectation_lower_limit {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {B C : ℝ}
    (hi : ∀ n, Integrable (Y n) μ) (hl : ∀ n, ∀ᵐ ω ∂μ, -B ≤ Y n ω) (hb : ∀ n, ∫ ω, Y n ω ∂μ ≤ C)
    (hZ : Integrable Z μ) (hc : ∀ᵐ ω ∂μ, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    ∫ ω, Z ω ∂μ ≤ C := by
  have hI (n) := (hi n).add (integrable_const (μ := μ) B)
  have hP (n : ℕ) : 0 ≤ᵐ[μ] (fun ω => Y n ω + B) := (hl n).mono fun ω h => by dsimp; linarith
  have hB (n : ℕ) : ∫ ω, Y n ω + B ∂μ ≤ C + B := by
    simpa [integral_add (hi n) (integrable_const _)] using add_le_add_right (hb n) B
  have hf := fatou_bound hI hP hB
  have hlim (ω) (h : Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    liminf (fun n => ENNReal.ofReal (Y n ω + B)) atTop = ENNReal.ofReal (Z ω + B) :=
    (ENNReal.tendsto_ofReal (h.add_const B)).liminf_eq
  simp only [Pi.add_apply] at hf
  rw [lintegral_congr_ae (hc.mono hlim)] at hf
  have hzP : 0 ≤ᵐ[μ] (fun ω => Z ω + B) := by
    filter_upwards [ae_all_iff.mpr hP, hc] with ω hp ht
    exact ge_of_tendsto (ht.add_const B) (Eventually.of_forall hp)
  have hCB : 0 ≤ C + B := (integral_nonneg_of_ae (hP 0)).trans (hB 0)
  have hIZ : Integrable (fun ω => Z ω + B) μ := hZ.add (integrable_const B)
  rw [← ofReal_integral_eq_lintegral_ofReal hIZ hzP, ENNReal.ofReal_le_ofReal_iff hCB,
    integral_add hZ (integrable_const B)] at hf
  simpa using hf

omit [IsProbabilityMeasure μ] in
private lemma fixation_meas {β γ M a b c d : ℝ} (hX : IsSolution β γ M a b c d ℱ μ X) :
    MeasurableSet (fixation X) := by
  let S (n : ℕ) := Ici (loBox n) ×ˢ ({0} : Set ℝ)
  have hS (n) : IsClosed (S n) := isClosed_Ici.prod isClosed_singleton
  have hhit (n) :=
    hX.2.2.1.adapted.isStoppingTime_hittingAfter_of_isClosed hX.2.1 (hS n) (0 : ℝ≥0)
  have hE : fixation X = ⋃ (n : ℕ) (m : ℕ), {ω | hittingAfter X (S n) 0 ω ≤ (m : ℝ≥0)} := by
    ext ω; simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨t, hy, hx⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      obtain ⟨m, hm⟩ := exists_nat_gt t
      refine
        ⟨n, m,
          (hittingAfter_le_of_mem (show (0 : ℝ≥0) ≤ t from bot_le)
                (show X t ω ∈ S n from ⟨hn.le, hy⟩)).trans
            ?_⟩
      exact_mod_cast hm.le
    · rintro ⟨n, m, hh⟩
      obtain ⟨t, _, h⟩ := (hittingAfter_le_iff_of_isClosed (hX.2.1 ω) (hS n)).mp hh
      exact ⟨t, h.2, lt_of_lt_of_le (show 0 < loBox n by unfold loBox; positivity) h.1⟩
  rw [hE]; exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun m => ℱ.le _ _ (hhit n m)

/-! ### Upper and lower comparisons for the fixation event -/

private noncomputable def testPay (a b c d : ℝ) (ψ : ℝ → ℝ) (e A L : ℝ) (q : ℝ × ℝ) :=
  e * approxF a b c d ψ q + L * lyap A q

private lemma lyap_smooth (A : ℝ) : ContDiffOn ℝ 2 (lyap A) {q | 0 < size q} := by
  unfold lyap profile het freq size
  fun_prop (disch := exact fun q (hq : 0 < q.1 + q.2) => hq.ne')

private lemma pay_smooth {β γ M a b c d e A L : ℝ} {ψ : ℝ → ℝ} (hψ : IsSizeFactor β γ M d ψ) :
    ContDiffOn ℝ 2 (testPay a b c d ψ e A L) {q | 0 < size q} :=
  (contDiffOn_const.mul (approx_smooth hψ a b c)).add (contDiffOn_const.mul (lyap_smooth A))

private lemma gen_scale {β γ M a b c d : ℝ} (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (r : ℝ) :
    generator β γ M a b c d (fun q => r * f q) q = r * generator β γ M a b c d f q := by
  simp only [generator, deriv_const_mul_field]; ring

private lemma test_lower {β γ M a b c d e A L : ℝ} {ψ : ℝ → ℝ} (hψ : IsSizeFactor β γ M d ψ)
    (hA : 0 < A) (hL : 0 < L) (he : |e| ≤ 1) :
    ∃ B ≥ 1, ∀ q ∈ admissible, -B ≤ testPay a b c d ψ e A L q := by
  let k := 1 / coexistenceFrequency a b c d
  let s := 1 - d / b
  let J := |s| * (1 + |k|)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  obtain ⟨R, hR⟩ :=
    eventually_atTop.mp
      (((hψ.isEquivalent_log.isBigO.trans_isLittleO Real.isLittleO_log_id_atTop).const_mul_left
            J).bound
        hL)
  obtain ⟨C, hC, hval⟩ := value_bound hψ
  let D := J * (C * (1 + |R|))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hψB (z : ℝ) (hz : 0 < z) : J * |ψ z| ≤ D + L * z := by
    rcases le_total R z with hh | hh
    · have h := hR z hh
      simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hJ, id_eq, abs_of_pos hz] at h
      linarith only [h, hD]
    · have h := mul_le_mul_of_nonneg_left (hval z hz) hJ
      apply h.trans; apply le_add_of_le_of_nonneg _ (mul_pos hL hz).le
      dsimp [D]; gcongr; exact hh.trans (le_abs_self _)
  refine ⟨1 + D, by linarith, fun q hq => ?_⟩
  let p := freq q; let z := size q; let v := p * (1 - p)
  have hp : p ∈ Icc (0 : ℝ) 1 := (coords hq).1
  have hz : 0 < z := hq.2.2
  have hv : 0 ≤ v := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  have hv₁ : v ≤ 1 := by dsimp [v, p]; nlinarith [sq_nonneg (freq q), hp.2]
  have hfac : |1 - p * k| ≤ 1 + |k| := by
    apply (abs_sub _ _).trans
    rw [abs_one, abs_mul, abs_of_nonneg hp.1]
    nlinarith [mul_le_mul_of_nonneg_right hp.2 (abs_nonneg k)]
  have hc : |e * ((1 - p * k) * s * ψ z)| ≤ D + L * z := by
    simp only [abs_mul]
    calc
      _ ≤ 1 * ((1 + |k|) * |s| * |ψ z|) := by gcongr
      _ = J * |ψ z| := by dsimp [J]; ring
      _ ≤ _ := hψB z hz
  have hlin := mul_le_mul_of_nonneg_left (abs_le.mp hc).1 hv
  have ep : -1 ≤ e * p := by nlinarith [mul_le_mul_of_nonneg_right (abs_le.mp he).1 hp.1, hp.2]
  change
    -(1 + D) ≤
      e * (p + v * (1 - p / coexistenceFrequency a b c d) * s * ψ z) + L * (v * (A + z))
  rw [div_eq_mul_one_div p]
  change -(1 + D) ≤ e * (p + v * (1 - p * k) * s * ψ z) + L * (v * (A + z))
  nlinarith only [hlin, ep, mul_le_mul_of_nonneg_right hv₁ hD,
    mul_nonneg (mul_nonneg hL.le hv) hA.le]

-- Apply Fatou to both signs of the payoff plus the nonnegative Lyapunov correction.
private theorem game_comparison {β γ M a b c d A L A' : ℝ} {ψ : ℝ → ℝ} (hγ : 0 ≤ γ) (hM : 0 < M)
    (ha : 0 < a) (hb : 0 < b) (hA : 0 < A) (hL : 0 < L) (hA' : 0 < A')
    (hψ : IsSizeFactor β γ M d ψ)
    (hesc : ∀ q ∈ interiorQ, generator β γ M a b c d (escape A') q ≤ -1)
    (hres :
      ∀ q ∈ admissible,
        |generator β γ M a b c d (approxF a b c d ψ) q| ≤
          -(L * generator β γ M a b c d (lyap A) q))
    (hX : IsSolution β γ M a b c d ℱ μ X) {q₀ : ℝ × ℝ} (hinit : ∀ᵐ ω ∂μ, X 0 ω = q₀)
    (hq₀ : q₀ ∈ interiorQ) : |μ.real (fixation X) - approxF a b c d ψ q₀| ≤ L * lyap A q₀ := by
  classical
  have hstay := mutant_stays_absent hγ hM ha hb hX hinit
  obtain ⟨τ, ht, hT, hK, hexit⟩ := exhaustion_exit hX hinit hq₀ hA' hesc
  have hsub : interiorQ ⊆ admissible := fun q hq => ⟨hq.1.le, hq.2.le, (posCoords hq).2.1⟩
  let S := fixation X
  have hS : MeasurableSet S := fixation_meas hX
  have hopen : IsOpen {q | 0 < size q} := isOpen_lt continuous_const (by unfold size; fun_prop)
  have bound (e : ℝ) (he : |e| ≤ 1) : e * μ.real S ≤ e * approxF a b c d ψ q₀ + L * lyap A q₀ := by
    let f := testPay a b c d ψ e A L
    have hc : ContDiffOn ℝ 2 f {q | 0 < size q} := pay_smooth hψ
    have hsg (q : ℝ × ℝ) (hq : q ∈ interiorQ) : generator β γ M a b c d f q ≤ 0 := by
      have hm := hopen.mem_nhds (posCoords hq).2.1
      have cF := ((approx_smooth hψ a b c) q (posCoords hq).2.1).contDiffAt hm
      have cU := ((lyap_smooth A) q (posCoords hq).2.1).contDiffAt hm
      change
        generator β γ M a b c d (fun q => e * approxF a b c d ψ q + L * lyap A q) (q.1, q.2) ≤ 0
      rw [gen_add_scaled L (contDiffAt_const.mul cF) cU, gen_scale]
      have hcap (x : ℝ) : e * x ≤ |x| :=
        (le_abs_self _).trans <| by
          rw [abs_mul]
          simpa using mul_le_mul_of_nonneg_right he (abs_nonneg x)
      have hle := (hcap _).trans (hres q (hsub hq))
      change
        e * generator β γ M a b c d (approxF a b c d ψ) q +
            L * generator β γ M a b c d (lyap A) q ≤
          0
      linarith only [hle]
    have hI (n : ℕ) :
      Integrable (fun ω => f (X (τ n ω) ω)) μ ∧ ∫ ω, f (X (τ n ω) ω) ∂μ ≤ f q₀ := by
      obtain ⟨K, hcK, hKU, hp⟩ := hK n
      exact
        local_stopped_comparison hX hcK hopen (fun q hq => (posCoords (hKU hq)).2.1) hc hinit
          (ht n) (hT n) hp (fun q hq => hsg q (hKU hq))
    obtain ⟨B, _, hB⟩ := test_lower (a := a) (b := b) (c := c) hψ hA hL he
    have hlow (n : ℕ) : ∀ᵐ ω ∂μ, -B ≤ f (X (τ n ω) ω) := by
      obtain ⟨K, _, hKU, hp⟩ := hK n
      exact hp.mono fun ω hω => hB _ (hsub (hKU (hω _ le_rfl)))
    let Z := fun ω => e * S.indicator (fun _ => (1 : ℝ)) ω
    have hiZ : Integrable Z μ := ((integrable_const (1 : ℝ)).indicator hS).const_mul e
    have hlim : ∀ᵐ ω ∂μ, Tendsto (fun n => f (X (τ n ω) ω)) atTop (𝓝 (Z ω)) := by
      filter_upwards [hexit, hstay] with ω hω stay
      obtain ⟨t, hτ, hz, haxis, hbefore⟩ := hω
      have hc' :=
        (hc.continuousOn.continuousAt (hopen.mem_nhds hz)).tendsto.comp
          (((hX.2.1 ω).tendsto t).comp hτ)
      suffices heq : f (X t ω) = Z ω by rw [← heq]; exact hc'
      rcases haxis with hx | hy
      · have hnot : ω ∉ S := by
          rintro ⟨s, hs, hpos⟩
          rcases lt_or_ge s t with hst | hst
          · exact (hbefore s hst).2.ne' hs
          · exact hpos.ne' (stay _ _ hst hx)
        have hp : freq (X t ω) = 0 := by simp [freq, hx]
        simp [f, testPay, approxF, weakSelectionApprox, lyap, profile, het, Z,
          Set.indicator_of_notMem hnot, hp]
      · have hx : 0 < (X t ω).1 := by simpa [size, hy] using hz
        have hyes : ω ∈ S := ⟨t, hy, hx⟩
        have hp : freq (X t ω) = 1 := by simp [freq, hy, hx.ne']
        simp [f, testPay, approxF, weakSelectionApprox, lyap, profile, het, Z,
          Set.indicator_of_mem hyes, hp]
    have hbd := expectation_lower_limit (fun n => (hI n).1) hlow (fun n => (hI n).2) hiZ hlim
    have hInt : (∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂μ) = μ.real S :=
      integral_indicator_one hS
    simpa only [Z, integral_const_mul, hInt, f, testPay] using hbd
  have h₁ := bound 1 (by norm_num); have h₂ := bound (-1) (by norm_num)
  change |μ.real S - approxF a b c d ψ q₀| ≤ _
  exact abs_le.mpr ⟨by linarith only [h₂], by linarith only [h₁]⟩

/-- **Weak-selection fixation probability in a competitive Lotka–Volterra diffusion**
(Czuppon and Traulsen 2018, Theorem 1, with Eqs. (9) and (10) and the boundary behaviours of
`ψ` of their Appendix E).

Let the birth rate `β`, the death rate `γ`, the system size `M` and the inverse competition
strength `d` satisfy `0 ≤ γ < β`, `M > 0` and `d > 0`. Then:

1. there is a size factor `ψ` (`IsSizeFactor β γ M d ψ`): a function that is `C²` on
   `(0, ∞)`, solves their Eq. (10)
   `0 = z + 1 / M + z ((β - γ) d - z) ψ'(z) - 3 / (z M) ((β + γ) d + z) ψ(z)`
   `    + z / (2 M) ((β + γ) d + z) ψ''(z)` for `z > 0`,
   tends to `0` as `z → 0⁺` and is asymptotically equivalent to `log z` as `z → ∞`;
2. for every such `ψ`, the fixation probability has the first-order expansion below.

The expansion. Let `a, b, c : ι → ℝ` be positive inverse competition strengths along a filter
`l` on a type `ι`, and write `s = 1 - d / b` and `p* = coexistenceFrequency a b c d`. Suppose
that the four quantities of their conditions (i)–(iv), `s ^ 2`, `s (2 - d / c - d / b)`,
`s (1 + d / a - 2 d / b)` and `s (1 / p* - 2)`, are negligible in the sense of the remainder:
`s ≠ 0` eventually along `l`, `s → 0` along `l`, and the last three are `O(s ^ 2)` along `l`.
Let `p ∈ [0, 1]` and `z > 0`. For every type `Ω` with a σ-algebra, every family of filtrations
`ℱ i` and probability measures `μ i` on it, and every family of processes `X i` such that
each `X i` solves the martingale problem for the competitive Lotka–Volterra diffusion with
parameters `β, γ, M, a i, b i, c i, d` with respect to `ℱ i` and `μ i`
(`IsSolution`, their Eq. (4)) and starts `μ i`-almost surely at `(p z, (1 - p) z)` (mutant
and resident densities), the probability under `μ i` of the event `fixation (X i)` (at some
time the resident density is `0` while the mutant density is positive, their Definition 1)
satisfies

`P_i(fixation) = p + p (1 - p) (1 - p / p*) (1 - d / b) ψ(z) + O(s ^ 2)` along `l`,

where the main part is `weakSelectionApprox (a i) (b i) (c i) d ψ p z` (their Eq. (9)).

Czuppon and Traulsen state the conditions as `≪ 1`, and their proof (Appendix D) drops each of
these products with the terms of second order; `O(s ^ 2)`, the order of the remainder, is the
reading here. The parameters `β, γ, M, d` are fixed along `l`. -/
theorem fixationProb_weakSelection {β γ M d : ℝ} (hγ : 0 ≤ γ) (hγβ : γ < β)
    (hM : 0 < M) (hd : 0 < d) :
    (∃ ψ, IsSizeFactor β γ M d ψ) ∧
    ∀ ψ, IsSizeFactor β γ M d ψ →
    ∀ (ι : Type) (l : Filter ι) (a b c : ι → ℝ), (∀ i, 0 < a i ∧ 0 < b i ∧ 0 < c i) →
      (∀ᶠ i in l, 1 - d / b i ≠ 0) →
      Tendsto (fun i => 1 - d / b i) l (𝓝 0) →
      ((fun i => (1 - d / b i) * (2 - d / c i - d / b i)) =O[l]
        fun i => (1 - d / b i) ^ 2) →
      ((fun i => (1 - d / b i) * (1 + d / a i - 2 * d / b i)) =O[l]
        fun i => (1 - d / b i) ^ 2) →
      ((fun i => (1 - d / b i) * (1 / coexistenceFrequency (a i) (b i) (c i) d - 2)) =O[l]
        fun i => (1 - d / b i) ^ 2) →
      ∀ p ∈ Icc (0 : ℝ) 1, ∀ z : ℝ, 0 < z →
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ℱ : ι → Filtration ℝ≥0 mΩ)
        (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (X : ι → ℝ≥0 → Ω → ℝ × ℝ),
        (∀ i, IsSolution β γ M (a i) (b i) (c i) d (ℱ i) (μ i) (X i)) →
        (∀ i, ∀ᵐ ω ∂(μ i), X i 0 ω = (p * z, (1 - p) * z)) →
        (fun i => (μ i).real (fixation (X i)) -
            weakSelectionApprox (a i) (b i) (c i) d ψ p z) =O[l]
          fun i => (1 - d / b i) ^ 2 := by
  refine ⟨sizeFactor_exists hγ hγβ hM hd, ?_⟩
  intro ψ hψ ι l a b c hpos hne ht h₁ h₂ h₃ p hp z hz Ω mΩ ℱ μ hprob X hX hinit
  obtain ⟨C, hC, hr⟩ := quadratic_residual hγ hγβ hM hd hψ hpos hne ht h₁ h₂ h₃
  obtain ⟨A, hA, B, hB, hu⟩ := eventual_quadratic_barrier hγ hγβ hM hd hne ht h₁ h₂
  obtain ⟨A', hA', hesc⟩ := eventual_escape hγ hγβ hM hd hne ht h₁ h₂
  let Q := (p * z, (1 - p) * z)
  have hq : size Q = z := by dsimp [size, Q]; ring
  have hfreq : freq Q = p := by change (p * z) / size Q = p; rw [hq]; field_simp
  refine IsBigO.of_bound ((C / B) * (p * (1 - p)) * (A + z)) ?_
  filter_upwards [hr, hu, hesc, hne] with i hir hiu hie hs
  let L := (C / B) * (1 - d / b i) ^ 2
  have hL : 0 < L := by dsimp [L]; positivity
  have hres (q : ℝ × ℝ) (had : q ∈ admissible) :
    |generator β γ M (a i) (b i) (c i) d (approxF (a i) (b i) (c i) d ψ) q| ≤
      -(L * generator β γ M (a i) (b i) (c i) d (lyap A) q) := by
    obtain ⟨hP, hQ⟩ := coords had
    have r := hir _ hP _ had.2.2; have u := hiu _ hP _ had.2.2; rw [hQ] at r u
    apply r.trans
    have aux := mul_le_mul_of_nonneg_left u hL.le
    apply (le_of_eq_of_le _ (neg_le_neg aux))
    dsimp [L]; field_simp [hB.ne']
  have hval : |(μ i).real (fixation (X i)) - approxF (a i) (b i) (c i) d ψ Q| ≤ L * lyap A Q := by
    rcases eq_or_lt_of_le hp.1 with h₀ | h₀
    · have H := mutant_stays_absent hγ hM (hpos i).1 (hpos i).2.1 (hX i) (hinit i)
      have he : fixation (X i) =ᵐ[μ i] ∅ := by
        filter_upwards [H, hinit i] with ω hω hinitω
        simp only [mem_empty_iff_false, iff_false]; rintro ⟨t, _, ht⟩
        exact ht.ne' (hω 0 t bot_le (by simp [hinitω, ← h₀]))
      have hfix := measureReal_congr he
      simp only [measureReal_empty] at hfix
      simp [approxF, weakSelectionApprox, hfreq, lyap, profile, het, hfix, ← h₀]
    · rcases eq_or_lt_of_le hp.2 with h₁' | h₁'
      · have hfix := fixation_one (μ := μ i) (X := X i) hz (h₁' ▸ hinit i)
        simp [approxF, weakSelectionApprox, hfreq, lyap, profile, het, hfix, h₁']
      · exact
          game_comparison hγ hM (hpos i).1 (hpos i).2.1 hA hL hA' hψ hie hres (hX i) (hinit i)
            ⟨mul_pos h₀ hz, mul_pos (sub_pos.mpr h₁') hz⟩
  change
    ‖(μ i).real (fixation (X i)) - weakSelectionApprox (a i) (b i) (c i) d ψ p z‖ ≤
      _ * ‖(1 - d / b i) ^ 2‖
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (1 - d / b i))]
  simp only [approxF, hfreq, hq, lyap, profile, het] at hval
  exact hval.trans_eq (by dsimp [L]; ring)

end WantedExt.Biology.PopulationGenetics.Diffusion.CompetitiveLotkaVolterraWanted
