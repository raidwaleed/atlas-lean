/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.FieldSimp
import MathlibExt.Analysis.ODE.ExponentialGrowth
import PhyslibExt.EarthScience.ElasticSeismicWaves
import PhyslibExt.Mechanics.ModalResponse

/-!
# Love waves in a layer over a half-space

For the real depth profiles of a horizontally polarised shear wave, decay fixes the
logarithmic derivative at the interface. Matching to a free-surface cosine then gives
`love_surface_wave_dispersion_theorem`. Subtracting the principal arctangent of the
impedance ratio from the layer phase turns the root count into a monotone level count.
-/

set_option autoImplicit false

open Filter Set Real Topology
open MathlibExt.Analysis.ODE.ExponentialGrowth PhyslibExt.Mechanics.ModalResponse

namespace WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted

noncomputable section

/-- Real depth profiles `U₁, U₂` for a horizontally polarised shear wave with positive
wavenumber `k` and positive angular frequency `ω`. Index 1 denotes the layer of thickness
`H` and index 2 the half-space below it; `ρ₁, ρ₂` are densities and `μ₁, μ₂` shear moduli.
The functions are `C²` on `ℝ` and solve `μ U'' = (μ k² - ρ ω²) U` on `[0,H]` and `[H,∞)`
respectively. The layer profile is nonzero somewhere in `[0,H]` and has zero derivative at
the surface. At `H` the values of `U` and `μ U'` agree; `U₂` tends to zero at depth.
Lean's `deriv` returns zero where its argument is not differentiable. The `C²` conditions
ensure that both derivatives used here exist, so that default never applies. -/
@[expose] public def IsLoveWave (ρ₁ μ₁ ρ₂ μ₂ H k ω : ℝ) (U₁ U₂ : ℝ → ℝ) : Prop :=
  0 < k ∧ 0 < ω ∧ ContDiff ℝ 2 U₁ ∧ ContDiff ℝ 2 U₂ ∧
  (∀ z ∈ Icc 0 H, μ₁ * deriv (deriv U₁) z = (μ₁ * k ^ 2 - ρ₁ * ω ^ 2) * U₁ z) ∧
  (∀ z ∈ Ici H, μ₂ * deriv (deriv U₂) z = (μ₂ * k ^ 2 - ρ₂ * ω ^ 2) * U₂ z) ∧
  deriv U₁ 0 = 0 ∧ U₁ H = U₂ H ∧ μ₁ * deriv U₁ H = μ₂ * deriv U₂ H ∧
  Tendsto U₂ atTop (nhds 0) ∧ ∃ z ∈ Icc 0 H, U₁ z ≠ 0

/-- The Love-wave equation $\tan(\omega H\eta_1) = \mu_2\eta_2/(\mu_1\eta_1)$, where
$\eta_1 = \sqrt{1/\beta_1^2 - 1/c^2}$ and $\eta_2 = \sqrt{1/c^2 - 1/\beta_2^2}$.
The layer of thickness `H` has shear modulus `μ₁` and shear speed `β₁`; the underlying
half-space has shear modulus `μ₂` and shear speed `β₂`. The angular frequency is `ω` and
the phase speed is `c`.

This predicate imposes no bounds on its real arguments. In Lean, `Real.sqrt` returns zero
on nonpositive inputs, division by zero gives zero, and `Real.tan` is zero at its poles
(where cosine vanishes). Thus if $1/\beta_1^2 - 1/c^2 \le 0$, in particular at $c = \beta_1$,
then $\eta_1 = 0$ and both sides are zero. The predicate therefore holds even in such cases.
The theorem uses it as a physical dispersion relation only for `β₁ < c < β₂`. -/
@[expose] public def loveDispersion (μ₁ μ₂ β₁ β₂ H ω c : ℝ) : Prop :=
  Real.tan (ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2)) =
    μ₂ * Real.sqrt (1 / c ^ 2 - 1 / β₂ ^ 2) / (μ₁ * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2))

private def η (a b : ℝ) := √(1 / a ^ 2 - 1 / b ^ 2)

variable {a b c d H ω k μ ν ρ σ : ℝ} {u v : ℝ → ℝ}

private lemma invSq_lt (ha : 0 < a) (hab : a < b) : 1 / b ^ 2 < 1 / a ^ 2 :=
  one_div_lt_one_div_of_lt (by positivity) ((sq_lt_sq₀ ha.le (ha.trans hab).le).mpr hab)

private lemma η_pos (ha : 0 < a) (hab : a < b) : 0 < η a b :=
  sqrt_pos.mpr (by linarith only [invSq_lt ha hab])

/-! ## Depth equations and decay -/

-- Unlike the global modal-coordinate problem, the ODE need hold only on the physical
-- interval. Compare two phase trajectories from either endpoint, retaining both traces.
private lemma profile_unique {q : ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (eu : ∀ z ∈ Icc a b, deriv (deriv u) z = q * u z)
    (ev : ∀ z ∈ Icc a b, deriv (deriv v) z = q * v z)
    (h : (u a = v a ∧ deriv u a = deriv v a) ∨ (u b = v b ∧ deriv u b = deriv v b)) :
    ∀ z ∈ Icc a b, u z = v z ∧ deriv u z = deriv v z := by
  let A := (ContinuousLinearMap.snd ℝ ℝ ℝ).prod (q • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let state := fun (w : ℝ → ℝ) z => (w z, deriv w z)
  have traj (w : ℝ → ℝ) (hw : ContDiff ℝ 2 w)
      (e : ∀ z ∈ Icc a b, deriv (deriv w) z = q * w z) (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivAt (state w) (A (state w z)) z := by
    have hw' := hw.differentiable (by norm_num) z
    have hw'' := hw.differentiable_deriv_two z
    exact (hw'.hasDerivAt.prodMk hw''.hasDerivAt).congr_deriv (by simp [A, state, e z hz])
  have du := traj u hu eu
  have dv := traj v hv ev
  have cu : ContinuousOn (state u) (Icc a b) :=
    fun z hz => (du z hz).continuousAt.continuousWithinAt
  have cv : ContinuousOn (state v) (Icc a b) :=
    fun z hz => (dv z hz).continuousAt.continuousWithinAt
  have eq : EqOn (state u) (state v) (Icc a b) := by
    rcases h with h | h
    · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => A) (s := fun _ => univ)
        (fun _ _ => A.lipschitzWith.lipschitzOnWith) cu
        (fun z hz => (du z (Ico_subset_Icc_self hz)).hasDerivWithinAt) (fun _ _ => trivial) cv
        (fun z hz => (dv z (Ico_subset_Icc_self hz)).hasDerivWithinAt) (fun _ _ => trivial)
        (Prod.ext h.1 h.2)
    · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => A) (s := fun _ => univ)
        (fun _ _ => A.lipschitzWith.lipschitzOnWith) cu
        (fun z hz => (du z (Ioc_subset_Icc_self hz)).hasDerivWithinAt) (fun _ _ => trivial) cv
        (fun z hz => (dv z (Ioc_subset_Icc_self hz)).hasDerivWithinAt) (fun _ _ => trivial)
        (Prod.ext h.1 h.2)
  exact fun _ hz => Prod.ext_iff.mp (eq hz)

-- The conserved energy vanishes: on every unit interval far down the half-space
-- the mean value theorem supplies a point where the derivative tends to zero.
private lemma decay_energy {q : ℝ} (hv : ContDiff ℝ 2 v)
    (e : ∀ z ∈ Ici H, deriv (deriv v) z = q * v z) (hlim : Tendsto v atTop (𝓝 0)) :
    deriv v H ^ 2 = q * v H ^ 2 := by
  let E := fun z => deriv v z ^ 2 - q * v z ^ 2
  have dv := hv.differentiable (by norm_num)
  have ddv := hv.differentiable_deriv_two
  have dE (z : ℝ) (hz : H ≤ z) : HasDerivAt E 0 z := by
    refine (((ddv z).hasDerivAt.pow 2).sub (((dv z).hasDerivAt.pow 2).const_mul q)).congr_deriv ?_
    rw [e z hz]
    ring
  have constE (z : ℝ) (hz : H < z) : E z = E H := by
    have hE : Differentiable ℝ E := by unfold E; fun_prop
    obtain ⟨x, hx, he⟩ := exists_deriv_eq_slope E hz hE.continuous.continuousOn hE.differentiableOn
    rw [(dE x hx.1.le).deriv, eq_comm, div_eq_zero_iff] at he
    rcases he with he | he <;> linarith only [he, hz]
  choose p hp hs using fun x : ℝ => exists_deriv_eq_slope v (show x < x + 1 by linarith)
    hv.continuous.continuousOn dv.differentiableOn
  have tp : Tendsto p atTop atTop := tendsto_atTop_mono (fun x => (hp x).1.le) tendsto_id
  have ts : Tendsto (fun x => deriv v (p x)) atTop (𝓝 0) := by
    simp only [add_sub_cancel_left, div_one] at hs
    simp_rw [hs]
    simpa using (hlim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hlim
  have tE : Tendsto (fun x => E (p x)) atTop (𝓝 0) := by
    simpa [E, Function.comp_def] using (ts.pow 2).sub (((hlim.comp tp).pow 2).const_mul q)
  have hzero : E H = 0 := tendsto_nhds_unique tendsto_const_nhds
    (tE.congr' (tp.eventually (eventually_gt_atTop H) |>.mono fun _ hz => constE _ hz))
  unfold E at hzero
  linarith only [hzero]

private lemma exp_profile (A r H : ℝ) :
    let f := fun z => A * exp (r * (z - H))
    ContDiff ℝ 2 f ∧ (∀ z, deriv (deriv f) z = r ^ 2 * f z) ∧
      f H = A ∧ deriv f H = r * A := by
  intro f
  have df (z : ℝ) : HasDerivAt f (r * f z) z := by
    have h := (expGrowthPath_hasDerivAt A r (z - H)).comp z
      ((hasDerivAt_id' z).sub (hasDerivAt_const z H))
    simpa [f, Function.comp_def, expGrowthPath] using h
  have d : deriv f = fun z => r * f z := funext fun z => (df z).deriv
  have hH : f H = A := by simp [f]
  refine ⟨by unfold f; fun_prop, fun z => ?_, hH, by simp only [d, hH]⟩
  rw [d, ((df z).const_mul r).deriv, sq, mul_assoc]

private lemma exp_decay (A H : ℝ) (hr : 0 < a) :
    Tendsto (fun z => A * exp (-(a * (z - H)))) atTop (𝓝 0) := by
  have t : Tendsto (fun z : ℝ => z - H) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-H) tendsto_id
  simpa [Function.comp_def] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (t.const_mul_atTop hr)).const_mul A

private lemma decay_rate {q : ℝ} (hv : ContDiff ℝ 2 v)
    (e : ∀ z ∈ Ici H, deriv (deriv v) z = q * v z) (hlim : Tendsto v atTop (𝓝 0))
    (hne : v H ≠ 0) (he : deriv v H ^ 2 = q * v H ^ 2) :
    ∃ r : ℝ, 0 < r ∧ q = r ^ 2 ∧ deriv v H = -r * v H ∧
      ∀ z ∈ Ici H, v z = v H * exp (-(r * (z - H))) := by
  let r := deriv v H / v H
  have hr : r ^ 2 = q := by
    unfold r
    rw [div_pow, he, mul_div_cancel_right₀ _ (pow_ne_zero 2 hne)]
  have dr : r * v H = deriv v H := div_mul_cancel₀ _ hne
  obtain ⟨hc, hd, h₀, h₁⟩ := exp_profile (v H) r H
  have eq (z : ℝ) (hz : H ≤ z) : v z = v H * exp (r * (z - H)) := by
    exact (profile_unique hv hc (fun x hx => e x hx.1) (fun x _ => hr ▸ hd x)
      (.inl ⟨h₀.symm, (h₁.trans dr).symm⟩) z (right_mem_Icc.mpr hz)).1
  have neg : r < 0 := by
    by_contra! h
    have hle : |v H| ≤ |(0 : ℝ)| := by
      apply ge_of_tendsto hlim.abs
      filter_upwards [eventually_ge_atTop H] with z hz
      rw [eq z hz, abs_mul, abs_of_pos (exp_pos _)]
      exact le_mul_of_one_le_right (abs_nonneg _)
        (one_le_exp_iff.mpr (mul_nonneg h (by linarith only [hz])))
    exact (abs_pos.mpr hne).not_ge (by simpa using hle)
  refine ⟨-r, neg_pos.mpr neg, ?_, ?_, ?_⟩
  · rw [neg_sq, hr]
  · rw [neg_neg, dr]
  · intro z hz
    rw [neg_mul, neg_neg, eq z hz]

-- A free surface and a negative product of displacement and derivative at H force
-- an oscillatory layer: otherwise u u' would be nondecreasing from zero.
private lemma layer_neg {q : ℝ} (hH : 0 < H) (hu : ContDiff ℝ 2 u)
    (e : ∀ z ∈ Icc 0 H, deriv (deriv u) z = q * u z) (h₀ : deriv u 0 = 0)
    (h : u H * deriv u H < 0) : q < 0 := by
  by_contra! hq
  have du := hu.differentiable (by norm_num)
  have ddu := hu.differentiable_deriv_two
  have mono : MonotoneOn (fun x => u x * deriv u x) (Icc 0 H) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (du.continuous.mul ddu.continuous).continuousOn (du.mul ddu).differentiableOn ?_
    intro x hx
    change 0 ≤ deriv (u * deriv u) x
    rw [((du x).hasDerivAt.mul (ddu x).hasDerivAt).deriv, e x (interior_subset hx)]
    nlinarith only [sq_nonneg (deriv u x), mul_nonneg hq (sq_nonneg (u x))]
  have hle := mono (left_mem_Icc.mpr hH.le) (right_mem_Icc.mpr hH.le) hH.le
  exact h.not_ge (by simpa [h₀] using hle)

private lemma cosine_profile (A : ℝ) (ha : 0 < a) :
    let f := fun z => A * cos (a * z)
    ContDiff ℝ 2 f ∧ (∀ z, deriv (deriv f) z = -(a ^ 2) * f z) ∧
      f 0 = A ∧ deriv f 0 = 0 ∧ ∀ z, deriv f z = A * (-a * sin (a * z)) := by
  intro f
  have hf : modalCoordinate (a ^ 2) A 0 = f := by
    funext z
    simp [modalCoordinate_of_pos (pow_pos ha 2), sqrt_sq ha.le, f]
  have sol := modalCoordinate_solves (sq_nonneg a) A 0
  rw [hf] at sol
  refine ⟨sol.1, fun z => ?_, sol.2.2.1, sol.2.2.2, fun z => ?_⟩
  · linarith only [sol.2.1 z]
  · have hd : HasDerivAt (fun z => cos (a * z)) (-a * sin (a * z)) z := by
      simpa using EarthScience.hasDerivAt_planeWave_space (k := a) (ω := 0) (t := 0) (x := z)
    exact (hd.const_mul A).deriv

private def coeff (a c ω : ℝ) := ω ^ 2 * (1 / c ^ 2 - 1 / a ^ 2)

private lemma reduced_eq (hρ : 0 < ρ) (hμ : 0 < μ) (hω : 0 < ω) (X Y : ℝ) :
    μ * X = (μ * k ^ 2 - ρ * ω ^ 2) * Y ↔ X = coeff (√(μ / ρ)) (ω / k) ω * Y := by
  have h : μ * coeff (√(μ / ρ)) (ω / k) ω = μ * k ^ 2 - ρ * ω ^ 2 := by
    unfold coeff
    rw [EarthScience.elastic_s_wave_speed_sq hρ hμ.le]
    field_simp
  rw [← h, mul_assoc, mul_right_inj' hμ.ne']

private lemma coeff_sq (ha : 0 < a) (hab : a < b) (ω : ℝ) :
    coeff b a ω = (ω * η a b) ^ 2 ∧ coeff a b ω = -((ω * η a b) ^ 2) := by
  unfold η coeff
  rw [mul_pow, sq_sqrt (sqrt_pos.mp (η_pos ha hab)).le]
  exact ⟨rfl, by ring⟩

-- The two directions also rule out the spurious pole case of totalised division.
private lemma traction_iff {A x y t : ℝ} (hμ : 0 < μ) (hν : 0 < ν) (hω : 0 < ω)
    (hx : 0 < x) (hy : 0 < y) (hA : A ≠ 0) :
    μ * (A * (-(ω * x) * sin t)) = ν * (-(ω * y) * (A * cos t)) ↔
      tan t = ν * y / (μ * x) := by
  rw [tan_eq_sin_div_cos]
  by_cases h : cos t = 0
  · have hs : sin t ≠ 0 := fun hz => by
      have ht := sin_sq_add_cos_sq t
      simp [h, hz] at ht
    simp [h, hs, hA, hμ.ne', hω.ne', hx.ne', (by positivity : 0 < ν * y / (μ * x)).ne]
  rw [div_eq_div_iff h (by positivity)]
  constructor
  · intro e
    apply mul_left_cancel₀ (mul_ne_zero hA hω.ne')
    linear_combination -e
  · intro e
    linear_combination -A * ω * e

private lemma wave_data (hρ : 0 < ρ) (hμ : 0 < μ) (hσ : 0 < σ) (hν : 0 < ν)
    (hH : 0 < H) (hw : IsLoveWave ρ μ σ ν H k ω u v) :
    let a := √(μ / ρ)
    let b := √(ν / σ)
    let c := ω / k
    c ∈ Ioo a b ∧ loveDispersion μ ν a b H ω c ∧ u 0 ≠ 0 ∧
      (∀ z ∈ Icc 0 H, u z = u 0 * cos (ω * η a c * z)) ∧
      ∀ z ∈ Ici H, v z = u 0 * cos (ω * η a c * H) * exp (-(ω * η c b * (z - H))) := by
  intro a b c
  obtain ⟨hk, hω, hu, hv, eu', ev', h₀, hval, hflux, hlim, z, hz, hn⟩ := hw
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hc : 0 < c := div_pos hω hk
  have eu (x : ℝ) (hx : x ∈ Icc 0 H) : deriv (deriv u) x = coeff a c ω * u x :=
    (reduced_eq hρ hμ hω _ _).mp (eu' x hx)
  have ev (x : ℝ) (hx : x ∈ Ici H) : deriv (deriv v) x = coeff b c ω * v x :=
    (reduced_eq hσ hν hω _ _).mp (ev' x hx)
  have he := decay_energy hv ev hlim
  have hne : v H ≠ 0 := by
    intro h
    have hd : deriv v H = 0 := by simpa [h] using he
    have hd' : deriv u H = 0 := by simpa [hd, hμ.ne'] using hflux
    apply hn
    exact (profile_unique (v := fun _ => 0) hu contDiff_const eu (by simp)
      (.inr ⟨hval.trans h, by simpa using hd'⟩) z hz).1
  obtain ⟨r, hr, er, dv, vv⟩ := decay_rate hv ev hlim hne he
  have neg : u H * deriv u H < 0 := by
    apply neg_of_mul_neg_right _ hμ.le
    rw [hval, ← mul_assoc, mul_comm μ, mul_assoc, hflux, dv]
    nlinarith only [mul_pos (mul_pos hν hr) (sq_pos_of_ne_zero hne)]
  have eq₁ := layer_neg hH hu eu h₀ neg
  have hac : a < c := by
    by_contra! h
    have hle : 1 / a ^ 2 ≤ 1 / c ^ 2 := h.eq_or_lt.elim (by intro e; rw [e])
      (fun ht => (invSq_lt hc ht).le)
    exact eq₁.not_ge (mul_nonneg (sq_nonneg _) (by linarith only [hle]))
  have hcb : c < b := by
    by_contra! h
    have hle : 1 / c ^ 2 ≤ 1 / b ^ 2 := h.eq_or_lt.elim (by intro e; rw [e])
      (fun ht => (invSq_lt hb ht).le)
    exact (er.symm ▸ sq_pos_of_pos hr : 0 < coeff b c ω).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hle]))
  have hx := η_pos ha hac
  have hy := η_pos hc hcb
  have hr' : r = ω * η c b := (sq_eq_sq₀ hr.le (mul_pos hω hy).le).mp
    (er.symm.trans (coeff_sq hc hcb ω).1)
  subst r
  obtain ⟨hf, ef, hf₀, df₀, df⟩ := cosine_profile (u 0) (mul_pos hω hx)
  rw [(coeff_sq ha hac ω).2] at eu
  have same := profile_unique hu hf eu (fun x _ => ef x) (.inl ⟨hf₀.symm, h₀.trans df₀.symm⟩)
  have hA : u 0 ≠ 0 := by
    intro h
    exact hn (by rw [(same z hz).1, h, zero_mul])
  have trace := same H (right_mem_Icc.mpr hH.le)
  have hV := hval.symm.trans trace.1
  refine ⟨⟨hac, hcb⟩, ?_, hA, fun x h => (same x h).1, fun x h => by rw [vv x h, hV]⟩
  rw [trace.2, df, dv, hV] at hflux
  have ht := (traction_iff hμ hν hω hx hy hA).mp hflux
  rw [mul_right_comm ω (η a c) H] at ht
  exact ht

private lemma wave_of_root (hρ : 0 < ρ) (hμ : 0 < μ) (hσ : 0 < σ) (hν : 0 < ν)
    (hH : 0 < H) (hk : 0 < k) (hω : 0 < ω) (hc : ω / k ∈ Ioo (√(μ / ρ)) (√(ν / σ)))
    (hd : loveDispersion μ ν (√(μ / ρ)) (√(ν / σ)) H ω (ω / k)) :
    ∃ u v, IsLoveWave ρ μ σ ν H k ω u v := by
  let x := η (√(μ / ρ)) (ω / k)
  let y := η (ω / k) (√(ν / σ))
  have ha : 0 < √(μ / ρ) := by positivity
  have hck := div_pos hω hk
  have hx : 0 < x := η_pos ha hc.1
  have hy : 0 < y := η_pos hck hc.2
  let u := fun z => 1 * cos (ω * x * z)
  let v := fun z => u H * exp (-(ω * y) * (z - H))
  obtain ⟨hu, eu, h₀, du₀, du⟩ := cosine_profile 1 (mul_pos hω hx)
  obtain ⟨hv, ev, hH', dv⟩ := exp_profile (u H) (-(ω * y)) H
  refine ⟨u, v, hk, hω, hu, hv, fun z _ => ?_, fun z _ => ?_, du₀, hH'.symm,
    ?_, ?_, 0, left_mem_Icc.mpr hH.le, h₀.trans_ne one_ne_zero⟩
  · rw [reduced_eq hρ hμ hω, (coeff_sq ha hc.1 ω).2]
    exact eu z
  · rw [reduced_eq hσ hν hω, (coeff_sq hck hc.2 ω).1]
    simpa only [neg_sq] using ev z
  · change μ * deriv (fun z => 1 * cos (ω * x * z)) H = ν * deriv v H
    rw [du, show deriv v H = _ from dv]
    apply (traction_iff hμ hν hω hx hy one_ne_zero).mpr
    rw [mul_right_comm ω x H]
    exact hd
  · simpa only [v, neg_mul] using exp_decay (u H) H (mul_pos hω hy)

/-! ## Counting the positive tangent branches -/

private def angle (μ ν a b c : ℝ) := arctan (ν * η c b / (μ * η a c))

private def phaseGap (μ ν a b H ω c : ℝ) := ω * H * η a c - angle μ ν a b c

private def cutoff (a b H : ℝ) (n : ℕ) := n * π / (H * η a b)

private lemma η_mono (ha : 0 < a) (hac : a < c) (hcd : c < d) : η a c < η a d :=
  sqrt_lt_sqrt (sqrt_pos.mp (η_pos ha hac)).le
    (by linarith only [invSq_lt (ha.trans hac) hcd])

private lemma angle_pos (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) (hc : c ∈ Ioo a b) :
    0 < angle μ ν a b c :=
  arctan_pos.mpr (div_pos (mul_pos hν (η_pos (ha.trans hc.1) hc.2)) (mul_pos hμ (η_pos ha hc.1)))

private lemma angle_anti (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) :
    AntitoneOn (angle μ ν a b) (Ioc a b) := by
  intro c hc d hd hcd
  apply arctan_mono
  have hs : 1 / d ^ 2 ≤ 1 / c ^ 2 := hcd.eq_or_lt.elim (by rintro rfl; exact le_rfl)
    (fun h => (invSq_lt (ha.trans hc.1) h).le)
  refine div_le_div₀ (mul_nonneg hν.le (sqrt_nonneg _)) ?_ (mul_pos hμ (η_pos ha hc.1)) ?_
  · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith only [hs])) hν.le
  · exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith only [hs])) hμ.le

private lemma gap_mono (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) (hH : 0 < H) (hω : 0 < ω) :
    StrictMonoOn (phaseGap μ ν a b H ω) (Ioc a b) := by
  intro c hc d hd hcd
  unfold phaseGap
  linarith only [mul_lt_mul_of_pos_left (η_mono ha hc.1 hcd) (mul_pos hω hH),
    angle_anti hμ hν ha hc hd hcd.le]

private lemma gap_right (μ ν a b H ω : ℝ) : phaseGap μ ν a b H ω b = ω * H * η a b := by
  simp [phaseGap, angle, η]

private lemma cutoff_lt (ha : 0 < a) (hab : a < b) (hH : 0 < H) (n : ℕ) :
    cutoff a b H n < ω ↔ n * π < ω * H * η a b := by
  rw [cutoff, div_lt_iff₀ (mul_pos hH (η_pos ha hab)), mul_assoc]

private lemma cutoff_nonneg (ha : 0 < a) (hab : a < b) (hH : 0 < H) (n : ℕ) :
    0 ≤ cutoff a b H n := div_nonneg (by positivity) (mul_pos hH (η_pos ha hab)).le

-- The gap is continuous up to b, not at the totalised denominator at a. Start the
-- intermediate value argument just to the right of a, below the angle at a fixed d.
private lemma level_exists (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (hH : 0 < H) (n : ℕ) (h : cutoff a b H n < ω) :
    ∃ c ∈ Ioo a b, phaseGap μ ν a b H ω c = n * π := by
  obtain ⟨d, had, hdb⟩ := exists_between hab
  have hlow : ∀ᶠ x in 𝓝[>] a, ω * H * η a x < angle μ ν a b d := by
    have hc : ContinuousAt (fun x => ω * H * η a x) a := by
      unfold η
      fun_prop (disch := positivity)
    apply (hc.continuousWithinAt (s := Ioi a)).tendsto.eventually_lt_const
    simpa [η] using angle_pos hμ hν ha (show d ∈ Ioo a b from ⟨had, hdb⟩)
  have hr : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  obtain ⟨x, hx, hax, hxd⟩ := (hlow.and (hr.and
    (eventually_lt_nhds had |>.filter_mono nhdsWithin_le_nhds))).exists
  have hxb := hxd.trans hdb
  have hneg : phaseGap μ ν a b H ω x < 0 := by
    unfold phaseGap
    linarith only [hx, angle_anti hμ hν ha ⟨hax, hxb.le⟩ ⟨had, hdb.le⟩ hxd.le]
  have hcont : ContinuousOn (phaseGap μ ν a b H ω) (Icc x b) := by
    intro y hy
    have hay : a < y := lt_of_lt_of_le hax hy.1
    have hy0 := ha.trans hay
    have hn := (mul_pos hμ (η_pos ha hay)).ne'
    apply ContinuousAt.continuousWithinAt
    unfold phaseGap angle η
    unfold η at hn
    fun_prop (disch := first | exact hn | positivity)
  have hhigh : n * π < phaseGap μ ν a b H ω b := by
    rw [gap_right]
    exact (cutoff_lt ha hab hH n).mp h
  obtain ⟨c, hc, he⟩ := intermediate_value_Ioo hxb.le hcont
    (show (n : ℝ) * π ∈ _ from ⟨hneg.trans_le (by positivity), hhigh⟩)
  exact ⟨c, ⟨lt_trans hax hc.1, hc.2⟩, he⟩

private lemma level_of_window (n : ℕ) (hd : loveDispersion μ ν a b H ω c)
    (hl : n * π < ω * H * η a c) (hr : ω * H * η a c < n * π + π / 2) :
    phaseGap μ ν a b H ω c = n * π := by
  have ht : tan (ω * H * η a c - n * π) = ν * η c b / (μ * η a c) := by
    rw [tan_sub_nat_mul_pi]
    exact hd
  have he := arctan_eq_of_tan_eq ht ⟨by linarith [pi_pos], by linarith⟩
  unfold phaseGap angle
  rw [he]
  ring

private lemma root_of_level (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) {n : ℕ}
    (hc : c ∈ Ioo a b) (he : phaseGap μ ν a b H ω c = n * π) :
    loveDispersion μ ν a b H ω c ∧ n * π < ω * H * η a c ∧
      ω * H * η a c < n * π + π / 2 := by
  have hpos := angle_pos hμ hν ha hc
  have hlt : angle μ ν a b c < π / 2 := arctan_lt_pi_div_two _
  unfold phaseGap at he
  refine ⟨?_, by linarith, by linarith⟩
  change tan (ω * H * η a c) = _
  rw [← tan_sub_nat_mul_pi _ n, show ω * H * η a c - n * π = angle μ ν a b c by linarith]
  exact tan_arctan _

private lemma level_of_root (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) (hH : 0 < H)
    (hω : 0 < ω) (hc : c ∈ Ioo a b) (hd : loveDispersion μ ν a b H ω c) :
    ∃ n : ℕ, phaseGap μ ν a b H ω c = n * π := by
  let t := ω * H * η a c
  have ht : 0 < t := mul_pos (mul_pos hω hH) (η_pos ha hc.1)
  have htan : 0 < tan t := by
    rw [show tan t = ν * η c b / (μ * η a c) from hd]
    exact arctan_pos.mp (angle_pos hμ hν ha hc)
  let n := ⌊t / π⌋₊
  have hl : n * π ≤ t := (le_div_iff₀ pi_pos).mp (Nat.floor_le (by positivity))
  have hu : t < (↑n + 1) * π := (div_lt_iff₀ pi_pos).mp (Nat.lt_floor_add_one _)
  refine ⟨n, level_of_window n hd (lt_of_le_of_ne hl ?_) ?_⟩
  · intro eq
    change ↑n * π = t at eq
    rw [← tan_sub_nat_mul_pi _ n, ← eq] at htan
    simp at htan
  · change t < _
    by_contra! h
    rw [← tan_sub_nat_mul_pi _ (n + 1), Nat.cast_add_one] at htan
    exact htan.not_ge (tan_nonpos_of_nonpos_of_neg_pi_div_two_le (by linarith) (by linarith))

private lemma level_active (ha : 0 < a) (hH : 0 < H) (hω : 0 < ω) (hc : c ∈ Ioo a b)
    {n : ℕ} (hl : n * π < ω * H * η a c) : cutoff a b H n < ω :=
  (cutoff_lt ha (hc.1.trans hc.2) hH n).mpr
    (hl.trans (mul_lt_mul_of_pos_left (η_mono ha hc.1 hc.2) (mul_pos hω hH)))

private lemma root_count (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (hH : 0 < H) (hω : 0 < ω) (f : ℕ → ℝ)
    (hf : ∀ n, cutoff a b H n < ω → f n ∈ Ioo a b ∧ phaseGap μ ν a b H ω (f n) = n * π) :
    {c | c ∈ Ioo a b ∧ loveDispersion μ ν a b H ω c}.ncard = ⌈ω * H * η a b / π⌉₊ := by
  let N := ⌈ω * H * η a b / π⌉₊
  have active (n : ℕ) : n ∈ (↑(Finset.range N) : Set ℕ) ↔ cutoff a b H n < ω := by
    rw [Finset.mem_coe, Finset.mem_range, Nat.lt_ceil, lt_div_iff₀ pi_pos, cutoff_lt ha hab hH]
  suffices (↑(Finset.range N) : Set ℕ).ncard =
      {c | c ∈ Ioo a b ∧ loveDispersion μ ν a b H ω c}.ncard by
    simpa only [Set.ncard_coe_finset, Finset.card_range] using this.symm
  apply Set.ncard_congr (fun n _ => f n)
  · intro n hn
    obtain ⟨hc, he⟩ := hf n ((active n).mp hn)
    exact ⟨hc, (root_of_level hμ hν ha hc he).1⟩
  · intro i j hi hj h
    have ei := (hf i ((active i).mp hi)).2
    rw [h, (hf j ((active j).mp hj)).2] at ei
    exact Nat.cast_injective (R := ℝ) (mul_right_cancel₀ pi_pos.ne' ei.symm)
  · rintro c ⟨hc, hd⟩
    obtain ⟨n, he⟩ := level_of_root hμ hν ha hH hω hc hd
    have hn := level_active ha hH hω hc (root_of_level hμ hν ha hc he).2.1
    obtain ⟨hm, eq⟩ := hf n hn
    exact ⟨n, (active n).mpr hn, (gap_mono hμ hν ha hH hω).injOn
      (Ioo_subset_Ioc_self hm) (Ioo_subset_Ioc_self hc) (eq.trans he.symm)⟩

-- Compare the root with any fixed interior speed. At cutoff the gap there is below
-- nπ even for n = 0; at high frequency it is eventually above nπ.
private lemma branch_limits (hμ : 0 < μ) (hν : 0 < ν) (ha : 0 < a) (hab : a < b)
    (hH : 0 < H) (n : ℕ) (f : ℝ → ℝ)
    (hf : ∀ ω, cutoff a b H n < ω → f ω ∈ Ioo a b ∧ phaseGap μ ν a b H ω (f ω) = n * π) :
    Tendsto f (𝓝[>] (cutoff a b H n)) (𝓝 b) ∧ Tendsto f atTop (𝓝 a) := by
  let w := cutoff a b H n
  have hw : 0 ≤ w := cutoff_nonneg ha hab hH n
  have hright : ∀ᶠ ω in 𝓝[>] w, w < ω := self_mem_nhdsWithin
  have htop : ∀ᶠ ω in atTop, w < ω := eventually_gt_atTop w
  constructor <;> apply tendsto_order.mpr <;> constructor
  · intro x hx
    obtain ⟨y, hy, hyb⟩ := exists_between (max_lt hab hx)
    have hay := (max_lt_iff.mp hy).1
    have hlow : phaseGap μ ν a b H w y < n * π := by
      have hle := mul_le_mul_of_nonneg_left (η_mono ha hay hyb).le (mul_nonneg hw hH.le)
      have heq : w * H * η a b = n * π := by
        rw [mul_assoc]
        exact div_mul_cancel₀ _ (mul_pos hH (η_pos ha hab)).ne'
      unfold phaseGap
      linarith only [hle, heq, angle_pos hμ hν ha (show y ∈ Ioo a b from ⟨hay, hyb⟩)]
    have ht : ContinuousAt (fun ω => phaseGap μ ν a b H ω y) w := by
      unfold phaseGap
      fun_prop
    filter_upwards [hright, (ht.continuousWithinAt (s := Ioi w)).tendsto.eventually_lt_const hlow]
      with ω hω hlo
    obtain ⟨hm, he⟩ := hf ω hω
    exact (max_lt_iff.mp hy).2.trans
      (((gap_mono hμ hν ha hH (hw.trans_lt hω)).lt_iff_lt ⟨hay, hyb.le⟩
        (Ioo_subset_Ioc_self hm)).mp (hlo.trans_eq he.symm))
  · intro x hx
    filter_upwards [hright] with ω hω
    exact (hf ω hω).1.2.trans hx
  · intro x hx
    filter_upwards [htop] with ω hω
    exact hx.trans (hf ω hω).1.1
  · intro x hx
    obtain ⟨y, hay, hy⟩ := exists_between (lt_min hab hx)
    have hyb := (lt_min_iff.mp hy).1
    have ht : Tendsto (fun ω : ℝ => ω * H * η a y) atTop atTop :=
      (tendsto_id.atTop_mul_const hH).atTop_mul_const (η_pos ha hay)
    filter_upwards [htop, ht.eventually (eventually_gt_atTop (n * π + angle μ ν a b y))]
      with ω hω hhi
    obtain ⟨hm, he⟩ := hf ω hω
    have hg : n * π < phaseGap μ ν a b H ω y := lt_sub_iff_add_lt.mpr hhi
    exact (((gap_mono hμ hν ha hH (hw.trans_lt hω)).lt_iff_lt (Ioo_subset_Ioc_self hm)
      ⟨hay, hyb.le⟩).mp (he.trans_lt hg)).trans (lt_min_iff.mp hy).2

/-- **Love surface-wave existence and dispersion.**
Consider a layer $0 \le z \le H$ (density $\rho_1$, shear modulus $\mu_1$) over a half-space
$z \ge H$ (density $\rho_2$, shear modulus $\mu_2$), with $\rho_1, \mu_1, \rho_2, \mu_2, H > 0$, and
let $\beta_j = \sqrt{\mu_j/\rho_j}$. A Love wave with wavenumber $k$ and frequency $\omega$ is a
displacement $u_y = U(z) e^{i(kx - \omega t)}$ with $k, \omega > 0$ whose depth profile consists of
$C^2$ functions $U_1$ (used on $[0, H]$) and $U_2$ (used on $[H, \infty)$) such that
$\mu_1 U_1'' = (\mu_1 k^2 - \rho_1 \omega^2) U_1$ on $[0, H]$,
$\mu_2 U_2'' = (\mu_2 k^2 - \rho_2 \omega^2) U_2$ on $[H, \infty)$, $U_1'(0) = 0$ (free surface),
$U_1(H) = U_2(H)$ and $\mu_1 U_1'(H) = \mu_2 U_2'(H)$ (welded interface), $U_2(z) \to 0$ as
$z \to \infty$, and $U_1$ is not identically zero on $[0, H]$. Its phase speed is $c = \omega/k$.
For $c \in (\beta_1, \beta_2)$ let $\eta_1 = \sqrt{\beta_1^{-2} - c^{-2}}$ and
$\eta_2 = \sqrt{c^{-2} - \beta_2^{-2}}$; the dispersion relation for $(\omega, c)$ is
$\tan(\omega H \eta_1) = \mu_2 \eta_2/(\mu_1 \eta_1)$. Let
$\eta_{\max} = \sqrt{\beta_1^{-2} - \beta_2^{-2}}$ and $\omega_n = n\pi/(H \eta_{\max})$. Then:
(1) Love waves exist iff $\beta_1 < \beta_2$, and every Love wave has $\beta_1 < c < \beta_2$;
(2) for $k, \omega > 0$ with $c = \omega/k \in (\beta_1, \beta_2)$, a Love wave with $(k, \omega)$
exists iff the dispersion relation holds, and every such wave has, for some $A \ne 0$,
$U_1(z) = A \cos(\omega \eta_1 z)$ on $[0, H]$ and
$U_2(z) = A \cos(\omega \eta_1 H) e^{-\omega \eta_2 (z - H)}$ on $[H, \infty)$; (3) if
$\beta_1 < \beta_2$, then for each $\omega > 0$ the dispersion relation has exactly
$\lceil \omega H \eta_{\max}/\pi \rceil$ roots $c \in (\beta_1, \beta_2)$, and there are branches
$c_n(\omega)$, $n = 0, 1, 2, \dots$, such that: for $\omega > \omega_n$, $c_n(\omega)$ is a root in
$(\beta_1, \beta_2)$ with $n\pi < \omega H \eta_1 < n\pi + \pi/2$ and is the only root in
$(\beta_1, \beta_2)$ in that window; for $0 < \omega \le \omega_n$ no root in $(\beta_1, \beta_2)$
has $\omega H \eta_1 > n\pi$; $c_n(\omega) < c_{n+1}(\omega)$ for $\omega > \omega_{n+1}$;
$c_n(\omega) \to \beta_2$ as $\omega \downarrow \omega_n$; and $c_n(\omega) \to \beta_1$ as
$\omega \to \infty$.

Sources:
- A. E. H. Love, *Some Problems of Geodynamics*, Cambridge University Press (1911), Chapter XI, for
  items 1 and 2 (not read; unverified).
- K. Aki and P. G. Richards, *Quantitative Seismology*, 2nd ed., University Science Books (2002),
  §7.1, pp. 249–261, for items 1 to 3 (not read; unverified). -/
public theorem love_surface_wave_dispersion_theorem
    (ρ₁ μ₁ ρ₂ μ₂ H : ℝ) (hρ₁ : 0 < ρ₁) (hμ₁ : 0 < μ₁) (hρ₂ : 0 < ρ₂) (hμ₂ : 0 < μ₂)
    (hH : 0 < H) :
    let β₁ := Real.sqrt (μ₁ / ρ₁)
    let β₂ := Real.sqrt (μ₂ / ρ₂)
    let ηmax := Real.sqrt (1 / β₁ ^ 2 - 1 / β₂ ^ 2)
    ((∃ k ω U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂) ↔ β₁ < β₂) ∧
    (∀ k ω U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂ → β₁ < ω / k ∧ ω / k < β₂) ∧
    (∀ k ω : ℝ, 0 < k → 0 < ω → ω / k ∈ Ioo β₁ β₂ →
      let c := ω / k
      let η₁ := Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2)
      let η₂ := Real.sqrt (1 / c ^ 2 - 1 / β₂ ^ 2)
      ((∃ U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂) ↔ loveDispersion μ₁ μ₂ β₁ β₂ H ω c) ∧
      ∀ U₁ U₂, IsLoveWave ρ₁ μ₁ ρ₂ μ₂ H k ω U₁ U₂ → ∃ A : ℝ, A ≠ 0 ∧
        (∀ z ∈ Icc 0 H, U₁ z = A * Real.cos (ω * η₁ * z)) ∧
        ∀ z ∈ Ici H, U₂ z = A * Real.cos (ω * η₁ * H) * Real.exp (-(ω * η₂ * (z - H)))) ∧
    (β₁ < β₂ →
      (∀ ω : ℝ, 0 < ω →
        Set.ncard {c : ℝ | c ∈ Ioo β₁ β₂ ∧ loveDispersion μ₁ μ₂ β₁ β₂ H ω c} =
          ⌈ω * H * ηmax / Real.pi⌉₊) ∧
      ∃ cn : ℕ → ℝ → ℝ, ∀ n : ℕ,
        (∀ ω : ℝ, 0 < ω → n * Real.pi / (H * ηmax) < ω →
          cn n ω ∈ Ioo β₁ β₂ ∧ loveDispersion μ₁ μ₂ β₁ β₂ H ω (cn n ω) ∧
          n * Real.pi < ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / cn n ω ^ 2) ∧
          ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / cn n ω ^ 2) < n * Real.pi + Real.pi / 2 ∧
          ∀ c ∈ Ioo β₁ β₂, loveDispersion μ₁ μ₂ β₁ β₂ H ω c →
            n * Real.pi < ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2) →
            ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2) < n * Real.pi + Real.pi / 2 →
            c = cn n ω) ∧
        (∀ ω : ℝ, 0 < ω → ω ≤ n * Real.pi / (H * ηmax) → ∀ c ∈ Ioo β₁ β₂,
          loveDispersion μ₁ μ₂ β₁ β₂ H ω c →
          ¬ (n * Real.pi < ω * H * Real.sqrt (1 / β₁ ^ 2 - 1 / c ^ 2))) ∧
        (∀ ω : ℝ, 0 < ω → (n + 1) * Real.pi / (H * ηmax) < ω → cn n ω < cn (n + 1) ω) ∧
        Tendsto (cn n) (nhdsWithin (n * Real.pi / (H * ηmax))
          (Ioi (n * Real.pi / (H * ηmax)))) (nhds β₂) ∧
        Tendsto (cn n) atTop (nhds β₁)) := by
  intro a b ηmax
  have ha : 0 < a := by unfold a; positivity
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨k, ω, u, v, hw⟩
    have hc := (wave_data hρ₁ hμ₁ hρ₂ hμ₂ hH hw).1
    exact hc.1.trans hc.2
  · intro hab
    obtain ⟨c, hc, he⟩ := level_exists hμ₁ hμ₂ ha hab hH 0 (ω := 1) (by simp [cutoff])
    have hd := (root_of_level hμ₁ hμ₂ ha hc he).1
    have hk := one_div_pos.mpr (ha.trans hc.1)
    refine ⟨1 / c, 1, wave_of_root hρ₁ hμ₁ hρ₂ hμ₂ hH hk one_pos ?_ ?_⟩
    · simpa using hc
    · simpa using hd
  · intro k ω u v hw
    exact (wave_data hρ₁ hμ₁ hρ₂ hμ₂ hH hw).1
  · intro k ω hk hω hc c η₁ η₂
    refine ⟨⟨?_, wave_of_root hρ₁ hμ₁ hρ₂ hμ₂ hH hk hω hc⟩, ?_⟩
    · rintro ⟨u, v, hw⟩
      exact (wave_data hρ₁ hμ₁ hρ₂ hμ₂ hH hw).2.1
    · intro u v hw
      exact ⟨u 0, (wave_data hρ₁ hμ₁ hρ₂ hμ₂ hH hw).2.2⟩
  · intro hab
    have branch (n : ℕ) (ω : ℝ) (hn : cutoff a b H n < ω) :=
      level_exists hμ₁ hμ₂ ha hab hH n hn
    choose! cn hmem heq using branch
    have spec (n : ℕ) (ω : ℝ) (hn : cutoff a b H n < ω) :=
      And.intro (hmem n ω hn) (heq n ω hn)
    refine ⟨fun ω hω => root_count hμ₁ hμ₂ ha hab hH hω (fun n => cn n ω)
      (fun n => spec n ω), cn, fun n => ?_⟩
    refine ⟨?_, ?_, ?_, branch_limits hμ₁ hμ₂ ha hab hH n (cn n) (spec n)⟩
    · intro ω hω hn
      obtain ⟨hm, he⟩ := spec n ω hn
      obtain ⟨hd, hl, hr⟩ := root_of_level hμ₁ hμ₂ ha hm he
      refine ⟨hm, hd, hl, hr, fun c hc hd' hl' hr' => ?_⟩
      exact (gap_mono hμ₁ hμ₂ ha hH hω).injOn (Ioo_subset_Ioc_self hc)
        (Ioo_subset_Ioc_self hm) ((level_of_window n hd' hl' hr').trans he.symm)
    · intro ω hω hn c hc _ hl
      exact hn.not_gt (level_active ha hH hω hc hl)
    · intro ω hω hn
      have hn' : cutoff a b H (n + 1) < ω := by
        rw [cutoff, Nat.cast_add_one]
        exact hn
      have hlt : (n : ℝ) * π < ↑(n + 1) * π := by
        rw [Nat.cast_add_one]
        exact mul_lt_mul_of_pos_right (lt_add_one _) pi_pos
      have hn₀ := (cutoff_lt ha hab hH n).mpr (hlt.trans ((cutoff_lt ha hab hH _).mp hn'))
      obtain ⟨h₀, e₀⟩ := spec n ω hn₀
      obtain ⟨h₁, e₁⟩ := spec (n + 1) ω hn'
      exact ((gap_mono hμ₁ hμ₂ ha hH hω).lt_iff_lt (Ioo_subset_Ioc_self h₀)
        (Ioo_subset_Ioc_self h₁)).mp (e₀.trans_lt (hlt.trans_eq e₁.symm))

end

end WantedExt.EarthScience.SeismicWavesSourcesFreeOscillationsWanted
