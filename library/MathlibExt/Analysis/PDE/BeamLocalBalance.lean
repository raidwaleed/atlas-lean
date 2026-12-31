/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.Complex.ValueDistribution.PlaneCalculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Energy of a vibrating beam

Write points as `(x, t)`. The plane derivatives `ValueDistribution.dx` and `ValueDistribution.dy`
are the spatial and time derivatives, respectively. The half-line hypotheses concern the traces
and the decay at infinity. The local balance law needs only four continuous derivatives.
-/

open Set Filter MeasureTheory ValueDistribution
open scoped Topology ContDiff Interval

namespace BeamLocalBalance

variable {K t : ℝ} {I : Set ℝ} {Ω : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
  {D : ℕ → ℕ → ℝ × ℝ → ℝ}

/-- A real beam with positive stiffness `K` on the open half-line during an open time
interval `I`, smooth up to the endpoint. `D a b` continuously extends the partial with `b`
space derivatives followed by `a` time derivatives. At `x = 0` the values are those of the
extensions, including `D 0 0` for the displacement. No boundary condition is imposed.

Source: [V. Ivrii, *Partial Differential Equations* (Problems to §2.7, Problem 2,
p. 90)][ivrii2021pde] (not read; unverified) for the half-line equation.
Background: K. F. Graff, *Wave Motion in Elastic Solids*, Clarendon Press, 1975,
Chapter 3 (not read; unverified). -/
public structure IsSmoothHalfLineBeam (K : ℝ) (I : Set ℝ) (u : ℝ × ℝ → ℝ)
    (D : ℕ → ℕ → ℝ × ℝ → ℝ) : Prop where
  positive : 0 < K
  open_time : IsOpen I
  interval : I.OrdConnected
  equation : ∀ z ∈ Ioi 0 ×ˢ I, dy (dy u) z + K * dx (dx (dx (dx u))) z = 0
  smooth : ContDiffOn ℝ ∞ u (Ioi 0 ×ˢ I)
  continuous : ∀ a b, ContinuousOn (D a b) (Ici 0 ×ˢ I)
  agrees : ∀ a b, EqOn (D a b) (dy^[a] (dx^[b] u)) (Ioi 0 ×ˢ I)

private lemma partials (h : IsSmoothHalfLineBeam K I u D) (a b : ℕ) :
    ContDiffOn ℝ ∞ (dy^[a] (dx^[b] u)) (Ioi 0 ×ˢ I) := by
  have ho := isOpen_Ioi (a := (0 : ℝ)) |>.prod h.open_time
  induction a with
  | zero =>
    induction b with
    | zero => exact h.smooth
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact (ih.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const
  | succ a ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.fderiv_of_isOpen ho (m := ∞) (by simp)).clm_apply contDiffOn_const

private lemma trace_step (h : IsSmoothHalfLineBeam K I u D) (a b : ℕ) (ht : t ∈ I) :
    HasDerivAt (fun s => D a b (0, s)) (D (a + 1) b (0, t)) t := by
  have lim (k : ℕ) (s : ℝ) (hs : s ∈ I) :
      Tendsto (D k b) (𝓝[≥] (0 : ℝ) ×ˢ 𝓝 s) (𝓝 (D k b (0, s))) := by
    have hp := (h.continuous k b (0, s) ⟨le_rfl, hs⟩).tendsto
    rwa [nhdsWithin_prod_eq, h.open_time.nhdsWithin_eq hs] at hp
  have hx : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[≥] 0) :=
    tendsto_id.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have htime : ∀ᶠ s in 𝓝 t, s ∈ I := h.open_time.mem_nhds ht
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := 𝓝[>] (0 : ℝ))
    (f := fun x s => D a b (x, s)) (f' := fun x s => D (a + 1) b (x, s))
    (g' := fun s => D (a + 1) b (0, s)) ?_ ?_ ?_
  · -- Both evaluations approach the same boundary value as (x,s) approaches (0,t).
    have hz : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝[≥] 0) :=
      tendsto_const_nhdsWithin le_rfl
    have hd := lim (a + 1) t ht
    have hdist := (hd.comp ((hz.comp tendsto_fst).prodMk (tendsto_snd (g := 𝓝 t)))).dist
      (hd.comp ((hx.comp tendsto_fst).prodMk tendsto_snd))
    rw [dist_self] at hdist
    exact Metric.tendstoUniformlyOnFilter_iff.mpr fun ε hε => hdist.eventually_lt_const hε
  · have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
    filter_upwards [hpos.prod_mk htime] with z hz
    have ho := isOpen_Ioi (a := (0 : ℝ)) |>.prod h.open_time
    have hd := ((partials h a b).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    rw [h.agrees (a + 1) b hz, Function.iterate_succ_apply']
    have line : HasDerivAt (fun s => (z.1, s)) (0, 1) z.2 :=
      HasDerivAt.prodMk (hasDerivAt_const z.2 z.1) (hasDerivAt_id z.2)
    apply (hd.hasFDerivAt.comp_hasDerivAt z.2 line).congr_of_eventuallyEq
    exact (h.open_time.eventually_mem hz.2).mono fun s hs => h.agrees a b ⟨hz.1, hs⟩
  · filter_upwards [htime] with s hs
    exact (lim a s hs).comp (hx.prodMk tendsto_const_nhds)

/-- For a smooth half-line beam, the endpoint trace of each spatial derivative is smooth
in time, and its time derivatives are the traces of the corresponding mixed partials. -/
public theorem IsSmoothHalfLineBeam.trace (h : IsSmoothHalfLineBeam K I u D) (b : ℕ) :
    ContDiffOn ℝ ∞ (fun s => D 0 b (0, s)) I ∧
      ∀ a : ℕ, ∀ s ∈ I, iteratedDeriv a (fun r => D 0 b (0, r)) s = D a b (0, s) := by
  have he (a : ℕ) : EqOn (iteratedDeriv a (fun r => D 0 b (0, r)))
      (fun r => D a b (0, r)) I := by
    induction a with
    | zero => rw [iteratedDeriv_zero]; exact fun _ _ => rfl
    | succ a ih =>
      rw [iteratedDeriv_succ]
      exact (ih.deriv h.open_time).trans fun s hs => (trace_step h a b hs).deriv
  refine ⟨?_, fun a _ hs => he a hs⟩
  apply contDiffOn_of_differentiableOn_deriv
  intro a _
  have hd : DifferentiableOn ℝ (fun r => D a b (0, r)) I :=
    fun s hs => (trace_step h a b hs).differentiableAt.differentiableWithinAt
  exact hd.congr ((iteratedDerivWithin_of_isOpen h.open_time).trans (he a))

/-- Every mixed partial decays faster than any inverse power of `1 + x` on the positive
half-line, with a common bound for the times in each compact subset of `I`. -/
public def RapidDecay (I : Set ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ (a b N : ℕ) (J : Set ℝ), IsCompact J → J ⊆ I → ∃ C : ℝ,
    ∀ x > 0, ∀ t ∈ J, (1 + x) ^ N * |dy^[a] (dx^[b] u) (x, t)| ≤ C

/-- Kinetic plus bending energy per unit length for a beam of unit mass density and
bending stiffness `K`, with `dy` the time derivative. -/
public noncomputable def density (K : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (dy u z ^ 2 + K * dx (dx u) z ^ 2) / 2

/-- The energy of the half-line beam at time `t`, integrated over `x > 0`. The density
is integrable for a smooth half-line solution with locally uniform rapid decay.

Source: [V. Ivrii, *Partial Differential Equations* (Problems to §2.7, Problem 2,
p. 90)][ivrii2021pde] (not read; unverified). -/
public noncomputable def energy (K : ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), density K u (x, t)

private lemma integrable_sq (h : IsSmoothHalfLineBeam K I u D) (hr : RapidDecay I u)
    (ht : t ∈ I) (a b : ℕ) :
    IntegrableOn (fun x => dy^[a] (dx^[b] u) (x, t) ^ 2) (Ioi (0 : ℝ)) := by
  obtain ⟨C, hC⟩ := hr a b 1 {t} isCompact_singleton (singleton_subset_iff.mpr ht)
  have hc : ContinuousOn (fun x => dy^[a] (dx^[b] u) (x, t)) (Ioi (0 : ℝ)) :=
    (partials h a b).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx => ⟨hx, ht⟩)
  have hi : IntegrableOn (fun x : ℝ => (x + 1) ^ (-2 : ℝ)) (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
  apply (hi.integrable.const_mul (C ^ 2)).mono' ((hc.pow 2).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  have hx' : 0 < x + 1 := add_pos (mem_Ioi.mp hx) one_pos
  have hb := hC x hx t rfl
  rw [pow_one, add_comm] at hb
  have hs := pow_le_pow_left₀ (mul_nonneg hx'.le (abs_nonneg _)) hb 2
  rw [mul_pow, sq_abs, mul_comm] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg hx'.le, Real.rpow_two,
    ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hx')]
  exact hs

/-- For a smooth half-line beam with locally uniform rapid decay, the energy density at
each time in the open interval is integrable, and half the integral of the sum of squares
with the bending term weighted by `K` equals the energy. -/
public theorem IsSmoothHalfLineBeam.energy_finite (h : IsSmoothHalfLineBeam K I u D)
    (hr : RapidDecay I u) (ht : t ∈ I) :
    IntegrableOn (fun x => density K u (x, t)) (Ioi (0 : ℝ)) ∧
      energy K u t = (∫ x in Ioi (0 : ℝ), dy u (x, t) ^ 2 + K * dx (dx u) (x, t) ^ 2) / 2 := by
  constructor
  · exact ((integrable_sq h hr ht 1 0).integrable.add
      ((integrable_sq h hr ht 0 2).integrable.const_mul K)).div_const 2
  · exact integral_div _ _

/-! ## Local conservation on an open region -/

/-- The flux of beam energy in the direction of increasing `x` for stiffness `K`.

Source: [V. Ivrii, *Partial Differential Equations* (Example 14.1.3, (14.1.16)–(14.1.17),
p. 396)][ivrii2021pde] (not read; unverified) for the biharmonic wave equation. -/
public noncomputable def flux (K : ℝ) (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  K * (dy u z * dx (dx (dx u)) z - dx (dy u) z * dx (dx u) z)

/-- For a real `C⁴` solution of the beam equation with positive stiffness on an open region,
the time derivative of the energy density is the negative spatial derivative of the rightward
flux. On any contained closed spatial segment throughout an open time interval, the energy
has derivative equal to the incoming flux at the left minus the outgoing flux at the right.
Positivity of `K` and connectedness of the time interval record the physical setting; the
identities themselves are local and impose no boundary or decay conditions.

Source: [V. Ivrii, *Partial Differential Equations* (Example 14.1.3, (14.1.16)–(14.1.17),
p. 396)][ivrii2021pde] (not read; unverified) for the biharmonic wave law. The interval
identity here concerns the one-dimensional beam. -/
public theorem density_and_boundary_flux (_hK : 0 < K) (ho : IsOpen Ω)
    (hu : ContDiffOn ℝ 4 u Ω)
    (heq : ∀ z ∈ Ω, dy (dy u) z + K * dx (dx (dx (dx u))) z = 0) :
    (∀ z ∈ Ω, dy (density K u) z + dx (flux K u) z = 0) ∧
    ∀ a b : ℝ, a < b → ∀ I : Set ℝ, IsOpen I → I.OrdConnected → Icc a b ×ˢ I ⊆ Ω →
      ∀ t ∈ I, HasDerivAt (fun s => (∫ x in a..b, dy u (x, s) ^ 2 +
        K * dx (dx u) (x, s) ^ 2) / 2) (flux K u (a, t) - flux K u (b, t)) t := by
  have hx : ContDiffOn ℝ 3 (dx u) Ω :=
    (hu.fderiv_of_isOpen ho (m := 3) (by norm_num)).clm_apply contDiffOn_const
  have ht : ContDiffOn ℝ 3 (dy u) Ω :=
    (hu.fderiv_of_isOpen ho (m := 3) (by norm_num)).clm_apply contDiffOn_const
  have hxx : ContDiffOn ℝ 2 (dx (dx u)) Ω :=
    (hx.fderiv_of_isOpen ho (m := 2) (by norm_num)).clm_apply contDiffOn_const
  have hxt : ContDiffOn ℝ 2 (dx (dy u)) Ω :=
    (ht.fderiv_of_isOpen ho (m := 2) (by norm_num)).clm_apply contDiffOn_const
  have hxxx : ContDiffOn ℝ 1 (dx (dx (dx u))) Ω :=
    (hxx.fderiv_of_isOpen ho (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hd : ContDiffOn ℝ 1 (density K u) Ω :=
    (((ht.of_le (by norm_num : (1 : ℕ∞ω) ≤ 3)).pow 2).add
      (contDiffOn_const.mul ((hxx.of_le (by norm_num)).pow 2))).div_const 2
  have hf : ContDiffOn ℝ 1 (flux K u) Ω :=
    contDiffOn_const.mul (((ht.of_le (by norm_num)).mul hxxx).sub
      ((hxt.of_le (by norm_num)).mul (hxx.of_le (by norm_num))))
  have law (z) (hz : z ∈ Ω) : dy (density K u) z + dx (flux K u) z = 0 := by
    obtain ⟨x, t⟩ := z
    have nh := ho.mem_nhds hz
    have ht' := (ht.contDiffAt nh).differentiableAt (by norm_num)
    have hxx' := (hxx.contDiffAt nh).differentiableAt (by norm_num)
    have hxt' := (hxt.contDiffAt nh).differentiableAt (by norm_num)
    have hxxx' := (hxxx.contDiffAt nh).differentiableAt one_ne_zero
    have swap {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (h : ContDiffAt ℝ 2 f p) :
        dx (dy f) p = dy (dx f) p := by
      have hdf := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      unfold dx dy
      rw [fderiv_clm_apply hdf (differentiableAt_const _),
        fderiv_clm_apply hdf (differentiableAt_const _)]
      simp [(h.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)]
    have hcomm : dx (dy u) =ᶠ[𝓝 (x, t)] dy (dx u) :=
      (ho.eventually_mem hz).mono fun p hp =>
        swap ((hu.contDiffAt (ho.mem_nhds hp)).of_le (by norm_num))
    have hm : dx (dx (dy u)) (x, t) = dy (dx (dx u)) (x, t) := by
      rw [← swap ((hx.contDiffAt nh).of_le (by norm_num))]
      exact DFunLike.congr_fun (hcomm.fderiv_eq (𝕜 := ℝ)) _
    have vt : HasDerivAt (fun s => (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have vx : HasDerivAt (fun y => (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    have he := (((ht'.hasFDerivAt.comp_hasDerivAt t vt).fun_pow 2).fun_add
      (((hxx'.hasFDerivAt.comp_hasDerivAt t vt).fun_pow 2).const_mul K)).div_const 2
    have hj := (((ht'.hasFDerivAt.comp_hasDerivAt x vx).fun_mul
      (hxxx'.hasFDerivAt.comp_hasDerivAt x vx)).fun_sub
      ((hxt'.hasFDerivAt.comp_hasDerivAt x vx).fun_mul
        (hxx'.hasFDerivAt.comp_hasDerivAt x vx))).const_mul K
    have he' := ((hd.contDiffAt nh).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t vt
    have hj' := ((hf.contDiffAt nh).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x vx
    change fderiv ℝ (density K u) (x, t) (0, 1) + fderiv ℝ (flux K u) (x, t) (1, 0) = 0
    rw [he'.unique he, hj'.unique hj]
    change fderiv ℝ (dx (dy u)) (x, t) (1, 0) = fderiv ℝ (dx (dx u)) (x, t) (0, 1) at hm
    simp only [Function.comp_apply, hm]
    norm_num
    unfold dx dy at heq ⊢
    linear_combination fderiv ℝ u (x, t) (0, 1) * heq _ hz
  refine ⟨law, ?_⟩
  intro a b hab I hi _ hs t hti
  rw [← uIcc_of_le hab.le] at hs
  let e (s x : ℝ) := density K u (x, s)
  have he : ContDiffOn ℝ 1 (Function.uncurry e) (I ×ˢ [[a, b]]) :=
    hd.comp (contDiffOn_snd.prodMk contDiffOn_fst) (fun _ hz => hs ⟨hz.2, hz.1⟩)
  have hc : ContinuousOn (fun x => fderiv ℝ (fun s => e s x) t) [[a, b]] :=
    (he.fderiv_left (n := 0) hi).continuousOn.comp (f := fun x => (t, x))
      (continuousOn_const.prodMk continuousOn_id) (fun _ hx => ⟨hti, hx⟩)
  have hp := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hi.mem_nhds hti) he).hasDerivAt
  simp_rw [← intervalIntegral.integral_div]
  apply hp.congr_deriv
  rw [ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable ..), ← neg_sub_neg]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -flux K u (x, t))
    (fun x h => ?_) ((hc.clm_apply continuousOn_const).intervalIntegrable ..)
  have hz : (x, t) ∈ Ω := hs ⟨h, hti⟩
  have ht' : HasDerivAt (fun s => e s x) (dy (density K u) (x, t)) t :=
    ((hd.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hx' : HasDerivAt (fun y => flux K u (y, t)) (dx (flux K u) (x, t)) x :=
    ((hf.contDiffAt (ho.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
      (f := fun y => (y, t)) ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  exact hx'.neg.congr_deriv ((eq_neg_of_add_eq_zero_left (law _ hz)).symm.trans ht'.deriv.symm)

end BeamLocalBalance
