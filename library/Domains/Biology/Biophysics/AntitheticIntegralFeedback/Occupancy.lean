/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback.Energy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The forward equation, first on finitely many holding intervals -/

noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

variable {σ Ω : Type} [DecidableEq σ] [Countable σ] [MeasurableSpace σ]
  [MeasurableSingletonClass σ] [MeasurableSpace Ω]
  {q : σ → σ → ℝ} {P : Measure Ω} {Y : ℕ → Ω → σ} {E : ℕ → Ω → ℝ}

omit [Countable σ] [MeasurableSpace σ] [MeasurableSingletonClass σ] in
lemma Rates.hold (h : Rates q) (x : σ) : holdRate q x = totalRate q x :=
  ite_eq_right (h.pos x).ne'

omit [Countable σ] [MeasurableSpace σ] [MeasurableSingletonClass σ] in
lemma Rates.hr (h : Rates q) (x : σ) : 0 < holdRate q x := h.hold x ▸ h.pos x

omit [Countable σ] [MeasurableSpace σ] [MeasurableSingletonClass σ] in
private lemma step_rate (h : Rates q) (x y : σ) :
    ENNReal.ofReal (jumpProb q x y) * ENNReal.ofReal (holdRate q x) =
      ENNReal.ofReal (edge q x y) := by
  rw [h.hold, ← ENNReal.ofReal_mul' (h.pos x).le, jumpProb, ite_eq_right (h.pos x).ne', edge]
  split
  · rw [zero_mul]
  · rw [div_mul_cancel₀ _ (h.pos x).ne']

private def occ (q : σ → σ → ℝ) (P : Measure Ω) (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ)
    (n : ℕ) (s : ℝ) (y : σ) := P ({ω | Y n ω = y} ∩ active q Y E n s)

private def arrived (q : σ → σ → ℝ) (P : Measure Ω) (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ)
    (n : ℕ) (s : ℝ) (y : σ) := P ({ω | Y n ω = y} ∩ {ω | jumpTime q Y E ω n ≤ s})

private def inflow (q : σ → σ → ℝ) (u : ℝ → σ → ℝ≥0∞) (y : σ) (s : ℝ) :=
  ∑' x, ENNReal.ofReal (edge q x y) * u s x

private def outflow (q : σ → σ → ℝ) (u : ℝ → σ → ℝ≥0∞) (y : σ) (s : ℝ) :=
  ENNReal.ofReal (totalRate q y) * u s y

omit [Countable σ] in
private lemma integral_fiber {V : Ω → σ} (hv : Measurable V) (y : σ) (s : Set Ω) :
    ∫⁻ ω in s, (if V ω = y then 1 else 0) ∂P = P ({ω | V ω = y} ∩ s) := by
  have ht : MeasurableSet {ω | V ω = y} := hv (measurableSet_singleton _)
  rw [← Measure.restrict_apply ht, ← lintegral_indicator_one ht]
  simp [Set.indicator]

variable (h : IsJumpHold q P Y E) (hr : Rates q)

include h hr in
private lemma arrival_succ (n : ℕ) (t : ℝ) (y : σ) :
    arrived q P Y E (n+1) t y = ∫⁻ s in Icc 0 t, inflow q (occ q P Y E n) y s := by
  have e := stepBalance h hr.hr (fun _ z => if z = y then 1 else 0)
    (fun x => ENNReal.ofReal (edge q x y)) (fun x => by simp [step_rate hr]) n t
  rw [integral_fiber (h.2.1 _)] at e
  refine e.trans (lintegral_congr fun s => ?_)
  exact fiberSum (h.2.1 n) (fun x => ENNReal.ofReal (edge q x y)) _

include h hr in
private lemma split_arrival (n : ℕ) (t : ℝ) (y : σ) :
    occ q P Y E n t y + (∫⁻ s in Icc 0 t, outflow q (occ q P Y E n) y s) =
      arrived q P Y E n t y := by
  have e := stepBalance h hr.hr (fun x _ => if x = y then 1 else 0)
    (fun x => if x = y then ENNReal.ofReal (totalRate q y) else 0) (fun x => by
      simp_rw [step_rate hr]
      split
      · subst x
        simp only [one_mul]
        rw [← ENNReal.ofReal_tsum_of_nonneg (hr.nn y) (hr.row y).summable, (hr.row y).tsum_eq]
      · simp only [zero_mul, tsum_zero]) n t
  rw [integral_fiber (h.2.1 _)] at e
  have el (s : ℝ) : (∫⁻ ω in active q Y E n s,
      (if Y n ω = y then ENNReal.ofReal (totalRate q y) else 0) ∂P) =
      outflow q (occ q P Y E n) y s := by
    rw [fiberSum (h.2.1 n) (fun x => if x = y then ENNReal.ofReal (totalRate q y) else 0)]
    simp [outflow, occ]
  simp_rw [el] at e
  rw [← e]
  let A := {ω | Y n ω = y} ∩ {ω | jumpTime q Y E ω n ≤ t}
  let B := {ω | jumpTime q Y E ω (n+1) ≤ t}
  have hb : NullMeasurableSet B P := nullMeasurableSet_le (timeMeas h _) aemeasurable_const
  have he : A \ B = {ω | Y n ω = y} ∩ active q Y E n t := by
    ext; simp [A, B, active, and_assoc]
  have he' : A ∩ B =ᵐ[P] {ω | Y n ω = y} ∩ B := by
    filter_upwards [monoTimes h hr.hr] with ω hw
    simp only [A, B, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h' => ⟨h'.1.1, h'.2⟩, fun h' => ⟨⟨h'.1, (hw (Nat.le_succ _)).trans h'.2⟩, h'.2⟩⟩
  have hA : NullMeasurableSet A P := ((h.2.1 n) (measurableSet_singleton y)).nullMeasurableSet.inter
    (nullMeasurableSet_le (timeMeas h n) aemeasurable_const)
  have ha : P (A \ B) + P (A ∩ B) = P A := by
    have hd : Disjoint (A \ B) (A ∩ B) := disjoint_left.mpr fun _ ha hb => ha.2 hb.2
    rw [← measure_union₀ (hA.inter hb) hd.aedisjoint, sdiff_union_inter]
  rw [he, measure_congr he'] at ha
  exact ha

private def Eqn (q : σ → σ → ℝ) (a : σ → ℝ≥0∞) (u v : ℝ → σ → ℝ≥0∞) : Prop :=
  ∀ y t, 0 ≤ t → u t y + (∫⁻ s in Icc 0 t, outflow q u y s) =
    a y + (∫⁻ s in Icc 0 t, inflow q v y s)

private def partialMass (q : σ → σ → ℝ) (P : Measure Ω) (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ)
    (N : ℕ) (s : ℝ) (x : σ) := ∑ n ∈ Finset.range N, occ q P Y E n s x

private def mass (q : σ → σ → ℝ) (P : Measure Ω) (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ)
    (s : ℝ) (x : σ) := ∑' n, occ q P Y E n s x

include h in
private lemma occ_meas (n : ℕ) (x : σ) : Measurable fun s => occ q P Y E n s x :=
  activeMassMeas h n _

include h hr in
private lemma partial_eqn (N : ℕ) : Eqn q (fun y => P {ω | Y 0 ω = y})
    (partialMass q P Y E (N+1)) (partialMass q P Y E N) := by
  intro y t ht
  have hin (s : ℝ) : inflow q (partialMass q P Y E N) y s =
      ∑ n ∈ Finset.range N, inflow q (occ q P Y E n) y s := by
    simp only [inflow, partialMass, Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  have ho (s : ℝ) : outflow q (partialMass q P Y E (N+1)) y s =
      ∑ n ∈ Finset.range (N+1), outflow q (occ q P Y E n) y s := by
    simp only [outflow, partialMass, Finset.mul_sum]
  simp_rw [hin, ho]
  rw [lintegral_finsetSum _ (f := fun i => outflow q (occ q P Y E i) y)
      (fun i _ => measurable_const.mul (occ_meas h i y)),
    lintegral_finsetSum _ (f := fun i => inflow q (occ q P Y E i) y)
      (fun i _ => Measurable.tsum fun x => measurable_const.mul (occ_meas h i x)),
    partialMass, ← Finset.sum_add_distrib]
  simp_rw [split_arrival h hr, ← arrival_succ h hr]
  rw [Finset.sum_range_succ', add_comm]
  simp [arrived, jumpTime, ht]

include h hr in
private lemma mass_eqn : Eqn q (fun y => P {ω | Y 0 ω = y}) (mass q P Y E) (mass q P Y E) := by
  intro y t ht
  have hin (s : ℝ) : inflow q (mass q P Y E) y s = ∑' n, inflow q (occ q P Y E n) y s := by
    simp only [inflow, mass, ENNReal.tsum_mul_left.symm]
    rw [tsum_comm]
  have ho (s : ℝ) : outflow q (mass q P Y E) y s = ∑' n, outflow q (occ q P Y E n) y s := by
    simp only [outflow, mass, ENNReal.tsum_mul_left]
  simp_rw [hin, ho]
  rw [lintegral_tsum (f := fun i => outflow q (occ q P Y E i) y)
      (fun i => (measurable_const.mul (occ_meas h i y)).aemeasurable),
    lintegral_tsum (f := fun i => inflow q (occ q P Y E i) y)
      (fun i => (Measurable.tsum fun x =>
      measurable_const.mul (occ_meas h i x)).aemeasurable), mass, ← tsum_add]
  simp_rw [split_arrival h hr, ← arrival_succ h hr]
  rw [tsum_eq_zero_add' CompleteLattice.summable]
  simp [arrived, jumpTime, ht]

private def primitive (f : ℝ → ℝ≥0∞) (t : ℝ) := ∫ s in (0 : ℝ)..t, (f s).toReal

private structure Loc (f : ℝ → ℝ≥0∞) : Prop where
  meas : Measurable f
  bound : ∃ B, B ≠ ∞ ∧ ∀ t, 0 ≤ t → f t ≤ B

namespace Loc

variable {f g : ℝ → ℝ≥0∞} (loc : Loc f)

include loc

lemma finite {s : ℝ} (hs : 0 ≤ s) : f s ≠ ∞ := by
  obtain ⟨_, hb, hf⟩ := loc.bound
  exact ne_top_of_le_ne_top hb (hf _ hs)

lemma int (t : ℝ) : IntegrableOn (fun s => (f s).toReal) (Icc 0 t) := by
  obtain ⟨B, hb, hf⟩ := loc.bound
  apply (integrableOn_const (C := B.toReal) (μ := volume) (s := Icc 0 t)
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).mono'
    loc.meas.ennreal_toReal.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hb (hf s hs.1)

lemma int_finite (t : ℝ) : (∫⁻ s in Icc 0 t, f s) ≠ ∞ := by
  obtain ⟨B, hb, hf⟩ := loc.bound
  refine ne_top_of_le_ne_top (b := ∫⁻ _ in Icc 0 t, B) ?_
    (setLIntegral_mono' measurableSet_Icc fun s hs => hf s hs.1)
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_ne_top hb ENNReal.ofReal_ne_top

lemma convert_int {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s in Icc 0 t, f s).toReal = primitive f t := by
  rw [primitive, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => ENNReal.toReal_nonneg))
      loc.meas.ennreal_toReal.aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact (ENNReal.ofReal_toReal (loc.finite hs.1)).symm

lemma prim_cont : ContinuousOn (primitive f) (Ici 0) := by
  intro t ht
  have he : Icc 0 (t+1) ∈ 𝓝[Ici 0] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (lt_add_one _))
  have hc := intervalIntegral.continuousOn_primitive (loc.int (t+1))
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ he
  refine (hc t ⟨ht, (lt_add_one t).le⟩).congr (fun s hs => ?_) ?_
  · exact intervalIntegral.integral_of_le hs.1
  · exact intervalIntegral.integral_of_le ht

lemma prim_diff (hc : ContinuousOn (fun s => (f s).toReal) (Ici 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (primitive f) (f t).toReal t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr (loc.int t)
  · exact loc.meas.ennreal_toReal.stronglyMeasurable.stronglyMeasurableAtFilter
  · exact hc.continuousAt (Ici_mem_nhds ht)

end Loc

section Equation

variable {a : σ → ℝ≥0∞} {u v : ℝ → σ → ℝ≥0∞} {π : σ → ℝ} {C : ℝ}

private def RealMass (u : ℝ → σ → ℝ≥0∞) (t : ℝ) (x : σ) := (u t x).toReal

private def Upper (π : σ → ℝ) (C : ℝ) (v : ℝ → σ → ℝ≥0∞) :=
  ∀ t, 0 ≤ t → ∀ y, v t y ≤ ENNReal.ofReal (C * π y)

omit [MeasurableSpace σ] [MeasurableSingletonClass σ] [Countable σ] in
private lemma in_bound (bal : Balance q π) (hv : Upper π C v)
    (x y : σ) (s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (edge q x y) * v s x ≤ ENNReal.ofReal (C * (π x * edge q x y)) := by
  rw [← mul_assoc, mul_comm (C * π x), ENNReal.ofReal_mul (bal.nn _ _)]
  exact mul_le_mul_of_nonneg_left (hv s hs x) bot_le

omit [MeasurableSpace σ] [MeasurableSingletonClass σ] [Countable σ] in
private lemma in_major (bal : Balance q π) (hc : 0 < C) (hv : Upper π C v)
    (y : σ) {t : ℝ} (ht : 0 ≤ t) :
    inflow q v y t ≤ ENNReal.ofReal (C * (π y * totalRate q y)) := by
  rw [← ((bal.flow y).mul_left C).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun x => mul_nonneg hc.le (mul_nonneg (bal.nnπ x) (bal.nn _ _)))
    ((bal.flow y).mul_left C).summable]
  exact tsum_le_tsum fun x => in_bound bal hv x y t ht

omit [MeasurableSpace σ] [MeasurableSingletonClass σ] [Countable σ] in
private lemma in_real (bal : Balance q π) (hv : Upper π C v) (y : σ) {t : ℝ} (ht : 0 ≤ t) :
    (inflow q v y t).toReal = incoming q (RealMass v t) y := by
  rw [inflow, ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hv t ht x)))]
  unfold incoming RealMass
  exact tsum_congr fun x => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (bal.nn _ _), mul_comm]

omit [MeasurableSpace σ] [MeasurableSingletonClass σ] [Countable σ] in
private lemma in_cont (bal : Balance q π) (hc : 0 < C) (hv : Upper π C v)
    (cv : ∀ x, ContinuousOn (fun t => RealMass v t x) (Ici 0)) (y : σ) :
    ContinuousOn (fun t => (inflow q v y t).toReal) (Ici 0) := by
  have he : ContinuousOn (fun t => incoming q (RealMass v t) y) (Ici 0) := by
    refine continuousOn_tsum (f := fun x t => RealMass v t x * edge q x y)
      (fun x => (cv x).mul continuousOn_const) ((bal.flow y).summable.mul_left C) fun x t ht => ?_
    rw [RealMass, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (bal.nn _ _)),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (hv t ht x)).trans
      (ENNReal.toReal_ofReal (mul_nonneg hc.le (bal.nnπ x))).le) (bal.nn _ _)
  exact he.congr fun t ht => in_real bal hv y ht

omit [MeasurableSpace σ] [MeasurableSingletonClass σ] in
private lemma regular (bal : Balance q π) (hc : 0 < C) (hv : Upper π C v)
    (lu : ∀ y, Loc (fun t => u t y)) (mv : ∀ y, Measurable (fun t => v t y))
    (ha : ∀ y, a y ≠ ∞) (he : Eqn q a u v) (y : σ) :
    RealMass u 0 y = (a y).toReal ∧ ContinuousOn (fun t => RealMass u t y) (Ici 0) ∧
    ((∀ x, ContinuousOn (fun t => RealMass v t x) (Ici 0)) → ∀ t, 0 < t →
      HasDerivAt (fun s => RealMass u s y) ((inflow q v y t).toReal -
        RealMass u t y * totalRate q y) t) := by
  have hi : Loc (inflow q v y) := ⟨Measurable.tsum fun x => measurable_const.mul (mv x),
    _, ENNReal.ofReal_ne_top, fun _ ht => in_major bal hc hv y ht⟩
  have ho : Loc (outflow q u y) := by
    obtain ⟨B, hb, hu⟩ := (lu y).bound
    exact ⟨measurable_const.mul (lu y).meas, ENNReal.ofReal (totalRate q y) * B,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb,
      fun _ ht => mul_le_mul_of_nonneg_left (hu _ ht) bot_le⟩
  have eq (t : ℝ) (ht : 0 ≤ t) : RealMass u t y =
      (a y).toReal + primitive (inflow q v y) t - primitive (outflow q u y) t := by
    have e := congrArg ENNReal.toReal (he y t ht)
    rw [ENNReal.toReal_add ((lu y).finite ht) (ho.int_finite _),
      ENNReal.toReal_add (ha y) (hi.int_finite _), ho.convert_int ht, hi.convert_int ht] at e
    exact eq_sub_iff_add_eq.mpr e
  have cu : ContinuousOn (fun t => RealMass u t y) (Ici 0) :=
    ((continuousOn_const.add hi.prim_cont).sub ho.prim_cont).congr eq
  refine ⟨by simp [eq 0 le_rfl, primitive], cu, fun cv t ht => ?_⟩
  have oo (s : ℝ) : (outflow q u y s).toReal = RealMass u s y * totalRate q y := by
    rw [outflow, ENNReal.toReal_mul, ENNReal.toReal_ofReal (bal.pos y).le, mul_comm]; rfl
  have co : ContinuousOn (fun s => (outflow q u y s).toReal) (Ici 0) :=
    (cu.mul continuousOn_const).congr fun s _ => oo s
  rw [← oo]
  exact (((hi.prim_diff (in_cont bal hc hv cv y) ht).const_add _).sub
    (ho.prim_diff co ht)).congr_of_eventuallyEq ((eventually_ge_nhds ht).mono eq)

private lemma compare {f : ℝ → ℝ} {b d : ℝ} (hi : f 0 ≤ b) (hf : ContinuousOn f (Ici 0))
    (hd : ∀ t, 0 < t → ∃ a, HasDerivAt f a t ∧ a ≤ b * d - f t * d) :
    ∀ t, 0 ≤ t → f t ≤ b := by
  let g (t : ℝ) := (f t - b) * Real.exp (t * d)
  have derivg (t : ℝ) (ht : 0 < t) : ∃ a, HasDerivAt g a t ∧ a ≤ 0 := by
    obtain ⟨a, ha, hb⟩ := hd t ht
    refine ⟨_, (ha.sub_const b).mul ((hasDerivAt_id' t).mul_const d).exp, ?_⟩
    simp only [one_mul]
    linarith [mul_le_mul_of_nonneg_right hb (Real.exp_pos (t*d)).le]
  have hm : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      ((hf.sub continuousOn_const).mul (by fun_prop)) ?_ ?_
    · rw [interior_Ici]
      exact fun t ht => (derivg t ht).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro t ht
      obtain ⟨a, ha, hb⟩ := derivg t ht
      rwa [ha.deriv]
  intro t ht
  have hle := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  have hn : g 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi) (Real.exp_pos _).le
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_left (hle.trans hn) (Real.exp_pos _))

private lemma partial_upper (bal : Balance q π) (hc : 0 < C) (hj : IsJumpHold q P Y E)
    (ha : ∀ y, (P {ω | Y 0 ω = y}).toReal ≤ C * π y) (N : ℕ) :
    Upper π C (partialMass q P Y E N) ∧
      ∀ x, ContinuousOn (fun t => RealMass (partialMass q P Y E N) t x) (Ici 0) := by
  let _ := hj.1
  have lp (n : ℕ) (y : σ) : Loc (fun t => partialMass q P Y E n t y) := by
    refine ⟨Finset.measurable_fun_sum _ fun i _ => occ_meas hj i y,
      ∑ _i ∈ Finset.range n, (1 : ℝ≥0∞), by simp, fun t _ => ?_⟩
    exact Finset.sum_le_sum fun _ _ => prob_le_one
  induction N with
  | zero => simp [Upper, RealMass, partialMass, continuousOn_const]
  | succ n ih =>
    have reg := regular bal hc ih.1 (lp (n+1)) (fun y => (lp n y).meas)
      (fun y => measure_ne_top P _) (partial_eqn hj bal.toRates n)
    refine ⟨fun t ht y => ?_, fun y => (reg y).2.1⟩
    have hbound : RealMass (partialMass q P Y E (n+1)) t y ≤ C * π y := by
      refine compare (d := totalRate q y) ((reg y).1.trans_le (ha y)) (reg y).2.1
        (fun s hs => ⟨_, (reg y).2.2 ih.2 s hs, ?_⟩) t ht
      refine sub_le_sub ?_ le_rfl
      rw [mul_assoc]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (in_major bal hc ih.1 y hs.le)).trans
        (ENNReal.toReal_ofReal (mul_nonneg hc.le (mul_nonneg (bal.nnπ y) (bal.pos y).le))).le
    exact (ENNReal.ofReal_toReal ((lp _ y).finite ht)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hbound)

private lemma forward_mass (bal : Balance q π) (hc : 0 < C) (hj : IsJumpHold q P Y E)
    (ha : ∀ y, (P {ω | Y 0 ω = y}).toReal ≤ C * π y)
    (h₀ : HasSum (fun y => (P {ω | Y 0 ω = y}).toReal) 1) :
    Forward q π C (RealMass (mass q P Y E)) := by
  let _ := hj.1
  have hu : Upper π C (mass q P Y E) := by
    intro t ht y
    rw [mass, ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun n => (partial_upper bal hc hj ha n).1 t ht y
  have lm (y : σ) : Loc (fun t => mass q P Y E t y) :=
    ⟨Measurable.tsum fun i => occ_meas hj i y, _, ENNReal.ofReal_ne_top, fun t ht => hu t ht y⟩
  have reg := regular bal hc hu lm (fun y => (lm y).meas)
    (fun y => measure_ne_top P _) (mass_eqn hj bal.toRates)
  have cont := fun y => (reg y).2.1
  refine ⟨bal, hc, fun t ht y => ⟨ENNReal.toReal_nonneg, ?_⟩, cont, fun x t ht => ?_,
    h₀.congr_fun (fun y => (reg y).1)⟩
  · exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu t ht y)).trans
      (ENNReal.toReal_ofReal (mul_nonneg hc.le (bal.nnπ y))).le
  · have hd := (reg x).2.2 cont t ht
    rw [in_real bal hu x ht.le] at hd
    exact hd

end Equation

variable {π : σ → ℝ} {C : ℝ}

include h in
private lemma occ_total (n : ℕ) (s : ℝ) : ∑' y, occ q P Y E n s y = P (active q Y E n s) := by
  simpa [occ] using (fiberSum (P := P) (h.2.1 n) (fun _ => 1) (active q Y E n s)).symm

include h in
private lemma nonexplosion (hf : Forward q π C (RealMass (mass q P Y E))) :
    ∀ᵐ ω ∂P, Tendsto (jumpTime q Y E ω) atTop atTop := by
  let _ := h.1
  have live (t : ℝ) (ht : 0 ≤ t) : ∀ᵐ ω ∂P, ω ∈ ⋃ n, active q Y E n t := by
    have hd : Pairwise (Function.onFun (AEDisjoint P) (fun n => active q Y E n t)) := by
      intro m n hmn
      change P (active q Y E m t ∩ active q Y E n t) = 0
      suffices ∀ᵐ ω ∂P, ω ∉ active q Y E m t ∩ active q Y E n t by
        simpa [ae_iff] using this
      filter_upwards [monoTimes h hf.hr] with ω hw
      rintro ⟨ha, hb⟩
      rcases lt_or_gt_of_ne hmn with hl | hl
      · exact ha.2.not_ge ((hw hl).trans hb.1)
      · exact hb.2.not_ge ((hw hl).trans ha.1)
    apply (mem_ae_iff_prob_eq_one₀ (.iUnion fun n => activeMeas h n t)).mpr
    rw [measure_iUnion₀ hd (fun n => activeMeas h n t)]
    simp_rw [← occ_total h]
    rw [tsum_comm]
    have he := (hf.mass ht).tsum_eq
    have he' := congrArg ENNReal.ofReal he
    rw [ENNReal.ofReal_tsum_of_nonneg (f := RealMass (mass q P Y E) t)
      (fun _ => ENNReal.toReal_nonneg) (hf.mass ht).summable,
      ENNReal.ofReal_one] at he'
    refine Eq.trans (tsum_congr fun x => ?_) he'
    have hb : mass q P Y E t x ≤ 1 := by
      apply le_trans (b := ∑' n, P (active q Y E n t))
      · exact tsum_le_tsum fun n => measure_mono inter_subset_right
      rw [← measure_iUnion₀ hd (fun n => activeMeas h n t)]
      exact prob_le_one
    exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hb)).symm
  filter_upwards [monoTimes h hf.hr, ae_all_iff.mpr (fun n : ℕ => live n (Nat.cast_nonneg _))]
    with ω hw hω
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt B
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hω n)
  exact (eventually_ge_atTop (m+1)).mono fun i hi => (hn.trans hm.2).le.trans (hw hi)

include h in
private lemma mass_ident (hf : Forward q π C (RealMass (mass q P Y E)))
    {t : ℝ} (ht : 0 ≤ t) (y : σ) :
    (P {ω | stateAt q Y E ω t = y}).toReal = RealMass (mass q P Y E) t y := by
  have he := stateMeanSum h hf.hr (nonexplosion h hf) (fun x => if x = y then 1 else 0) ht
  have hm := stateMeas h hf.hr (nonexplosion h hf) ht
  have hset : NullMeasurableSet {ω | stateAt q Y E ω t = y} P :=
    hm.nullMeasurable (measurableSet_singleton y)
  have hi : (∫⁻ ω, (if stateAt q Y E ω t = y then 1 else 0) ∂P) =
      P {ω | stateAt q Y E ω t = y} := by
    simpa [Set.indicator] using lintegral_indicator_one₀ hset
  simp_rw [hi, integral_fiber (h.2.1 _)] at he
  exact congrArg ENNReal.toReal he

include h in
private lemma stationary (bal : Balance q π) :
    (∀ y, (P {ω | Y 0 ω = y}).toReal = π y) →
    (∀ᵐ ω ∂P, Tendsto (jumpTime q Y E ω) atTop atTop) ∧
      ∀ t, 0 ≤ t → ∀ y, (P {ω | stateAt q Y E ω t = y}).toReal = π y := by
  intro hi
  have hf := forward_mass bal zero_lt_one h (fun y => by rw [hi, one_mul])
    (bal.prob.congr_fun hi)
  refine ⟨nonexplosion h hf, fun t ht y => ?_⟩
  have hb (x : σ) : RealMass (mass q P Y E) t x ≤ π x := by simpa using (hf.bound t ht x).2
  rw [mass_ident h hf ht]
  refine (hb y).eq_or_lt.resolve_right fun hlt => ?_
  have he := (hf.mass ht).summable.tsum_lt_tsum hb hlt bal.prob.summable
  rw [(hf.mass ht).tsum_eq, bal.prob.tsum_eq] at he
  exact he.false

omit [DecidableEq σ] in
private lemma sum_mean {X : Ω → σ} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (f : σ → ℝ) (hfn : ∀ x, 0 ≤ f x) :
    (∫ ω, f (X ω) ∂P) = ∑' x, (P {ω | X ω = x}).toReal * f x := by
  have hm := (measurable_of_countable f).comp_aemeasurable hX
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => hfn _)
      hm.aestronglyMeasurable,
    ← lintegral_map' (f := fun x => ENNReal.ofReal (f x))
      (measurable_of_countable _).aemeasurable hX,
    lintegral_countable', ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (measure_ne_top _ _))]
  exact tsum_congr fun x => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hfn x),
      Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x), mul_comm]; rfl

include h in
private lemma point_forward (bal : Balance q π) {x₀ : σ} (hx : 0 < π x₀)
    (hi : ∀ᵐ ω ∂P, Y 0 ω = x₀) : Forward q π (π x₀)⁻¹ (RealMass (mass q P Y E)) := by
  let _ := h.1
  have hinit (y : σ) : (P {ω | Y 0 ω = y}).toReal = if y = x₀ then 1 else 0 := by
    have he : {ω | Y 0 ω = y} =ᵐ[P] { _ω | x₀ = y} := by
      filter_upwards [hi] with ω hw
      simp [hw]
    rw [measure_congr he]
    by_cases hy : y = x₀
    · simp [hy]
    · simp [hy, Ne.symm hy]
  refine forward_mass bal (inv_pos.mpr hx) h (fun y => ?_) ?_
  · rw [hinit]
    split
    · subst y; rw [inv_mul_cancel₀ hx.ne']
    exact mul_nonneg (inv_pos.mpr hx).le (bal.nnπ _)
  · simpa only [hinit] using (hasSum_ite_eq x₀ (1 : ℝ))

public lemma mixing {Λ : Set σ} (bal : Balance q π) (hs : ∀ x, 0 < π x ↔ x ∈ Λ) :
    IsErgodic q Λ ∧ ∀ x₀ ∈ Λ, ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
        (Y : ℕ → Ω → σ) (E : ℕ → Ω → ℝ),
        IsJumpHold q P Y E → (∀ᵐ ω ∂P, Y 0 ω = x₀) →
        ∀ f : σ → ℝ, (∀ x, 0 ≤ f x) → Summable (fun x => π x * f x) →
        Tendsto (fun t => ∫ ω, f (stateAt q Y E ω t) ∂P) atTop (𝓝 (∑' x, π x * f x)) := by
  constructor
  · refine ⟨π, ⟨bal.nnπ, bal.prob, fun _ _ _ _ _ hj => stationary hj bal⟩, ?_⟩
    intro x₀ hx Ω mΩ P Y E hj hi
    have hf := point_forward hj bal ((hs x₀).mpr hx) hi
    exact ⟨nonexplosion hj hf, fun y => (hf.converge y).congr'
      ((eventually_ge_atTop 0).mono fun _ ht => (mass_ident hj hf ht y).symm)⟩
  intro x₀ hx Ω mΩ P Y E hj hi f hfn hfs
  let _ := hj.1
  have hf := point_forward hj bal ((hs x₀).mpr hx) hi
  have he : Tendsto (fun t => ∑' x, RealMass (mass q P Y E) t x * f x) atTop
      (𝓝 (∑' x, π x * f x)) := by
    refine tendsto_tsum_of_dominated_convergence (hfs.mul_left (π x₀)⁻¹)
      (fun x => (hf.converge x).mul_const (f x)) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.bound t ht x).1 (hfn x)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hf.bound t ht x).2 (hfn x)
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [sum_mean (stateMeas hj hf.hr (nonexplosion hj hf) ht) f hfn]
  exact tsum_congr fun x => by rw [mass_ident hj hf ht]

end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted.Internal
