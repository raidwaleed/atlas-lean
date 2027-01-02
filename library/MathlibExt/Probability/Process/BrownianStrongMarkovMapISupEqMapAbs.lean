/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The Brownian reflection principle and the law of the running maximum

For a positive time, the probability that a continuous Brownian path reaches a level `a ≥ 0`
while ending at or below `b ≤ a` equals the Gaussian upper tail at `2 * a - b`.
The proof reflects the final increment after the first grid crossing and takes the mesh to zero.
The marginal law of the running maximum is the law of the absolute terminal value.

## References

* J.-F. Le Gall, *Intégration, Probabilités et Processus Aléatoires* (ENS lecture notes),
  Théorème 14.5.1, Théorème 14.5.2 and Corollaire 14.5.3.
* J.-F. Le Gall, *Brownian Motion, Martingales, and Stochastic Calculus*, Graduate Texts in
  Mathematics 274, Springer, 2016, Chapter 2,
  section "The strong Markov property of Brownian motion".
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology ProbabilityTheory

namespace MathlibExt.Probability.BrownianStrongMarkovWanted

/-- If a measurable `X` has a centred Gaussian law under `P`, then `-X` and `X` satisfy any
measurable predicate `p` with the same probability. -/
private theorem measure_neg_mem_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal 0 v) P) (hXm : Measurable X)
    {p : ℝ → Prop} (hp : MeasurableSet {x | p x}) :
    P {ω | p (-X ω)} = P {ω | p (X ω)} := by
  have hneg : HasLaw (-X) (gaussianReal 0 v) P := by
    simpa only [neg_zero] using gaussianReal_neg hX
  exact ((hneg.measurePreserving hXm.neg).measure_preimage hp.nullMeasurableSet).trans
    ((hX.measurePreserving hXm).measure_preimage hp.nullMeasurableSet).symm

private theorem increment_sign_symmetry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ) :
    P {ω | B t ω - B s ω < -c} = P {ω | c < B t ω - B s ω} := by
  have hlaw : HasLaw (fun ω ↦ B t ω - B s ω) (gaussianReal 0 (t - s)) P := by
    simpa only [add_tsub_cancel_of_le hst] using (hB.shift s).hasLaw_eval (t - s)
  simpa only [lt_neg] using measure_neg_mem_eq hlaw ((hBm t).sub (hBm s))
    (p := fun x ↦ c < x) (measurableSet_Ioi (a := c))

private theorem past_increment_sign_symmetry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun ω (u : Set.Iic s) ↦ B u ω) inferInstance] A) (c : ℝ) :
    P (A ∩ {ω | B t ω - B s ω < -c}) = P (A ∩ {ω | c < B t ω - B s ω}) := by
  have hi : IndepFun (fun ω ↦ B t ω - B s ω)
      (fun ω (u : Set.Iic s) ↦ B u ω) P := by
    have h := (hB.toIsPreBrownianReal.indepFun_shift s).comp
      (measurable_pi_apply (t - s)) measurable_id
    simpa only [Function.comp_def, add_tsub_cancel_of_le hst, id_eq] using h
  have hm : Measurable[MeasurableSpace.comap
      (fun ω ↦ B t ω - B s ω) inferInstance] (fun ω ↦ B t ω - B s ω) :=
    Measurable.of_comap_le le_rfl
  have hn := hi.symm.meas_inter (t := {ω | B t ω - B s ω < -c}) hA
    (measurableSet_lt hm measurable_const)
  have hp := hi.symm.meas_inter (t := {ω | c < B t ω - B s ω}) hA
    (measurableSet_lt measurable_const hm)
  exact hn.trans ((congrArg (P A * ·) (increment_sign_symmetry hB hBm hst c)).trans hp.symm)

private def firstCross {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (q : ℕ → ℝ≥0)
    (a : ℝ) (i : ℕ) : Set Ω :=
  {ω | a < B (q i) ω ∧ ∀ j : Fin i, B (q j) ω ≤ a}

private theorem measurable_firstCross {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (q : ℕ → ℝ≥0) (a : ℝ) (i : ℕ) : MeasurableSet (firstCross B q a i) := by
  simp only [firstCross, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt measurable_const (hBm (q i))).inter
    (MeasurableSet.iInter fun j : Fin i ↦ measurableSet_le (hBm (q j)) measurable_const)

private theorem measurable_firstCross_past {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} {q : ℕ → ℝ≥0} (hq : Monotone q) (a : ℝ) (i : ℕ) :
    MeasurableSet[MeasurableSpace.comap (fun ω (u : Set.Iic (q i)) ↦ B u ω)
      inferInstance] (firstCross B q a i) := by
  have hm (j : ℕ) (hj : j ≤ i) : Measurable[MeasurableSpace.comap
      (fun ω (u : Set.Iic (q i)) ↦ B u ω) inferInstance] (B (q j)) := by
    simpa only [Function.comp_def] using
      (measurable_pi_apply (⟨q j, hq hj⟩ : Set.Iic (q i))).comp
        (comap_measurable (fun ω (u : Set.Iic (q i)) ↦ B u ω))
  simp only [firstCross, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_lt measurable_const (hm i le_rfl)).inter
    (MeasurableSet.iInter fun j : Fin i ↦ measurableSet_le (hm j j.isLt.le) measurable_const)

private theorem disjoint_firstCross {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (q : ℕ → ℝ≥0) (a : ℝ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (firstCross B q a i) (firstCross B q a j) := by
  rw [Set.disjoint_left]
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact (not_lt_of_ge (hj.2 ⟨i, h⟩)) hi.1
  · exact (not_lt_of_ge (hi.2 ⟨j, h⟩)) hj.1

private theorem finite_crossing_symmetry {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) {q : ℕ → ℝ≥0} (hq : Monotone q)
    {t : ℝ≥0} (n : ℕ) (hqt : ∀ i ≤ n, q i ≤ t) (a c : ℝ) :
    P (⋃ i ∈ Finset.range (n + 1), firstCross B q a i ∩ {ω | B t ω + c < B (q i) ω}) =
      P (⋃ i ∈ Finset.range (n + 1), firstCross B q a i ∩ {ω | B (q i) ω < B t ω - c}) := by
  rw [measure_biUnion_finset, measure_biUnion_finset]
  · apply Finset.sum_congr rfl
    intro i hi
    have hL : {ω | B t ω + c < B (q i) ω} = {ω | B t ω - B (q i) ω < -c} := by
      ext ω; change (_ < _) ↔ (_ < _); constructor <;> intro h <;> linarith
    have hR : {ω | B (q i) ω < B t ω - c} = {ω | c < B t ω - B (q i) ω} := by
      ext ω; change (_ < _) ↔ (_ < _); constructor <;> intro h <;> linarith
    rw [hL, hR]
    exact past_increment_sign_symmetry hB hBm (hqt i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      (measurable_firstCross_past hq a i) c
  · intro i hi j hj hij
    exact (disjoint_firstCross q a hij).mono Set.inter_subset_left Set.inter_subset_left
  · intro i hi
    exact (measurable_firstCross hBm q a i).inter (measurableSet_lt (hBm _) ((hBm t).sub_const c))
  · intro i hi j hj hij
    exact (disjoint_firstCross q a hij).mono Set.inter_subset_left Set.inter_subset_left
  · intro i hi
    exact (measurable_firstCross hBm q a i).inter (measurableSet_lt ((hBm t).add_const c) (hBm _))

private noncomputable def grid (t : ℝ≥0) (n i : ℕ) : ℝ≥0 := (i : ℝ≥0) * t / (n + 1)

private theorem grid_mono (t : ℝ≥0) (n : ℕ) : Monotone (grid t n) := by
  intro i j hij
  dsimp [grid]
  gcongr

private theorem grid_le (t : ℝ≥0) (n : ℕ) {i : ℕ} (hi : i ≤ n + 1) : grid t n i ≤ t := by
  dsimp [grid]
  rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < n + 1)]
  calc
    (i : ℝ≥0) * t ≤ (n + 1) * t := by gcongr; exact_mod_cast hi
    _ = t * (n + 1) := mul_comm _ _

private theorem grid_dist (t : ℝ≥0) (n : ℕ) {i : ℕ} (hi : 0 < i) :
    dist (grid t n i) (grid t n (i - 1)) = (t : ℝ) / (n + 1) := by
  change dist (grid t n i : ℝ) (grid t n (i - 1) : ℝ) = _
  have hd : (grid t n i : ℝ) - (grid t n (i - 1) : ℝ) = (t : ℝ) / (n + 1) := by
    simp only [grid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hi.ne'), Nat.cast_one]
    ring
  rw [Real.dist_eq, hd, abs_of_nonneg (by positivity)]

private theorem grid_mesh_tendsto (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (t : ℝ) / (n + 1)) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp h)

private theorem grid_floor_tendsto {t : ℝ≥0} (ht : 0 < t) (s : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ grid t n ⌊(s : ℝ) / t * ((n : ℝ) + 1)⌋₊) atTop (𝓝 s) := by
  apply NNReal.tendsto_coe.mp
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hlim := (tendsto_nat_floor_mul_div_atTop (show (0 : ℝ) ≤ (s : ℝ) / t by positivity)).comp h
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simpa only [grid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
    NNReal.coe_one, div_mul_cancel₀ _ ht', Function.comp_def, div_mul_eq_mul_div] using
    hlim.mul_const (t : ℝ)

private theorem grid_floor_le {t : ℝ≥0} (ht : 0 < t) {s : ℝ≥0} (hs : s ≤ t) (n : ℕ) :
    ⌊(s : ℝ) / t * ((n : ℝ) + 1)⌋₊ ≤ n + 1 := by
  apply Nat.floor_le_of_le
  have hst : (s : ℝ) / t ≤ 1 := (div_le_one (by exact_mod_cast ht)).mpr (by exact_mod_cast hs)
  have h := mul_le_mul_of_nonneg_right hst (show 0 ≤ (n : ℝ) + 1 by positivity)
  simpa using h

private theorem crossing_overshoot_eventually {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hcont : ∀ ω, Continuous fun t ↦ B t ω)
    (ω : Ω) {t : ℝ≥0} (ht : 0 < t) {a : ℝ} (h0 : B 0 ω < a)
    (hs : ∃ s : Set.Icc (0 : ℝ≥0) t, a < B s ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ i ≤ n + 1,
      ω ∈ firstCross B (grid t n) a i ∧ B (grid t n i) ω < a + ε := by
  obtain ⟨s, hs⟩ := hs
  have hlim := ((hcont ω).tendsto s).comp (grid_floor_tendsto ht s)
  have hsample := hlim.eventually (Ioi_mem_nhds hs)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (hcont ω).continuousOn) ε hε
  have hmesh := (grid_mesh_tendsto t).eventually (Iio_mem_nhds hδ)
  filter_upwards [hsample, hmesh] with n hn hdn
  have hex : ∃ i : ℕ, a < B (grid t n i) ω := ⟨_, hn⟩
  let i := Nat.find hex
  have hic : a < B (grid t n i) ω := Nat.find_spec hex
  have hib : i ≤ n + 1 := (Nat.find_min' hex hn).trans (grid_floor_le ht s.2.2 n)
  have hip : 0 < i := by
    by_contra h
    have hiz : i = 0 := Nat.eq_zero_of_not_pos h
    simp only [hiz, grid, Nat.cast_zero, zero_mul, zero_div] at hic
    exact (not_lt_of_ge h0.le) hic
  have hcross : ω ∈ firstCross B (grid t n) a i := by
    refine ⟨hic, ?_⟩
    intro j
    exact le_of_not_gt (Nat.find_min hex j.isLt)
  have hprev : B (grid t n (i - 1)) ω ≤ a :=
    le_of_not_gt (Nat.find_min hex (Nat.sub_lt hip (by decide)))
  have hm1 : grid t n i ∈ Set.Icc (0 : ℝ≥0) t := ⟨bot_le, grid_le t n hib⟩
  have hm2 : grid t n (i - 1) ∈ Set.Icc (0 : ℝ≥0) t :=
    ⟨bot_le, grid_le t n ((Nat.sub_le i 1).trans hib)⟩
  have hd := huc _ hm1 _ hm2 (by simpa only [grid_dist t n hip] using hdn)
  have hdiff := (abs_lt.mp (show |B (grid t n i) ω - B (grid t n (i - 1)) ω| < ε from hd)).2
  exact ⟨i, hib, hcross, by linarith⟩

private theorem bounded_path {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun t ↦ B t ω) (ω : Ω) (t : ℝ≥0) :
    BddAbove (Set.range fun s : Set.Icc (0 : ℝ≥0) t ↦ B s ω) := by
  have hc : Continuous fun s : Set.Icc (0 : ℝ≥0) t ↦ B s ω :=
    (hcont ω).comp continuous_subtype_val
  simpa only [Set.image_univ] using isCompact_univ.bddAbove_image hc.continuousOn

-- A first-crossing grid point converges to the barrier from above. Hence any test that
-- is constant on a right neighbourhood of the barrier eventually gives its barrier value.
private theorem crossing_test_eventually {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hcont : ∀ ω, Continuous fun t ↦ B t ω) (ω : Ω) {t : ℝ≥0} (ht : 0 < t)
    {a : ℝ} (h0 : B 0 ω < a) (test : ℝ → Prop)
    (hloc : ∃ δ > 0, ∀ z, a < z → z < a + δ → (test z ↔ test a)) :
    ∀ᶠ n : ℕ in atTop, (∃ i ≤ n + 1, ω ∈ firstCross B (grid t n) a i ∧
      test (B (grid t n i) ω)) ↔ a < ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω ∧ test a := by
  have : Nonempty (Set.Icc (0 : ℝ≥0) t) := ⟨⟨0, bot_le, bot_le⟩⟩
  by_cases hS : a < ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω
  · obtain ⟨δ, hδ, hh⟩ := hloc
    have hs := (lt_ciSup_iff (bounded_path hcont ω t)).mp hS
    filter_upwards [crossing_overshoot_eventually hcont ω ht h0 hs hδ] with n h
    obtain ⟨i, hi, hc, hz⟩ := h
    have he := hh _ hc.1 hz
    constructor
    · rintro ⟨j, _, hj, hv⟩
      have hji : j = i := by
        by_contra hn
        exact Set.disjoint_left.mp (disjoint_firstCross (grid t n) a hn) hj hc
      exact ⟨hS, he.mp (hji ▸ hv)⟩
    · rintro ⟨_, hv⟩
      exact ⟨i, hi, hc, he.mpr hv⟩
  · apply Eventually.of_forall
    intro n
    constructor
    · rintro ⟨i, hi, hc, _⟩
      exact (hS (hc.1.trans_le (le_ciSup (bounded_path hcont ω t)
        ⟨grid t n i, bot_le, grid_le t n hi⟩))).elim
    · rintro ⟨h, _⟩
      exact (hS h).elim

private theorem locally_lt_right {a v : ℝ} (hv : v ≠ a) :
    ∃ δ > 0, ∀ z, a < z → z < a + δ → (v < z ↔ v < a) := by
  rcases lt_or_gt_of_ne hv with h | h
  · exact ⟨1, one_pos, fun _ hz _ ↦ iff_of_true (h.trans hz) h⟩
  · refine ⟨v - a, sub_pos.mpr h, fun z _ hz ↦ iff_of_false ?_ h.not_gt⟩
    linarith

private theorem locally_gt_right {a v : ℝ} (hv : v ≠ a) :
    ∃ δ > 0, ∀ z, a < z → z < a + δ → (z < v ↔ a < v) := by
  rcases lt_or_gt_of_ne hv with h | h
  · exact ⟨1, one_pos, fun _ hz _ ↦ iff_of_false (h.trans hz).not_gt h.not_gt⟩
  · refine ⟨v - a, sub_pos.mpr h, fun z _ hz ↦ iff_of_true ?_ h⟩
    linarith

private theorem measurable_sup {Ω : Type*} [MeasurableSpace Ω]
    {B : ℝ≥0 → Ω → ℝ} (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t ↦ B t ω) (t : ℝ≥0) :
    Measurable fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω := by
  obtain ⟨T, hTc, hTd⟩ := TopologicalSpace.exists_countable_dense (Set.Icc (0 : ℝ≥0) t)
  have := hTc.to_subtype
  have h (ω : Ω) : ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω = ⨆ s : T, B (s : Set.Icc (0 : ℝ≥0) t) ω :=
    (hTd.ciSup' ((hcont ω).comp continuous_subtype_val)).symm
  simp only [h]
  exact Measurable.iSup fun s ↦ hBm _

/-- For a Brownian motion `B` and a time `t > 0`, `B t` almost surely avoids any given value
`v`. -/
private theorem ae_eval_ne {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {t : ℝ≥0} (ht : 0 < t)
    (v : ℝ) : ∀ᵐ ω ∂P, B t ω ≠ v := by
  have : NullSingletonClass (gaussianReal 0 t) := nullSingletonClass_gaussianReal ht.ne'
  exact ((hB.hasLaw_eval t).ae_iff (p := fun x ↦ x ≠ v)
    (measurableSet_setOfPred.mp (measurableSet_singleton v).compl)).2 ((gaussianReal 0 t).ae_ne v)

private theorem joint_reflection_strict {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous fun t ↦ B t ω)
    {t : ℝ≥0} (ht : 0 < t) {a b : ℝ} (ha : 0 < a) (hb : b ≤ a) :
    P {ω | a < ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω ∧ B t ω < b} = P {ω | 2 * a - b < B t ω} := by
  let c := a - b
  let L (n : ℕ) := ⋃ i ∈ Finset.range (n + 2), firstCross B (grid t n) a i ∩
    {ω | B t ω + c < B (grid t n i) ω}
  let R (n : ℕ) := ⋃ i ∈ Finset.range (n + 2), firstCross B (grid t n) a i ∩
    {ω | B (grid t n i) ω < B t ω - c}
  have : IsProbabilityMeasure P := (hB.hasLaw_eval t).isProbabilityMeasure
  have hne := ae_eval_ne hB ht
  have hS := measurable_sup hBm hcont t
  have hmL (n : ℕ) : MeasurableSet (L n) := by
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      (measurable_firstCross hBm _ _ _).inter (measurableSet_lt ((hBm t).add_const c) (hBm _))
  have hmR (n : ℕ) : MeasurableSet (R n) := by
    exact MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun _ ↦
      (measurable_firstCross hBm _ _ _).inter (measurableSet_lt (hBm _) ((hBm t).sub_const c))
  have hL := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ := P)
    (A := {ω | a < ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω} ∩ {ω | B t ω < b})
    ((measurableSet_lt measurable_const hS).inter (measurableSet_lt (hBm t) measurable_const))
    hmL (by
      filter_upwards [hB.eval_zero_ae_eq_zero, hne b] with ω hz hv
      have hd : B t ω + c ≠ a := by intro he; apply hv; dsimp [c] at he; linarith
      have h := crossing_test_eventually hcont ω ht (hz ▸ ha) (fun z ↦ B t ω + c < z)
        (locally_lt_right hd)
      have hcut : B t ω + c < a ↔ B t ω < b := by dsimp [c]; constructor <;> intro he <;> linarith
      simpa only [L, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, exists_prop, hcut] using h)
  have hR := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ := P)
    (A := {ω | 2 * a - b < B t ω}) (measurableSet_lt measurable_const (hBm t)) hmR (by
      filter_upwards [hB.eval_zero_ae_eq_zero, hne (2 * a - b)] with ω hz hv
      have hd : B t ω - c ≠ a := by intro he; apply hv; dsimp [c] at he; linarith
      have h := crossing_test_eventually hcont ω ht (hz ▸ ha) (fun z ↦ z < B t ω - c)
        (locally_gt_right hd)
      have hcut : (a < ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω ∧ a < B t ω - c) ↔ 2 * a - b < B t ω := by
        constructor
        · rintro ⟨_, h⟩; dsimp [c] at h; linarith
        · intro hv
          have hle := le_ciSup (bounded_path hcont ω t) (⟨t, bot_le, le_rfl⟩ : Set.Icc 0 t)
          constructor
          · linarith
          · dsimp [c]; linarith
      simpa only [R, Set.mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, exists_prop, hcut] using h)
  have he (n : ℕ) : P (L n) = P (R n) :=
    finite_crossing_symmetry hB hBm (grid_mono t n) (n + 1) (fun i hi ↦ grid_le t n hi) a c
  exact tendsto_nhds_unique (hL.congr he) hR

private theorem measure_neg_bt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (t : ℝ≥0) (a : ℝ) :
    P {ω | B t ω ≤ -a} = P {ω | a ≤ B t ω} := by
  simpa only [le_neg] using measure_neg_mem_eq (hB.toIsPreBrownianReal.hasLaw_eval t) (hBm t)
    (p := fun x ↦ a ≤ x) (measurableSet_Ici (a := a))

/-- For a Brownian motion `B` with continuous paths and measurable coordinates, and for `t > 0`,
`a > 0` and `b ≤ a`, the probability that the running maximum up to `t` is at least `a` while
`B t < b` equals the probability that `2 * a - b ≤ B t`. -/
private theorem joint_reflection {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hBm : ∀ t, Measurable (B t)) (hcont : ∀ ω, Continuous fun t ↦ B t ω)
    {t : ℝ≥0} (ht : 0 < t) {a b : ℝ} (ha : 0 < a) (hb : b ≤ a) :
    P {ω | a ≤ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω ∧ B t ω < b} = P {ω | 2 * a - b ≤ B t ω} := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval t).isProbabilityMeasure
  let d (n : ℕ) : ℝ := a / (n + 2)
  have hd (n : ℕ) : 0 < d n := by positivity
  have hda (n : ℕ) : d n < a := div_lt_self ha (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  have hlim : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hu (x y : ℝ) : ∀ᶠ n in atTop, y - d n < x ↔ y ≤ x := by
    by_cases h : y ≤ x
    · exact .of_forall fun n ↦ iff_of_true (by linarith [hd n]) h
    · filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.2 (not_le.1 h)))] with n hn
      exact iff_of_false (by linarith) h
  have hl (x y : ℝ) : ∀ᶠ n in atTop, x < y - d n ↔ x < y := by
    by_cases h : x < y
    · filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.2 h))] with n hn
      exact iff_of_true (by linarith) h
    · exact .of_forall fun n ↦ iff_of_false (by linarith [hd n]) h
  have hmS := measurable_sup hBm hcont t
  have hL := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ := P)
    (As := fun n ↦ {ω | a - d n < ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω ∧ B t ω < b - d n})
    (A := {ω | a ≤ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω ∧ B t ω < b})
    ((measurableSet_le measurable_const hmS).inter (measurableSet_lt (hBm t) measurable_const))
    (fun n ↦ (measurableSet_lt measurable_const hmS).inter
      (measurableSet_lt (hBm t) measurable_const))
    (.of_forall fun ω ↦ by
      filter_upwards [hu (⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω) a, hl (B t ω) b] with n hn hm
      exact and_congr hn hm)
  have hR := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop (μ := P)
    (As := fun n ↦ {ω | 2 * a - b - d n < B t ω}) (A := {ω | 2 * a - b ≤ B t ω})
    (measurableSet_le measurable_const (hBm t))
    (fun n ↦ measurableSet_lt measurable_const (hBm t)) (.of_forall fun ω ↦ hu (B t ω) _)
  refine tendsto_nhds_unique (hL.congr fun n ↦ ?_) hR
  rw [joint_reflection_strict hB hBm hcont ht (sub_pos.2 (hda n)) (by linarith),
    show 2 * (a - d n) - (b - d n) = 2 * a - b - d n by ring]

/-- **The running maximum has the law of `|B_t|`.** For a Brownian motion `B` with continuous
paths and measurable coordinates and `t > 0`, `S_t = sup_{s ≤ t} B s` has the same law as
`|B_t|` (Le Gall, ENS notes *Intégration, Probabilités et Processus Aléatoires*,
Théorème 14.5.2, second assertion). -/
theorem IsBrownianReal.map_iSup_eq_map_abs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t ↦ B t ω) {t : ℝ≥0} (ht : 0 < t) :
    P.map (fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω) = P.map (fun ω ↦ |B t ω|)
    := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval t).isProbabilityMeasure
  have hle (ω : Ω) (s : Set.Icc (0 : ℝ≥0) t) : B s ω ≤ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω :=
    le_ciSup (bounded_path hcont ω t) s
  refine Measure.ext_of_Ici _ _ fun a ↦ ?_
  rw [Measure.map_apply (measurable_sup hBm hcont t) measurableSet_Ici,
    Measure.map_apply (f := fun ω ↦ |B t ω|) (by fun_prop) measurableSet_Ici]
  rcases le_or_gt a 0 with ha | ha
  · refine measure_congr ?_
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hω
    exact iff_of_true ((ha.trans hω.ge).trans (hle ω ⟨0, le_rfl, bot_le⟩)) (ha.trans (abs_nonneg _))
  · -- Split both events according to whether `B t < a`.
    have hm : MeasurableSet {ω | B t ω < a} := measurableSet_lt (hBm t) measurable_const
    rw [← measure_inter_add_sdiff _ hm, ← measure_inter_add_sdiff ((fun ω ↦ |B t ω|) ⁻¹' _) hm]
    congr 1
    · refine (joint_reflection hB hBm hcont ht ha le_rfl).trans ?_
      rw [show 2 * a - a = a by ring, ← measure_neg_bt hB hBm t a]
      congr 1 with ω
      change B t ω ≤ -a ↔ a ≤ |B t ω| ∧ B t ω < a
      rw [le_abs]
      constructor
      · exact fun h ↦ ⟨.inr (by linarith), by linarith⟩
      · rintro ⟨h | h, h'⟩ <;> linarith
    · congr 1 with ω
      exact and_congr_left fun h ↦ iff_of_true ((not_lt.1 h).trans (hle ω ⟨t, bot_le, le_rfl⟩))
        ((not_lt.1 h).trans (le_abs_self _))

/-- **Reflection principle.** For a Brownian motion `B` with continuous paths,
`S_t = sup_{s ≤ t} B s`, `t > 0`, `a ≥ 0` and `b ≤ a`, `P(S_t ≥ a, B_t ≤ b) = P(B_t ≥ 2a - b)`
(Le Gall, ENS notes *Intégration, Probabilités et Processus Aléatoires*, Théorème 14.5.2, proved
by applying the strong Markov property at the hitting time of `a`). -/
theorem IsBrownianReal.reflection_principle {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (hcont : ∀ ω, Continuous fun t ↦ B t ω) {t : ℝ≥0} (ht : 0 < t) {a b : ℝ} (ha : 0 ≤ a)
    (hba : b ≤ a) :
    P {ω | a ≤ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω ∧ B t ω ≤ b} = P {ω | 2 * a - b ≤ B t ω} := by
  -- A Brownian coordinate need only be a.e. measurable for the original σ-algebra. Complete
  -- it without changing the mass of any set or adding a hypothesis to the reflection law.
  let B' (u : ℝ≥0) (ω : NullMeasurableSpace Ω P) : ℝ := B u ω
  have hBm (u : ℝ≥0) : Measurable (B' u) := (hB.aemeasurable u).nullMeasurable.measurable'
  have hB' : IsBrownianReal B' P.completion := by
    constructor
    · constructor
      intro I
      have h := hB.hasLaw I
      have hm : Measurable (fun ω : NullMeasurableSpace Ω P ↦ I.restrict (B' · ω)) :=
        h.aemeasurable.nullMeasurable.measurable'
      refine ⟨hm.aemeasurable, ?_⟩
      ext s hs
      calc
        _ = P.completion ((fun ω : NullMeasurableSpace Ω P ↦ I.restrict (B' · ω)) ⁻¹' s) :=
          Measure.map_apply hm hs
        _ = P ((fun ω ↦ I.restrict (B · ω)) ⁻¹' s) := rfl
        _ = _ := by rw [← Measure.map_apply_of_aemeasurable h.aemeasurable hs, h.map_eq]
    · exact Eventually.of_forall hcont
  rcases ha.eq_or_lt with rfl | ha
  · refine (measure_congr (t := {ω | B' t ω ≤ b}) ?_).trans ?_
    · filter_upwards [hB'.eval_zero_ae_eq_zero] with ω hω
      exact and_iff_right
        (hω.ge.trans (le_ciSup (bounded_path hcont ω t) (⟨0, bot_le, bot_le⟩ : Set.Icc 0 t)))
    · simpa only [neg_neg, mul_zero, zero_sub] using! measure_neg_bt hB' hBm t (-b)
  · refine (measure_congr ?_).trans (joint_reflection hB' hBm hcont ht ha hba)
    filter_upwards [ae_eval_ne hB' ht b] with ω h
    exact and_congr_right fun _ ↦ ⟨fun h' ↦ h'.lt_of_ne h, le_of_lt⟩

end MathlibExt.Probability.BrownianStrongMarkovWanted
