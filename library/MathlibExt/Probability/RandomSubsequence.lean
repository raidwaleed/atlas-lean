/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Measurable random subsequences

First restrict to visits to a bounded ball, whose radius can depend on the sample.
Then refine the subsequence one coordinate at a time by approaching its lower limit.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace MathlibExt

section

variable {Ω : Type*} [MeasurableSpace Ω] {s : Set Ω}

-- At each step take the first later hit. Outside s every later index is admissible.
private lemma measurable_hits (hs : MeasurableSet s) (P : ℕ → ℕ → Ω → Prop)
    (hm : ∀ k n, MeasurableSet {w | P k n w})
    (hf : ∀ k w, w ∈ s → ∃ᶠ n in atTop, P k n w) :
    ∃ τ : ℕ → Ω → ℕ, (∀ w, StrictMono (fun k ↦ τ k w)) ∧ (∀ k, Measurable (τ k)) ∧
      ∀ w ∈ s, ∀ k, P k (τ k w) w := by
  classical
  let hit (k : ℕ) (u : Ω → ℕ) (w : Ω) (n : ℕ) := u w < n ∧ (w ∉ s ∨ P k n w)
  have ex (k : ℕ) (u : Ω → ℕ) (w : Ω) : ∃ n, hit k u w n := by
    by_cases hw : w ∈ s
    · obtain ⟨n, hn, hp⟩ := frequently_atTop'.mp (hf k w hw) (u w)
      exact ⟨n, hn, .inr hp⟩
    · exact ⟨u w + 1, Nat.lt_succ_self _, .inl hw⟩
  let t : ℕ → Ω → ℕ := Nat.rec (motive := fun _ ↦ Ω → ℕ) (fun _ ↦ 0)
    fun k u w ↦ Nat.find (ex k u w)
  have mt : ∀ k, Measurable (t k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact measurable_find (p := hit k (t k)) (ex k (t k)) fun n ↦
        (measurableSet_lt ih measurable_const).inter (hs.compl.union (hm k n))
  have step (k : ℕ) (w : Ω) : t k w < t (k + 1) w ∧ (w ∉ s ∨ P k (t (k + 1) w) w) :=
    Nat.find_spec (ex k (t k) w)
  exact ⟨fun k ↦ t (k + 1), fun w ↦ strictMono_nat_of_lt_succ fun k ↦ (step (k + 1) w).1,
    fun k ↦ mt (k + 1), fun w hw k ↦ (step k w).2.resolve_left (not_not.mpr hw)⟩

-- Below the lower limit we have an eventual bound. For the upper bound select
-- visits within a decreasing tolerance of that limit.
private lemma scalar_subsequence (hs : MeasurableSet s) {f : ℕ → Ω → ℝ}
    (hf : ∀ n, Measurable (f n)) {R : Ω → ℝ} (hb : ∀ w ∈ s, ∀ n, |f n w| ≤ R w) :
    ∃ τ : ℕ → Ω → ℕ, (∀ w, StrictMono (fun k ↦ τ k w)) ∧ (∀ k, Measurable (τ k)) ∧
      ∀ w ∈ s, ∃ a, Tendsto (fun k ↦ f (τ k w) w) atTop (𝓝 a) := by
  let a w := liminf (fun n ↦ f n w) atTop
  have ha : Measurable a := Measurable.liminf hf
  let P (k n : ℕ) (w : Ω) := f n w < a w + 1 / ((k : ℝ) + 1)
  have hm (k n) : MeasurableSet {w | P k n w} :=
    measurableSet_lt (hf n) (ha.add_const _)
  have freq (k w) (hw : w ∈ s) : ∃ᶠ n in atTop, P k n w := by
    have upper (n) : f n w ≤ R w := (abs_le.mp (hb w hw n)).2
    exact frequently_lt_of_liminf_lt (isCoboundedUnder_ge_of_le atTop upper)
      (lt_add_of_pos_right _ (by positivity))
  obtain ⟨τ, hτ, mτ, hit⟩ := measurable_hits hs P hm freq
  refine ⟨τ, hτ, mτ, fun w hw ↦ ⟨a w, tendsto_order.mpr ⟨?_, ?_⟩⟩⟩
  · intro b hba
    have lower (n) : -R w ≤ f n w := (abs_le.mp (hb w hw n)).1
    exact (hτ w).tendsto_atTop.eventually (eventually_lt_of_lt_liminf hba
      (isBoundedUnder_of_eventually_ge (Eventually.of_forall lower)))
  · intro b hab
    have ht : Tendsto (fun k : ℕ ↦ a w + 1 / ((k : ℝ) + 1)) atTop (𝓝 (a w)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (a w)
    exact (ht.eventually (gt_mem_nhds hab)).mono fun k hk ↦ lt_trans (hit w hw k) hk

variable {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma select_coordinates (hX : Measurable (fun p : Ω × ℕ ↦ X p.2 p.1))
    (hs : MeasurableSet s) {R : Ω → ℝ} (hR : Measurable R)
    (hf : ∀ w ∈ s, ∃ᶠ n in atTop, ‖X n w‖ < R w) (t : Finset (Fin d)) :
    ∃ τ : ℕ → Ω → ℕ, (∀ w, StrictMono (fun k ↦ τ k w)) ∧ (∀ k, Measurable (τ k)) ∧
      ∀ w ∈ s, (∀ k, ‖X (τ k w) w‖ ≤ R w) ∧
        ∀ i ∈ t, ∃ a, Tendsto (fun k ↦ X (τ k w) w i) atTop (𝓝 a) := by
  induction t using Finset.induction_on with
  | empty =>
    have mx (n) : Measurable (X n) := hX.comp (measurable_id.prodMk measurable_const)
    obtain ⟨τ, hτ, mτ, hit⟩ := measurable_hits hs (fun _ n w ↦ ‖X n w‖ < R w)
      (fun _ n ↦ measurableSet_lt (mx n).norm hR) (fun _ ↦ hf)
    exact ⟨τ, hτ, mτ, fun w hw ↦ ⟨fun k ↦ (hit w hw k).le, by simp⟩⟩
  | @insert i t _ ih =>
    obtain ⟨τ, hτ, mτ, prev⟩ := ih
    let f (n : ℕ) (w : Ω) := X (τ n w) w i
    have mf (n) : Measurable (f n) :=
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp
        (hX.comp (measurable_id.prodMk (mτ n)))
    have hb (w) (hw : w ∈ s) (n) : |f n w| ≤ R w := by
      rw [← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (X (τ n w) w) i).trans ((prev w hw).1 n)
    obtain ⟨σ, hσ, mσ, conv⟩ := scalar_subsequence hs mf hb
    have mt : Measurable (fun p : Ω × ℕ ↦ τ p.2 p.1) := measurable_from_prod_countable_left mτ
    refine ⟨fun k w ↦ τ (σ k w) w, fun w ↦ (hτ w).comp (hσ w),
      fun k ↦ mt.comp (measurable_id.prodMk (mσ k)), fun w hw ↦ ⟨fun k ↦ (prev w hw).1 _, ?_⟩⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact conv w hw
    · obtain ⟨a, ha⟩ := (prev w hw).2 j hj
      exact ⟨a, ha.comp (hσ w).tendsto_atTop⟩

end

/-- On a probability space with sub-σ-field `G`, let `X` be a sequence of `G`-measurable
vectors in `ℝᵈ` whose norms have finite lower limit almost surely. There are `G`-measurable
natural-valued indices `τ k`, strictly increasing at every sample point, and a `G`-measurable
vector `Y` such that each diagonal sample `w ↦ X (τ k w) w` is `G`-measurable and these
samples converge to `Y` almost surely. -/
public theorem measurable_random_subsequence {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (d : ℕ)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (_hG : G ≤ m) (hX : ∀ n, Measurable[G] (X n))
    (hfin : ∀ᵐ w ∂μ, liminf (fun n ↦ ENNReal.ofReal ‖X n w‖) atTop < ⊤) :
    ∃ (τ : ℕ → Ω → ℕ) (Y : Ω → EuclideanSpace ℝ (Fin d)),
      (∀ w, StrictMono (fun k ↦ τ k w)) ∧ (∀ k, Measurable[G] (τ k)) ∧ Measurable[G] Y ∧
      (∀ k, Measurable[G] (fun w ↦ X (τ k w) w)) ∧
      ∀ᵐ w ∂μ, Tendsto (fun k ↦ X (τ k w) w) atTop (𝓝 (Y w)) := by
  let : MeasurableSpace Ω := G
  let L w := liminf (fun n ↦ ENNReal.ofReal ‖X n w‖) atTop
  let s := {w | L w < ⊤}
  let R w := (L w).toReal + 1
  have hL : Measurable L := Measurable.liminf fun n ↦ (hX n).norm.ennreal_ofReal
  have hs : MeasurableSet s := measurableSet_lt hL measurable_const
  have hR : Measurable R := hL.ennreal_toReal.add_const 1
  have hf (w) (hw : w ∈ s) : ∃ᶠ n in atTop, ‖X n w‖ < R w := by
    have h : L w < ENNReal.ofReal (R w) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (ne_of_lt hw)).mpr (lt_add_one _)
    apply (frequently_lt_of_liminf_lt (h := h)).mono
    intro n hn
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.toReal_lt_of_lt_ofReal hn
  have mx : Measurable (fun p : Ω × ℕ ↦ X p.2 p.1) := measurable_from_prod_countable_left hX
  obtain ⟨τ, hτ, mτ, h⟩ := select_coordinates (X := X) mx hs hR hf Finset.univ
  let Z (k : ℕ) (w : Ω) := X (τ k w) w
  have mZ (k) : Measurable (Z k) := mx.comp (measurable_id.prodMk (mτ k))
  -- The real liminf is measurable everywhere, even off the event of convergence.
  let y (w : Ω) (i : Fin d) := liminf (fun k ↦ Z k w i) atTop
  have my : Measurable y := measurable_pi_iff.mpr fun i ↦ Measurable.liminf fun k ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (mZ k)
  refine ⟨τ, fun w ↦ WithLp.toLp 2 (y w), hτ, mτ,
    (WithLp.measurable_toLp 2 _).comp my, mZ, hfin.mono fun w hw ↦ ?_⟩
  have ht : Tendsto (fun k i ↦ Z k w i) atTop (𝓝 (y w)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    obtain ⟨a, ha⟩ := (h w hw).2 i (Finset.mem_univ _)
    change Tendsto (fun k ↦ X (τ k w) w i) atTop (𝓝 (liminf (fun k ↦ X (τ k w) w i) atTop))
    rwa [ha.liminf_eq]
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).tendsto (y w)).comp ht

end MathlibExt
