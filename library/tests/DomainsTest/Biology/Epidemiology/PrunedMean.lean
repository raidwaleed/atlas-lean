/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.PrunedMean
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for the continuity of the mean of pruned functionals

* Let `t > 0`. If the number alive at `t` before deletion has finite mean, then on the measurable
  programs the mean number alive at `t` after pruning is uniformly continuous for the distance
  `sup_{s ≤ t} |α(s) - β(s)|`.
* For `t > 0`, the mean of the indicator of survival past `t` is uniformly continuous for the same
  distance, on the programs for which this indicator is almost everywhere measurable.
* The theorem gives that a constant functional with a finite value has finite mean under every
  program.
* The condition on the path up to `t > 0` cannot be dropped. On an immortal line of descent, with
  one child for each individual at age one, the indicator of infinitely many births after time zero
  is monotone with pruning and at most one, with almost everywhere measurable values under the
  constant programs. Its mean is one under the program zero, and zero under every constant program
  with a positive value.
-/

open Pruned Set MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] (L : Law Ω U)

/-! ### The number alive at the horizon -/

private lemma population_upTo (t : ℝ≥0) : MonotoneUpTo t (population t) :=
  ⟨population_mono t, fun _ _ _ _ _ _ h => h t le_rfl⟩

-- Under a measurable program each address is retained on a measurable event.
private lemma measurableSet_live {α : Program} (hα : Measurable α) (a : Addr) :
    MeasurableSet {w : Ω × U | live (L.tree w.1) (L.marks w.2) α a} := by
  induction a with
  | nil => simp [live]
  | cons j a ih =>
    have hb : Measurable fun w : Ω × U => (L.tree w.1).birth (j :: a) :=
      (L.times (j :: a)).comp measurable_fst
    have h1 : MeasurableSet {w : Ω × U | (L.tree w.1).birth (j :: a) < ∞} :=
      measurableSet_lt hb measurable_const
    have h2 : MeasurableSet {w : Ω × U |
        (α ((L.tree w.1).birth (j :: a)).toNNReal).val < L.marks w.2 (j :: a)} :=
      measurableSet_lt (measurable_subtype_coe.comp (hα.comp hb.ennreal_toNNReal))
        ((L.measurable (j :: a)).comp measurable_snd)
    simpa only [live, ofPred_and] using h1.inter (h2.inter ih)

private lemma population_eq_tsum (t : ℝ≥0) (z : Tree) (s : Set Addr) :
    population t z s =
      ∑' a, {a ∈ s | z.birth a ≤ t ∧ (t : ℝ≥0∞) < z.birth a + z.life a}.indicator 1 a := by
  rw [population, ← tsum_subtype]
  simp

private lemma measurable_population {α : Program} (hα : Measurable α) (t : ℝ≥0) :
    Measurable (value L (population t) α) := by
  have h : value L (population t) α = fun w => ∑' a, {w : Ω × U |
      live (L.tree w.1) (L.marks w.2) α a ∧ (L.tree w.1).birth a ≤ t ∧
        (t : ℝ≥0∞) < (L.tree w.1).birth a + (L.tree w.1).life a}.indicator 1 w := by
    funext w
    exact population_eq_tsum t _ _
  rw [h]
  refine Measurable.tsum fun a => measurable_one.indicator ?_
  have hb : Measurable fun w : Ω × U => (L.tree w.1).birth a := (L.times a).comp measurable_fst
  have hl : Measurable fun w : Ω × U => (L.tree w.1).life a := (L.lifetimes a).comp measurable_fst
  exact (measurableSet_live L hα a).inter
    ((measurableSet_le hb measurable_const).inter (measurableSet_lt measurable_const (hb.add hl)))

/-- If the number alive at `t` before deletion has finite mean, the mean number alive at `t` is
uniformly continuous on the measurable programs. -/
example (t : ℝ≥0) (ht : 0 < t) (hfin : ∫⁻ ω, population t (L.tree ω) univ ∂L.μ < ∞) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ α β : Program, Measurable α → Measurable β →
      (∀ s ≤ t, |(α s : ℝ) - β s| ≤ η) →
      |(mean L (population t) α).toReal - (mean L (population t) β).toReal| ≤ ε := by
  have hm : Measurable fun ω => population t (L.tree ω) univ := by
    simp only [population_eq_tsum]
    refine Measurable.tsum fun a => ?_
    have h : MeasurableSet {ω | a ∈ (univ : Set Addr) ∧ (L.tree ω).birth a ≤ t ∧
        (t : ℝ≥0∞) < (L.tree ω).birth a + (L.tree ω).life a} :=
      MeasurableSet.univ.inter ((measurableSet_le (L.times a) measurable_const).inter
        (measurableSet_lt measurable_const ((L.times a).add (L.lifetimes a))))
    exact measurable_one.indicator h
  have hdom (α : Program) : ∀ᵐ w ∂L.μ.prod L.ν,
      value L (population t) α w ≤ population t (L.tree w.1) univ :=
    ae_of_all _ fun w => ENat.toENNReal_mono (encard_mono fun _ ha => ⟨mem_univ _, ha.2⟩)
  intro ε hε
  obtain ⟨η, hη, h⟩ := (uniformContinuity_mean L ht (population_upTo t)
    (fun z => population t z univ) hm.aemeasurable hfin hdom).2 ε hε
  exact ⟨η, hη, fun α β hα hβ => h α β (measurable_population L hα t).aemeasurable
    (measurable_population L hβ t).aemeasurable⟩

/-! ### Survival past the horizon -/

-- The population survives past `t` exactly when it is not empty at any time up to `t`.
private lemma lt_extinct_iff (z : Tree) (s : Set Addr) (t : ℝ≥0) :
    (t : ℝ≥0∞) < extinct z s ↔ ∀ r ≤ t, population r z s ≠ 0 := by
  constructor
  · intro h r hr h0
    exact h.not_ge ((sInf_le (mem_image_of_mem _ h0)).trans (ENNReal.coe_le_coe.mpr hr))
  · intro h
    have hne := h t le_rfl
    simp only [population, ne_eq, ENat.toENNReal_eq_zero, encard_eq_zero,
      ← nonempty_iff_ne_empty] at hne
    obtain ⟨a, ha, hb, hd⟩ := hne
    refine hd.trans_le (le_sInf ?_)
    rintro _ ⟨r, hr, rfl⟩
    by_contra! hlt
    have hrt : t ≤ r := le_of_not_ge fun hle => h r hle hr
    have h0 : {a ∈ s | z.birth a ≤ r ∧ (r : ℝ≥0∞) < z.birth a + z.life a} = ∅ := by
      simpa [population] using hr
    exact notMem_empty a (h0 ▸ ⟨ha, hb.trans (ENNReal.coe_le_coe.mpr hrt), hlt⟩)

private lemma survives_upTo (t : ℝ≥0) : MonotoneUpTo t (survives t) := by
  refine ⟨survives_mono t, fun z z' s s' _ _ h => ?_⟩
  have hiff : (t : ℝ≥0∞) < extinct z s ↔ (t : ℝ≥0∞) < extinct z' s' := by
    rw [lt_extinct_iff, lt_extinct_iff]
    exact forall_congr' fun r => forall_congr' fun hr => by rw [h r hr]
  simp only [survives, hiff]

/-- The mean of the indicator of survival past `t` is uniformly continuous on the programs for
which the indicator is almost everywhere measurable. -/
example (t : ℝ≥0) (ht : 0 < t) : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ α β : Program,
    AEMeasurable (value L (survives t) α) (L.μ.prod L.ν) →
    AEMeasurable (value L (survives t) β) (L.μ.prod L.ν) →
    (∀ s ≤ t, |(α s : ℝ) - β s| ≤ η) →
    |(mean L (survives t) α).toReal - (mean L (survives t) β).toReal| ≤ ε := by
  have := L.prob
  refine (uniformContinuity_mean L ht (survives_upTo t) (fun _ => 1) aemeasurable_const
    (by simp) fun α => ae_of_all _ fun w => ?_).2
  simp only [value, survives]
  split_ifs
  exacts [le_rfl, zero_le_one]

/-! ### Constant functionals -/

/-- A constant functional with a finite value has finite mean under every program. -/
example (c : ℝ≥0) (α : Program) : mean L (fun _ _ => (c : ℝ≥0∞)) α < ∞ := by
  have := L.prob
  exact (uniformContinuity_mean L (t := 1) one_pos
    ⟨fun _ _ _ _ _ _ => le_rfl, fun _ _ _ _ _ _ _ => rfl⟩
    (fun _ => (c : ℝ≥0∞)) aemeasurable_const (by simp) fun _ => ae_of_all _ fun _ => le_rfl).1 α

/-! ### The condition on the path cannot be dropped -/

-- An immortal line of descent: individual `n` is born at time `n` and has one child, at age one.
private noncomputable def line : Tree where
  birth a := if a = List.replicate a.length 0 then a.length else ∞
  life _ := ∞
  root := by simp
  born := by
    intro j a h
    by_cases ha : j :: a = List.replicate (j :: a).length 0
    · have ha' : a = List.replicate a.length 0 := by
        rw [List.length_cons, List.replicate_succ, List.cons.injEq] at ha
        exact ha.2
      rw [ite_eq_left ha, ite_eq_left ha']
      simp
    · rw [ite_eq_right ha] at h
      exact (lt_irrefl _ h).elim
  finite := by
    intro t
    refine ((finite_Iic ⌈t⌉₊).image fun n => List.replicate n (0 : ℕ)).subset fun a ha => ?_
    rw [mem_ofPred_eq] at ha
    split_ifs at ha with h
    · refine ⟨a.length, ?_, h.symm⟩
      have h1 : (a.length : ℝ≥0) ≤ t := by exact_mod_cast ha
      exact_mod_cast h1.trans (Nat.le_ceil t)
    · simp at ha

private lemma line_birth (n : ℕ) : line.birth (List.replicate n 0) = n := by simp [line]

private lemma eq_replicate_of_birth {a : Addr} (h : line.birth a < ∞) :
    a = List.replicate a.length 0 := by
  by_contra hn
  simp [line, ite_eq_right hn] at h

-- The deterministic line with independent uniform marks.
private noncomputable def lineLaw : Law Unit (Addr → unitInterval) where
  μ := Measure.dirac ()
  ν := Measure.infinitePi fun _ => volume
  prob := inferInstance
  aux := inferInstance
  tree _ := line
  times _ := measurable_const
  lifetimes _ := measurable_const
  marks u a := u a
  measurable a := measurable_subtype_coe.comp (measurable_pi_apply a)
  uniform a x y _ := by
    have h : {u : Addr → unitInterval | x.val < (u a : ℝ) ∧ (u a : ℝ) ≤ y.val} =
        Function.eval a ⁻¹' Ioc x y := rfl
    rw [h, (measurePreserving_eval_infinitePi (fun _ : Addr => (volume : Measure unitInterval))
      a).measure_preimage measurableSet_Ioc.nullMeasurableSet, unitInterval.volume_Ioc]
  independent := iIndepFun_infinitePi (X := fun _ (x : unitInterval) => (x : ℝ))
    fun _ => measurable_subtype_coe

-- The indicator of infinitely many retained births after time zero.
private noncomputable def forever : Obs := fun z s => if birthCount ∞ z s = ∞ then 1 else 0

private lemma forever_mono : MonotonePruning forever := by
  intro z s hs s' hs' h
  have hb := birthCount_mono ∞ z hs hs' h
  simp only [forever]
  split_ifs with h1 h2
  · exact le_rfl
  · exact (h2 (top_unique (h1.symm.trans_le hb))).elim
  · exact zero_le_one
  · exact le_rfl

-- Under the program zero, positive marks retain the whole line.
private lemma forever_zero (u : Addr → unitInterval) (h : ∀ a, 0 < u a) :
    value lineLaw forever (fun _ => 0) ((), u) = 1 := by
  have hk (n : ℕ) : List.replicate n 0 ∈ kept line (fun a => (u a : ℝ)) fun _ => 0 := by
    change live line (fun a => (u a : ℝ)) (fun _ => 0) (List.replicate n 0)
    induction n with
    | zero => trivial
    | succ n ih =>
      have hb := line_birth (n + 1)
      rw [List.replicate_succ] at hb ⊢
      rw [live]
      exact ⟨by rw [hb]; exact ENNReal.natCast_lt_top _, h _, ih⟩
  have hinf : {a ∈ kept line (fun a => (u a : ℝ)) fun _ => 0 |
      0 < line.birth a ∧ line.birth a ≤ ∞ ∧ line.birth a < ∞}.Infinite := by
    refine infinite_of_injective_forall_mem (f := fun n : ℕ => List.replicate (n + 1) 0) ?_ ?_
    · intro m n hmn
      simpa using congrArg List.length hmn
    · intro n
      refine ⟨hk _, ?_⟩
      rw [line_birth]
      exact ⟨by simp, le_top, ENNReal.natCast_lt_top _⟩
  change forever line (kept line (fun a => (u a : ℝ)) fun _ => 0) = 1
  rw [forever, birthCount, hinf.encard_eq, ENat.toENNReal_top, ite_eq_left rfl]

-- One mark at most `p` on the line after the ancestor leaves finitely many births.
private lemma forever_pos (p : unitInterval) (u : Addr → unitInterval) {n : ℕ}
    (h : u (List.replicate (n + 1) 0) ≤ p) :
    value lineLaw forever (fun _ => p) ((), u) = 0 := by
  have hdead (m : ℕ) :
      List.replicate (n + 1 + m) 0 ∉ kept line (fun a => (u a : ℝ)) fun _ => p := by
    change ¬live line (fun a => (u a : ℝ)) (fun _ => p) (List.replicate (n + 1 + m) 0)
    induction m with
    | zero =>
      rw [add_zero, List.replicate_succ, live, ← List.replicate_succ]
      exact fun hl => hl.2.1.not_ge h
    | succ m ih =>
      rw [← add_assoc, List.replicate_succ, live]
      exact fun hl => ih hl.2.2
  have hfin : {a ∈ kept line (fun a => (u a : ℝ)) fun _ => p |
      0 < line.birth a ∧ line.birth a ≤ ∞ ∧ line.birth a < ∞}.Finite := by
    refine ((finite_Iic n).image fun m => List.replicate m (0 : ℕ)).subset ?_
    rintro a ⟨ha, -, -, hb⟩
    have he := eq_replicate_of_birth hb
    refine ⟨a.length, ?_, he.symm⟩
    by_contra hlt
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_not_le hlt)
    refine hdead m ?_
    rwa [he, show a.length = n + 1 + m from hm] at ha
  change forever line (kept line (fun a => (u a : ℝ)) fun _ => p) = 0
  rw [forever, birthCount, ite_eq_right]
  simpa using hfin

-- The event that all marks on the line after the ancestor exceed a positive cutoff is null.
private lemma all_marks_null (p : unitInterval) (hp : 0 < p) :
    (Measure.infinitePi fun _ : Addr => (volume : Measure unitInterval))
      {u | ∀ n : ℕ, p < u (List.replicate (n + 1) 0)} = 0 := by
  have hle (k : ℕ) : (Measure.infinitePi fun _ : Addr => (volume : Measure unitInterval))
      {u | ∀ n : ℕ, p < u (List.replicate (n + 1) 0)} ≤ ENNReal.ofReal (1 - p) ^ k := by
    let S : Finset Addr := (Finset.range k).image fun n => List.replicate (n + 1) 0
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective _ fun m n hmn => by simpa using congrArg List.length hmn,
        Finset.card_range]
    refine (measure_mono (t := (S : Set Addr).pi fun _ => Ioi p) ?_).trans_eq ?_
    · intro u hu a ha
      obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp ha
      exact hu n
    · rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_Ioi]
      simp [unitInterval.volume_Ioi, hS]
  have hlt : ENNReal.ofReal (1 - p) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    have : (0 : ℝ) < p := hp
    linarith
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
    zero_le

/-- On the line, the indicator of infinitely many births after time zero is monotone with pruning
and at most one, and its value is almost everywhere measurable under the program zero and under
each positive constant. Its mean is one under the program zero and zero under each positive
constant. -/
example : MonotonePruning forever ∧ (∀ z s, forever z s ≤ 1) ∧
    (AEMeasurable (value lineLaw forever fun _ => 0) (lineLaw.μ.prod lineLaw.ν) ∧
      mean lineLaw forever (fun _ => 0) = 1) ∧
    ∀ p : unitInterval, 0 < p →
      AEMeasurable (value lineLaw forever fun _ => p) (lineLaw.μ.prod lineLaw.ν) ∧
        mean lineLaw forever (fun _ => p) = 0 := by
  have := lineLaw.prob
  have := lineLaw.aux
  have hsnd : QuasiMeasurePreserving Prod.snd (lineLaw.μ.prod lineLaw.ν) lineLaw.ν :=
    Measure.quasiMeasurePreserving_snd
  refine ⟨forever_mono, fun z s => ?_, ?_, fun p hp => ?_⟩
  · rw [forever]
    split_ifs
    exacts [le_rfl, zero_le_one]
  · have h : ∀ᵐ u ∂lineLaw.ν, ∀ a, 0 < u a := by
      refine ae_all_iff.mpr fun a => ?_
      have h0 := (measurePreserving_eval_infinitePi
        (fun _ : Addr => (volume : Measure unitInterval)) a).measure_preimage
          (measurableSet_singleton 0).nullMeasurableSet
      rw [measure_singleton] at h0
      refine measure_mono_null (fun u hu => ?_) h0
      exact le_antisymm (not_lt.mp hu) unitInterval.nonneg'
    have h1 : value lineLaw forever (fun _ => 0) =ᵐ[lineLaw.μ.prod lineLaw.ν] fun _ => 1 := by
      filter_upwards [hsnd.ae h] with w hw using forever_zero w.2 hw
    refine ⟨aemeasurable_const.congr h1.symm, ?_⟩
    rw [mean, lintegral_congr_ae h1]
    simp
  · have h : ∀ᵐ u ∂lineLaw.ν, ∃ n : ℕ, u (List.replicate (n + 1) 0) ≤ p := by
      refine measure_mono_null (fun u hu => ?_) (all_marks_null p hp)
      intro n
      by_contra hn
      exact hu ⟨n, not_lt.mp hn⟩
    have h1 : value lineLaw forever (fun _ => p) =ᵐ[lineLaw.μ.prod lineLaw.ν] fun _ => 0 := by
      filter_upwards [hsnd.ae h] with w hw
      obtain ⟨n, hn⟩ := hw
      exact forever_pos p w.2 hn
    refine ⟨aemeasurable_const.congr h1.symm, ?_⟩
    rw [mean, lintegral_congr_ae h1, lintegral_zero]
