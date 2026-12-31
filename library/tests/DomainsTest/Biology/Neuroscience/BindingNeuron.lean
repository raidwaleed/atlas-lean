/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.BindingNeuron
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import Mathlib.Probability.BorelCantelli
import Mathlib.Tactic.Linarith

/-!
# A stationary binding neuron with rate one, storage time three and delay one

Use independent gap rows indexed by all integers. A row whose first gap exceeds one
leaves the clock at one regardless of the incoming state. Replay just the rows since the
last such reset. This gives a shift-equivariant output and a clock using only past rows.
-/

open Domains.Biology.Neuroscience.BindingNeuron
open MeasureTheory ProbabilityTheory Filter Set
open ProbabilityTheory.PoissonFutureReward (epoch)
open scoped Classical ENNReal

namespace DomainsTest.Biology.Neuroscience.BindingNeuron

noncomputable section

example {s τ : ℝ} {e : ℕ → ℝ} {k : ℕ} (h : epoch k e < s) (h' : s ≤ epoch (k + 1) e) :
    ¬fires τ s e k := fun hf => hf.2 ⟨h, h'⟩

example {τ : ℝ} {e : ℕ → ℝ} {k : ℕ} (h : e (k + 1) < τ) : fires τ (epoch k e) e k :=
  ⟨h, fun h' => (lt_irrefl _) h'.1⟩

example (s : ℝ) (e : ℕ → ℝ) (k : ℕ) : ¬fires (e (k + 1)) s e k :=
  fun h => (lt_irrefl _) h.1

example (e : ℕ → ℝ) (k : ℕ) : epoch (k + 1) e - epoch k e = e (k + 1) := by
  unfold epoch
  rw [PoissonProcess.arrivalTime_succ, add_sub_cancel_left]

example {Δ s t u : ℝ} (hu : 0 < u) (h : t + u < s) :
    advance Δ (advance Δ s t) u = s - (t + u) := by
  rw [advance, advance, ite_eq_left (show t < s by linarith), ite_eq_left (by linarith), sub_sub]

example (s : ℝ) : advance 1 s s = 1 := ite_eq_right (lt_irrefl _)

-- A deterministic interval has a constant predictor, even for the empty history.
example : ¬usesFirst (Measure.dirac ()) (fun _ _ => 1) 0 := by
  rintro ⟨B, _, h⟩
  apply h
  by_cases hb : (1 : ℝ) ∈ B
  · exact ⟨fun _ => 1, measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩,
      fun D _ => by simp [hb]⟩
  · exact ⟨fun _ => 0, measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩,
      fun D _ => by simp [hb]⟩

-- Select the first hit, defaulting to zero when the event never occurs.
private lemma total (p : ℕ → Prop) : ∃ n, p n ∨ ¬∃ j, p j := by
  by_cases h : ∃ j, p j
  · exact ⟨Nat.find h, .inl (Nat.find_spec h)⟩
  · exact ⟨0, .inr h⟩

private def first (p : ℕ → Prop) : ℕ := Nat.find (total p)

private lemma first_spec {p : ℕ → Prop} (h : ∃ j, p j) :
    p (first p) ∧ ∀ j < first p, ¬p j :=
  ⟨(Nat.find_spec (total p)).resolve_right (not_not.mpr h),
    fun _ hj hp => Nat.find_min (total p) hj (.inl hp)⟩

private lemma first_eq {p : ℕ → Prop} {k : ℕ} (hk : p k) (hm : ∀ j < k, ¬p j) : first p = k := by
  obtain ⟨hf, hl⟩ := first_spec (p := p) ⟨k, hk⟩
  exact le_antisymm (le_of_not_gt fun h => hl k h hk) (le_of_not_gt fun h => hm _ h hf)

private lemma measurable_first {X : Type} [MeasurableSpace X] (p : X → ℕ → Prop)
    (hp : ∀ n, MeasurableSet {x | p x n}) (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n)) :
    Measurable (fun x => f (first (p x)) x) := by
  have he : MeasurableSet {x | ∃ j, p x j} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion hp
  exact Measurable.find (p := fun n x => p x n ∨ ¬∃ j, p x j) hf
    (fun n => (hp n).union he.compl) (fun x => total (p x))

private abbrev Row := ℕ → ℝ
private abbrev Past := ℕ → Row
private abbrev Ω := ℤ × ℕ → ℝ

private def duration (s : ℝ) (e : Row) := epoch (first (fires 3 s e) + 1) e

private lemma meas_duration {X : Type} [MeasurableSpace X] {s : X → ℝ} {e : X → Row}
    (hs : Measurable s) (he : Measurable e) : Measurable fun x => duration (s x) (e x) := by
  have hm (n) : Measurable (fun x => epoch n (e x)) := by
    unfold epoch PoissonProcess.arrivalTime
    fun_prop
  exact measurable_first (fun x => fires 3 (s x) (e x)) (fun n =>
    (measurableSet_lt ((measurable_pi_apply (n + 1)).comp he) measurable_const).inter
      ((measurableSet_lt (hm n) hs).inter (measurableSet_le hs (hm (n + 1)))).compl)
    (fun n x => epoch (n + 1) (e x)) (fun n => hm (n + 1))

private def replay : ℕ → Past → ℝ
  | 0, _ => 1
  | n + 1, w =>
    let s := replay n (fun j => w (j + 1))
    advance 1 s (duration s (w 0))

private lemma meas_replay (n : ℕ) : Measurable (replay n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hs : Measurable (fun w : Past => replay n (fun j => w (j + 1))) :=
      ih.comp (Measurable.of_eval fun j => measurable_pi_apply (j + 1))
    have ht := meas_duration hs (measurable_pi_apply 0)
    exact Measurable.ite (measurableSet_lt ht hs) (hs.sub ht) measurable_const

private def clock (w : Past) := replay (first (fun k => 1 < w k 0)) w

private lemma meas_clock : Measurable clock :=
  measurable_first (fun w : Past => fun k => 1 < w k 0)
    (fun k => measurableSet_lt measurable_const ((measurable_pi_apply 0).comp
      (measurable_pi_apply k))) replay meas_replay

private lemma gap_le {e : Row} (he : ∀ j, 0 < e j) {j k : ℕ} (h : j ≤ k) :
    e j ≤ epoch k e := by
  unfold epoch PoissonProcess.arrivalTime
  exact Finset.single_le_sum (fun i _ => (he i).le) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

private lemma replay_mem (n : ℕ) (w : Past) (hw : ∀ i j, 0 < w i j) :
    replay n w ∈ Ioc 0 1 := by
  induction n generalizing w with
  | zero => exact ⟨zero_lt_one, le_rfl⟩
  | succ n ih =>
    exact advance_mem (ih _ (fun i => hw (i + 1)))
      ((hw 0 0).trans_le (gap_le (hw 0) (Nat.zero_le _)))

private def past (i : ℤ) (ω : Ω) (k j : ℕ) := ω (i - 1 - k, j)
private def s (i : ℤ) (ω : Ω) := clock (past i ω)
private def e (i : ℤ) (ω : Ω) (j : ℕ) := ω (i, j)
private def T (i : ℕ) (ω : Ω) := duration (s i ω) (e i ω)

private lemma ms (i : ℤ) : Measurable (s i) :=
  meas_clock.comp (Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _)

private lemma mT (i : ℕ) : Measurable (T i) :=
  meas_duration (ms i) (Measurable.of_eval fun _ => measurable_pi_apply _)

private lemma clock_step (w : Past) (hw : ∀ i j, 0 < w i j) (hr : ∃ k, 1 < w (k + 1) 0) :
    clock w = advance 1 (clock (fun j => w (j + 1)))
      (duration (clock (fun j => w (j + 1))) (w 0)) := by
  by_cases h0 : 1 < w 0 0
  · have ht : clock (fun j => w (j + 1)) ≤ 1 :=
      (replay_mem _ (fun j => w (j + 1)) fun i => hw (i + 1)).2
    have he (c) : 1 < duration c (w 0) :=
      h0.trans_le (gap_le (hw 0) (Nat.zero_le _))
    rw [advance, ite_eq_right (not_lt.mpr (ht.trans (he _).le))]
    unfold clock
    rw [first_eq (p := fun j => 1 < w j 0) (k := 0) h0 (by simp), replay]
  · obtain ⟨hit, minimal⟩ := first_spec hr
    have hi : first (fun k => 1 < w k 0) = first (fun k => 1 < w (k + 1) 0) + 1 := by
      refine first_eq hit ?_
      rintro (_ | j) hj
      · exact h0
      · exact minimal j (Nat.lt_of_succ_lt_succ hj)
    unfold clock
    rw [hi, replay]

private lemma next (i : ℕ) (ω : Ω) (hω : ∀ ij, 0 < ω ij)
    (hr : ∃ k, 1 < past i ω k 0) : s (i + 1) ω = advance 1 (s i ω) (T i ω) := by
  have h : (fun j => past (i + 1) ω (j + 1)) = past i ω := by
    funext j k
    simp [past, sub_sub, add_comm (j : ℤ) 1]
  have h0 : past (i + 1) ω 0 = e i ω := by funext j; simp [past, e]
  rw [← h] at hr
  have hu := clock_step (past (i + 1) ω) (fun _ _ => hω _) hr
  rw [h, h0] at hu
  exact hu

private abbrev law (_ : ℤ × ℕ) := expMeasure 1
local instance unitExpProb : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure one_pos
private abbrev P : Measure Ω := Measure.infinitePi law

private lemma independent : iIndepFun (fun ij (ω : Ω) => ω ij) P :=
  iIndepFun_infinitePi (P := law) (X := fun _ x => x) (fun _ => measurable_id)

-- An infinite list of distinct coordinates hits (1,2] arbitrarily far along the list.
private lemma hits (f : ℕ → ℤ × ℕ) (hf : Function.Injective f) :
    ∀ᵐ ω ∂P, ∀ m, ∃ n ≥ m, ω (f n) ∈ Ioc (1 : ℝ) 2 := by
  let E (n : ℕ) := {ω : Ω | ω (f n) ∈ Ioc (1 : ℝ) 2}
  have hm (n) : MeasurableSet (E n) := (measurable_pi_apply _) measurableSet_Ioc
  have hi : iIndepSet E P := (iIndepSet_iff_meas_biInter hm).2 fun _ =>
    (independent.precomp hf).meas_biInter (fun _ _ => ⟨Ioc 1 2, measurableSet_Ioc, rfl⟩)
  have hn : expMeasure 1 (Ioc 1 2) ≠ 0 := by
    have hp : 0 < (expMeasure 1).real (Ioc 1 2) := by
      rw [← Ioi_sdiff_Ioi, measureReal_sdiff (Ioi_subset_Ioi (by norm_num)) measurableSet_Ioi,
        expMeasure_real_Ioi_of_nonneg one_pos one_pos.le,
        expMeasure_real_Ioi_of_nonneg one_pos (by norm_num), sub_pos, Real.exp_lt_exp]
      norm_num
    exact fun h => hp.ne' (by simp [Measure.real, h])
  have hE (n) : P (E n) = expMeasure 1 (Ioc 1 2) :=
    (measurePreserving_eval_infinitePi law (f n)).measure_preimage
      measurableSet_Ioc.nullMeasurableSet
  have hlim := measure_limsup_eq_one hm hi (by
    simp_rw [hE]; exact ENNReal.tsum_const_eq_top_of_ne_zero hn)
  have ha : ∀ᵐ ω ∂P, ω ∈ limsup E atTop :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.measurableSet_limsup hm)).2 hlim
  exact ha.mono fun _ h => frequently_atTop.mp (mem_limsup_iff_frequently_mem.mp h)

private lemma state (i : ℕ) : ∀ᵐ ω ∂P, s i ω ∈ Ioc 0 1 ∧
    s (i + 1) ω = advance 1 (s i ω) (T i ω) ∧
    ∃ k, fires 3 (s i ω) (e i ω) k ∧ (∀ j < k, ¬fires 3 (s i ω) (e i ω) j) ∧
      T i ω = epoch (k + 1) (e i ω) := by
  have pos : ∀ᵐ ω ∂P, ∀ ij, 0 < ω ij := by
    rw [ae_all_iff]
    intro ij
    exact (PoissonProcess.ae_interarrival_pos (r := 1) (T := fun _ (ω : Ω) => ω ij)
      one_pos (fun _ => (measurePreserving_eval_infinitePi law ij).hasLaw)).mono
      fun _ h => h 0
  filter_upwards [pos, hits (fun k => ((i : ℤ) - 1 - k, 0)) (by simp [Function.Injective]),
    hits (fun j => ((i : ℤ), j)) (by simp [Function.Injective])] with ω hw hr hrow
  obtain ⟨k, _, hk⟩ := hr 0
  have hs : s i ω ∈ Ioc 0 1 := replay_mem _ (past i ω) fun _ _ => hw _
  refine ⟨hs, next i ω hw ⟨k, hk.1⟩, ?_⟩
  obtain ⟨a, _, ha⟩ := hrow 0
  obtain ⟨b, hb, hb'⟩ := hrow (a + 1)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
  have hl : s i ω < epoch b (e i ω) :=
    (hs.2.trans_lt ha.1).trans_le (gap_le (fun j => hw (i, j)) (Nat.le_of_succ_le_succ hb))
  have hex : ∃ j, fires 3 (s i ω) (e i ω) j :=
    ⟨b, hb'.2.trans_lt (by norm_num), fun h => hl.asymm h.1⟩
  exact ⟨_, (first_spec hex).1, (first_spec hex).2, rfl⟩

private def gap (i j : ℕ) (ω : Ω) := ω (i, j)

private lemma fresh : IndepFun (s 0) (fun ω (ij : ℕ × ℕ) => gap ij.1 ij.2 ω) P := by
  let A := {ij : ℤ × ℕ | ij.1 < 0}
  let B := {ij : ℤ × ℕ | 0 ≤ ij.1}
  have hd : Disjoint A B := disjoint_left.mpr fun ij ha hb =>
    (show ij.1 < 0 from ha).not_ge hb
  let before (w : A → ℝ) (k j : ℕ) := w ⟨(0 - 1 - k, j), by simp [A]; omega⟩
  let after (w : B → ℝ) (ij : ℕ × ℕ) := w ⟨(ij.1, ij.2), by simp [B]⟩
  have hb : Measurable before := Measurable.of_eval fun _ =>
    Measurable.of_eval fun _ => measurable_pi_apply _
  have ha : Measurable after := Measurable.of_eval fun _ => measurable_pi_apply _
  exact (independent.indepFun_set A B hd measurable_pi_apply).comp (meas_clock.comp hb) ha

private lemma stationary (h : ℕ) :
    P.map (fun ω i => T (h + i) ω) = P.map (fun ω i => T i ω) := by
  let shift (ij : ℤ × ℕ) := ((h : ℤ) + ij.1, ij.2)
  let move (ω : Ω) (ij : ℤ × ℕ) := ω (shift ij)
  have hm : Measurable move := Measurable.of_eval fun ij => measurable_pi_apply (shift ij)
  have hp : P.map move = P := Measure.map_infinitePi_infinitePi_of_inj (P := law)
    (f := shift) (by rintro ⟨a, b⟩ ⟨c, d⟩; simp [shift])
  have heq : (fun ω i => T (h + i) ω) = (fun ω i => T i ω) ∘ move := by
    funext ω i
    have ht : past (↑(h + i)) ω = past i (move ω) := by
      funext k j
      simp [past, move, shift, ← add_sub_assoc]
    simp only [Function.comp_apply, T, s, ht]
    congr 1
  rw [heq, ← Measure.map_map (Measurable.of_eval mT) hm, hp]

-- The model hypotheses hold simultaneously, including stationarity and fresh input.
example : IsProbabilityMeasure P ∧ Nonempty (StationaryOutput P 1 3 1 T) := by
  refine ⟨inferInstance, ⟨⟨gap, fun i => s i, mT, fun i => ms i, fun _ _ => measurable_pi_apply _,
    fun i j => (measurePreserving_eval_infinitePi law (i, j)).hasLaw, ?_, fresh,
    ae_all_iff.mpr state, stationary⟩⟩⟩
  exact independent.precomp (g := fun ij : ℕ × ℕ => ((ij.1 : ℤ), ij.2))
    (by rintro ⟨a, b⟩ ⟨c, d⟩; simp)

end

end DomainsTest.Biology.Neuroscience.BindingNeuron
