/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

namespace WantedExt.Probability.WorkloadServiceOrder

/-- The total remaining service requirement at time `t`. -/
@[expose]
public noncomputable def workload {ι : Type*} (r : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' i, r i t

@[expose]
public noncomputable def arrivalWork {ι : Type*} (a b : ι → ℝ) (s t : ℝ) : ℝ :=
  ∑' i, if s < a i ∧ a i ≤ t then b i else 0

/-- Remaining requirements are nonnegative, bounded by the original requirements, zero before
arrival, and nonincreasing after arrival. Aggregate conservation subtracts exactly the time
spent busy, expressing unit service speed and absence of idling, creation, or loss of work. -/
@[expose]
public def IsWorkConserving {ι : Type*} (a b : ι → ℝ) (r : ι → ℝ → ℝ) : Prop :=
  (∀ i t, 0 ≤ r i t ∧ r i t ≤ b i ∧ (t < a i → r i t = 0)) ∧
  (∀ i s t, a i ≤ s → s ≤ t → r i t ≤ r i s) ∧
  Measurable (workload r) ∧
  ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    workload r t = workload r s + arrivalWork a b s t -
      ∫ u in s..t, (if 0 < workload r u then (1 : ℝ) else 0)

@[expose]
public def busyTimes {ι : Type*} (r : ι → ℝ → ℝ) : Set ℝ :=
  {t | 0 ≤ t ∧ 0 < workload r t}

section Helpers

private lemma workload_nonneg {ι : Type*} {a b : ι → ℝ} {r : ι → ℝ → ℝ}
    (hw : IsWorkConserving a b r) (t : ℝ) : 0 ≤ workload r t :=
  tsum_nonneg fun i => (hw.1 i t).1

private lemma measurable_busyIndicator {ι : Type*} {a b : ι → ℝ} {r : ι → ℝ → ℝ}
    (hw : IsWorkConserving a b r) :
    Measurable (fun u : ℝ => if 0 < workload r u then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_lt measurable_const hw.2.2.1) measurable_const measurable_const

private lemma intervalIntegrable_busyIndicator {ι : Type*} {a b : ι → ℝ} {r : ι → ℝ → ℝ}
    (hw : IsWorkConserving a b r) (s t : ℝ) :
    IntervalIntegrable (fun u : ℝ => if 0 < workload r u then (1 : ℝ) else 0) volume s t := by
  refine IntervalIntegrable.mono_fun' (g := fun _ : ℝ => (1 : ℝ)) intervalIntegrable_const
    (measurable_busyIndicator hw).aestronglyMeasurable ?_
  filter_upwards with u
  split_ifs <;> norm_num

private lemma integral_busyIndicator_nonneg {ι : Type*} {r : ι → ℝ → ℝ}
    {s t : ℝ} (hst : s ≤ t) :
    0 ≤ ∫ u in s..t, (if 0 < workload r u then (1 : ℝ) else 0) := by
  refine intervalIntegral.integral_nonneg hst fun u _ => ?_
  split_ifs <;> norm_num

private lemma integral_busyIndicator_le {ι : Type*} {a b : ι → ℝ} {r : ι → ℝ → ℝ}
    (hw : IsWorkConserving a b r) {s t : ℝ} (hst : s ≤ t) :
    (∫ u in s..t, (if 0 < workload r u then (1 : ℝ) else 0)) ≤ t - s := by
  calc
    (∫ u in s..t, (if 0 < workload r u then (1 : ℝ) else 0))
        ≤ ∫ _u in s..t, (1 : ℝ) := by
          refine intervalIntegral.integral_mono_on hst (intervalIntegrable_busyIndicator hw s t)
            intervalIntegrable_const fun u _ => ?_
          split_ifs <;> norm_num
    _ = t - s := by simp

private lemma arrivalWork_eq_zero_of_no_arrivals {ι : Type*} {a b : ι → ℝ} {s t : ℝ}
    (hno : ∀ i, a i ∉ Set.Ioc s t) : arrivalWork a b s t = 0 := by
  unfold arrivalWork
  have hzero : ∀ i, (if s < a i ∧ a i ≤ t then b i else 0) = 0 := fun i =>
    ite_eq_right (by simpa [Set.mem_Ioc] using hno i)
  simp [hzero]

private lemma workload_antitone_of_no_arrivals {ι : Type*} {a b : ι → ℝ} {r : ι → ℝ → ℝ}
    (hw : IsWorkConserving a b r) {s t : ℝ} (hs : 0 ≤ s)
    (hno : ∀ i, a i ∉ Set.Ioc s t) {u v : ℝ} (hsu : s ≤ u) (huv : u ≤ v) (hvt : v ≤ t) :
    workload r v ≤ workload r u := by
  have hcons := hw.2.2.2 u v (le_trans hs hsu) huv
  have hno_uv : ∀ i, a i ∉ Set.Ioc u v := fun i hi =>
    hno i ⟨lt_of_le_of_lt hsu hi.1, le_trans hi.2 hvt⟩
  rw [arrivalWork_eq_zero_of_no_arrivals hno_uv, add_zero] at hcons
  have hint := integral_busyIndicator_nonneg (r := r) huv
  linarith

private lemma workload_eq_max_of_no_arrivals {ι : Type*} {a b : ι → ℝ} {r : ι → ℝ → ℝ}
    (hw : IsWorkConserving a b r) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hno : ∀ i, a i ∉ Set.Ioc s t) :
    workload r t = max 0 (workload r s - (t - s)) := by
  have hcons := hw.2.2.2 s t hs hst
  rw [arrivalWork_eq_zero_of_no_arrivals hno, add_zero] at hcons
  have hnn : 0 ≤ workload r t := workload_nonneg hw t
  have hle_int : (∫ u in s..t, (if 0 < workload r u then (1 : ℝ) else 0)) ≤ t - s :=
    integral_busyIndicator_le hw hst
  have hge : max 0 (workload r s - (t - s)) ≤ workload r t :=
    max_le hnn (by linarith)
  refine le_antisymm ?_ hge
  rcases eq_or_lt_of_le hnn with hzero | hpos
  · rw [← hzero]
    exact le_max_left _ _
  · have hall_pos : ∀ u ∈ Set.uIcc s t,
        (if 0 < workload r u then (1 : ℝ) else 0) = (1 : ℝ) := by
      intro u hu
      rw [Set.uIcc_of_le hst] at hu
      have hwu : workload r t ≤ workload r u :=
        workload_antitone_of_no_arrivals hw hs hno hu.1 hu.2 le_rfl
      exact ite_eq_left (lt_of_lt_of_le hpos hwu)
    have hint_eq : (∫ u in s..t, (if 0 < workload r u then (1 : ℝ) else 0)) = t - s := by
      rw [intervalIntegral.integral_congr hall_pos]
      simp
    rw [hcons, hint_eq]
    exact le_max_right _ _

private lemma tendsto_workload_nhdsLT {ι : Type*} {a b : ι → ℝ} {r : ι → ℝ → ℝ}
    (harr : ∀ t, 0 ≤ t → Set.Finite {i | a i ≤ t})
    (hw : IsWorkConserving a b r) {t : ℝ} (ht : 0 < t) :
    Tendsto (workload r) (𝓝[<] t)
      (𝓝 (workload r t - ∑' i, if a i = t then b i else 0)) := by
  let S : Finset ι := (harr t ht.le).toFinset.filter (fun i => a i < t)
  have hs₀ : ∃ s₀ : ℝ, 0 ≤ s₀ ∧ s₀ < t ∧ ∀ i : ι, a i < t → a i ≤ s₀ := by
    by_cases hne : S.Nonempty
    · refine ⟨max 0 (S.sup' hne a), le_max_left _ _, ?_, ?_⟩
      · refine max_lt ht ?_
        rw [Finset.sup'_lt_iff]
        intro i hi
        exact (Finset.mem_filter.mp hi).2
      · intro i hi
        have hiS : i ∈ S := Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr hi.le, hi⟩
        exact le_trans (Finset.le_sup' a hiS) (le_max_right _ _)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, le_rfl, ht, fun i hi => ?_⟩
      have hiS : i ∈ S := Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr hi.le, hi⟩
      rw [hne] at hiS
      exact (Finset.notMem_empty i hiS).elim
  rcases hs₀ with ⟨s₀, hs₀_nn, hs₀_lt, hs₀_bound⟩
  let L : ℝ := workload r t - ∑' i, if a i = t then b i else 0
  have hev_eq : ∀ᶠ u in 𝓝[<] t,
      workload r u = L + ∫ x in u..t, (if 0 < workload r x then (1 : ℝ) else 0) := by
    have hmem : Set.Ioo s₀ t ∈ 𝓝[<] t := Ioo_mem_nhdsLT hs₀_lt
    filter_upwards [hmem] with u hu
    have hu_nn : 0 ≤ u := le_trans hs₀_nn hu.1.le
    have hcons := hw.2.2.2 u t hu_nn hu.2.le
    have harr_eq : arrivalWork a b u t = ∑' i, if a i = t then b i else 0 := by
      unfold arrivalWork
      congr 1
      funext i
      congr 1
      apply propext
      constructor
      · intro ⟨h1, h2⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · rfl
        · exfalso
          linarith [hs₀_bound i hlt, hu.1]
      · intro h
        rw [h]
        exact ⟨hu.2, le_rfl⟩
    rw [harr_eq] at hcons
    dsimp only [L]
    linarith
  have hlo : Tendsto (fun _ : ℝ => L) (𝓝[<] t) (𝓝 L) := tendsto_const_nhds
  have hhi : Tendsto (fun u : ℝ => L + (t - u)) (𝓝[<] t) (𝓝 L) := by
    have hsub : Tendsto (fun u : ℝ => t - u) (𝓝[<] t) (𝓝 (t - t)) :=
      tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    simpa [sub_self] using hlo.add hsub
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev_eq, self_mem_nhdsWithin] with u hu hult
    rw [hu]
    linarith [integral_busyIndicator_nonneg (r := r) (le_of_lt hult)]
  · filter_upwards [hev_eq, self_mem_nhdsWithin] with u hu hult
    rw [hu]
    linarith [integral_busyIndicator_le hw (le_of_lt hult)]

private lemma workload_eq_of_initial {ι : Type*} {a b : ι → ℝ} {r₀ r₁ : ι → ℝ → ℝ}
    (harr : ∀ t, 0 ≤ t → Set.Finite {i | a i ≤ t})
    (hw₀ : IsWorkConserving a b r₀) (hw₁ : IsWorkConserving a b r₁)
    (h0 : workload r₀ 0 = workload r₁ 0) :
    ∀ t : ℝ, 0 ≤ t → workload r₀ t = workload r₁ t := by
  have hind : ∀ n : ℕ, ∀ (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t), workload r₀ s = workload r₁ s →
      ((harr t (le_trans hs hst)).toFinset.filter (fun i => s < a i)).card ≤ n →
      workload r₀ t = workload r₁ t := by
    intro n
    induction n with
    | zero =>
      intro s t hs hst hws hcard
      have hemp : (harr t (le_trans hs hst)).toFinset.filter (fun i => s < a i) = ∅ :=
        Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
      have hno : ∀ i, a i ∉ Set.Ioc s t := by
        intro i ⟨h1, h2⟩
        have hi : i ∈ (harr t (le_trans hs hst)).toFinset.filter (fun i => s < a i) :=
          Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr h2, h1⟩
        rw [hemp] at hi
        exact Finset.notMem_empty i hi
      rw [workload_eq_max_of_no_arrivals hw₀ hs hst hno,
        workload_eq_max_of_no_arrivals hw₁ hs hst hno, hws]
    | succ n ih =>
      intro s t hs hst hws hcard
      set S := (harr t (le_trans hs hst)).toFinset.filter (fun i => s < a i)
      by_cases hne : S.Nonempty
      · let t₁ : ℝ := (S.image a).min' (hne.image a)
        have ht₁_mem : t₁ ∈ S.image a := Finset.min'_mem _ _
        rcases Finset.mem_image.mp ht₁_mem with ⟨i₀, hi₀S, hi₀_eq⟩
        have hi₀_gt : s < t₁ := by
          rw [← hi₀_eq]
          exact (Finset.mem_filter.mp hi₀S).2
        have ht₁_le : t₁ ≤ t := by
          rw [← hi₀_eq]
          exact (Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hi₀S).1
        have ht₁_pos : 0 < t₁ := lt_of_le_of_lt hs hi₀_gt
        have hmin : ∀ i ∈ S, t₁ ≤ a i := fun i hi =>
          Finset.min'_le _ _ (Finset.mem_image_of_mem a hi)
        have heq_lt : ∀ u ∈ Set.Ioo s t₁, workload r₀ u = workload r₁ u := by
          intro u hu
          have hno : ∀ i, a i ∉ Set.Ioc s u := by
            intro i ⟨h1, h2⟩
            have hiS : i ∈ S := Finset.mem_filter.mpr
              ⟨(Set.Finite.mem_toFinset _).mpr (le_trans h2 (le_trans hu.2.le ht₁_le)), h1⟩
            linarith [hmin i hiS, hu.2]
          rw [workload_eq_max_of_no_arrivals hw₀ hs hu.1.le hno,
            workload_eq_max_of_no_arrivals hw₁ hs hu.1.le hno, hws]
        have hlim₀ := tendsto_workload_nhdsLT harr hw₀ ht₁_pos
        have hlim₁ := tendsto_workload_nhdsLT harr hw₁ ht₁_pos
        have hlim₀' : Tendsto (workload r₀) (𝓝[<] t₁)
            (𝓝 (workload r₁ t₁ - ∑' i, if a i = t₁ then b i else 0)) := by
          refine hlim₁.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT hi₀_gt] with u hu
          exact (heq_lt u hu).symm
        have hlim_eq := tendsto_nhds_unique hlim₀ hlim₀'
        have hwt₁ : workload r₀ t₁ = workload r₁ t₁ := by linarith
        set S' := (harr t (le_trans hs hst)).toFinset.filter (fun i => t₁ < a i)
        have hsub : S' ⊂ S := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun i hi => ?_, fun heq => ?_⟩
          · rw [Finset.mem_filter] at hi ⊢
            exact ⟨hi.1, lt_trans hi₀_gt hi.2⟩
          · have : i₀ ∈ S' := heq.symm ▸ hi₀S
            have : t₁ < a i₀ := (Finset.mem_filter.mp this).2
            linarith
        have hcard' : S'.card ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hsub)
          hcard)
        exact ih t₁ t ht₁_pos.le ht₁_le hwt₁ hcard'
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hno : ∀ i, a i ∉ Set.Ioc s t := by
          intro i ⟨h1, h2⟩
          have hi : i ∈ S := Finset.mem_filter.mpr
            ⟨(Set.Finite.mem_toFinset _).mpr h2, h1⟩
          rw [hne] at hi
          exact Finset.notMem_empty i hi
        rw [workload_eq_max_of_no_arrivals hw₀ hs hst hno,
          workload_eq_max_of_no_arrivals hw₁ hs hst hno, hws]
  intro t ht
  exact hind ((harr t ht).toFinset.filter (fun i => 0 < a i)).card 0 t le_rfl ht h0 le_rfl

end Helpers

/-- The workload of a single-server queue is independent of its work-conserving service order,
including preemptive orders. Customers have countable indices, finite nonnegative service
requirements, and finitely many arrivals up to each nonnegative time; customers already present
at time zero are included in this finite set. Time-zero workloads are compared after any arrivals
at zero and must agree. Workload paths are measurable and satisfy aggregate conservation with
unit-speed service whenever positive.

For every sample path, the two workloads agree for all nonnegative times. At each positive time
the jump is the sum of requirements of customers arriving then, including simultaneous arrivals.
On an arrival-free interval the workload is its initial value minus elapsed time, clipped at zero.
Busy periods are the connected components of the set of nonnegative times with positive workload.
For random arrival data and remaining requirements on a probability space, if the first workload
has a time-independent marginal law, every discipline has the same time-independent extended
nonnegative mean. No finite-mean assumption is needed. Deterministic queues are the instance of a
one-point probability space.

Adan and Resing, *Queueing Systems* (26 March 2015), §9.4, after (9.8), give the workload
observation for a stable single-server queue with nonpreemptive service and selection independent
of service times. Here the aggregate balance also permits preemption without lost work.
https://www.win.tue.nl/~iadan/queueing.pdf. -/
public theorem workloadIndependentOfServiceOrder
    {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Ω → ι → ℝ) (R : Fin 2 → Ω → ι → ℝ → ℝ)
    (harrivals : ∀ ω t, 0 ≤ t → Set.Finite {i | a ω i ≤ t})
    (hservice : ∀ ω i, 0 ≤ b ω i)
    (hwork : ∀ k ω, IsWorkConserving (a ω) (b ω) (R k ω))
    (hinitial : ∀ ω, workload (R 0 ω) 0 = workload (R 1 ω) 0) :
    (∀ ω,
      (∀ t : ℝ, 0 ≤ t → workload (R 0 ω) t = workload (R 1 ω) t) ∧
      (∀ (k : Fin 2) (t : ℝ), 0 < t →
        Tendsto (workload (R k ω)) (𝓝[<] t)
          (𝓝 (workload (R k ω) t - ∑' i, if a ω i = t then b ω i else 0))) ∧
      (∀ (k : Fin 2) (s t : ℝ), 0 ≤ s → s ≤ t →
        (∀ i, a ω i ∉ Set.Ioc s t) →
        workload (R k ω) t = max 0 (workload (R k ω) s - (t - s))) ∧
      (∀ t : ℝ, connectedComponentIn (busyTimes (R 0 ω)) t =
        connectedComponentIn (busyTimes (R 1 ω)) t)) ∧
    ((∀ t : ℝ, 0 ≤ t →
        IdentDistrib (fun ω => workload (R 0 ω) t)
          (fun ω => workload (R 0 ω) 0) μ μ) →
      ∀ (k : Fin 2) (t : ℝ), 0 ≤ t →
        (∫⁻ ω, ENNReal.ofReal (workload (R k ω) t) ∂μ) =
          ∫⁻ ω, ENNReal.ofReal (workload (R 0 ω) 0) ∂μ) := by
  have _ := hservice
  have hpath : ∀ ω t, 0 ≤ t → workload (R 0 ω) t = workload (R 1 ω) t := fun ω =>
    workload_eq_of_initial (harrivals ω) (hwork 0 ω) (hwork 1 ω) (hinitial ω)
  refine ⟨fun ω => ?_, ?_⟩
  · refine ⟨hpath ω, ?_, ?_, ?_⟩
    · intro k t ht
      exact tendsto_workload_nhdsLT (harrivals ω) (hwork k ω) ht
    · intro k s t hs hst hno
      exact workload_eq_max_of_no_arrivals (hwork k ω) hs hst hno
    · intro t
      have hbusy : busyTimes (R 0 ω) = busyTimes (R 1 ω) := by
        ext u
        simp only [busyTimes, Set.mem_ofPred_eq]
        constructor
        · intro ⟨hu, hpos⟩; exact ⟨hu, hpath ω u hu ▸ hpos⟩
        · intro ⟨hu, hpos⟩; exact ⟨hu, (hpath ω u hu).symm ▸ hpos⟩
      rw [hbusy]
  · intro hstat k t ht
    have hwk : ∀ ω, workload (R k ω) t = workload (R 0 ω) t := fun ω => by
      fin_cases k
      · rfl
      · exact (hpath ω t ht).symm
    simp_rw [hwk]
    have hid := (hstat t ht).comp ENNReal.measurable_ofReal
    exact hid.lintegral_eq

end WantedExt.Probability.WorkloadServiceOrder
