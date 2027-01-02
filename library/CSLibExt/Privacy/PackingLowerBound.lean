/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.FiniteHistogram
public import CSLibExt.Privacy.DifferentialPrivacyKFold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite packing lower bounds for differential privacy

Packing lower bounds following Dwork and Roth (2014), Lemma 8.4, and Vadhan
(2017), Theorems 7.5.13 and 7.5.14, incorporating the March 14 2017 errata
(the printed `-δ` is corrected to `-m δ`).
-/

@[expose] public section

namespace CSLibExt.Privacy.DifferentialPrivacy

private theorem toOuterMeasure_ne_top {Ω : Type*} (p : PMF Ω) (s : Set Ω) :
    p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((MeasureTheory.measure_mono (Set.subset_univ s)).trans
    ((p.toOuterMeasure_apply_eq_one_iff _).2 (Set.subset_univ _)).le)

theorem toOuterMeasure_sum_le_one {Ω I : Type*} [Fintype I] (p : PMF Ω) (G : I → Set Ω) (hdisj : Pairwise (fun i j => Disjoint (G i) (G j))) : ∑ i : I, p.toOuterMeasure (G i) ≤ 1 := by
  let : MeasurableSpace Ω := ⊤
  simp_rw [← p.toMeasure_apply_eq_toOuterMeasure]
  rw [← MeasureTheory.measure_biUnion_finset (fun _ _ _ _ h => hdisj h) fun _ _ => .of_discrete]
  exact MeasureTheory.prob_le_one

theorem isDP_chain_event {D Ω : Type*} {M : D → PMF Ω} {adj : D → D → Prop} {ε : ℝ} (hM : IsDP M adj ε) {k : ℕ} {d d' : D} (hchain : Relation.RelatesInSteps adj d d' k) (s : Set Ω) : (M d).toOuterMeasure s ≤ ENNReal.ofReal (Real.exp ((k : ℝ) * ε)) * (M d').toOuterMeasure s := by
  have h := isApproxDP_chain (isApproxDP_zero_iff.mpr hM) hchain s
  rw [zero_mul, ENNReal.ofReal_zero, add_zero] at h
  exact h

theorem packing_lower_bound_approx {D Ω I : Type*} [Fintype I] {M : D → PMF Ω} {adj : D → D → Prop} {ε δ p : ℝ} {m : ℕ} (hM : IsApproxDP M adj ε δ) (d₀ : D) (d : I → D) (G : I → Set Ω) (hchain : ∀ i : I, ∃ k ≤ m, Relation.RelatesInSteps adj (d i) d₀ k) (hdisj : Pairwise (fun i j => Disjoint (G i) (G j))) (hprob : ∀ i : I, p ≤ ((M (d i)).toOuterMeasure (G i)).toReal) : (Fintype.card I : ℝ) * p ≤ Real.exp ((m : ℝ) * ε) + (Fintype.card I : ℝ) * (δ * ∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε)) := by
  have hε := hM.1
  have hδ := hM.2.1
  have hidx : ∀ i : I, p ≤ Real.exp ((m : ℝ) * ε) * ((M d₀).toOuterMeasure (G i)).toReal +
      δ * ∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε) := by
    intro i
    obtain ⟨k, hkm, hk⟩ := hchain i
    have hfin := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Real.exp ((k : ℝ) * ε)))
      (toOuterMeasure_ne_top (M d₀) (G i))
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩)
      (isApproxDP_chain hM hk (G i))
    rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal
        (mul_nonneg hδ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))] at h
    exact (hprob i).trans (h.trans (by gcongr))
  have hsum : (∑ i : I, ((M d₀).toOuterMeasure (G i)).toReal) ≤ 1 := by
    rw [← ENNReal.toReal_sum fun i _ => toOuterMeasure_ne_top _ _, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (toOuterMeasure_sum_le_one _ _ hdisj)
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hidx i
  rw [Finset.sum_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at h
  exact h.trans (by gcongr; exact mul_le_of_le_one_right (Real.exp_pos _).le hsum)

theorem packing_lower_bound_approx_errata {D Ω I : Type*} [Fintype I] {M : D → PMF Ω} {adj : D → D → Prop} {ε δ p : ℝ} {m : ℕ} (hM : IsApproxDP M adj ε δ) (d₀ : D) (d : I → D) (G : I → Set Ω) (hchain : ∀ i : I, ∃ k ≤ m, Relation.RelatesInSteps adj (d i) d₀ k) (hdisj : Pairwise (fun i j => Disjoint (G i) (G j))) (hprob : ∀ i : I, p ≤ ((M (d i)).toOuterMeasure (G i)).toReal) : (Fintype.card I : ℝ) * (p * Real.exp (-((m : ℝ) * ε)) - (m : ℝ) * δ) ≤ 1 := by
  have h := packing_lower_bound_approx hM d₀ d G hchain hdisj hprob
  have hsum : ∑ j ∈ Finset.range m, Real.exp ((j : ℝ) * ε) ≤ m * Real.exp ((m : ℝ) * ε) := by
    simpa using Finset.sum_le_card_nsmul (Finset.range m) (fun j : ℕ => Real.exp ((j : ℝ) * ε)) _
      fun j hj => Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (Finset.mem_range.1 hj).le) hM.1)
  have hδ := mul_le_mul_of_nonneg_left hsum
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card I)) hM.2.1)
  rw [Real.exp_neg, ← mul_le_mul_iff_left₀ (Real.exp_pos ((m : ℝ) * ε))]
  field_simp
  linarith

theorem packing_lower_bound_pure {D Ω I : Type*} [Fintype I] {M : D → PMF Ω} {adj : D → D → Prop} {ε p : ℝ} {m : ℕ} (hM : IsDP M adj ε) (d₀ : D) (d : I → D) (G : I → Set Ω) (hchain : ∀ i : I, ∃ k ≤ m, Relation.RelatesInSteps adj (d i) d₀ k) (hdisj : Pairwise (fun i j => Disjoint (G i) (G j))) (hprob : ∀ i : I, p ≤ ((M (d i)).toOuterMeasure (G i)).toReal) : (Fintype.card I : ℝ) * p ≤ Real.exp ((m : ℝ) * ε) := by
  have h := packing_lower_bound_approx (isApproxDP_zero_iff.mpr hM) d₀ d G hchain
    hdisj hprob
  simpa using h

theorem packing_lower_bound_pure_log {D Ω I : Type*} [Fintype I] {M : D → PMF Ω} {adj : D → D → Prop} {ε p : ℝ} {m : ℕ} (hM : IsDP M adj ε) (d₀ : D) (d : I → D) (G : I → Set Ω) (hchain : ∀ i : I, ∃ k ≤ m, Relation.RelatesInSteps adj (d i) d₀ k) (hdisj : Pairwise (fun i j => Disjoint (G i) (G j))) (hprob : ∀ i : I, p ≤ ((M (d i)).toOuterMeasure (G i)).toReal) (hI : 0 < Fintype.card I) (hp : 0 < p) : Real.log ((Fintype.card I : ℝ) * p) ≤ (m : ℝ) * ε := by
  have hbase := packing_lower_bound_pure hM d₀ d G hchain hdisj hprob
  have hpos : 0 < (Fintype.card I : ℝ) * p :=
    mul_pos (Nat.cast_pos.mpr hI) hp
  exact (Real.log_le_iff_le_exp hpos).mpr hbase

theorem packing_lower_bound_pure_eps_ge {D Ω I : Type*} [Fintype I] {M : D → PMF Ω} {adj : D → D → Prop} {ε p : ℝ} {m : ℕ} (hM : IsDP M adj ε) (d₀ : D) (d : I → D) (G : I → Set Ω) (hchain : ∀ i : I, ∃ k ≤ m, Relation.RelatesInSteps adj (d i) d₀ k) (hdisj : Pairwise (fun i j => Disjoint (G i) (G j))) (hprob : ∀ i : I, p ≤ ((M (d i)).toOuterMeasure (G i)).toReal) (hI : 0 < Fintype.card I) (hp : 0 < p) (hm : 0 < m) : Real.log ((Fintype.card I : ℝ) * p) / (m : ℝ) ≤ ε := by
  have h := packing_lower_bound_pure_log hM d₀ d G hchain hdisj hprob hI hp
  rw [div_le_iff₀ (Nat.cast_pos.mpr hm)]
  linarith [h]

theorem packing_lower_bound_pure_steps_ge {D Ω I : Type*} [Fintype I] {M : D → PMF Ω} {adj : D → D → Prop} {ε p : ℝ} {m : ℕ} (hM : IsDP M adj ε) (d₀ : D) (d : I → D) (G : I → Set Ω) (hchain : ∀ i : I, ∃ k ≤ m, Relation.RelatesInSteps adj (d i) d₀ k) (hdisj : Pairwise (fun i j => Disjoint (G i) (G j))) (hprob : ∀ i : I, p ≤ ((M (d i)).toOuterMeasure (G i)).toReal) (hI : 0 < Fintype.card I) (hp : 0 < p) (hε : 0 < ε) : Real.log ((Fintype.card I : ℝ) * p) / ε ≤ (m : ℝ) := by
  have h := packing_lower_bound_pure_log hM d₀ d G hchain hdisj hprob hI hp
  rw [div_le_iff₀ hε]
  exact h

theorem packing_lower_bound_approx_vacuous_of_delta_large {I : Type*} [Fintype I] {ε δ p : ℝ} {m : ℕ} (h : (m : ℝ) * δ ≥ p * Real.exp (-((m : ℝ) * ε))) : (Fintype.card I : ℝ) * (p * Real.exp (-((m : ℝ) * ε)) - (m : ℝ) * δ) ≤ 1 := by
  exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.2 h)).trans zero_le_one

def histAccurate {n N : ℕ} (α : ℝ) (d : Fin n → Fin N) : Set (Fin N → ℝ) := {v | ∀ c : Fin N, |v c - (histCount d c : ℝ)| ≤ α}

def histPackingDB {n N : ℕ} (m : ℕ) (c₀ c : Fin N) : Fin n → Fin N := fun i => if (i : ℕ) < m then c else c₀

theorem histPackingDB_replaceOneChain {n N : ℕ} {m : ℕ} (c₀ c : Fin N) : ReplaceOneChain m (histPackingDB (n := n) m c₀ c) (histPackingDB (n := n) m c₀ c₀) := by
  rw [show histPackingDB m c₀ c₀ = fun _ : Fin n => c₀ from funext fun _ => ite_self _]
  induction m with
  | zero =>
    rw [show histPackingDB 0 c₀ c = fun _ : Fin n => c₀ from
      funext fun _ => ite_eq_right (Nat.not_lt_zero _)]
    exact .refl _
  | succ m ih =>
    refine .head _ _ _ _ (fun i hi i' hi' => ?_) ih
    grind [histPackingDB]

private theorem histCount_packingDB_sub {n N m : ℕ} (hmn : m ≤ n) (c₀ c c' : Fin N)
    (hne : c ≠ c') :
    histCount (histPackingDB (n := n) m c₀ c) c
      = histCount (histPackingDB (n := n) m c₀ c') c + m := by
  have h : Finset.univ.filter (fun i => histPackingDB (n := n) m c₀ c i = c) =
      Finset.univ.filter (fun i => histPackingDB (n := n) m c₀ c' i = c) ∪
        Finset.univ.filter (fun i : Fin n => (i : ℕ) < m) := by
    grind [histPackingDB]
  rw [histCount, h, Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 (by grind [histPackingDB])), Fin.card_filter_val_lt,
    min_eq_right hmn, histCount]

theorem histAccurate_pairwise_disjoint {n N : ℕ} {m : ℕ} {α : ℝ} (hmn : m ≤ n) (hα : 2 * α < (m : ℝ)) (c₀ : Fin N) : Pairwise (fun c c' => Disjoint (histAccurate α (histPackingDB (n := n) m c₀ c)) (histAccurate α (histPackingDB (n := n) m c₀ c'))) := by
  refine fun c c' hne => Set.disjoint_left.2 fun v hv hv' => ?_
  have h := abs_le.1 (hv c)
  have h' := abs_le.1 (hv' c)
  rw [histCount_packingDB_sub hmn c₀ c c' hne, Nat.cast_add] at h
  linarith

theorem histogram_packing_lower_bound {n N : ℕ} (c₀ : Fin N) {M : (Fin n → Fin N) → PMF (Fin N → ℝ)} {ε p α : ℝ} {m : ℕ} (hmn : m ≤ n) (hα : 2 * α < (m : ℝ)) (hM : IsDP M ReplaceOne ε) (hprob : ∀ d : Fin n → Fin N, p ≤ ((M d).toOuterMeasure (histAccurate α d)).toReal) : (N : ℝ) * p ≤ Real.exp ((m : ℝ) * ε) := by
  have hbase := packing_lower_bound_pure (I := Fin N) hM (histPackingDB m c₀ c₀)
    (fun c => histPackingDB m c₀ c)
    (fun c => histAccurate α (histPackingDB (n := n) m c₀ c))
    (fun c => ⟨m, le_rfl, histPackingDB_replaceOneChain c₀ c⟩)
    (histAccurate_pairwise_disjoint hmn hα c₀)
    (fun c => hprob _)
  rwa [Fintype.card_fin] at hbase

/-- Let there be a bin `c₀ : Fin N` (so `N ≥ 1`), and let `M` be `ε`-DP with respect to
`ReplaceOne` with `0 < ε`. Suppose that for every dataset `d` the output of `M d` lies in
`histAccurate α d` with probability at least `p`, where `0 < p`. Then
`log (N p) / ε ≤ m` for every `m ≤ n` with `2 α < m`. -/
private theorem histogram_log_div_le {n N : ℕ} (c₀ : Fin N)
    {M : (Fin n → Fin N) → PMF (Fin N → ℝ)} {ε p α : ℝ} {m : ℕ} (hmn : m ≤ n)
    (hα : 2 * α < (m : ℝ)) (hM : IsDP M ReplaceOne ε)
    (hprob : ∀ d : Fin n → Fin N, p ≤ ((M d).toOuterMeasure (histAccurate α d)).toReal)
    (hp : 0 < p) (hε : 0 < ε) :
    Real.log ((N : ℝ) * p) / ε ≤ (m : ℝ) := by
  have hbase := histogram_packing_lower_bound c₀ hmn hα hM hprob
  have hpos : 0 < (N : ℝ) * p := mul_pos (Nat.cast_pos.mpr c₀.pos) hp
  rw [div_le_iff₀ hε]
  exact (Real.log_le_iff_le_exp hpos).mpr hbase

theorem histogram_sample_complexity_lower_bound {n N : ℕ} (c₀ : Fin N) {M : (Fin n → Fin N) → PMF (Fin N → ℝ)} {ε p α : ℝ} (hα : 2 * α < (n : ℝ)) (hM : IsDP M ReplaceOne ε) (hprob : ∀ d : Fin n → Fin N, p ≤ ((M d).toOuterMeasure (histAccurate α d)).toReal) (hp : 0 < p) (hε : 0 < ε) : Real.log ((N : ℝ) * p) / ε ≤ (n : ℝ) := by
  exact histogram_log_div_le (m := n) c₀ le_rfl hα hM hprob hp hε

theorem histogram_error_lower_bound {n N : ℕ} (c₀ : Fin N) {M : (Fin n → Fin N) → PMF (Fin N → ℝ)} {ε p α : ℝ} (hα0 : 0 ≤ α) (hmn : ⌊2 * α⌋₊ + 1 ≤ n) (hM : IsDP M ReplaceOne ε) (hprob : ∀ d : Fin n → Fin N, p ≤ ((M d).toOuterMeasure (histAccurate α d)).toReal) (hp : 0 < p) (hε : 0 < ε) : (Real.log ((N : ℝ) * p) / ε - 1) / 2 ≤ α := by
  have h := histogram_log_div_le c₀ hmn (by exact_mod_cast Nat.lt_floor_add_one (2 * α)) hM hprob
    hp hε
  have hfloor := Nat.floor_le (a := 2 * α) (by positivity)
  push_cast at h
  linarith

theorem histogram_freq_error_lower_bound {n N : ℕ} (c₀ : Fin N) {M : (Fin n → Fin N) → PMF (Fin N → ℝ)} {ε p α : ℝ} (hn : 0 < n) (hα0 : 0 ≤ α) (hα1 : α < 1 / 2) (hM : IsDP M ReplaceOne ε) (hprob : ∀ d : Fin n → Fin N, p ≤ ((M d).toOuterMeasure {v : Fin N → ℝ | ∀ c : Fin N, |v c - histFreq d c| ≤ α}).toReal) (hp : 0 < p) (hε : 0 < ε) : (Real.log ((N : ℝ) * p) / ε - 1) / (2 * (n : ℝ)) ≤ α := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hprob' : ∀ d : Fin n → Fin N,
      p ≤ (((postProcess (fun v c => (n : ℝ) * v c) M) d).toOuterMeasure
        (histAccurate (α * (n : ℝ)) d)).toReal := by
    refine fun d => (hprob d).trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) ?_)
    change _ ≤ ((M d).map _).toOuterMeasure _
    rw [PMF.toOuterMeasure_map_apply]
    refine MeasureTheory.measure_mono fun v hv c => ?_
    change |(n : ℝ) * v c - histCount d c| ≤ α * n
    have hscale : (n : ℝ) * v c - histCount d c = (v c - histFreq d c) * n := by
      rw [histFreq]
      field_simp
    rw [hscale, abs_mul, abs_of_pos hn']
    exact mul_le_mul_of_nonneg_right (hv c) hn'.le
  have h := histogram_error_lower_bound c₀ (by positivity)
    (Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by nlinarith)))
    (isDP_postProcess hM _) hprob' hp hε
  rw [div_le_iff₀ (by positivity)]
  linarith

end CSLibExt.Privacy.DifferentialPrivacy
