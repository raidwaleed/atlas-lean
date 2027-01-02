/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Epidemiology.PrunedCMJ
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Continuity of the mean of pruned Crump–Mode–Jagers functionals

A random nonexplosive family tree `Z` with one ancestor is pruned under a program `α`, which gives
an immune fraction `α(s) ∈ [0, 1]` at each time `s ≥ 0`. A child born at time `s` to a retained
parent is retained exactly when its mark exceeds `α(s)`. The marks are independent, uniform on
`[0, 1]`, independent of the tree and the same for all programs. This is the coupling `Pruned.Law`.
For a functional `f` of the pruned tree `Z_α`, `Pruned.value` and `Pruned.mean` give the value of
`f` on `Z_α` and its lower integral, even when the value is not measurable. Both `f` and the
dominating functional `g` below take values in `[0, ∞]`.

## Main definition and result

* `Pruned.MonotoneUpTo`: the `[0, ∞]`-valued functionals that are monotone with pruning and
  determined by the numbers of individuals alive at the times up to `t`.
* `Pruned.uniformContinuity_mean`: let `f` be such a functional for a horizon `t > 0`, and let `g`
  be a functional of the unpruned tree such that `g(Z)` is almost everywhere measurable with finite
  mean and, for every program `α`, `f(Z_α) ≤ g(Z)` almost surely. Then every mean `E[f(Z_α)]` is
  finite, and `α ↦ E[f(Z_α)]` is uniformly continuous for the distance `sup_{s ≤ t} |α(s) - β(s)|`
  on the programs for which `f(Z_α)` is almost everywhere measurable.

## Proof

Let `N` be the number of individuals born by `t` before deletion. On a fixed tree, if two programs
differ by at most `η` on `[0, t]`, then they retain the same individuals among those born by `t`
unless the mark of one of them is greater than the smaller of its two cutoffs and at most the
larger, which has probability at most `N η`.
Hence the two means differ by at most `E[g(Z) min(1, N η)]`. Since `N` is finite, this tends to
zero with `η`, by dominated convergence.
-/

@[expose] public section

namespace Pruned

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

/-- **Functionals monotone with pruning and determined by the population path up to a time.** For
`t ≥ 0`, the `[0, ∞]`-valued observations `f` with two properties. Pruning cannot increase `f`. And
`f` takes the same value on any two pruned trees that have, at every time `r ≤ t`, the same number
of individuals alive (`population r`). Nothing is required on sets of addresses that are not
prunings. The theorem `uniformContinuity_mean` uses the class for `t > 0`. For `t = 0` the value of
`f` can depend only on the number alive at time zero.

For example, the number alive at `t` and the indicator of survival past `t` are of this kind. The
number of births in `(0, t]` need not be: an individual with lifetime zero is never counted as
alive.

Source: F. Ball, M. González, R. Martínez and M. Slavtchova-Bojkova, *Stochastic monotonicity
and continuity properties of functions defined on Crump-Mode-Jagers branching processes,
with application to vaccination in epidemic modelling*, Bernoulli 20 (2014), 2076–2101,
arXiv:1410.6020 (2014), §3.1 (not read; unverified). -/
structure MonotoneUpTo (t : ℝ≥0) (f : Obs) : Prop where
  /-- Pruning cannot increase the functional. The proof of `uniformContinuity_mean` does not use
  this property. -/
  mono : MonotonePruning f
  /-- Pruned trees with the same number alive at every time up to `t` have the same value. -/
  path : ∀ (z z' : Tree) (s s' : Set Addr), z.Pruning s → z'.Pruning s' →
    (∀ r ≤ t, population r z s = population r z' s') → f z s = f z' s'

/-- If no birth by `t` has a mark that is greater than the smaller of its two cutoffs and at most
the larger, the two programs retain the same individuals among those born by `t`. -/
private lemma mem_kept_iff (z : Tree) (u : Addr → ℝ) {α β : Program} {t : ℝ≥0}
    (h : ∀ a, z.birth a ≤ t →
      ((α (z.birth a).toNNReal).val < u a ↔ (β (z.birth a).toNNReal).val < u a)) :
    ∀ a, z.birth a ≤ t → (a ∈ kept z u α ↔ a ∈ kept z u β) := by
  intro a
  induction a with
  | nil => exact fun _ => Iff.rfl
  | cons j a ih =>
    intro ha
    have hlt : z.birth (j :: a) < ∞ := ha.trans_lt ENNReal.coe_lt_top
    have hp := ih ((z.born j a hlt).1.trans ha)
    change live z u α (j :: a) ↔ live z u β (j :: a)
    rw [live, live]
    exact and_congr_right fun _ => and_congr (h _ ha) hp

/-- The number alive at a time up to `t` depends only on the individuals born by `t`. -/
private lemma population_congr {z : Tree} {s s' : Set Addr} {t : ℝ≥0}
    (h : ∀ a, z.birth a ≤ t → (a ∈ s ↔ a ∈ s')) {r : ℝ≥0} (hr : r ≤ t) :
    population r z s = population r z s' := by
  have hs : {a ∈ s | z.birth a ≤ r ∧ (r : ℝ≥0∞) < z.birth a + z.life a} =
      {a ∈ s' | z.birth a ≤ r ∧ (r : ℝ≥0∞) < z.birth a + z.life a} := by
    ext a
    exact and_congr_left fun ha => h a (ha.1.trans (ENNReal.coe_le_coe.mpr hr))
  rw [population, population, hs]

/-- The number of individuals born by `t` before deletion, the ancestor included. -/
private noncomputable def births (z : Tree) (t : ℝ≥0) : ℝ≥0∞ :=
  ∑' a, if z.birth a ≤ t then 1 else 0

/-- The tree is nonexplosive. -/
private lemma births_lt_top (z : Tree) (t : ℝ≥0) : births z t < ∞ := by
  rw [births, tsum_eq_sum (s := (z.finite t).toFinset)]
  · exact ENNReal.sum_lt_top.mpr fun a _ => by split_ifs <;> simp
  · intro a ha
    exact ite_eq_right fun h => ha ((z.finite t).mem_toFinset.mpr h)

variable {Ω U : Type*} [MeasurableSpace Ω] [MeasurableSpace U] (L : Law Ω U)

/-- A mark separates two cutoffs at distance at most `η` with probability at most `η`. -/
private lemma measure_between_le (a : Addr) (x y : Icc (0 : ℝ) 1) {η : ℝ}
    (h : |(x : ℝ) - y| ≤ η) :
    L.ν {u | ¬(x.val < L.marks u a ↔ y.val < L.marks u a)} ≤ ENNReal.ofReal η := by
  wlog hxy : x ≤ y generalizing x y
  · have := this y x (by rwa [abs_sub_comm]) (le_of_not_ge hxy)
    simpa only [iff_comm] using this
  have hs : {u | ¬(x.val < L.marks u a ↔ y.val < L.marks u a)} ⊆
      {u | x.val < L.marks u a ∧ L.marks u a ≤ y.val} := by
    intro u hu
    by_cases hx : x.val < L.marks u a
    · exact ⟨hx, le_of_not_gt fun hy => hu (iff_of_true hx hy)⟩
    · exact (hu (iff_of_false hx fun hy => hx (lt_of_le_of_lt hxy hy))).elim
  refine (measure_mono hs).trans ((L.uniform a x y hxy).le.trans (ENNReal.ofReal_le_ofReal ?_))
  rw [abs_sub_comm] at h
  exact (le_abs_self _).trans h

variable {t : ℝ≥0} {f : Obs}

/-- On a fixed tree, the values under two programs that differ by at most `η` on `[0, t]` are
different with probability at most `η` times the number of births by `t`. -/
private lemma measure_value_ne_le (hf : MonotoneUpTo t f) {α β : Program} {η : ℝ}
    (h : ∀ s ≤ t, |(α s : ℝ) - β s| ≤ η) (ω : Ω) :
    L.ν {u | value L f α (ω, u) ≠ value L f β (ω, u)} ≤
      births (L.tree ω) t * ENNReal.ofReal η := by
  set z := L.tree ω
  let B (a : Addr) : Set U := {u | z.birth a ≤ t ∧
    ¬((α (z.birth a).toNNReal).val < L.marks u a ↔ (β (z.birth a).toNNReal).val < L.marks u a)}
  have hsub : {u | value L f α (ω, u) ≠ value L f β (ω, u)} ⊆ ⋃ a, B a := by
    intro u hu
    by_contra hn
    refine hu (hf.path z z _ _ (kept_pruning _ _ α) (kept_pruning _ _ β) fun r hr =>
      population_congr (mem_kept_iff z (L.marks u) fun a ha => ?_) hr)
    by_contra hc
    exact hn (mem_iUnion.mpr ⟨a, ha, hc⟩)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [births, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun a => ?_
  by_cases ha : z.birth a ≤ t
  · have hB : B a = {u | ¬((α (z.birth a).toNNReal).val < L.marks u a ↔
        (β (z.birth a).toNNReal).val < L.marks u a)} := by
      ext u
      exact and_iff_right ha
    rw [ite_eq_left ha, one_mul, hB]
    exact measure_between_le L a _ _ (h _ (ENNReal.toNNReal_mono ENNReal.coe_ne_top ha))
  · have hB : B a = ∅ := eq_empty_of_forall_notMem fun u hu => ha hu.1
    rw [hB, measure_empty]
    exact zero_le

/-- If the programs differ by at most `η` on `[0, t]` and `G` dominates the value under `α`, then
the mean under `α` exceeds the mean under `β` by at most `E[G min(1, N η)]`, with `N` the number of
births by `t`. -/
private lemma mean_le_add (hf : MonotoneUpTo t f) {G : Ω → ℝ≥0∞} (hG : Measurable G)
    {α β : Program} {η : ℝ} (h : ∀ s ≤ t, |(α s : ℝ) - β s| ≤ η)
    (hα : AEMeasurable (value L f α) (L.μ.prod L.ν))
    (hβ : AEMeasurable (value L f β) (L.μ.prod L.ν))
    (hdom : ∀ᵐ w ∂L.μ.prod L.ν, value L f α w ≤ G w.1) :
    mean L f α ≤ mean L f β +
      ∫⁻ ω, G ω * min 1 (births (L.tree ω) t * ENNReal.ofReal η) ∂L.μ := by
  have := L.prob
  have := L.aux
  let F := hα.mk (value L f α)
  let F' := hβ.mk (value L f β)
  let D : Set (Ω × U) := {w | F w ≠ F' w}
  have hD : MeasurableSet D :=
    (measurableSet_eq_fun hα.measurable_mk hβ.measurable_mk).compl
  have hg : Measurable (D.indicator fun w => G w.1) := (hG.comp measurable_fst).indicator hD
  have h1 : mean L f α ≤ ∫⁻ w, F' w + D.indicator (fun w => G w.1) w ∂L.μ.prod L.ν := by
    refine lintegral_mono_ae ?_
    filter_upwards [hα.ae_eq_mk, hdom] with w hw hle
    by_cases hd : w ∈ D
    · rw [indicator_of_mem hd]
      exact hle.trans le_add_self
    · have he : F w = F' w := not_not.mp hd
      rw [hw, indicator_of_notMem hd, add_zero]
      exact he.le
  have h2 : ∫⁻ w, F' w ∂L.μ.prod L.ν = mean L f β := lintegral_congr_ae hβ.ae_eq_mk.symm
  rw [lintegral_add_right _ hg, h2] at h1
  refine h1.trans (add_le_add le_rfl ?_)
  rw [lintegral_prod _ hg.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [Measure.ae_ae_of_ae_prod hα.ae_eq_mk, Measure.ae_ae_of_ae_prod hβ.ae_eq_mk]
    with ω h3 h4
  have h5 : (fun u => D.indicator (fun w => G w.1) (ω, u)) =
      (Prod.mk ω ⁻¹' D).indicator fun _ => G ω := rfl
  rw [h5, lintegral_indicator_const (measurable_prodMk_left hD)]
  refine mul_le_mul_right (le_min prob_le_one ?_) _
  refine le_trans (measure_mono_ae ?_) (measure_value_ne_le L hf h ω)
  filter_upwards [h3, h4] with u h6 h7 hu
  exact fun he => hu (h6.symm.trans (he.trans h7))

/-- The number of births by `t` is a random variable. -/
private lemma measurable_births : Measurable fun ω => births (L.tree ω) t :=
  Measurable.tsum fun a =>
    Measurable.ite (measurableSet_le (L.times a) measurable_const) measurable_const
      measurable_const

/-- The error bound tends to zero along the distances `1 / (n + 1)`. -/
private lemma tendsto_error {G : Ω → ℝ≥0∞} (hG : Measurable G) (hfin : ∫⁻ ω, G ω ∂L.μ ≠ ∞) :
    Tendsto (fun n : ℕ => ∫⁻ ω, G ω *
      min 1 (births (L.tree ω) t * ENNReal.ofReal (1 / ((n : ℝ) + 1))) ∂L.μ) atTop (𝓝 0) := by
  rw [← lintegral_zero (μ := L.μ)]
  refine tendsto_lintegral_of_dominated_convergence G (fun n => ?_) (fun n => ?_) hfin ?_
  · exact hG.mul (measurable_const.min ((measurable_births L).mul_const _))
  · exact ae_of_all _ fun ω => mul_le_of_le_one_right' (min_le_left _ _)
  · filter_upwards [ae_lt_top hG hfin] with ω hω
    have h0 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun n : ℕ => births (L.tree ω) t *
        ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h0 (Or.inr (births_lt_top _ t).ne)
    have h2 : Tendsto (fun n : ℕ => min 1 (births (L.tree ω) t *
        ENNReal.ofReal (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.min h1
    simpa using ENNReal.Tendsto.const_mul h2 (Or.inr hω.ne)

/-- **Continuity of the mean of pruned CMJ functionals.** Let `L` be a coupling law: a random
nonexplosive family tree `Z` with one ancestor, and independent uniform marks, independent of `Z`,
that prune it to `Z_α` under every program `α`, a function from the nonnegative times to `[0, 1]`.
Let `f` and `g` take values in `[0, ∞]`. Let `t > 0`, and let `f` be monotone with pruning and
determined by the numbers alive at the times up to `t` (`MonotoneUpTo`). Suppose that `g` on the
unpruned tree dominates `f`: `g(Z)` is almost everywhere measurable, `E[g(Z)]` is finite, and for
every program `α`, `f(Z_α) ≤ g(Z)` almost surely.

Then `E[f(Z_α)]` is finite for every program `α`. For every `ε > 0` there is `η > 0` such that
`|E[f(Z_α)] - E[f(Z_β)]| ≤ ε` for all programs `α` and `β` for which `f(Z_α)` and `f(Z_β)` are
almost everywhere measurable and `|α(s) - β(s)| ≤ η` for all `s ≤ t`.

The proof does not use that `t` is positive, nor that `f` is monotone with pruning. The programs
themselves need not be measurable, and for a value that is not almost everywhere measurable the
mean is the lower integral. The histories of different individuals need not be independent or
identically distributed.

Source: F. Ball, M. González, R. Martínez and M. Slavtchova-Bojkova, *Stochastic monotonicity
and continuity properties of functions defined on Crump-Mode-Jagers branching processes,
with application to vaccination in epidemic modelling*, Bernoulli 20 (2014), 2076–2101,
arXiv:1410.6020 (2014), §§2 and 3.1, Theorem 3.2(a) (not read; unverified). -/
theorem uniformContinuity_mean (_ht : 0 < t) (hf : MonotoneUpTo t f) (g : Tree → ℝ≥0∞)
    (hgm : AEMeasurable (fun ω => g (L.tree ω)) L.μ) (hg : ∫⁻ ω, g (L.tree ω) ∂L.μ < ∞)
    (hfg : ∀ α, ∀ᵐ w ∂L.μ.prod L.ν, value L f α w ≤ g (L.tree w.1)) :
    (∀ α, mean L f α < ∞) ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ α β : Program,
      AEMeasurable (value L f α) (L.μ.prod L.ν) → AEMeasurable (value L f β) (L.μ.prod L.ν) →
      (∀ s ≤ t, |(α s : ℝ) - β s| ≤ η) →
      |(mean L f α).toReal - (mean L f β).toReal| ≤ ε := by
  have := L.prob
  have := L.aux
  let G := hgm.mk _
  have hG : Measurable G := hgm.measurable_mk
  have hGe : ∫⁻ ω, G ω ∂L.μ = ∫⁻ ω, g (L.tree ω) ∂L.μ := lintegral_congr_ae hgm.ae_eq_mk.symm
  have hdom (α : Program) : ∀ᵐ w ∂L.μ.prod L.ν, value L f α w ≤ G w.1 := by
    filter_upwards [hfg α, Measure.quasiMeasurePreserving_fst.ae hgm.ae_eq_mk] with w h1 h2
    exact h1.trans_eq h2
  have hfin (α : Program) : mean L f α < ∞ := by
    refine (lintegral_mono_ae (hdom α)).trans_lt ?_
    rwa [measurePreserving_fst.lintegral_comp hG, hGe]
  refine ⟨hfin, fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := ((tendsto_error L (t := t) hG (hGe ▸ hg.ne)).eventually
    (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  have key (α β : Program) (hα : AEMeasurable (value L f α) (L.μ.prod L.ν))
      (hβ : AEMeasurable (value L f β) (L.μ.prod L.ν))
      (h : ∀ s ≤ t, |(α s : ℝ) - β s| ≤ 1 / ((n : ℝ) + 1)) :
      (mean L f α).toReal ≤ (mean L f β).toReal + ε := by
    have h1 := (mean_le_add L hf hG h hα hβ (hdom α)).trans (add_le_add le_rfl (le_of_lt hn))
    have h2 := ENNReal.toReal_mono (by simp [(hfin β).ne]) h1
    rwa [ENNReal.toReal_add (hfin β).ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h2
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun α β hα hβ h => ?_⟩
  rw [abs_sub_le_iff]
  constructor
  · linarith [key α β hα hβ h]
  · linarith [key β α hβ hα fun s hs => by rw [abs_sub_comm]; exact h s hs]

end Pruned
