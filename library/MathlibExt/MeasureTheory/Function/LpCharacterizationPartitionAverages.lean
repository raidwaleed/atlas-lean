/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
# L^p on [0,1] via averages over interval partitions

The following OpenBMB notice applies to the adapted declarations and their documentation.

Copyright (c) 2026 OpenBMB

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Attribution and modification notice: the declarations below are adapted from
openbmb/ma-proofbench at
commit 31bab4c78fd1b0c464e767d62e9202163d1e9029, `benchmark/level2/ma_proofbench_l2_02.lean`
(MA-ProofBench, L. Pu et al., *MA-ProofBench: A Two-Tiered Evaluation of LLMs for Theorem
Proving in Mathematical Analysis*, arXiv:2606.13782), distributed under the MIT License above.
See also the Hugging Face dataset openbmb/MA-ProofBench. Changes made: converted
`theorem ma_proofbench_l2_02 … := by sorry` into the Batteries `theorem_wanted`
`memLp_iff_bddAbove_partitionAverageSum`; moved the informal problem statement docstring onto it
and placed the declarations in namespace
`MathlibExt.MeasureTheory.LpCharacterizationPartitionAveragesWanted`; replaced `import Mathlib`
by `public import Mathlib` under the module system; added docstrings to helper definitions.
This move supplies a proof and narrows the imports to the modules used.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Order.Interval.Set.Union
import Mathlib.Tactic.Positivity

/-! # Characterizing Lp by interval partition averages -/

@[expose] public section

open MeasureTheory Set Filter IsUnifLocDoublingMeasure
open scoped BigOperators ENNReal Topology

namespace MathlibExt.MeasureTheory.LpCharacterizationPartitionAveragesWanted

noncomputable section

/-- **Partitions of the unit interval.** For a natural number $n$, real numbers
$t_0, t_1, \dots, t_n$ form a partition of $[0, 1]$ when $0 = t_0 < t_1 < \dots < t_n = 1$. -/
def IsPartition01 {n : ℕ} (t : Fin (n + 1) → ℝ) : Prop :=
  t 0 = 0 ∧ t (Fin.last n) = 1 ∧ StrictMono t

/-- **Partition average sum.** For a function $f : \mathbb{R} \to \mathbb{R}$, a real number $p$
and real numbers $t_0, t_1, \dots, t_n$, the partition average sum is
$$\sum_{i=0}^{n-1} (t_{i+1} - t_i)
\left(\frac{1}{t_{i+1} - t_i} \int_{[t_i, t_{i+1}]} |f(x)|\,dx\right)^p,$$
where the integrals are Lebesgue integrals over the closed intervals $[t_i, t_{i+1}]$ (empty when
$t_{i+1} < t_i$), the integral of a function that is not integrable there counts as $0$, $1/0 = 0$,
and $0^p$ is taken to be $1$ when $p = 0$ and $0$ when $p \ne 0$. -/
def partitionAverageSum (f : ℝ → ℝ) (p : ℝ) {n : ℕ} (t : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n,
    let a := t i.castSucc
    let b := t i.succ
    (b - a) * Real.rpow ((1 / (b - a)) * ∫ x in Set.Icc a b, |f x|) p

private def cell {n : ℕ} (t : Fin (n + 1) → ℝ) (i : Fin n) : Set ℝ :=
  Ioc (t i.castSucc) (t i.succ)

private theorem endpoints {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : IsPartition01 t) (i : Fin n) :
    0 ≤ t i.castSucc ∧ t i.castSucc < t i.succ ∧ t i.succ ≤ 1 := by
  refine ⟨?_, ht.2.2 Fin.castSucc_lt_succ, ?_⟩
  · rw [← ht.1]; exact ht.2.2.monotone (Fin.zero_le _)
  · rw [← ht.2.1]; exact ht.2.2.monotone (Fin.le_last _)

/-- Each cell of a partition of [0, 1] is contained in Ioc 0 1. -/
private theorem cell_subset_Ioc {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : IsPartition01 t) (i : Fin n) :
    cell t i ⊆ Ioc 0 1 :=
  Set.Ioc_subset_Ioc (endpoints ht i).1 (endpoints ht i).2.2

private theorem pairwise_cell {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : IsPartition01 t) :
    Pairwise (Function.onFun Disjoint (cell t)) :=
  (pairwise_disjoint_on _).2 fun _ _ hij =>
    Set.Ioc_disjoint_Ioc_of_le (ht.2.2.monotone (Fin.succ_le_castSucc_iff.mpr hij))

private theorem iUnion_cell {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : IsPartition01 t) :
    (⋃ i : Fin n, cell t i) = Ioc 0 1 := by
  refine (iUnion_subset (cell_subset_Ioc ht)).antisymm fun x hx => ?_
  let a (k : ℕ) := t (Fin.ofNat (n + 1) k)
  have ha {k : ℕ} (hk : k < n + 1) : a k = t ⟨k, hk⟩ :=
    congrArg t (Fin.ext (Nat.mod_eq_of_lt hk))
  have hx' : x ∈ Ioc (a 0) (a n) := by
    rw [ha n.succ_pos, ha n.lt_succ_self]
    exact ht.1.symm ▸ ht.2.1.symm ▸ hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (Ioc_subset_biUnion_Ioc n a hx')
  have hin := Finset.mem_range.mp hi
  rw [ha (hin.trans n.lt_succ_self), ha (Nat.succ_lt_succ hin)] at hxi
  exact mem_iUnion.mpr ⟨⟨i, hin⟩, hxi⟩

private def uniform (n : ℕ) (i : Fin (n + 1 + 1)) : ℝ :=
  (i.val : ℝ) / (n + 1 : ℝ)

private theorem uniform_partition (n : ℕ) : IsPartition01 (uniform n) := by
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  refine ⟨by simp [uniform], by simp [uniform, Nat.cast_succ, hn], ?_⟩
  intro i j hij
  apply (div_lt_div_iff_of_pos_right (by positivity : 0 < (n + 1 : ℝ))).2
  exact_mod_cast (show i.val < j.val from hij)

private theorem uniform_length (n : ℕ) (i : Fin (n + 1)) :
    uniform n i.succ - uniform n i.castSucc = (n + 1 : ℝ)⁻¹ := by
  simp only [uniform, Fin.val_succ, Fin.val_castSucc, Nat.cast_succ]
  rw [← sub_div]
  simp [one_div]

/-- For a partition $0 = t_0 < \dots < t_n = 1$, any $f : \mathbb{R} \to \mathbb{R}$ and any real
$p$, the partition average sum is the sum over the cells of the cell length times the $p$-th power
of the average of $|f|$ over the half-open cell $(t_i, t_{i+1}]$. -/
private theorem partitionAverageSum_eq {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : IsPartition01 t)
    (f : ℝ → ℝ) (p : ℝ) : partitionAverageSum f p t =
      ∑ i : Fin n, (t i.succ - t i.castSucc) * (⨍ x in cell t i, |f x|) ^ p := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cell, setAverage_eq, Real.volume_real_Ioc_of_le (endpoints ht i).2.1.le, smul_eq_mul,
    ← one_div, ← integral_Icc_eq_integral_Ioc]
  rfl

private theorem jensen_cell {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : IsPartition01 t)
    {f : ℝ → ℝ} {p : ℝ} (hp : 1 ≤ p) (i : Fin n)
    (hf : IntegrableOn (fun x => |f x|) (cell t i))
    (hf' : IntegrableOn (fun x => |f x| ^ p) (cell t i)) :
    (t i.succ - t i.castSucc) * (⨍ x in cell t i, |f x|) ^ p ≤ ∫ x in cell t i, |f x| ^ p := by
  have hl : 0 < t i.succ - t i.castSucc := sub_pos.mpr (endpoints ht i).2.1
  have hm : (volume : Measure ℝ) (cell t i) = ENNReal.ofReal (t i.succ - t i.castSucc) :=
    Real.volume_Ioc
  have hj : (⨍ x in cell t i, |f x|) ^ p ≤ ⨍ x in cell t i, |f x| ^ p :=
    (convexOn_rpow hp).map_set_average_le
      (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn isClosed_Ici
      (by rw [hm]; exact (ENNReal.ofReal_pos.mpr hl).ne') (hm ▸ ENNReal.ofReal_ne_top)
      (Eventually.of_forall fun x => abs_nonneg (f x)) hf hf'
  rw [setAverage_eq _ (fun x => |f x| ^ p), Measure.real, hm, ENNReal.toReal_ofReal hl.le,
    smul_eq_mul, ← div_eq_inv_mul] at hj
  rw [mul_comm]
  exact (le_div_iff₀ hl).mp hj

private def steps (f : ℝ → ℝ) (p : ℝ) (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑ i : Fin (n + 1), (cell (uniform n) i).indicator
    (fun _ => ENNReal.ofReal ((⨍ y in cell (uniform n) i, |f y|) ^ p)) x

private theorem steps_measurable (f : ℝ → ℝ) (p : ℝ) (n : ℕ) : Measurable (steps f p n) := by
  unfold steps
  exact Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator
    (show MeasurableSet (cell (uniform n) i) from measurableSet_Ioc)

private theorem steps_at_cell (f : ℝ → ℝ) (p : ℝ) {n : ℕ} {i : Fin (n + 1)} {x : ℝ}
    (hx : x ∈ cell (uniform n) i) :
    steps f p n x = ENNReal.ofReal ((⨍ y in cell (uniform n) i, |f y|) ^ p) := by
  unfold steps
  rw [Finset.sum_eq_single i, indicator_of_mem hx]
  · intro j _ hji
    exact indicator_of_notMem
      (Set.disjoint_left.mp (pairwise_cell (uniform_partition n) hji.symm) hx) _
  · simp

private theorem steps_integral (f : ℝ → ℝ) (p : ℝ) (n : ℕ) :
    (∫⁻ x in Ioc 0 1, steps f p n x) =
      ENNReal.ofReal (partitionAverageSum f p (uniform n)) := by
  simp only [steps]
  rw [partitionAverageSum_eq (uniform_partition n),
    lintegral_finsetSum (f := fun (i : Fin (n + 1)) x => (cell (uniform n) i).indicator
      (fun _ => ENNReal.ofReal ((⨍ y in cell (uniform n) i, |f y|) ^ p)) x) _
      (fun i _ => measurable_const.indicator
        (show MeasurableSet (cell (uniform n) i) from measurableSet_Ioc)),
    ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg
      (sub_nonneg.mpr (endpoints (uniform_partition n) i).2.1.le)
      (Real.rpow_nonneg (average_nonneg fun _ => abs_nonneg _) _))]
  apply Finset.sum_congr rfl
  intro i _
  have hmeas : MeasurableSet (cell (uniform n) i) := measurableSet_Ioc
  rw [lintegral_indicator_const hmeas, Measure.restrict_apply hmeas,
    inter_eq_left.mpr (cell_subset_Ioc (uniform_partition n) i), cell, Real.volume_Ioc,
    ENNReal.ofReal_mul (sub_nonneg.mpr (endpoints (uniform_partition n) i).2.1.le), mul_comm]

private theorem ae_steps_tendsto {f : ℝ → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hf : IntegrableOn (fun x => |f x|) (Icc 0 1)) :
    ∀ᵐ x ∂((volume : Measure ℝ).restrict (Ioc 0 1)),
      Tendsto (fun n => steps f p n x) atTop (𝓝 (ENNReal.ofReal (|f x| ^ p))) := by
  have hg : Integrable ((Ioc (0 : ℝ) 1).indicator fun x => |f x|) :=
    (hf.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc
  have hδ : Tendsto (fun n : ℕ => (n + 1 : ℝ)⁻¹ / 2) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2,
      .of_forall fun n => by simp only [mem_Ioi]; positivity⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (ae_tendsto_average volume hg.locallyIntegrable 1)] with x hx hlim
  have hcells (n : ℕ) : ∃ i : Fin (n + 1), x ∈ cell (uniform n) i := by
    rwa [← mem_iUnion, iUnion_cell (uniform_partition n)]
  choose i hi using hcells
  have hball (n : ℕ) : Metric.closedBall
      ((uniform n (i n).castSucc + uniform n (i n).succ) / 2) ((n + 1 : ℝ)⁻¹ / 2) =
      Icc (uniform n (i n).castSucc) (uniform n (i n).succ) := by
    rw [← uniform_length n (i n), ← Real.Icc_eq_closedBall]
  have havg := hlim _ _ hδ (.of_forall fun n => by
    rw [one_mul, hball]; exact Ioc_subset_Icc_self (hi n))
  rw [indicator_of_mem hx] at havg
  refine (((ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hp)).tendsto _).comp
    havg).congr fun n => ?_
  rw [steps_at_cell f p (hi n), Function.comp_apply, hball, ← setAverage_congr Ioc_ae_eq_Icc,
    setAverage_congr_fun measurableSet_Ioc (.of_forall fun y hy =>
      indicator_of_mem (cell_subset_Ioc (uniform_partition n) (i n) hy) _)]
  rfl

/-- **$L^p$ on $[0,1]$ via averages over partitions.** Let $f : \mathbb{R} \to \mathbb{R}$ be in
$L^1([0, 1])$ and let $p > 1$ be a real number. Then $f \in L^p([0, 1])$ if and only if there is
a real number $C$ such that
$$\sum_{i=0}^{n-1} (t_{i+1} - t_i)
\left(\frac{1}{t_{i+1} - t_i} \int_{t_i}^{t_{i+1}} |f(x)|\,dx\right)^p \le C$$
for every partition $0 = t_0 < t_1 < \dots < t_n = 1$ of $[0, 1]$. Here $L^1([0, 1])$ and
$L^p([0, 1])$ are taken with respect to Lebesgue measure restricted to $[0, 1]$.

Source: MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Measure and integration;
Classical measure theory), `benchmark/level2/ma_proofbench_l2_02.lean` at
openbmb/ma-proofbench@31bab4c.
-/
theorem memLp_iff_bddAbove_partitionAverageSum
    (f : ℝ → ℝ) (p : ℝ)
    (hp : 1 < p)
    (hf_L1 : MemLp f 1 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Icc (0 : ℝ) 1)) ↔
      ∃ C : ℝ, ∀ n : ℕ, ∀ t : Fin (n + 1) → ℝ,
        IsPartition01 t →
          partitionAverageSum f p t ≤ C := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hf : IntegrableOn (fun x => |f x|) (Icc 0 1) := by
    rw [IntegrableOn]
    simpa only [Real.norm_eq_abs] using (memLp_one_iff_integrable.mp hf_L1).norm
  have hμ : (volume : Measure ℝ).restrict (Ioc 0 1) = volume.restrict (Icc 0 1) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  constructor
  · intro h
    have hpint : IntegrableOn (fun x => |f x| ^ p) (Ioc 0 1) := by
      rw [IntegrableOn, hμ]
      simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp0.le] using
        (integrable_norm_rpow_iff h.aestronglyMeasurable hpne ENNReal.ofReal_ne_top).mpr h
    refine ⟨∫ x in Ioc 0 1, |f x| ^ p, fun n t ht => ?_⟩
    have hcell (i : Fin n) := hpint.mono_set (cell_subset_Ioc ht i)
    calc
      _ ≤ ∑ i : Fin n, ∫ x in cell t i, |f x| ^ p := by
        rw [partitionAverageSum_eq ht]
        refine Finset.sum_le_sum fun i _ => jensen_cell ht hp.le i ?_ (hcell i)
        exact hf.mono_set ((cell_subset_Ioc ht i).trans Ioc_subset_Icc_self)
      _ = ∫ x in Ioc 0 1, |f x| ^ p := by
        rw [← integral_iUnion_fintype
          (fun i => (show MeasurableSet (cell t i) from measurableSet_Ioc))
          (pairwise_cell ht) hcell, iUnion_cell ht]
  · rintro ⟨C, hC⟩
    have hbound (n : ℕ) : (∫⁻ x in Ioc 0 1, steps f p n x) ≤ ENNReal.ofReal C := by
      rw [steps_integral]
      exact ENNReal.ofReal_le_ofReal (hC (n + 1) (uniform n) (uniform_partition n))
    have hlim : (fun x => liminf (fun n => steps f p n x) atTop) =ᵐ[
        (volume : Measure ℝ).restrict (Ioc 0 1)] (fun x => ENNReal.ofReal (|f x| ^ p)) :=
      (ae_steps_tendsto hp0.le hf).mono fun _ h => h.liminf_eq
    have hfinite : (∫⁻ x in Ioc 0 1, ENNReal.ofReal (|f x| ^ p)) < ⊤ := by
      rw [← lintegral_congr_ae hlim]
      refine (lintegral_liminf_le (steps_measurable f p)).trans_lt ?_
      exact (liminf_le_of_frequently_le (Eventually.of_forall hbound).frequently).trans_lt
        ENNReal.ofReal_lt_top
    rw [MeasureTheory.memLp_iff_eLpNorm_of_isFiniteMeasure]
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hpne ENNReal.ofReal_ne_top
      hf_L1.aestronglyMeasurable).2
    rw [hμ] at hfinite
    simpa only [ENNReal.toReal_ofReal hp0.le, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le] using hfinite

end

end MathlibExt.MeasureTheory.LpCharacterizationPartitionAveragesWanted
