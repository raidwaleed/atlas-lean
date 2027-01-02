/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import Domains.Biology.PopulationGenetics.Selection
public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import MathlibExt.Probability.CanonicalMarkovChain
public import MathlibExt.Probability.Distributions.FiniteMultinomialHistogram
import Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
import MathlibExt.Probability.Distributions.BinomialEventCount

/-!
# A four-class Wright–Fisher chain

The census records haplotype counts after sampling. The chain allows any positive census
size and arbitrary positive fitnesses for the four haplotypes. No mutation step intervenes
between selection, recombination, and sampling.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics Selection Linkage WrightFisherChain
open MathlibExt.Probability.MarkovChainConstruction
open MathlibExt.Probability.MarkovChainChapmanKolmogorov
open MathlibExt.Probability.FiniteMarkovChain

namespace Domains.Biology.PopulationGenetics.FourClassKernel

variable {M : ℕ}

/-- A census of `M` haplotypes, with the two Booleans recording the alleles at the two loci. -/
abbrev Census (M : ℕ) := ↥((univ : Finset (Bool × Bool)).piAntidiag M)

/-- The number of haplotypes belonging to the specified set of cells. -/
def count (S : Finset (Bool × Bool)) (n : Census M) : Fin (M + 1) :=
  ⟨∑ g ∈ S, n.val g, Nat.lt_succ_of_le <|
    (sum_le_sum_of_subset (subset_univ S)).trans_eq (mem_piAntidiag.mp n.property).1⟩

/-- Count the occurrences of each haplotype in `M` draws. -/
def histogram (x : Fin M → Bool × Bool) : Census M :=
  ⟨fun g => #{i | x i = g}, by
    rw [mem_piAntidiag]
    simp [sum_card_fiberwise_eq_card_filter]⟩

/-- Push the `M`-fold product of `ν` forward by `histogram`. For a probability law `ν`,
this is the census distribution of `M` independent draws. -/
noncomputable def sample (M : ℕ) (ν : Measure (Bool × Bool)) : Measure (Census M) :=
  (Measure.pi fun _ : Fin M => ν).map histogram

private theorem sample_count (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν]
    (S : Finset (Bool × Bool)) (i k : Fin (M + 1)) (hS : ν.real S = bernstein.z i) :
    (sample M ν).real {n | count S n = k} = (wrightFisher M).prob i k := by
  let μ := Measure.pi fun _ : Fin M => ν
  let E (j : Fin M) : Set (Fin M → Bool × Bool) := {x | x j ∈ S}
  have hE (j) : MeasurableSet (E j) := measurable_pi_apply j S.measurableSet
  have hi : iIndepFun (fun j (x : Fin M → Bool × Bool) => x j) μ :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hind : iIndepSet E μ := (iIndepSet_iff_meas_biInter hE).mpr fun t =>
    hi.measure_inter_preimage_eq_mul t (sets := fun _ => (S : Set (Bool × Bool)))
      (fun _ _ => S.measurableSet)
  have hp (j) : μ.real (E j) = bernstein.z i :=
    ((measurePreserving_eval (fun _ : Fin M => ν) j).hasLaw.measureReal_eq
      (p := fun g => g ∈ S) S.measurableSet).trans hS
  have h := hind.hasLaw_ncard_binomial hE hp
  rw [sample, map_measureReal_apply (measurable_of_countable _) (Set.to_countable _).measurableSet,
    wrightFisher_prob_eq_binomial]
  refine Eq.trans ?_ (h.measureReal_eq (p := (· = k.val)) (measurableSet_singleton _))
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.ext_iff, count, histogram,
    sum_card_fiberwise_eq_card_filter, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, E]

private theorem sample_singleton (ν : Measure (Bool × Bool)) [IsProbabilityMeasure ν]
    (m : Census M) : (sample M ν).real {m} = multinomialReal M (fun g => ν.real {g}) m.val := by
  have hi : iIndepFun (fun j (x : Fin M → Bool × Bool) => x j) (Measure.pi fun _ => ν) :=
    iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id
  have hl := hi.hasLaw_fin_histogram fun j => (measurePreserving_eval (fun _ : Fin M => ν) j).hasLaw
  have he : histogram ⁻¹' {m} = {x : Fin M → Bool × Bool | (histogram x).val = m.val} := by
    ext x
    exact Subtype.ext_iff
  rw [sample, map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton m), he]
  refine (hl.measureReal_eq (p := (· = m.val)) (measurableSet_singleton _)).trans ?_
  rw [Set.ofPred_eq_eq_singleton, measureReal_def, PMF.toMeasure_apply_singleton _ _
    (measurableSet_singleton _), multinomial_apply, ENNReal.toReal_ofReal]
  exact multinomialReal_nonneg (fun _ => measureReal_nonneg) _

/-- The census counts divided by `M`, with value zero when `M = 0`. -/
noncomputable def freq (n : Census M) (g : Bool × Bool) : ℝ := n.val g / (M : ℝ)

/-- Apply haploid selection and then recombination to the census frequencies. For `M > 0`,
positive fitnesses, and `0 ≤ r ≤ 1/2`, the entries are the sampling probabilities. -/
noncomputable def weights (w : Bool × Bool → ℝ) (r : ℝ) (n : Census M) :=
  recombine r (select (freq n) w)

variable {w : Bool × Bool → ℝ} {r : ℝ}
  (hM : 0 < M) (hw : ∀ g, 0 < w g) (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2))

open Domains.Biology.CancerGenomics
open DriverAccumulationWrightFisher (freq_nonneg sum_freq)

include hM hw in
private theorem selected_total (n : Census M) : ∑ g, select (freq n) w g = 1 := by
  have hn := (mem_piAntidiag.mp n.property).1
  have hf : freq n = DriverAccumulationWrightFisher.freq n.val := by
    funext g
    rw [freq, DriverAccumulationWrightFisher.freq, ← Nat.cast_sum, hn]
  rw [hf]
  exact sum_select (meanFitness_pos (freq_nonneg n.val)
    (sum_freq (m := n.val) (by rw [hn]; exact hM.ne')) hw).ne'

include hM hw hr in
private theorem weights_nonneg (n : Census M) (g : Bool × Bool) : 0 ≤ weights w r n g := by
  have hn := (mem_piAntidiag.mp n.property).1
  have hf : freq n = DriverAccumulationWrightFisher.freq n.val := by
    funext i
    rw [freq, DriverAccumulationWrightFisher.freq, ← Nat.cast_sum, hn]
  rw [weights, hf]
  exact recombine_nonneg (select_nonneg (freq_nonneg n.val)
    (sum_freq (m := n.val) (by rw [hn]; exact hM.ne')) hw) hr.1 (hr.2.trans (by norm_num)) g

/-- The law of one draw from the post-recombination frequencies for a positive census size,
positive fitnesses, and recombination fraction in `[0, 1/2]`. -/
noncomputable def draw (n : Census M) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun g => ENNReal.ofReal (weights w r n g)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ => weights_nonneg hM hw hr n g),
      weights, sum_recombine (selected_total hM hw n), ENNReal.ofReal_one])

private theorem draw_mass (n : Census M) (g : Bool × Bool) :
    (draw hM hw hr n).toMeasure.real {g} = weights w r n g := by
  rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton g), draw,
    PMF.ofFintype_apply, ENNReal.toReal_ofReal (weights_nonneg hM hw hr n g)]

/-- For a positive population size, positive fitnesses, and `0 ≤ r ≤ 1/2`, take the histogram
of `M` independent draws from the selected and recombined population. -/
noncomputable def kernel : Kernel (Census M) (Census M) :=
  Kernel.ofFunOfCountable fun n => sample M (draw hM hw hr n).toMeasure

/-- For `M > 0`, positive fitnesses, and `0 ≤ r ≤ 1/2`, each row is a probability measure
on the finite census space. -/
instance instIsMarkovKernel : IsMarkovKernel (kernel hM hw hr) where
  isProbabilityMeasure n := by
    change IsProbabilityMeasure (sample M (draw hM hw hr n).toMeasure)
    unfold sample
    infer_instance

private theorem kernel_mass (n m : Census M) :
    (kernel hM hw hr n).real {m} = multinomialReal M (weights w r n) m.val := by
  change (sample M (draw hM hw hr n).toMeasure).real {m} = _
  rw [sample_singleton, funext (draw_mass hM hw hr n)]

/-- The haplotypes carrying allele `a` at a locus given by its coordinate projection. -/
def cells (loc : Bool × Bool → Bool) (a : Bool) : Finset (Bool × Bool) :=
  univ.filter fun g => loc g = a

include hM hw in
private theorem neutral_select (heq : ∀ g g', w g = w g') (n : Census M) :
    select (freq n) w = freq n := by
  funext g
  have hmean : meanFitness (freq n) w = w g := by
    unfold meanFitness
    calc
      _ = ∑ i, freq n i * w g := sum_congr rfl fun i _ => by rw [heq i g]
      _ = _ := by
        rw [← sum_mul, mul_eq_right₀ (hw g).ne']
        have hn := (mem_piAntidiag.mp n.property).1
        simpa only [freq, DriverAccumulationWrightFisher.freq, ← Nat.cast_sum, hn] using
          sum_freq (m := n.val) (by rw [hn]; exact hM.ne')
  rw [select, hmean, mul_div_cancel_right₀ _ (hw g).ne']

private theorem neutral_row (heq : ∀ g g', w g = w g') (loc : Bool × Bool → Bool)
    (hl : loc = Prod.fst ∨ loc = Prod.snd) (a : Bool) (n : Census M) (k : Fin (M + 1)) :
    (kernel hM hw hr n).real {m | count (cells loc a) m = k} =
      (wrightFisher M).prob (count (cells loc a) n) k := by
  apply sample_count (draw hM hw hr n).toMeasure
  rw [← sum_measureReal_singleton, coe_z]
  simp only [draw_mass, weights, neutral_select hM hw heq, count, Nat.cast_sum, sum_div]
  change (∑ g ∈ cells loc a, recombine r (freq n) g) = ∑ g ∈ cells loc a, freq n g
  have hn := (mem_piAntidiag.mp n.property).1
  have hsum : ∑ g, freq n g = 1 := by
    simpa only [freq, DriverAccumulationWrightFisher.freq, ← Nat.cast_sum, hn] using
      sum_freq (m := n.val) (by rw [hn]; exact hM.ne')
  rcases hl with rfl | rfl
  · have h := alleleFreqFst_recombine hsum r a
    cases a <;> simpa [cells, sum_filter, Fintype.sum_prod_type, alleleFreqFst] using h
  · have h := alleleFreqSnd_recombine hsum r a
    cases a <;> simpa [cells, sum_filter, Fintype.sum_prod_type_right, alleleFreqSnd] using h

/-- Paths with the prescribed sequence of full censuses from time zero through `t`. -/
def history (t : ℕ) (h : ↥(Iic t) → Census M) : Set (ℕ → Census M) :=
  Preorder.frestrictLe (π := fun _ : ℕ => Census M) t ⁻¹' {h}

private theorem history_step (K : Kernel (Census M) (Census M)) [IsMarkovKernel K]
    (n₀ : Census M) (t : ℕ) (h : ↥(Iic t) → Census M) (B : Set (Census M)) :
    let P := markovChainMeasure K (Measure.dirac n₀)
    P.real (history t h ∩ {ω | ω (t + 1) ∈ B}) =
      P.real (history t h) * (K (h ⟨t, mem_Iic.mpr le_rfl⟩)).real B := by
  have hb := (Set.to_countable B).measurableSet
  have hh := measurableSet_singleton h
  have eq := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ => Census M) (κ := markovLiftKernel K) (μ₀ := Measure.dirac n₀) (a := t)
  have joint := congrArg (fun μ => μ ({h} ×ˢ B)) eq
  rw [Measure.compProd_apply_prod hh hb, lintegral_singleton,
    Measure.map_apply (Preorder.measurable_frestrictLe t) hh,
    Measure.map_apply (by fun_prop) (hh.prod hb), mul_comm] at joint
  exact (congrArg ENNReal.toReal joint.symm).trans ENNReal.toReal_mul

private theorem projected_chain {P : Measure (ℕ → Census M)}
    (hP : IsMarkovChain (fun t ω => ω t) Filtration.piLE (kernel hM hw hr) P)
    (heq : ∀ g g', w g = w g') (loc : Bool × Bool → Bool)
    (hl : loc = Prod.fst ∨ loc = Prod.snd) (a : Bool) :
    IsFiniteMarkovChain (fun t ω => count (cells loc a) (ω t)) (wrightFisher M)
      Filtration.piLE P := by
  refine ⟨fun t => (measurable_of_countable (count (M := M) (cells loc a))).comp
    (hP.adapted t), ?_⟩
  intro t k
  have h := hP.markov_prop t {n | count (cells loc a) n = k} (Set.to_countable _).measurableSet
  simpa only [Function.comp_def, Set.indicator_apply, Set.mem_ofPred_eq, ← measureReal_def,
    neutral_row hM hw hr heq loc hl a] using h

/-- **A finite haploid selection–recombination Wright–Fisher chain.** For any `M > 0`,
positive haplotype fitnesses and `0 ≤ r ≤ 1/2`, selection followed by recombination has the
signed linkage-disequilibrium correction. Sampling `M` times independently gives a stochastic
multinomial row on the four-part compositions of `M`, with `0 ^ 0 = 1`. From every initial
census this kernel defines a Markov chain without mutation. Under equal fitnesses, the count
of either allele at either locus has the neutral `wrightFisher M` kernel given the full census
history. The joint probabilities include histories of probability zero.

Source: J. Felsenstein, "The evolutionary advantage of recombination", Genetics 78 (1974),
737–756, <https://doi.org/10.1093/genetics/78.2.737> (not read; unverified).
The general chain and its marginal laws are derived here with `Selection.select`,
`Linkage.recombine`, `ProbabilityTheory.multinomial`, and `WrightFisherChain.wrightFisher`. -/
theorem recombination_kernel_and_marginals (n₀ : Census M) :
    let K := kernel hM hw hr
    let P := markovChainMeasure K (Measure.dirac n₀)
    (∀ n : Census M,
      let y := select (freq n) w
      let p := weights w r n
      (∀ g, 0 ≤ p g ∧ p g = y g - (if g.1 = g.2 then 1 else -1) * r * linkageDiseq y) ∧
      ∑ g, p g = 1 ∧
      (∀ m : Census M, 0 ≤ (K n).real {m} ∧
        (K n).real {m} = (M.factorial : ℝ) / (∏ g, ((m.val g).factorial : ℝ)) *
          ∏ g, p g ^ m.val g) ∧ ∑ m, (K n).real {m} = 1) ∧
    IsProbabilityMeasure P ∧ (∀ᵐ ω ∂P, ω 0 = n₀) ∧
    IsMarkovChain (fun t ω => ω t) Filtration.piLE K P ∧
    (∀ (t : ℕ) (h : ↥(Iic t) → Census M) (m : Census M),
      P.real (history t h ∩ {ω | ω (t + 1) = m}) =
        P.real (history t h) * (K (h ⟨t, mem_Iic.mpr le_rfl⟩)).real {m}) ∧
    ((∀ g g', w g = w g') → ∀ loc : Bool × Bool → Bool, loc = Prod.fst ∨ loc = Prod.snd →
      ∀ a : Bool, let C := count (M := M) (cells loc a)
      IsFiniteMarkovChain (fun t ω => C (ω t)) (wrightFisher M) Filtration.piLE P ∧
      ∀ (t : ℕ) (h : ↥(Iic t) → Census M) (k : Fin (M + 1)),
        P.real (history t h ∩ {ω | C (ω (t + 1)) = k}) =
          P.real (history t h) * (wrightFisher M).prob (C (h ⟨t, mem_Iic.mpr le_rfl⟩)) k) := by
  let : Nonempty (Census M) := ⟨n₀⟩
  let K := kernel hM hw hr
  have hP := isMarkovChain_markovChainMeasure K (Measure.dirac n₀)
  refine ⟨?_, inferInstance, ae_eval_zero_markovChainMeasure_dirac K n₀, hP,
    fun t h m => history_step K n₀ t h {m}, ?_⟩
  · intro n
    have hy := selected_total hM hw n
    refine ⟨fun g => ⟨weights_nonneg hM hw hr n g, recombine_eq_sub hy r g⟩,
      sum_recombine hy r, fun m => ⟨measureReal_nonneg, ?_⟩, by simp⟩
    rw [kernel_mass, multinomialReal_eq_factorial_div (mem_piAntidiag.mp m.property).1]
  · intro heq loc hl a
    refine ⟨projected_chain hM hw hr hP heq loc hl a, ?_⟩
    intro t h k
    exact (history_step K n₀ t h {m | count (cells loc a) m = k}).trans
      (congrArg (_ * ·) (neutral_row hM hw hr heq loc hl a _ k))

end Domains.Biology.PopulationGenetics.FourClassKernel
