/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.UniformBlockErgodicity
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import MathlibExt.InformationTheory.TotalVariationProduct

/-!
**Ergodicity of finite-memory stochastic spiking circuits.** A silent window of duration
$\tau$ clears the entire history. If total firing intensity is bounded by $R$, the reset mass is
at least $\varepsilon=\exp(-R\tau)$. For exogenous Markov rates the reset is conditional on the
rate trajectory, not on the realized spikes. Mixing of the rates supplies the remaining overlap.
All bounds concern the supremum of probability differences over measurable events.

Source: [S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit
models* (Theorem 1 and Lemmas 2–3)][habenschuss2013stochastic] (not read; unverified).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
open MathlibExt.Probability.TotalVariationDistance MathlibExt.InformationTheory.MeasurePinsker
open MathlibExt.InformationTheory.DobrushinContraction

namespace Domains.Biology.Neuroscience.SpikingNetworkErgodicity

variable {T I Z : Type*} [AddCommMonoid T] [MeasurableSpace I] [MeasurableSpace Z]

private theorem row_le_of_overlap {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (c : ℝ)
    (h : ∀ B, MeasurableSet B → c ≤ μ.real B + ν.real Bᶜ) : totalVariationDist μ ν ≤ 1 - c := by
  obtain ⟨B, hB, he⟩ := exists_add_compl_eq_one_sub_totalVariationDist (μ := μ) (ν := ν)
  linarith [h B hB]

/-- **Fixed-input silence implies uniform ergodicity.** Let $P$ be a time-homogeneous Markov
transition family. Suppose that in one memory window $d$ every starting state has reset mass
at least $e^{-L}$ at the same empty history, where $L=R\tau$ bounds the cumulative intensity.
Then there is a unique stationary probability and after $n$ windows and an arbitrary remainder
the total variation contraction and convergence factors are at most $(1-e^{-L})^n$.

Source: [S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit
models* (Methods, Lemma 2)][habenschuss2013stochastic] (not read; unverified). -/
theorem fixedInput (P : T → Kernel Z Z) [∀ t, IsMarkovKernel (P t)]
    (hadd : ∀ s t, P (s + t) = P s ∘ₖ P t) (d : T) (L : ℝ≥0) (rest : Z)
    (hreset : ∀ z B, MeasurableSet B → rest ∈ B → Real.exp (-L) ≤ (P d z).real B) :
    ∃ π : ProbabilityMeasure Z, Kernel.UniformBlockLimit P d (1 - Real.exp (-L)) π := by
  have hne : Nonempty Z := ⟨rest⟩
  have hpos := Real.exp_pos (-(L : ℝ))
  have hle : Real.exp (-(L : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr L.2)
  apply Kernel.exists_uniformBlockLimit hadd _ (by linarith)
  apply Real.iSup_le _ (by linarith)
  intro z
  apply Real.iSup_le _ (by linarith)
  intro w
  apply row_le_of_overlap
  intro B hB
  by_cases hr : rest ∈ B
  · exact (hreset z B hB hr).trans (le_add_of_nonneg_right measureReal_nonneg)
  · exact (hreset w Bᶜ hB.compl hr).trans (le_add_of_nonneg_left measureReal_nonneg)

private theorem block_minor (P : T → Kernel (I × Z) (I × Z))
    (Q : T → Kernel I I) (s d : T) (rest : Z) (e : ℝ≥0∞)
    (hadd : P (s + d) = P d ∘ₖ P s)
    (haut : ∀ x, (P s x).map Prod.fst = Q s x.1)
    (hsil : ∀ x B, MeasurableSet B → e * Q d x.1 ((fun i ↦ (i, rest)) ⁻¹' B) ≤ P d x B)
    (x : I × Z) {B : Set (I × Z)} (hB : MeasurableSet B) :
    e * ((Q d ∘ₖ Q s) x.1) ((fun i ↦ (i, rest)) ⁻¹' B) ≤ P (s + d) x B := by
  have hpre : MeasurableSet ((fun i ↦ (i, rest)) ⁻¹' B) :=
    (measurable_id.prodMk measurable_const) hB
  rw [hadd, Kernel.comp_apply' _ _ _ hB, Kernel.comp_apply' _ _ _ hpre, ← haut x,
    lintegral_map ((Q d).measurable_coe hpre) measurable_fst]
  exact (lintegral_const_mul_le e _).trans (lintegral_mono fun y ↦ hsil y B hB)

private theorem joint_coefficient (P : T → Kernel (I × Z) (I × Z)) [∀ t, IsMarkovKernel (P t)]
    (Q : T → Kernel I I) [∀ t, IsMarkovKernel (Q t)] (s d : T) (rest : Z) (e : ℝ)
    (he : 0 ≤ e) (he' : e ≤ 1) (hadd : P (s + d) = P d ∘ₖ P s)
    (haut : ∀ x, (P s x).map Prod.fst = Q s x.1)
    (hsil : ∀ x B, MeasurableSet B →
      ENNReal.ofReal e * Q d x.1 ((fun i ↦ (i, rest)) ⁻¹' B) ≤ P d x B)
    (hmix : ∀ i j, totalVariationDist (Q s i) (Q s j) ≤ 1 / 2) :
    dobrushinCoeff (P (s + d)) ≤ 1 - e / 2 := by
  have hminor (x : I × Z) {B : Set (I × Z)} (hB : MeasurableSet B) :
      e * ((Q d ∘ₖ Q s) x.1).real ((fun i ↦ (i, rest)) ⁻¹' B) ≤ (P (s + d) x).real B := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal he] using
      ENNReal.toReal_mono (measure_ne_top _ _) (block_minor P Q s d rest _ hadd haut hsil x hB)
  apply Real.iSup_le _ (by linarith)
  intro x
  apply Real.iSup_le _ (by linarith)
  intro y
  apply row_le_of_overlap
  intro B hB
  have hpre := (measurable_id.prodMk (measurable_const (a := rest))) hB
  have htv : totalVariationDist ((Q d ∘ₖ Q s) x.1) ((Q d ∘ₖ Q s) y.1) ≤ 1 / 2 :=
    (totalVariationDist_comp_le_self (Q d) (Q s x.1) (Q s y.1)).trans (hmix x.1 y.1)
  have hover := one_sub_totalVariationDist_le_add_compl
    (μ := (Q d ∘ₖ Q s) x.1) (ν := (Q d ∘ₖ Q s) y.1) hpre
  have hhalf : 1 / 2 ≤ ((Q d ∘ₖ Q s) x.1).real ((fun i ↦ (i, rest)) ⁻¹' B) +
      ((Q d ∘ₖ Q s) y.1).real ((fun i ↦ (i, rest)) ⁻¹' Bᶜ) :=
    le_trans (by linarith only [htv]) hover
  linarith [mul_le_mul_of_nonneg_left hhalf he, hminor x hB, hminor y hB.compl,
    mul_add e (((Q d ∘ₖ Q s) x.1).real ((fun i ↦ (i, rest)) ⁻¹' B))
      (((Q d ∘ₖ Q s) y.1).real ((fun i ↦ (i, rest)) ⁻¹' Bᶜ))]

/-- **Uniformly ergodic exogenous Markov rates give joint ergodicity.** Suppose $P$ is the joint
transition family and its input marginal is the autonomous law $Q$. At the times $k u$ assume
$d_{TV}(Q_{ku}(i),\pi_I)\le C\gamma^k$ uniformly in $i$, with $0\le\gamma<1$. Conditional
on the input rate trajectory a silent window of length $d$ resets the whole history with mass
at least $e^{-L}$, $L=R\tau$. In kernel form the reset slice dominates $e^{-L}Q_d(i,dj)$.
There is a time $s=k u$ at which every two input rows have overlap at least $1/2$; after the
following window every two joint rows have overlap at least $e^{-L}/2$. The joint stationary
probability is unique and convergence from all laws is bounded by $(1-e^{-L}/2)^n$ after $n$
blocks of length $s+d$.

Source: [S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit
models* (Methods, Lemma 3)][habenschuss2013stochastic] (not read; unverified). -/
theorem markovInput (P : T → Kernel (I × Z) (I × Z)) [∀ t, IsMarkovKernel (P t)]
    (Q : T → Kernel I I) [∀ t, IsMarkovKernel (Q t)] (u d : T) (rest : Z) (L : ℝ≥0)
    (πI : ProbabilityMeasure I) (C γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hadd : ∀ s t, P (s + t) = P s ∘ₖ P t)
    (haut : ∀ t x, (P t x).map Prod.fst = Q t x.1)
    (hmix : ∀ k : ℕ, ∀ i, totalVariationDist (Q (k • u) i) πI.toMeasure ≤ C * γ ^ k)
    (hsil : ∀ x B, MeasurableSet B →
      ENNReal.ofReal (Real.exp (-L)) * Q d x.1 ((fun i ↦ (i, rest)) ⁻¹' B) ≤ P d x B) :
    ∃ k : ℕ, (∀ i j, totalVariationDist (Q (k • u) i) (Q (k • u) j) ≤ 1 / 2) ∧
      dobrushinCoeff (P (k • u + d)) ≤ 1 - Real.exp (-L) / 2 ∧
      ∃ π : ProbabilityMeasure (I × Z),
        Kernel.UniformBlockLimit P (k • u + d) (1 - Real.exp (-L) / 2) π := by
  have hi : Nonempty I := nonempty_of_isProbabilityMeasure πI.toMeasure
  have hz : Nonempty Z := ⟨rest⟩
  have hlim : Tendsto (fun k : ℕ ↦ C * γ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hγ').const_mul C
  obtain ⟨k, hk⟩ := (hlim.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)).exists
  have hclose (i j : I) : totalVariationDist (Q (k • u) i) (Q (k • u) j) ≤ 1 / 2 := by
    have ht := totalVariationDist_triangle (μ := Q (k • u) i) (ν := πI.toMeasure) (ρ := Q (k • u) j)
    rw [totalVariationDist_comm (μ := πI.toMeasure)] at ht
    linarith [hmix k i, hmix k j]
  have hpos := Real.exp_pos (-(L : ℝ))
  have hle := Real.exp_le_one_iff.mpr (neg_nonpos.mpr L.2)
  have hc := joint_coefficient P Q (k • u) d rest _ hpos.le hle (by rw [add_comm, hadd])
    (haut _) hsil hclose
  exact ⟨k, hclose, hc, Kernel.exists_uniformBlockLimit hadd hc (by linarith)⟩

/-- **Conditional silence along input paths gives the reset slice.** Let $M$ be the law of an
input-rate path $w$, with terminal input $j(w)$, and $K_w$ the conditional network law. If
$K_w(\{0\})\ge e$ almost surely, the joint window law dominates $e$ times the law of
$(j(w),0)$. This integrates the conditional bound before any two starting states are compared.

Source: derived here for the conditional reset step of [S. Habenschuss, Z. Jonke and W. Maass,
*Stochastic computations in cortical microcircuit models* (Lemma 3)][habenschuss2013stochastic]
(not read; unverified). -/
theorem conditionalSilence {W : Type*} [MeasurableSpace W] (M : Measure W) (last : W → I)
    (hlast : Measurable last) (rest : Z) (K : W → Measure Z) (e : ℝ≥0∞)
    (hsil : ∀ᵐ w ∂M, e ≤ K w {rest}) {B : Set (I × Z)} (hB : MeasurableSet B) :
    e * (M.map last) ((fun i ↦ (i, rest)) ⁻¹' B) ≤
      ∫⁻ w, K w (Prod.mk (last w) ⁻¹' B) ∂M := by
  classical
  set A : Set W := (fun w ↦ (last w, rest)) ⁻¹' B with hA
  have hm : MeasurableSet A := (hlast.prodMk measurable_const) hB
  have heq : (M.map last) ((fun i ↦ (i, rest)) ⁻¹' B) = M A :=
    Measure.map_apply hlast ((measurable_id.prodMk measurable_const) hB)
  rw [heq, ← lintegral_indicator_const hm]
  apply lintegral_mono_ae
  filter_upwards [hsil] with w hw
  by_cases hin : w ∈ A
  · rw [Set.indicator_of_mem hin]
    exact hw.trans (measure_mono (singleton_subset_iff.mpr hin))
  · simp [hin]

/-- **Every subset of neurons inherits the network rate.** Let $h_i$ read the spike history of
neuron $i$ from a fixed-input or joint state, and let $h_A=(h_i)_{i\in A}$ for any subset $A$.
If the full process has stationary block limit $\pi$ with factor $q$, then
$d_{TV}((h_A)_*(\mu P_{nd+r}),(h_A)_*\pi)\le q^n$ for every initial probability $\mu$.
The projected histories need not themselves be Markov.

Source: [S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit
models* (Results, Theorem 1)][habenschuss2013stochastic] (not read; unverified). -/
theorem subsetMarginal {P : T → Kernel Z Z} [∀ t, IsMarkovKernel (P t)] {d : T} {q : ℝ}
    {π : ProbabilityMeasure Z} (h : Kernel.UniformBlockLimit P d q π)
    {J H : Type*} [MeasurableSpace H] (history : J → Z → H) (hh : ∀ i, Measurable (history i))
    (A : Set J) (μ : ProbabilityMeasure Z) (n : ℕ) (r : T) :
    totalVariationDist
      ((P (n • d + r) ∘ₘ μ.toMeasure).map (fun z (i : A) ↦ history i.val z))
      (π.toMeasure.map (fun z (i : A) ↦ history i.val z)) ≤ q ^ n := by
  exact (MathlibExt.InformationTheory.TotalVariationProduct.totalVariationDist_map_le
    (Measurable.of_eval fun (i : A) ↦ hh i.val) _ _).trans (h.2.2.2 n r μ)

/-- **Continuous time counts only complete memory windows.** For window length $d>0$, put
$n=\lfloor t/d\rfloor$. A uniform block limit satisfies
$d_{TV}(\mu P_t,\nu P_t)\le q^n d_{TV}(\mu,\nu)$ and $d_{TV}(\mu P_t,\pi)\le q^n$.

Source: derived here by separating the final partial window in the setting of [S. Habenschuss,
Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit models*
(Methods, Lemmas 2–3)][habenschuss2013stochastic] (not read; unverified). -/
theorem atTime {P : ℝ≥0 → Kernel Z Z} [∀ t, IsMarkovKernel (P t)] {d : ℝ≥0} {q : ℝ}
    {π : ProbabilityMeasure Z} (h : Kernel.UniformBlockLimit P d q π) (hd : 0 < d) (t : ℝ≥0)
    (μ ν : ProbabilityMeasure Z) :
    totalVariationDist (P t ∘ₘ μ.toMeasure) (P t ∘ₘ ν.toMeasure) ≤
        q ^ ⌊t / d⌋₊ * totalVariationDist μ.toMeasure ν.toMeasure ∧
      totalVariationDist (P t ∘ₘ μ.toMeasure) π.toMeasure ≤ q ^ ⌊t / d⌋₊ := by
  have hle : ⌊t / d⌋₊ • d ≤ t := by
    rw [nsmul_eq_mul]
    exact (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  have heq := add_tsub_cancel_of_le hle
  simpa only [heq] using And.intro (h.2.2.1 ⌊t / d⌋₊ (t - ⌊t / d⌋₊ • d) μ ν)
    (h.2.2.2 ⌊t / d⌋₊ (t - ⌊t / d⌋₊ • d) μ)

/-- **Rate bound for the probability of a silent reset.** In a window of length $\tau$, let
$N$ be the event of no spike and $H$ the final history. If $H=0$ on $N$ and the first-spike
survival law is $\Pr(N)=\exp(-\int_0^\tau\lambda(t)\,dt)$, where $\lambda$ is the total hazard
along the silent trajectory and $\lambda(t)\le R$, then $\Pr(H\in B)\ge e^{-R\tau}$ for every
measurable $B$ containing the empty history. The same calculation applies with a conditional
path law for each external rate trajectory.

Source: [S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit
models* (Methods, Lemma 2)][habenschuss2013stochastic] (not read; unverified). -/
theorem boundedHazardReset {W : Type*} [MeasurableSpace W] (M : Measure W) (τ R : ℝ≥0)
    (total : ℝ → ℝ) (hint : IntervalIntegrable total volume 0 τ)
    (hr : ∀ t ∈ Icc (0 : ℝ) τ, total t ≤ R) (silent : Set W)
    (hsurv : M silent = ENNReal.ofReal (Real.exp (-(∫ t in (0 : ℝ)..τ, total t))))
    (record : W → Z) (hm : Measurable record) (rest : Z) (hclear : ∀ w ∈ silent, record w = rest)
    {B : Set Z} (hB : MeasurableSet B) (hrest : rest ∈ B) :
    ENNReal.ofReal (Real.exp (-(R * τ : ℝ≥0))) ≤ M.map record B := by
  have hcum : (∫ t in (0 : ℝ)..τ, total t) ≤ R * (τ : ℝ) := by
    calc (∫ t in (0 : ℝ)..τ, total t) ≤ ∫ _t in (0 : ℝ)..τ, (R : ℝ) :=
           intervalIntegral.integral_mono_on τ.2 hint intervalIntegrable_const hr
         _ = _ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [Measure.map_apply hm hB]
  calc ENNReal.ofReal (Real.exp (-(R * τ : ℝ≥0))) ≤ M silent := by
         rw [hsurv]
         exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg hcum))
       _ ≤ M (record ⁻¹' B) := measure_mono fun w hw ↦ by
         change record w ∈ B
         rwa [hclear w hw]

/-- **Fixed-input convergence from bounded firing hazards.** For each starting state $z$, the law
of its window-end history is the image of a path law. A spike-free window erases the history,
and its probability is the survival exponential of the integrated total firing rate along that
window. If the total rate is bounded by $R$, the network has a unique stationary law $\pi$ and
contracts distances at time $t$ by $(1-e^{-R\tau})^{\lfloor t/\tau\rfloor}$; this factor also
bounds the distance to $\pi$ from every initial law.

Source: [S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit
models* (Methods, Lemma 2)][habenschuss2013stochastic] (not read; unverified). -/
theorem fixedInputOfHazard {W : Type*} [MeasurableSpace W] (P : ℝ≥0 → Kernel Z Z)
    [∀ t, IsMarkovKernel (P t)] (hadd : ∀ s t, P (s + t) = P s ∘ₖ P t) (τ R : ℝ≥0) (hτ : 0 < τ)
    (M : Z → Measure W) (total : Z → ℝ → ℝ) (silent : Set W) (record : W → Z) (rest : Z)
    (hm : Measurable record) (hclear : ∀ w ∈ silent, record w = rest)
    (hlaw : ∀ z, P τ z = (M z).map record) (hint : ∀ z, IntervalIntegrable (total z) volume 0 τ)
    (hr : ∀ z t, t ∈ Icc (0 : ℝ) τ → total z t ≤ R)
    (hsurv : ∀ z, M z silent = ENNReal.ofReal (Real.exp (-(∫ t in (0 : ℝ)..τ, total z t)))) :
    ∃ π : ProbabilityMeasure Z, Kernel.UniformBlockLimit P τ (1 - Real.exp (-(R * τ : ℝ≥0))) π ∧
      ∀ (t : ℝ≥0) (μ ν : ProbabilityMeasure Z),
        totalVariationDist (P t ∘ₘ μ.toMeasure) (P t ∘ₘ ν.toMeasure) ≤
          (1 - Real.exp (-(R * τ : ℝ≥0))) ^ ⌊t / τ⌋₊ * totalVariationDist μ.toMeasure ν.toMeasure ∧
        totalVariationDist (P t ∘ₘ μ.toMeasure) π.toMeasure ≤
          (1 - Real.exp (-(R * τ : ℝ≥0))) ^ ⌊t / τ⌋₊ := by
  obtain ⟨π, hπ⟩ := fixedInput P hadd τ (R * τ) rest (by
    intro z B hB hrest
    have hbound := boundedHazardReset (M z) τ R (total z) (hint z) (hr z) silent (hsurv z)
      record hm rest hclear hB hrest
    rw [← hlaw z] at hbound
    simpa only [measureReal_def, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono (measure_ne_top _ _) hbound)
  exact ⟨π, hπ, atTime hπ hτ⟩

/-- **Ergodicity from a bounded firing hazard conditional on Markov input paths.** An exogenous
rate path over a window of length $\tau>0$ has terminal law $Q_\tau(i,\cdot)$. Given that path
and the initial history, the first-spike survival probability is
$\exp(-\int_0^\tau \lambda(t)\,dt)$, where $\lambda(t)\le R$ is the total silent-path hazard.
Silence clears the history, so the conditional reset mass is at least $e^{-R\tau}$. If the input
law at time $ku$ is uniformly within $C\gamma^k$ of $\pi_I$, some block of length $b=ku+\tau$
has contraction factor at most $q=1-e^{-R\tau}/2$. Its unique stationary law attracts every
initial law in total variation with bound $q^{\lfloor t/b\rfloor}$.

Source: [S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit
models* (Methods, Lemma 3)][habenschuss2013stochastic] (not read; unverified). -/
theorem markovInputOfPaths {W V : Type*} [MeasurableSpace W] [MeasurableSpace V]
    (P : ℝ≥0 → Kernel (I × Z) (I × Z)) [∀ t, IsMarkovKernel (P t)]
    (Q : ℝ≥0 → Kernel I I) [∀ t, IsMarkovKernel (Q t)] (u τ R : ℝ≥0) (hτ : 0 < τ) (rest : Z)
    (πI : ProbabilityMeasure I) (C γ : ℝ) (hγ : 0 ≤ γ) (hγ' : γ < 1)
    (hadd : ∀ s t, P (s + t) = P s ∘ₖ P t) (haut : ∀ t x, (P t x).map Prod.fst = Q t x.1)
    (hmix : ∀ k : ℕ, ∀ i, totalVariationDist (Q (k • u) i) πI.toMeasure ≤ C * γ ^ k)
    (M : I → Measure W) (last : W → I) (hlast : Measurable last)
    (hinput : ∀ i, (M i).map last = Q τ i) (N : (I × Z) → Kernel W V)
    (record : V → Z) (hm : Measurable record) (silent : Set V)
    (hclear : ∀ v ∈ silent, record v = rest)
    (hwindow : ∀ x B, MeasurableSet B →
      P τ x B = ∫⁻ w, ((N x w).map record) (Prod.mk (last w) ⁻¹' B) ∂M x.1)
    (total : (I × Z) → W → ℝ → ℝ)
    (hint : ∀ x, ∀ᵐ w ∂M x.1, IntervalIntegrable (total x w) volume 0 τ)
    (hr : ∀ x, ∀ᵐ w ∂M x.1, ∀ t ∈ Icc (0 : ℝ) τ, total x w t ≤ R)
    (hsurv : ∀ x, ∀ᵐ w ∂M x.1,
      N x w silent = ENNReal.ofReal (Real.exp (-(∫ t in (0 : ℝ)..τ, total x w t)))) :
    ∃ k : ℕ, dobrushinCoeff (P (k • u + τ)) ≤ 1 - Real.exp (-(R * τ : ℝ≥0)) / 2 ∧
      ∃ π : ProbabilityMeasure (I × Z),
        Kernel.UniformBlockLimit P (k • u + τ) (1 - Real.exp (-(R * τ : ℝ≥0)) / 2) π ∧
          ∀ (t : ℝ≥0) (μ : ProbabilityMeasure (I × Z)),
            totalVariationDist (P t ∘ₘ μ.toMeasure) π.toMeasure ≤
              (1 - Real.exp (-(R * τ : ℝ≥0)) / 2) ^ ⌊t / (k • u + τ)⌋₊ := by
  have hsil (x : I × Z) : ∀ᵐ w ∂M x.1,
      ENNReal.ofReal (Real.exp (-(R * τ : ℝ≥0))) ≤ (N x w).map record {rest} := by
    filter_upwards [hint x, hr x, hsurv x] with w hw hb hs
    set μ := (N x w).map record
    have hB := measurableSet_toMeasurable μ ({rest} : Set Z)
    have hrest := subset_toMeasurable μ ({rest} : Set Z) (mem_singleton rest)
    exact (boundedHazardReset (N x w) τ R (total x w) hw hb silent hs record hm rest hclear
      hB hrest).trans_eq (measure_toMeasurable (μ := μ) {rest})
  obtain ⟨k, _, hc, π, hπ⟩ := markovInput P Q u τ rest (R * τ) πI C γ hγ hγ' hadd haut hmix (by
    intro x B hB
    rw [hwindow x B hB, ← hinput x.1]
    exact conditionalSilence (M x.1) last hlast rest (fun w ↦ (N x w).map record) _ (hsil x) hB)
  have hblock : 0 < k • u + τ := add_pos_of_nonneg_of_pos (by positivity) hτ
  exact ⟨k, hc, π, hπ, fun t μ ↦ (atTime hπ hblock t μ π).2⟩

/-- **Discrete time counts complete blocks by integer division.** At step $t$, the total variation
contraction and convergence factors of a chain with block limit $\pi$ are at most
$q^{\lfloor t/d\rfloor}$ for a positive block length $d$.

Source: the discrete bound is derived here by Euclidean division for the block argument of
[S. Habenschuss, Z. Jonke and W. Maass, *Stochastic computations in cortical microcircuit models*
(Methods, Lemmas 2–3)][habenschuss2013stochastic] (not read; unverified). -/
theorem atStep {P : ℕ → Kernel Z Z} [∀ t, IsMarkovKernel (P t)] {d : ℕ} {q : ℝ}
    {π : ProbabilityMeasure Z} (h : Kernel.UniformBlockLimit P d q π) (t : ℕ)
    (μ ν : ProbabilityMeasure Z) :
    totalVariationDist (P t ∘ₘ μ.toMeasure) (P t ∘ₘ ν.toMeasure) ≤
        q ^ (t / d) * totalVariationDist μ.toMeasure ν.toMeasure ∧
      totalVariationDist (P t ∘ₘ μ.toMeasure) π.toMeasure ≤ q ^ (t / d) := by
  have heq : (t / d) • d + t % d = t := by
    simpa only [nsmul_eq_mul, Nat.cast_id, Nat.mul_comm d] using Nat.div_add_mod t d
  simpa only [heq] using And.intro (h.2.2.1 (t / d) (t % d) μ ν) (h.2.2.2 (t / d) (t % d) μ)

end Domains.Biology.Neuroscience.SpikingNetworkErgodicity
