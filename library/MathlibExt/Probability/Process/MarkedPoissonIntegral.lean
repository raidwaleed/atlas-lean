/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.SigmaFinitePoissonPointProcess
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import MathlibExt.Probability.Distributions.PoissonKernel
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-!
# Compensation for predictable marked Poisson integrals

The counting measure on time and marks is the integrator; its cumulative counts are the
associated temporal point process. Rectangle identities below use only marks of finite intensity,
so they never involve subtraction of two infinite counts.

## References

* [A. Eberle, *Stochastic Analysis* (§2.2)][eberle2019stochastic].
-/

open Set MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [mS : MeasurableSpace S]

attribute [local instance] Measure.Subtype.measureSpace

local notation "T₊" => Ioi (0 : ℝ)
local notation "W[" s "," t "]" => ((Subtype.val : T₊ → ℝ) ⁻¹' Ioc (s : ℝ) (t : ℝ))

local notation "Rects[" F "," X "," Y "]" => Set.ofPred (fun D : Set (X × T₊ × Y) ↦
  ∃ (s t : ℝ≥0) (A : Set X) (B : Set Y),
    s ≤ t ∧ @MeasurableSet X (F s) A ∧ MeasurableSet B ∧ D = SProd.sprod A (SProd.sprod W[s,t] B))

/-- **Predictable σ-algebra for marked processes.** Let $\mathcal B$ be the σ-algebra of
marks on $S$.
On $\Omega\times(0,\infty)\times S$ the predictable σ-algebra is
$\mathcal P=\sigma\{A\times(s,t]\times B:0\le s\le t<\infty,\ A\in\mathcal F_s,\ B\in\mathcal B\}$.

Source: [A. Eberle, *Stochastic Analysis* (§2.2, Definition 2.8)][eberle2019stochastic]. -/
@[expose, instance_reducible]
public def markedPredictable (ℱ : Filtration ℝ≥0 mΩ) (S : Type*) [MeasurableSpace S] :
    MeasurableSpace (Ω × T₊ × S) :=
  MeasurableSpace.generateFrom Rects[ℱ,Ω,S]

/-- **Integral against a marked counting measure.** For each sample $\omega$ and time $t$, set
$(G\bullet N)_t(\omega)=\int_{(0,t]\times S}G_s(\omega,y)\,N(\omega,ds\,dy)$.
The integral is assigned zero if the integrand is not integrable for that sample.

Source: [A. Eberle, *Stochastic Analysis* (§2.2, (2.10))][eberle2019stochastic]. -/
@[expose] public noncomputable def markedPoissonIntegral (N : Ω → Measure (T₊ × S))
    (G : Ω × T₊ × S → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∫ z in W[0,t] ×ˢ univ, G (ω, z) ∂N ω

/-- **Compensated marked Poisson integral.** For $N$ with intensity $ds\,\nu(dy)$, the
compensated integral subtracts the integral against the intensity from the observed integral.
On integrable samples this reads
$(G\bullet\widetilde N)_t=(G\bullet N)_t-\int_0^t\int_S G_s(y)\,\nu(dy)\,ds$.
Each of the two integrals over time and marks is assigned zero if it is not integrable.

Source: [A. Eberle, *Stochastic Analysis* (§2.2, (2.11), Theorem 2.10)][eberle2019stochastic]. -/
@[expose] public noncomputable def compensatedMarkedPoissonIntegral (N : Ω → Measure (T₊ × S))
    (ν : Measure S) (G : Ω × T₊ × S → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  markedPoissonIntegral N G t ω - markedPoissonIntegral (fun _ ↦ (volume : Measure T₊).prod ν) G t ω

private lemma windows_inter (a b s t : ℝ≥0) : W[a,b] ∩ W[s,t] = W[max a s,min b t] := by
  ext z
  simp [max_lt_iff, le_min_iff, and_and_and_comm]

private lemma rectangles_pi (ℱ : Filtration ℝ≥0 mΩ) : IsPiSystem Rects[ℱ,Ω,S] := by
  rintro _ ⟨a, b, A, B, _, hA, hB, rfl⟩ _ ⟨s, t, C, D, _, hC, hD, rfl⟩ hn
  obtain ⟨⟨ω, z, y⟩, ⟨_, hz, _⟩, _, hz', _⟩ := hn
  refine ⟨max a s, min b t, A ∩ C, B ∩ D, ?_,
    (ℱ.mono (le_max_left a s) _ hA).inter (ℱ.mono (le_max_right a s) _ hC), hB.inter hD, ?_⟩
  · exact_mod_cast (max_lt (show (a : ℝ) < z.val from hz.1) hz'.1).le.trans (le_min hz.2 hz'.2)
  · rw [prod_inter_prod, prod_inter_prod, windows_inter]
    rfl

private lemma section_measurable (ℱ : Filtration ℝ≥0 mΩ) {D : Set (Ω × T₊ × S)}
    (hD : MeasurableSet[markedPredictable ℱ S] D) (ω : Ω) : MeasurableSet (Prod.mk ω ⁻¹' D) := by
  apply (show Measurable[inferInstance, markedPredictable ℱ S] (Prod.mk ω) from ?_) hD
  apply measurable_generateFrom
  rintro _ ⟨s, t, A, B, _, _, hB, rfl⟩
  by_cases hω : ω ∈ A
  · simpa [hω] using (measurable_subtype_coe measurableSet_Ioc).prod hB
  · simp [hω]

private abbrev Agree (m : MeasurableSpace Ω) (Q : @Measure Ω mΩ) (f g : Ω → ℝ≥0∞) :=
  Measurable[m] f ∧ Measurable[m] g ∧ (∫⁻ ω, f ω ∂Q) = ∫⁻ ω, g ω ∂Q

-- On a finite window, complements subtract from the total mass and disjoint unions add.
private lemma agree_sets (ℱ : Filtration ℝ≥0 mΩ) (b : ℝ≥0) (Q : Measure Ω)
    (k l : Ω → Measure (T₊ × S))
    (hk : ∀ ω, k ω univ ≠ ∞) (hl : ∀ ω, l ω univ ≠ ∞)
    (hq : (∫⁻ ω, l ω univ ∂Q) ≠ ∞)
    (hu : Agree (ℱ b) Q (fun ω ↦ k ω univ) (fun ω ↦ l ω univ))
    (hr : ∀ D ∈ Rects[ℱ,Ω,S], Agree (ℱ b) Q (fun ω ↦ k ω (Prod.mk ω ⁻¹' D))
      (fun ω ↦ l ω (Prod.mk ω ⁻¹' D))) {D : Set (Ω × T₊ × S)}
    (hD : MeasurableSet[markedPredictable ℱ S] D) :
    Agree (ℱ b) Q (fun ω ↦ k ω (Prod.mk ω ⁻¹' D)) (fun ω ↦ l ω (Prod.mk ω ⁻¹' D)) := by
  induction D, hD using MeasurableSpace.induction_on_inter rfl (rectangles_pi ℱ) with
  | empty => simp [Agree]
  | basic D hD => exact hr D hD
  | compl D hD ih =>
    have hcmp (v : Ω → Measure (T₊ × S)) (hv : ∀ ω, v ω univ ≠ ∞) (ω : Ω) :
        v ω (Prod.mk ω ⁻¹' Dᶜ) = v ω univ - v ω (Prod.mk ω ⁻¹' D) :=
      measure_compl (section_measurable ℱ hD ω) (measure_lt_top_of_subset (subset_univ _) (hv ω)).ne
    simp_rw [hcmp k hk, hcmp l hl]
    have hle (v : Ω → Measure (T₊ × S)) :
        (fun ω ↦ v ω (Prod.mk ω ⁻¹' D)) ≤ᵐ[Q] fun ω ↦ v ω univ :=
      Filter.Eventually.of_forall fun ω ↦ measure_mono (subset_univ _)
    have hfin := (lt_of_le_of_lt (lintegral_mono_ae (hle l)) hq.lt_top).ne
    refine ⟨hu.1.sub ih.1, hu.2.1.sub ih.2.1, ?_⟩
    rw [lintegral_sub' (ih.1.mono (ℱ.le b) le_rfl).aemeasurable (ih.2.2 ▸ hfin) (hle k),
      lintegral_sub' (ih.2.1.mono (ℱ.le b) le_rfl).aemeasurable hfin (hle l), hu.2.2, ih.2.2]
  | iUnion f hd hf ih =>
    have hsum (v : Ω → Measure (T₊ × S)) (ω : Ω) :
        v ω (Prod.mk ω ⁻¹' ⋃ i, f i) = ∑' i, v ω (Prod.mk ω ⁻¹' f i) := by
      rw [preimage_iUnion, measure_iUnion]
      · exact hd.mono fun _ _ h ↦ Disjoint.preimage _ h
      · exact fun i ↦ section_measurable ℱ (hf i) ω
    simp_rw [hsum]
    refine ⟨?_, ?_, ?_⟩
    · let m := ℱ b
      exact Measurable.tsum (fun i ↦ (ih i).1)
    · let m := ℱ b
      exact Measurable.tsum (fun i ↦ (ih i).2.1)
    rw [lintegral_tsum (fun i ↦ ((ih i).1.mono (ℱ.le b) le_rfl).aemeasurable),
      lintegral_tsum (fun i ↦ ((ih i).2.1.mono (ℱ.le b) le_rfl).aemeasurable)]
    exact tsum_congr fun i ↦ (ih i).2.2

private lemma agree_iSup {m : MeasurableSpace Ω} {Q : @Measure Ω mΩ} (hm : m ≤ mΩ)
    {f g : ℕ → Ω → ℝ≥0∞} (hf : Monotone f) (hg : Monotone g) (h : ∀ i, Agree m Q (f i) (g i)) :
    Agree m Q (fun ω ↦ ⨆ i, f i ω) (fun ω ↦ ⨆ i, g i ω) := by
  refine ⟨.iSup (fun i ↦ (h i).1), .iSup (fun i ↦ (h i).2.1), ?_⟩
  rw [lintegral_iSup (fun i ↦ ((h i).1.mono hm le_rfl)) hf,
    lintegral_iSup (fun i ↦ ((h i).2.1.mono hm le_rfl)) hg]
  exact iSup_congr fun i ↦ (h i).2.2

-- Simple predictable integrands give sums; monotone convergence removes simplicity.
private lemma agree_functions (ℱ : Filtration ℝ≥0 mΩ) (b : ℝ≥0) (Q : Measure Ω)
    (k l : Ω → Measure (T₊ × S))
    (hs : ∀ D, MeasurableSet[markedPredictable ℱ S] D →
      Agree (ℱ b) Q (fun ω ↦ k ω (Prod.mk ω ⁻¹' D)) (fun ω ↦ l ω (Prod.mk ω ⁻¹' D)))
    (G : Ω × T₊ × S → ℝ≥0∞) (hG : Measurable[markedPredictable ℱ S] G) :
    Agree (ℱ b) Q (fun ω ↦ ∫⁻ z, G (ω, z) ∂k ω) (fun ω ↦ ∫⁻ z, G (ω, z) ∂l ω) := by
  have hsec {F : Ω × T₊ × S → ℝ≥0∞} (hF : Measurable[markedPredictable ℱ S] F) (ω : Ω) :
      Measurable (fun z ↦ F (ω, z)) := fun _ hU ↦ section_measurable ℱ (hF hU) ω
  refine Measurable.ennreal_induction (mα := markedPredictable ℱ S) ?_ ?_ ?_ hG
  · intro c D hD
    have hi (v : Ω → Measure (T₊ × S)) (ω : Ω) :
        (∫⁻ z, D.indicator (fun _ ↦ c) (ω, z) ∂v ω) = c * v ω (Prod.mk ω ⁻¹' D) := by
      rw [← lintegral_indicator_const (section_measurable ℱ hD ω) c]
      apply lintegral_congr
      intro z
      by_cases hz : (ω, z) ∈ D <;> simp [indicator, hz]
    simp_rw [hi]
    obtain ⟨hk, hl, he⟩ := hs D hD
    exact ⟨measurable_const.mul hk, measurable_const.mul hl, by
      rw [lintegral_const_mul _ (hk.mono (ℱ.le b) le_rfl),
        lintegral_const_mul _ (hl.mono (ℱ.le b) le_rfl), he]⟩
  · intro F G _ hF _ ihF ihG
    simp_rw [Pi.add_apply, lintegral_add_left (hsec hF _)]
    exact ⟨ihF.1.add ihG.1, ihF.2.1.add ihG.2.1, by
      rw [lintegral_add_left (ihF.1.mono (ℱ.le b) le_rfl),
        lintegral_add_left (ihF.2.1.mono (ℱ.le b) le_rfl), ihF.2.2, ihG.2.2]⟩
  · intro F hF hm ih
    have hmono (ω : Ω) : Monotone (fun i z ↦ F i (ω, z)) := fun _ _ hij z ↦ hm hij (ω, z)
    simp_rw [lintegral_iSup (fun i ↦ hsec (hF i) _) (hmono _)]
    exact agree_iSup (ℱ.le b) (fun _ _ hij ω ↦ lintegral_mono (hmono ω hij))
      (fun _ _ hij ω ↦ lintegral_mono (hmono ω hij)) ih

local notation "Λ[" ν "]" => (Measure.prod (volume : Measure T₊) ν)

private lemma volume_window {a b : ℝ≥0} (hab : a ≤ b) : volume W[a,b] = (b - a : ℝ≥0) := by
  rw [volume_preimage_coe measurableSet_Ioi.nullMeasurableSet measurableSet_Ioc,
    inter_eq_left.mpr (show Ioc (a : ℝ) b ⊆ Ioi 0 from fun _ hx ↦ a.coe_nonneg.trans_lt hx.1),
    Real.volume_Ioc,
    ← NNReal.coe_sub hab, ENNReal.ofReal_coe_nnreal]

private lemma poisson_lmean (r : ℝ≥0) : (∫⁻ n : ℕ, (n : ℝ≥0∞) ∂poissonMeasure r) = r := by
  have he := ofReal_integral_eq_lintegral_ofReal (integrable_natCast_poissonMeasure r)
    (Filter.Eventually.of_forall fun n ↦ Nat.cast_nonneg n)
  simpa [integral_natCast_poissonMeasure] using he.symm

private abbrev BoxStats (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (ν : Measure S)
    (K : Ω → Measure (T₊ × S)) :=
  ∀ (a b : ℝ≥0), a ≤ b → ∀ B : Set S, MeasurableSet B → ν B < ∞ →
    Measurable[ℱ b] (fun ω ↦ K ω (W[a,b] ×ˢ B)) ∧ (∀ ω, K ω (W[a,b] ×ˢ B) ≠ ∞) ∧
    ∀ H : Set Ω, MeasurableSet[ℱ a] H →
      (∫⁻ ω in H, K ω (W[a,b] ×ˢ B) ∂P) = Λ[ν] (W[a,b] ×ˢ B) * P H

private lemma box_stats {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure S} [SigmaFinite ν] {N : ℝ≥0 → Ω → Measure S} (hN : IsPoissonPointProcess N ν P)
    {K : Ω → Measure (T₊ × S)}
    (hK : ∀ (a b : ℝ≥0), a ≤ b → ∀ B, MeasurableSet B → ν B < ∞ →
      ∀ ω, K ω (W[a,b] ×ˢ B) = N b ω B - N a ω B)
    (had : ∀ t B, MeasurableSet B → Measurable[ℱ t] (fun ω ↦ N t ω B))
    (hind : ∀ (a b : ℝ≥0), a ≤ b → ∀ B, MeasurableSet B → ν B < ∞ →
      Indep (.comap (fun ω ↦ N b ω B - N a ω B) inferInstance) (ℱ a) P) : BoxStats ℱ P ν K := by
  intro a b hab B hB hf
  obtain ⟨M, hM, hPois⟩ := hN.poisson B hB hf
  let X := fun ω ↦ N b ω B - N a ω B
  have hx (ω : Ω) : X ω = ((M b ω - M a ω : ℕ) : ℝ≥0∞) := by
    simp only [X, hM, ENNReal.natCast_sub]
  have hm : Measurable[ℱ b] X := (had b B hB).sub ((had a B hB).mono (ℱ.mono hab) le_rfl)
  have hrate : (∫⁻ ω, X ω ∂P) = Λ[ν] (W[a,b] ×ˢ B) := by
    simp_rw [hx]
    rw [(hPois.hasLaw_sub hab).lintegral_comp (f := (Nat.cast : ℕ → ℝ≥0∞)) (by fun_prop),
      poisson_lmean, Measure.prod_prod, volume_window hab, ENNReal.coe_mul,
      ENNReal.coe_toNNReal hf.ne, mul_comm]
  simp_rw [hK a b hab B hB hf]
  refine ⟨hm, fun ω ↦ by change X ω ≠ ∞; rw [hx]; exact ENNReal.natCast_ne_top _, ?_⟩
  intro H hH
  have hmH : Measurable[ℱ a] (H.indicator (1 : Ω → ℝ≥0∞)) := by
    let m := ℱ a
    exact measurable_one.indicator hH
  have hi := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
    (hm.mono (ℱ.le b) le_rfl).comap_le (ℱ.le a) (hind a b hab B hB hf)
    (Measurable.of_comap_le (f := X) le_rfl) hmH
  rw [hrate, lintegral_indicator_one (ℱ.le a _ hH)] at hi
  rw [← lintegral_indicator (ℱ.le a _ hH)]
  refine Eq.trans (lintegral_congr fun ω ↦ ?_) hi
  by_cases hω : ω ∈ H <;> simp [hω, X]

-- Test the future count against a second event already known at the start of the window.
private lemma agree_box {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {ν : Measure S}
    {K : Ω → Measure (T₊ × S)} (hs : BoxStats ℱ P ν K) {a b c d : ℝ≥0}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) {H A : Set Ω}
    (hH : MeasurableSet[ℱ a] H) (hA : MeasurableSet[ℱ c] A)
    {B : Set S} (hB : MeasurableSet B) (hf : ν B < ∞) :
    Agree (ℱ b) (P.restrict H) (A.indicator fun ω ↦ K ω (W[c,d] ×ˢ B))
      (A.indicator fun _ ↦ Λ[ν] (W[c,d] ×ˢ B)) := by
  obtain ⟨hm, _, he⟩ := hs c d hcd B hB hf
  refine ⟨(hm.mono (ℱ.mono hdb) le_rfl).indicator (ℱ.mono (hcd.trans hdb) _ hA),
    measurable_const.indicator (ℱ.mono (hcd.trans hdb) _ hA), ?_⟩
  simp only [lintegral_indicator (ℱ.le c _ hA), Measure.restrict_restrict (ℱ.le c _ hA),
    lintegral_const, Measure.restrict_apply_univ]
  exact he (A ∩ H) (hA.inter (ℱ.mono hac _ hH))

private lemma window_meas (a b : ℝ≥0) {C : Set S} (hC : MeasurableSet C) :
    MeasurableSet (W[a,b] ×ˢ C) := (measurable_subtype_coe measurableSet_Ioc).prod hC

/-- **Integral of an elementary marked rectangle.** For $G=\mathbf 1_{A\times(s,r]\times B}$,
its integral up to $t$ is $\mathbf 1_A N((s\wedge t,r\wedge t]\times B)$ whenever the count is
finite. The real value assigned to an infinite count is zero on both sides.

Source: [A. Eberle, *Stochastic Analysis* (§2.2, (2.13))][eberle2019stochastic]. -/
public theorem markedPoissonIntegral_rectangle (K : Ω → Measure (T₊ × S)) (A : Set Ω)
    {B : Set S} (hB : MeasurableSet B) (s r t : ℝ≥0) (ω : Ω) :
    markedPoissonIntegral K ((A ×ˢ (W[s,r] ×ˢ B)).indicator (fun _ ↦ (1 : ℝ))) t ω =
      A.indicator (fun w ↦ (K w).real (W[min s t,min r t] ×ˢ B)) ω := by
  unfold markedPoissonIntegral
  by_cases hω : ω ∈ A
  · have hsec (z : T₊ × S) : (A ×ˢ (W[s,r] ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) (ω, z) =
        (W[s,r] ×ˢ B).indicator (fun _ ↦ 1) z := by
      by_cases hz : z ∈ W[s,r] ×ˢ B <;> simp [indicator, mem_prod, hω, hz] at *
    have htime : W[0,t] ∩ W[s,r] = W[min s t,min r t] := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_Ioc, min_lt_iff, le_min_iff]
      exact ⟨fun h ↦ ⟨Or.inl h.2.1, h.2.2, h.1.2⟩, fun h ↦
        ⟨⟨z.property, h.2.2⟩, h.1.resolve_right (not_lt_of_ge h.2.2), h.2.1⟩⟩
    simp only [hsec, indicator_of_mem hω,
      setIntegral_indicator (window_meas s r hB), prod_inter_prod, htime, univ_inter,
      setIntegral_const, smul_eq_mul, mul_one]
  · simp [indicator, hω]

private lemma agree_local {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure S} [SigmaFinite ν] {K : Ω → Measure (T₊ × S)} (hs : BoxStats ℱ P ν K)
    {a b : ℝ≥0} (hab : a ≤ b) {H : Set Ω} (hH : MeasurableSet[ℱ a] H)
    {C : Set S} (hC : MeasurableSet C) (hf : ν C < ∞)
    {G : Ω × T₊ × S → ℝ≥0∞} (hG : Measurable[markedPredictable ℱ S] G) :
    Agree (ℱ b) (P.restrict H) (fun ω ↦ ∫⁻ z in W[a,b] ×ˢ C, G (ω, z) ∂K ω)
      (fun ω ↦ ∫⁻ z in W[a,b] ×ˢ C, G (ω, z) ∂Λ[ν]) := by
  obtain ⟨hm, hkfin, hav⟩ := hs a b hab C hC hf
  have hlfin : Λ[ν] (W[a,b] ×ˢ C) ≠ ∞ := by
    rw [Measure.prod_prod, volume_window hab]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hf.ne
  apply agree_functions ℱ b (P.restrict H) (fun ω ↦ (K ω).restrict (W[a,b] ×ˢ C))
    (fun _ ↦ Λ[ν].restrict (W[a,b] ×ˢ C)) _ G hG
  apply agree_sets
  · simpa using hkfin
  · intro ω
    simpa only [Measure.restrict_apply_univ] using hlfin
  · simp only [Measure.restrict_apply_univ, lintegral_const]
    exact ENNReal.mul_ne_top hlfin (measure_ne_top _ _)
  · simpa [Agree, lintegral_const] using And.intro hm (And.intro
      (measurable_const : Measurable[ℱ b] (fun _ : Ω ↦ Λ[ν] (W[a,b] ×ˢ C))) (hav H hH))
  rintro _ ⟨s, t, A, B, _, hA, hB, rfl⟩
  have hval (v : Ω → Measure (T₊ × S)) (ω : Ω) :
      (v ω).restrict (W[a,b] ×ˢ C) (Prod.mk ω ⁻¹' (A ×ˢ (W[s,t] ×ˢ B))) =
        A.indicator (fun w ↦ v w (W[max a s,min b t] ×ˢ (C ∩ B))) ω := by
    by_cases hω : ω ∈ A
    · simp [hω, Measure.restrict_apply (window_meas s t hB), prod_inter_prod, windows_inter,
        inter_comm B C, max_comm (s : ℝ) a, min_comm (t : ℝ) b]
    · simp [hω]
  simp_rw [hval K, hval (fun _ ↦ Λ[ν])]
  by_cases hh : max a s ≤ min b t
  · exact agree_box hs (le_max_left ..) hh (min_le_left ..) hH (ℱ.mono (le_max_right ..) _ hA)
      (hC.inter hB) ((measure_mono inter_subset_left).trans_lt hf)
  · have hem : W[max a s,min b t] = ∅ := by
      have hba : min (b : ℝ) t ≤ max (a : ℝ) s := by exact_mod_cast le_of_not_ge hh
      simp only [Ioc_eq_empty_of_le hba, preimage_empty]
    simp [hem, Agree]

private noncomputable abbrev mass (K : Ω → Measure (T₊ × S)) (G : Ω × T₊ × S → ℝ≥0∞)
    (a b : ℝ≥0) (ω : Ω) :=
  ∫⁻ z in W[a,b] ×ˢ univ, G (ω, z) ∂K ω

-- Exhaust the marks by the increasing finite-intensity sets provided by σ-finiteness.
private lemma agree_interval {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure S} [SigmaFinite ν] {K : Ω → Measure (T₊ × S)} (hs : BoxStats ℱ P ν K)
    {a b : ℝ≥0} (hab : a ≤ b) {H : Set Ω} (hH : MeasurableSet[ℱ a] H)
    {G : Ω × T₊ × S → ℝ≥0∞} (hG : Measurable[markedPredictable ℱ S] G) :
    Agree (ℱ b) (P.restrict H) (mass K G a b) (mass (fun _ ↦ Λ[ν]) G a b) := by
  let D (n : ℕ) := W[a,b] ×ˢ spanningSets ν n
  have hmono : Monotone D := fun _ _ hij ↦ prod_mono_right (monotone_spanningSets ν hij)
  have hlim (v : Ω → Measure (T₊ × S)) (ω : Ω) :
      mass v G a b ω = ⨆ n, ∫⁻ z in D n, G (ω, z) ∂v ω := by
    rw [← setLIntegral_iUnion_of_directed _ hmono.directed_le]
    simp [D, ← prod_iUnion, mass]
  simp_rw [show mass K G a b = _ from funext (hlim K),
    show mass (fun _ ↦ Λ[ν]) G a b = _ from funext (hlim (fun _ ↦ Λ[ν]))]
  exact agree_iSup (ℱ.le b) (fun _ _ hij _ ↦ lintegral_mono_set (hmono hij))
    (fun _ _ hij _ ↦ lintegral_mono_set (hmono hij)) (fun n ↦ agree_local hs hab hH
      (measurableSet_spanningSets ν n) (measure_spanningSets_lt_top ν n) hG)

private lemma mass_split (v : Ω → Measure (T₊ × S)) (G : Ω × T₊ × S → ℝ≥0∞)
    {a b : ℝ≥0} (hab : a ≤ b) (ω : Ω) : mass v G 0 b ω = mass v G 0 a ω + mass v G a b ω := by
  have hu : (W[0,a] ×ˢ (univ : Set S)) ∪ (W[a,b] ×ˢ univ) = W[0,b] ×ˢ univ := by
    rw [← union_prod, ← preimage_union, Ioc_union_Ioc_eq_Ioc a.coe_nonneg (by exact_mod_cast hab)]
  have hd : Disjoint (W[0,a] ×ˢ (univ : Set S)) (W[a,b] ×ˢ univ) := by
    exact disjoint_left.mpr fun _ h₁ h₂ ↦ (not_lt_of_ge h₁.1.2) h₂.1.1
  simpa only [mass, NNReal.coe_zero, hu] using lintegral_union (μ := v ω) (f := fun z ↦ G (ω, z))
    (window_meas a b MeasurableSet.univ) hd

local notation "Time[" u "]" => {t : ℝ≥0 // (t : ℝ≥0∞) < u}

/-- **Completed filtration before a horizon.** For $0\le t<u$, the completed σ-algebra is
$\mathcal F_t^P=\{D\subseteq\Omega:\exists A\in\mathcal F_t,\ P^*(D\triangle A)=0\}$,
where $P^*$ is the ambient outer measure and $D\triangle A$ is the symmetric difference. The
ambient space carries the completed measure.

Source: [A. Eberle, *Stochastic Analysis* (§2.2, Theorem 2.10)][eberle2019stochastic]. -/
@[expose] public def completedFiltrationBefore (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (u : ℝ≥0∞) :
    Filtration Time[u] (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)) where
  seq t := eventuallyMeasurableSpace (ℱ t.val) (ae P)
  mono' := by
    rintro i j hij D ⟨A, hA, he⟩
    exact ⟨A, ℱ.mono hij _ hA, he⟩
  le' := by
    rintro i D ⟨A, hA, he⟩
    exact ⟨A, ℱ.le _ _ hA, he⟩

-- A completed event has a raw-filtration representative with the same set integrals.
private lemma completed_martingale {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {u : ℝ≥0∞} (X : Time[u] → Ω → ℝ) (hm : ∀ i, Measurable[ℱ i.val] (X i))
    (hi : ∀ i, Integrable (X i) P) (he : ∀ i j : Time[u], i ≤ j → ∀ A, MeasurableSet[ℱ i.val] A →
      ∫ ω in A, X i ω ∂P = ∫ ω in A, X j ω ∂P) :
    Martingale (fun i (ω : NullMeasurableSpace Ω P) ↦ X i ω) (completedFiltrationBefore ℱ P u)
      P.completion := by
  have hPc : IsProbabilityMeasure P.completion := ⟨show P univ = 1 from measure_univ⟩
  let e : NullMeasurableSpace Ω P → Ω := fun ω ↦ ω
  have hem : Measurable e := fun _ h ↦ h.nullMeasurableSet
  have hep : MeasurePreserving e P.completion P := by
    refine ⟨hem, Measure.ext fun A hA ↦ ?_⟩
    rw [Measure.map_apply hem hA]
    rfl
  have ha (i : Time[u]) : Measurable[(completedFiltrationBefore ℱ P u) i] (X i ∘ e) :=
    fun A hA ↦ ⟨_, hm i hA, Filter.Eventually.of_forall (fun _ ↦ Iff.rfl)⟩
  have hip (i : Time[u]) := hep.integrable_comp_of_integrable (hi i)
  have hsv (A : Set Ω) (hA : MeasurableSet A) (i : Time[u]) :
      ∫ ω in e ⁻¹' A, X i (e ω) ∂P.completion = ∫ ω in A, X i ω ∂P := by
    have hpA := hep.restrict_preimage hA
    rw [← hpA.map_eq]
    exact (integral_map hpA.measurable.aemeasurable
      (((hm i).mono (ℱ.le _) le_rfl).stronglyMeasurable.aestronglyMeasurable)).symm
  refine ⟨fun i ↦ (ha i).stronglyMeasurable, fun {i j} hij ↦ ?_⟩
  apply Filter.EventuallyEq.symm
  apply ae_eq_condExp_of_forall_setIntegral_eq ((completedFiltrationBefore ℱ P u).le i) (hip j)
  · exact fun _ _ _ ↦ (hip i).integrableOn
  · rintro D ⟨A, hA, hDA⟩ _
    have hd : D =ᵐ[P.completion] e ⁻¹' A := hDA
    exact (setIntegral_congr_set hd).trans ((hsv A (ℱ.le _ _ hA) i).trans
      ((he i j hij A hA).trans
        ((hsv A (ℱ.le _ _ hA) j).symm.trans (setIntegral_congr_set hd.symm))))
  · exact (ha i).stronglyMeasurable.aestronglyMeasurable

private lemma positive_result {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure S} [SigmaFinite ν] {K : Ω → Measure (T₊ × S)} (hs : BoxStats ℱ P ν K)
    {u : ℝ≥0∞} {G : Ω × T₊ × S → ℝ≥0∞} (hG : Measurable[markedPredictable ℱ S] G)
    (hf : ∀ t : Time[u], (∫⁻ ω, mass (fun _ ↦ Λ[ν]) G 0 t.val ω ∂P) ≠ ∞) :
    (∀ t : Time[u], Measurable[ℱ t.val] (fun ω ↦ (mass K G 0 t.val ω).toReal)) ∧
      Martingale (fun t (ω : NullMeasurableSpace Ω P) ↦
        (mass K G 0 t.val ω).toReal - (mass (fun _ ↦ Λ[ν]) G 0 t.val ω).toReal)
        (completedFiltrationBefore ℱ P u) P.completion := by
  let L : Ω → Measure (T₊ × S) := fun _ ↦ Λ[ν]
  let X := mass K G
  let Y := mass L G
  have hopen (a : ℝ≥0) (b : Time[u]) (hab : a ≤ b.val) :
      Agree (ℱ b.val) P (X a b.val) (Y a b.val) := by
    simpa only [Measure.restrict_univ] using agree_interval hs hab (H := univ) .univ hG
  have hfy (a : ℝ≥0) (b : Time[u]) (hab : a ≤ b.val) : (∫⁻ ω, Y a b.val ω ∂P) ≠ ∞ :=
    (lt_of_le_of_lt (lintegral_mono fun ω ↦ by
      change mass L G a b.val ω ≤ mass L G 0 b.val ω
      rw [mass_split L G hab]
      exact le_add_self)
      (hf b).lt_top).ne
  have hfx (a : ℝ≥0) (b : Time[u]) (hab : a ≤ b.val) : (∫⁻ ω, X a b.val ω ∂P) ≠ ∞ :=
    (hopen a b hab).2.2.trans_ne (hfy a b hab)
  have hmX a b hab := ((hopen a b hab).1.mono (ℱ.le _) le_rfl).aemeasurable (μ := P)
  have hmY a b hab := ((hopen a b hab).2.1.mono (ℱ.le _) le_rfl).aemeasurable (μ := P)
  have hix a b hab := integrable_toReal_of_lintegral_ne_top (hmX a b hab) (hfx a b hab)
  have hiy a b hab := integrable_toReal_of_lintegral_ne_top (hmY a b hab) (hfy a b hab)
  have hax a b hab := ae_lt_top' (hmX a b hab) (hfx a b hab)
  have hay a b hab := ae_lt_top' (hmY a b hab) (hfy a b hab)
  have hmx (t : Time[u]) := (hopen 0 t zero_le).1.ennreal_toReal
  have hmy (t : Time[u]) := (hopen 0 t zero_le).2.1.ennreal_toReal
  refine ⟨hmx, completed_martingale _ (fun i ↦ (hmx i).sub (hmy i))
    (fun i ↦ (hix 0 i zero_le).sub (hiy 0 i zero_le)) ?_⟩
  intro i j hij A hA
  have he := (agree_interval hs (a := i.val) (b := j.val) hij hA hG).2.2
  have hinc : (∫ ω in A, (X i.val j.val ω).toReal ∂P) = ∫ ω in A, (Y i.val j.val ω).toReal ∂P := by
    rw [integral_toReal (hmX _ _ hij).restrict (ae_restrict_of_ae (hax _ _ hij)),
      integral_toReal (hmY _ _ hij).restrict (ae_restrict_of_ae (hay _ _ hij))]
    exact congrArg ENNReal.toReal he
  have hsplit (v : Ω → Measure (T₊ × S))
      (h₁ : ∀ᵐ ω ∂P, mass v G 0 i.val ω < ∞) (h₂ : ∀ᵐ ω ∂P, mass v G i.val j.val ω < ∞)
      (hi₁ : Integrable (fun ω ↦ (mass v G 0 i.val ω).toReal) P)
      (hi₂ : Integrable (fun ω ↦ (mass v G i.val j.val ω).toReal) P) :
      (∫ ω in A, (mass v G 0 j.val ω).toReal ∂P) =
        (∫ ω in A, (mass v G 0 i.val ω).toReal ∂P) +
          ∫ ω in A, (mass v G i.val j.val ω).toReal ∂P := by
    rw [← integral_add hi₁.integrableOn hi₂.integrableOn]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h₁, ae_restrict_of_ae h₂] with ω hω hω'
    rw [mass_split v G hij, ENNReal.toReal_add hω.ne hω'.ne]
  change (∫ ω in A, (X 0 i.val ω).toReal - (Y 0 i.val ω).toReal ∂P) =
    ∫ ω in A, (X 0 j.val ω).toReal - (Y 0 j.val ω).toReal ∂P
  rw [integral_sub (hix 0 i zero_le).integrableOn (hiy 0 i zero_le).integrableOn,
    integral_sub (hix 0 j zero_le).integrableOn (hiy 0 j zero_le).integrableOn]
  have hx := hsplit K (hax _ _ zero_le) (hax _ _ hij) (hix _ _ zero_le) (hix _ _ hij)
  have hy := hsplit L (hay _ _ zero_le) (hay _ _ hij) (hiy _ _ zero_le) (hiy _ _ hij)
  dsimp only [X, Y] at hinc ⊢
  linarith

private lemma completed_measurable_congr {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {u : ℝ≥0∞}
    (t : Time[u]) {f g : Ω → ℝ} (hf : Measurable[ℱ t.val] f) (hg : f =ᵐ[P] g) :
    Measurable[(completedFiltrationBefore ℱ P u) t] (fun ω : NullMeasurableSpace Ω P ↦ g ω) := by
  intro U hU
  refine ⟨f ⁻¹' U, hf hU, ?_⟩
  filter_upwards [hg] with ω he
  change g ω ∈ U ↔ f ω ∈ U
  rw [show f ω = g ω from he]

/-- **Martingale of compensated marked Poisson integrals.** Let $N_t$ be a Poisson point process
of σ-finite intensity $\nu$ under $P$, adapted on measurable mark sets to $(\mathcal F_t)$.
Its space-time measure $K$ assigns mass $N_b(B)-N_a(B)$ to $(a,b]\times B$ for marks of finite
intensity, and these increments are independent of $\mathcal F_a$. If $G$ is predictable and
$E\int_{(0,u]\times S}|G|\,ds\,d\nu<\infty$, then $G\bullet K$ is adapted before $u$ to the
completed filtration and $G\bullet K-\int_{(0,\cdot]\times S}G\,ds\,d\nu$ is a martingale
for that filtration. The horizon $u$ may be infinite.

Source: [A. Eberle, *Stochastic Analysis* (§2.2, Definition 2.8 and Theorem 2.10,
parts 1–2)][eberle2019stochastic]. -/
public theorem IsPoissonPointProcess.martingale_compensatedMarkedIntegral
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure S} [SigmaFinite ν] {N : ℝ≥0 → Ω → Measure S} (hN : IsPoissonPointProcess N ν P)
    {K : Ω → Measure (T₊ × S)}
    (hK : ∀ (a b : ℝ≥0), a ≤ b → ∀ B, MeasurableSet B → ν B < ∞ →
      ∀ ω, K ω (W[a,b] ×ˢ B) = N b ω B - N a ω B)
    (had : ∀ t B, MeasurableSet B → Measurable[ℱ t] (fun ω ↦ N t ω B))
    (hind : ∀ (a b : ℝ≥0), a ≤ b → ∀ B, MeasurableSet B → ν B < ∞ →
      Indep (.comap (fun ω ↦ N b ω B - N a ω B) inferInstance) (ℱ a) P)
    {u : ℝ≥0∞} {G : Ω × T₊ × S → ℝ} (hG : Measurable[markedPredictable ℱ S] G)
    (hfin : (∫⁻ ω, ∫⁻ z in {z : T₊ × S | ENNReal.ofReal z.1.val ≤ u}, ‖G (ω, z)‖ₑ ∂Λ[ν] ∂P) ≠ ∞) :
    Adapted (completedFiltrationBefore ℱ P u)
        (fun t (ω : NullMeasurableSpace Ω P) ↦ markedPoissonIntegral K G t.val ω) ∧
      Martingale (fun t (ω : NullMeasurableSpace Ω P) ↦
        compensatedMarkedPoissonIntegral K ν G t.val ω)
        (completedFiltrationBefore ℱ P u) P.completion := by
  let L : Ω → Measure (T₊ × S) := fun _ ↦ Λ[ν]
  let F (p : Ω × T₊ × S) := ‖G p‖ₑ
  let U (p : Ω × T₊ × S) := ENNReal.ofReal (G p)
  let V (p : Ω × T₊ × S) := ENNReal.ofReal (-G p)
  have hs := box_stats hN hK had hind
  have hF : Measurable[markedPredictable ℱ S] F := by
    let m := markedPredictable ℱ S
    exact hG.eNorm
  have hU : Measurable[markedPredictable ℱ S] U := hG.ennreal_ofReal
  have hV : Measurable[markedPredictable ℱ S] V := hG.neg.ennreal_ofReal
  have hloc (t : Time[u]) : (∫⁻ ω, mass L F 0 t.val ω ∂P) ≠ ∞ := by
    apply (lt_of_le_of_lt (lintegral_mono fun ω ↦ lintegral_mono_set ?_) hfin.lt_top).ne
    intro z hz
    exact (ENNReal.ofReal_le_ofReal hz.1.2).trans (by simpa using t.property.le)
  have hdom {J : Ω × T₊ × S → ℝ≥0∞} (hj : J ≤ F) (t : Time[u]) :
      (∫⁻ ω, mass L J 0 t.val ω ∂P) ≠ ∞ := (lt_of_le_of_lt
    (lintegral_mono fun ω ↦ lintegral_mono fun z ↦ hj (ω, z)) (hloc t).lt_top).ne
  have hu := positive_result hs hU (hdom (J := U) fun p ↦ by
    simpa [U, F, Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (le_abs_self (G p)))
  have hv := positive_result hs hV (hdom (J := V) fun p ↦ by
    simpa [V, F, Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal (neg_le_abs (G p)))
  have hn (t : Time[u]) : Agree (ℱ t.val) P (mass K F 0 t.val) (mass L F 0 t.val) := by
    simpa only [Measure.restrict_univ] using
      agree_interval hs (show 0 ≤ t.val from zero_le) (H := univ) .univ hF
  have hparts (v : Ω → Measure (T₊ × S)) (t : Time[u]) (ht : ∀ᵐ ω ∂P, mass v F 0 t.val ω < ∞) :
      (fun ω ↦ (mass v U 0 t.val ω).toReal - (mass v V 0 t.val ω).toReal) =ᵐ[P]
        markedPoissonIntegral v G t.val := by
    filter_upwards [ht] with ω hω
    have hm : Measurable (fun z ↦ G (ω, z)) := fun _ hD ↦ section_measurable ℱ (hG hD) ω
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      ⟨hm.stronglyMeasurable.aestronglyMeasurable, hω⟩).symm
  have hk (t : Time[u]) := hparts K t (ae_lt_top ((hn t).1.mono (ℱ.le _) le_rfl)
    ((hn t).2.2.trans_ne (hloc t)))
  have hl (t : Time[u]) := hparts L t (ae_lt_top ((hn t).2.1.mono (ℱ.le _) le_rfl) (hloc t))
  have ha (t : Time[u]) := completed_measurable_congr t ((hu.1 t).sub (hv.1 t)) (hk t)
  have hmL (t : Time[u]) {J : Ω × T₊ × S → ℝ≥0∞} (hJ : Measurable[markedPredictable ℱ S] J) :=
    (agree_interval hs (show 0 ≤ t.val from zero_le) (H := univ) .univ hJ).2.1.ennreal_toReal
  have hb (t : Time[u]) := completed_measurable_congr t ((hmL t hU).sub (hmL t hV)) (hl t)
  refine ⟨ha, (hu.2.sub hv.2).congr (fun t ↦ ((ha t).sub (hb t)).stronglyMeasurable) ?_⟩
  intro t
  filter_upwards [show ∀ᵐ ω ∂P.completion, _ from hk t, show ∀ᵐ ω ∂P.completion, _ from hl t]
    with ω h₁ h₂
  change _ - _ - (_ - _) = markedPoissonIntegral K G t.val ω - markedPoissonIntegral L G t.val ω
  rw [← h₁, ← h₂]
  ring

end ProbabilityTheory
