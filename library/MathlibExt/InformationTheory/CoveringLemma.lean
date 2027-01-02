/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ConditionalEntropy
public import Mathlib.MeasureTheory.Constructions.Pi
import MathlibExt.MeasureTheory.Measure.PiWithDensity
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.StrongLaw

/-!
# The covering lemma for random codebooks

Throughout: `μ` is a probability measure on a product `X × Y` of two measurable spaces, the joint
law of a pair `(A, B)`, with marginals `P` and `Q`, and `I(A; B)` is its mutual information in bits.

`covering_lemma`: let `R > I(A; B)`, let `(A^n, B^n)` consist of `n` independent copies of the pair,
and draw `M ≥ 2 ^ (n R)` words independently from the law of `B^n`, independently of `A^n`. Then for
every measurable set `F` of pairs of words, the probability that some drawn word forms a pair of `F`
with `A^n` is at least the probability that `(A^n, B^n)` lies in `F`, up to an error that tends to
`0` with `n` and depends neither on `F` nor on `M`.

For the proof, let `D` be the density of the law of `(A^n, B^n)` with respect to the product of the
laws of `A^n` and `B^n`. By the law of large numbers `D ≤ exp (n c)` outside a set of small
probability, for a number `c` between `I(A; B) log 2` and `R log 2`. For almost every first word
`x`, one drawn word forms a pair of `F` with `x` with a probability of at least `exp (-n c) v`,
where `v` is the integral of `D` over the words `y` with `(x, y) ∈ F` and `D (x, y) ≤ exp (n c)`; so
all `M` words fail with probability at most `1 - v` plus a small error. The mean of `v` is the
probability of this part of `F` under the joint law.

For finite alphabets, `random_covering_test_bound` in
`MathlibExt.InformationTheory.RandomCoveringTestBound` bounds the probability of a miss for one
block and a fixed number of words; the present theorem is the limit statement, for any two
measurable spaces.
-/

public section

open Filter Topology Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InformationTheory

/-- If `u ≤ 1`, `0 ≤ h ≤ 1` and `t h ≤ M u`, then `(1 - u) ^ M ≤ 1 - h + exp (-t)`. -/
private theorem one_sub_pow_le {M : ℕ} {u h t : ℝ} (hu : u ≤ 1) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (ht : t * h ≤ M * u) : (1 - u) ^ M ≤ 1 - h + Real.exp (-t) := by
  have e1 : (1 - u) ^ M ≤ Real.exp (-(t * h)) := by
    calc (1 - u) ^ M ≤ Real.exp (-u) ^ M :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg u) M
      _ = Real.exp (-(M * u)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  have e2 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-t))
    (sub_nonneg.mpr h1) h0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at e2
  rw [show h * -t = -(t * h) by ring] at e2
  have e3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-t)).le
  linarith

/-- For a probability measure `μ` and a measurable integrable function `L` with mean less than `c`,
the probability that the sum of `L` over `n` independent points exceeds `n c` tends to `0`. -/
private theorem tendsto_pi_sum_gt {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    [IsProbabilityMeasure μ] {L : Z → ℝ} (hL : Measurable L) (hint : Integrable L μ) {c : ℝ}
    (hc : ∫ z, L z ∂μ < c) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => μ) {w | n * c < ∑ i, L (w i)}) atTop
      (𝓝 0) := by
  obtain ⟨Ω, _, P, X, hm, hl, hi, hP⟩ := exists_iid ℕ μ
  have hint' (i : ℕ) : Integrable (fun ω => L (X i ω)) P := by
    have h := hint
    rw [← (hl i).map_eq] at h
    exact h.comp_measurable (hm i)
  have hmean : ∫ ω, L (X 0 ω) ∂P = ∫ z, L z ∂μ := by
    rw [← (hl 0).map_eq, integral_map (hm 0).aemeasurable hL.aestronglyMeasurable]
  have hlaw := strong_law_ae_real (fun i ω => L (X i ω)) (hint' 0)
    (fun i j hij => (hi.indepFun hij).comp hL hL) fun i =>
      (IdentDistrib.mk (hm i).aemeasurable (hm 0).aemeasurable
        ((hl i).map_eq.trans (hl 0).map_eq.symm)).comp hL
  rw [hmean] at hlaw
  have hmeas := tendstoInMeasure_of_tendsto_ae (fun n =>
    ((Finset.measurable_sum _ fun i _ => hL.comp (hm i)).div_const _).aestronglyMeasurable) hlaw
  rw [tendstoInMeasure_iff_dist] at hmeas
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hmeas (c - ∫ z, L z ∂μ) (sub_pos.mpr hc)) (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpi : (Measure.pi fun _ : Fin n => μ) = P.map fun ω (i : Fin n) => X i ω := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i : Fin n => (hm i).aemeasurable).mp
      (hi.precomp Fin.val_injective)]
    simp only [(hl _).map_eq]
  rw [hpi, Measure.map_apply (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))]
  refine measure_mono fun ω hω => ?_
  simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fin.sum_univ_eq_sum_range (fun i => L (X i ω)) n, mul_comm, ← lt_div_iff₀ hn'] at hω
  rw [Real.dist_eq]
  refine le_trans ?_ (le_abs_self _)
  simp only [Function.comp_apply]
  linarith

/-- For a probability measure `ν` and a measurable set `A`, the probability that one of `M`
independent points lies in `A` is `1 - (1 - ν A) ^ M`. -/
private theorem hit_eq {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν]
    {A : Set Y} (hA : MeasurableSet A) (M : ℕ) :
    ((Measure.pi fun _ : Fin M => ν) {c | ∃ m, c m ∈ A}).toReal =
      1 - (1 - (ν A).toReal) ^ M := by
  have h : {c : Fin M → Y | ∃ m, c m ∈ A} = (Set.univ.pi fun _ => Aᶜ)ᶜ := by
    ext c
    simp
  have hm : MeasurableSet (Set.univ.pi fun _ : Fin M => Aᶜ) :=
    MeasurableSet.univ_pi fun _ => hA.compl
  rw [h, ← measureReal_def, probReal_compl_eq_one_sub hm, measureReal_def, Measure.pi_pi,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def,
    probReal_compl_eq_one_sub hA, measureReal_def]

/-- **Covering lemma.** Let `μ` be a probability measure on a product `X × Y` of two measurable
spaces, the joint law of a pair `(A, B)`, and let `R` be a real number greater than the mutual
information `I(A; B)` in bits. Then there are errors `δ n`, tending to `0` as `n → ∞`, with the
following property.

Let `n` and `M` be natural numbers with `M ≥ 2 ^ (n R)`, and let `F` be a measurable set of pairs of
a word of length `n` over `X` and a word of length `n` over `Y`. Let `(A^n, B^n)` be `n` independent
copies of `(A, B)`, and let `C_1, …, C_M` be independent words with the law of `B^n`, independent of
`A^n`. Then

`Pr[(A^n, C_m) ∈ F for some m] + δ n ≥ Pr[(A^n, B^n) ∈ F]`.

The errors depend on `μ` and `R` only. This includes the case of exactly `2 ^ (n R)` words, when
this number is an integer.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
Press, 2025, Theorem 25.5 (not read; unverified). The proof is derived here. -/
theorem covering_lemma {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure (X × Y)) [hμ : IsProbabilityMeasure μ] {R : ℝ}
    (hR : measureMutualInformation ⟨μ, hμ⟩ < ENNReal.ofReal R) :
    ∃ δ : ℕ → ℝ≥0∞, Tendsto δ atTop (𝓝 0) ∧
      ∀ n M : ℕ, (2 : ℝ) ^ (n * R) ≤ M →
        ∀ F : Set ((Fin n → X) × (Fin n → Y)), MeasurableSet F →
          (Measure.pi fun _ : Fin n => μ) {w | (fun i => (w i).1, fun i => (w i).2) ∈ F} ≤
            ((Measure.pi fun _ : Fin n => μ.map Prod.fst).prod
              (Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin n => μ.map Prod.snd))
                {w | ∃ m, (w.1, w.2 m) ∈ F} + δ n := by
  set P := μ.map Prod.fst with hP
  set Q := μ.map Prod.snd with hQ
  have : IsProbabilityMeasure P := by
    rw [hP]
    infer_instance
  have : IsProbabilityMeasure Q := by
    rw [hQ]
    infer_instance
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the divergence in nats
  have hkl : klDiv μ (P.prod Q) < ENNReal.ofReal (R * Real.log 2) := by
    have h : klDiv μ (P.prod Q) / ENNReal.ofReal (Real.log 2) < ENNReal.ofReal R := hR
    rwa [ENNReal.div_lt_iff (Or.inl (by simp [hlog])) (Or.inl ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_mul' hlog.le] at h
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hkl.ne_top
  have hmean : ∫ z, llr μ (P.prod Q) z ∂μ < R * Real.log 2 := by
    rw [← toReal_klDiv_of_measure_eq hac (by simp)]
    exact (ENNReal.lt_ofReal_iff_toReal_lt hkl.ne_top).mp hkl
  obtain ⟨c, hc1, hc2⟩ := exists_between hmean
  set r := R * Real.log 2 with hr
  let f := μ.rnDeriv (P.prod Q)
  have hf : Measurable f := Measure.measurable_rnDeriv _ _
  have hfμ : (P.prod Q).withDensity f = μ := Measure.withDensity_rnDeriv_eq _ _ hac
  refine ⟨fun n => (Measure.pi fun _ : Fin n => μ) {w | n * c < ∑ i, llr μ (P.prod Q) (w i)} +
    ENNReal.ofReal (Real.exp (-Real.exp (n * (r - c)))), ?_, ?_⟩
  · have h1 := tendsto_pi_sum_gt μ (measurable_llr _ _) hint hc1
    have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (Real.exp (-Real.exp (n * (r - c))))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Real.tendsto_exp_atTop.comp ?_))
      exact tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.mpr hc2)
    simpa using h1.add h2
  intro n M hM F hF
  set πP := Measure.pi fun _ : Fin n => P
  set πQ := Measure.pi fun _ : Fin n => Q
  set πμ := Measure.pi fun _ : Fin n => μ with hπμ
  let D : (Fin n → X) × (Fin n → Y) → ℝ≥0∞ := fun z => ∏ i, f (z.1 i, z.2 i)
  have hD : Measurable D := by
    simp only [D]
    fun_prop
  have hK0 : (0 : ℝ) < Real.exp (n * c) := Real.exp_pos _
  -- the law of the pairs has the density `D` with respect to the product of the marginals
  have hdens (G : Set ((Fin n → X) × (Fin n → Y))) (hG : MeasurableSet G) :
      πμ {w | (fun i => (w i).1, fun i => (w i).2) ∈ G} =
        ∫⁻ x, ∫⁻ y, G.indicator D (x, y) ∂πQ ∂πP := by
    have hpres := measurePreserving_arrowProdEquivProdArrow X Y (Fin n) (fun _ => P) fun _ => Q
    have h1 : πμ = (Measure.pi fun _ : Fin n => P.prod Q).withDensity fun w => ∏ i, f (w i) := by
      have hs (i : Fin n) : SigmaFinite ((P.prod Q).withDensity f) := by
        rw [hfμ]
        infer_instance
      rw [← Measure.pi_withDensity fun _ => hf]
      simp only [hfμ]
      rfl
    have h2 : {w : Fin n → X × Y | (fun i => (w i).1, fun i => (w i).2) ∈ G} =
        MeasurableEquiv.arrowProdEquivProdArrow X Y (Fin n) ⁻¹' G := rfl
    rw [h1, h2, withDensity_apply _ (hpres.measurable hG)]
    have h3 := hpres.setLIntegral_comp_preimage hG hD
    rw [← lintegral_prod _ (hD.indicator hG).aemeasurable, lintegral_indicator hG, ← h3]
    rfl
  -- for almost every `x` the density integrates to `1`
  have hone : ∀ᵐ x ∂πP, ∫⁻ y, D (x, y) ∂πQ = 1 := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (g := fun _ => 1)
      hD.lintegral_prod_right' measurable_const fun A hA _ => ?_
    have h1 := hdens (A ×ˢ Set.univ) (hA.prod MeasurableSet.univ)
    have h2 : πμ {w | (fun i => (w i).1, fun i => (w i).2) ∈ A ×ˢ (Set.univ : Set (Fin n → Y))} =
        πP A := by
      have h3 : πμ.map (fun w i => (w i).1) = πP :=
        (Measure.pi_map_pi fun _ => measurable_fst.aemeasurable)
      rw [← h3, Measure.map_apply (by fun_prop) hA]
      congr 1
      ext w
      simp
    rw [h2] at h1
    rw [setLIntegral_one, h1, ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ A
    · simp [hx, Set.indicator]
    · simp [hx, Set.indicator]
  let G := F ∩ {z | D z ≤ ENNReal.ofReal (Real.exp (n * c))}
  have hG : MeasurableSet G := hF.inter (measurableSet_le hD measurable_const)
  let H : Set ((Fin n → X) × (Fin M → Fin n → Y)) := {w | ∃ m, (w.1, w.2 m) ∈ F}
  have hH : MeasurableSet H := by
    have h : H = ⋃ m, {w | (w.1, w.2 m) ∈ F} := by
      ext w
      simp [H]
    rw [h]
    refine MeasurableSet.iUnion fun m => ?_
    exact (measurable_fst.prodMk ((measurable_pi_apply m).comp measurable_snd)) hF
  -- the bound for one value of the first word
  have hpoint : ∀ᵐ x ∂πP, ∫⁻ y, G.indicator D (x, y) ∂πQ ≤
      (Measure.pi fun _ : Fin M => πQ) (Prod.mk x ⁻¹' H) +
        ENNReal.ofReal (Real.exp (-Real.exp (n * (r - c)))) := by
    filter_upwards [hone] with x hx
    set V := ∫⁻ y, G.indicator D (x, y) ∂πQ
    have hV1 : V ≤ 1 := by
      rw [← hx]
      exact lintegral_mono fun y => Set.indicator_le_self _ _ _
    have hA : MeasurableSet {y | (x, y) ∈ F} := measurable_prodMk_left hF
    have hVU : V ≤ ENNReal.ofReal (Real.exp (n * c)) * πQ {y | (x, y) ∈ F} := by
      rw [← lintegral_indicator_const hA]
      refine lintegral_mono fun y => ?_
      by_cases h : (x, y) ∈ G
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show y ∈ {y | (x, y) ∈ F} from h.1)]
        exact h.2
      · rw [Set.indicator_of_notMem h]
        exact zero_le
    have hVf : V ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hV1
    have hhit := hit_eq πQ hA M
    have hu1 : (πQ {y | (x, y) ∈ F}).toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := πQ))
    have hVU' : V.toReal ≤ Real.exp (n * c) * (πQ {y | (x, y) ∈ F}).toReal := by
      have h := ENNReal.toReal_mono (by finiteness) hVU
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0.le] at h
    have hM' : Real.exp (n * r) ≤ M := by
      refine le_trans (le_of_eq ?_) hM
      rw [Real.rpow_def_of_pos two_pos, hr]
      ring_nf
    have hb := one_sub_pow_le (M := M) (t := Real.exp (n * (r - c))) hu1
      (ENNReal.toReal_nonneg (a := V)) (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hV1)
      (by
        calc Real.exp (n * (r - c)) * V.toReal
            ≤ Real.exp (n * (r - c)) * (Real.exp (n * c) * (πQ {y | (x, y) ∈ F}).toReal) :=
              mul_le_mul_of_nonneg_left hVU' (Real.exp_pos _).le
          _ = Real.exp (n * r) * (πQ {y | (x, y) ∈ F}).toReal := by
              rw [← mul_assoc, ← Real.exp_add]
              ring_nf
          _ ≤ _ := mul_le_mul_of_nonneg_right hM' ENNReal.toReal_nonneg)
    have hpre : Prod.mk x ⁻¹' H = {c | ∃ m, c m ∈ {y | (x, y) ∈ F}} := rfl
    rw [hpre, ← ENNReal.ofReal_toReal hVf, ← ENNReal.ofReal_toReal (measure_ne_top
      (Measure.pi fun _ : Fin M => πQ) {c | ∃ m, c m ∈ {y | (x, y) ∈ F}}),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.exp_pos _).le, hhit]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hGbound : πμ {w | (fun i => (w i).1, fun i => (w i).2) ∈ G} ≤
      (πP.prod (Measure.pi fun _ : Fin M => πQ)) H +
        ENNReal.ofReal (Real.exp (-Real.exp (n * (r - c)))) := by
    rw [hdens G hG, Measure.prod_apply hH]
    refine (lintegral_mono_ae hpoint).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  -- the pairs of large density
  have hlarge : πμ {w | ¬ D (fun i => (w i).1, fun i => (w i).2) ≤
      ENNReal.ofReal (Real.exp (n * c))} ≤ πμ {w | n * c < ∑ i, llr μ (P.prod Q) (w i)} := by
    refine measure_mono_ae ?_
    have h1 : ∀ᵐ z ∂μ, 0 < f z ∧ f z ≠ ∞ := by
      filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_ne_top μ (P.prod Q))]
        with z h1 h2 using ⟨h1, h2⟩
    have h2 : ∀ᵐ w ∂πμ, ∀ i, 0 < f (w i) ∧ f (w i) ≠ ∞ :=
      ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae h1
    filter_upwards [h2] with w hw hlt
    have hprod : D (fun i => (w i).1, fun i => (w i).2) =
        ENNReal.ofReal (Real.exp (∑ i, llr μ (P.prod Q) (w i))) := by
      rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [llr, Real.exp_log (ENNReal.toReal_pos (hw i).1.ne' (hw i).2),
        ENNReal.ofReal_toReal (hw i).2]
    change ¬ _ at hlt
    rw [hprod, not_le, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at hlt
    exact hlt
  calc πμ {w | (fun i => (w i).1, fun i => (w i).2) ∈ F}
      ≤ πμ ({w | (fun i => (w i).1, fun i => (w i).2) ∈ G} ∪
          {w | ¬ D (fun i => (w i).1, fun i => (w i).2) ≤ ENNReal.ofReal (Real.exp (n * c))}) := by
        refine measure_mono fun w hw => ?_
        by_cases h : D (fun i => (w i).1, fun i => (w i).2) ≤ ENNReal.ofReal (Real.exp (n * c))
        · exact Or.inl ⟨hw, h⟩
        · exact Or.inr h
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hGbound hlarge
    _ = _ := by rw [add_assoc, add_comm (ENNReal.ofReal _)]

end InformationTheory
