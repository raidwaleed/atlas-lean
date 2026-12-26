/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.BernoulliShiftTwoSided
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
public import MathlibExt.InformationTheory.Typical.TypicalSets
import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyEqEntropyRelOfIsGenerator
import MathlibExt.Dynamics.Ergodic.BernoulliEntropy
import MathlibExt.InformationTheory.InformationMeasures
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.InfinitePi

/-!
# Block probabilities for the two-sided Bernoulli shift

The partition at the origin generates in both time directions. In positive entropy, a
slightly shorter typical output block has few words compared to the reciprocal mass of
any typical input word. The entropy of a letter is in bits throughout the block estimates.
-/

noncomputable section

namespace MathlibExt.Dynamics.Ornstein

open MeasureTheory Filter Topology Finset _root_.InformationTheory
open MathlibExt.Dynamics.Ergodic.BernoulliShift MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
open MathlibExt.Dynamics.KolmogorovSinaiWanted MathlibExt.InformationTheory.RandomCodingBound
open scoped ENNReal

variable {A B : Type*} [Fintype A] [Fintype B]

section Shift

variable [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

omit [Fintype A] [MeasurableSingletonClass A] in
private lemma inverse_iterate (n : ℕ) (x : ℤ → A) (k : ℤ) :
    twoSidedShiftEquiv.symm^[n] x k = x (k - n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    change x (-1 + (k - n)) = _
    congr 1
    omega

/-- The Kolmogorov–Sinai entropy of a two-sided iid shift on a finite alphabet is the
Shannon entropy of one letter, converted from bits to nats. -/
public theorem ksEntropy_twoSidedShift (p : Measure A) [IsProbabilityMeasure p] :
    ksEntropy (Measure.infinitePi fun _ : ℤ => p) twoSidedShift =
      ENNReal.ofReal (shannonEntropy p.toPMF * Real.log 2) := by
  classical
  let e := Fintype.equivFin A
  let ξ := fun i => {x : ℤ → A | e (x 0) = i}
  let μ := Measure.infinitePi fun _ : ℤ => p
  have hp : IsMeasurablePartition μ ξ := by
    refine ⟨fun i => (measurable_of_countable e |>.comp (measurable_pi_apply 0))
      (measurableSet_singleton i), fun i j hij => ?_, ?_⟩
    · have hd : ξ i ∩ ξ j = ∅ := Set.eq_empty_of_forall_notMem fun _ h =>
        hij (Eq.trans h.1.symm h.2)
      change μ (ξ i ∩ ξ j) = 0
      rw [hd, measure_empty]
    · have hc : (⋃ i, ξ i) = Set.univ :=
        Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨e (x 0), rfl⟩
      rw [hc, Set.compl_univ, measure_empty]
  have hg := ksEntropy_eq_entropyRel_of_isGenerator twoSidedShiftEquiv
    (measurePreserving_twoSidedShift p) hp
  rw [coe_twoSidedShiftEquiv] at hg
  rw [hg, ← shannonEntropyNats_eq_mul_log_two]
  · unfold entropyRel
    refine (tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn => ?_).limsup_eq
    have hπ : (μ.map fun x (i : Fin n) => x i) = Measure.pi (fun _ => p) := by
      rw [Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => p)
        (f := fun i : Fin n => (i : ℤ)) (by intro i j h; exact Fin.ext (Int.ofNat_inj.mp h)),
        Measure.infinitePi_eq_pi]
    have hH : partitionEntropy μ (iterateJoin twoSidedShift ξ n) =
        n * shannonEntropyNats p.toPMF := by
      unfold shannonEntropyNats partitionEntropy
      rw [← Ergodic.BernoulliEntropy.sum_negMulLog_prod
        (MathlibExt.InformationTheory.GallagerExponent.sum_toReal_eq_one p.toPMF) n]
      refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e.symm) _ _ fun w => ?_
      have hc : iterateJoin twoSidedShift ξ n w =
          (fun (x : ℤ → A) (i : Fin n) => x i) ⁻¹' {fun i => e.symm (w i)} := by
        ext x
        simp [iterateJoin, ξ, twoSidedShift_iterate_apply, funext_iff, Equiv.eq_symm_apply]
      rw [hc, ← Measure.map_apply (Measurable.of_eval fun _ => measurable_pi_apply _)
        (measurableSet_singleton _), hπ, Measure.pi_singleton, ENNReal.toReal_prod]
      rfl
    rw [hH, mul_div_cancel_left₀]
    exact_mod_cast Nat.ne_of_gt hn
  · intro s hs
    refine ⟨s, ?_, .of_forall fun _ => Iff.rfl⟩
    let m := MeasurableSpace.generateFrom
      (Set.range (fun q : ℕ × Fin (Fintype.card A) => twoSidedShift^[q.1] ⁻¹' ξ q.2) ∪
        Set.range (fun q : ℕ × Fin (Fintype.card A) => twoSidedShiftEquiv.symm^[q.1] ⁻¹' ξ q.2))
    apply (show MeasurableSpace.pi (X := fun _ : ℤ => A) ≤ m from ?_) s hs
    refine iSup_le fun k => measurable_iff_comap_le.mp ?_
    let _ : MeasurableSpace (ℤ → A) := m
    refine measurable_to_countable' fun a => MeasurableSpace.measurableSet_generateFrom ?_
    rcases le_total 0 k with hk | hk
    · refine Or.inl ⟨(k.toNat, e a), ?_⟩
      ext x
      simp [ξ, twoSidedShift_iterate_apply, Int.toNat_of_nonneg hk]
    · refine Or.inr ⟨((-k).toNat, e a), ?_⟩
      ext x
      simp [ξ, inverse_iterate, Int.toNat_of_nonneg (neg_nonneg.mpr hk)]

private lemma point_mass (p : Measure A) [IsProbabilityMeasure p]
    (h : shannonEntropy p.toPMF = 0) : ∃ a : A, p = Measure.dirac a := by
  obtain ⟨a, ha⟩ := (shannonEntropy_eq_zero_iff p.toPMF).mp h
  exact ⟨a, by rw [← Measure.toPMF_toMeasure p, ha, PMF.toMeasure_pure]⟩

public theorem entropy_cases (p : Measure A) [IsProbabilityMeasure p] (q : Measure B)
    [IsProbabilityMeasure q] (h : ksEntropy (Measure.infinitePi fun _ : ℤ => p) twoSidedShift =
      ksEntropy (Measure.infinitePi fun _ : ℤ => q) twoSidedShift) :
    IsIsomorphicMod0 (Measure.infinitePi fun _ : ℤ => p) twoSidedShift
      (Measure.infinitePi fun _ : ℤ => q) twoSidedShift ∨
      shannonEntropy p.toPMF = shannonEntropy q.toPMF ∧ 0 < shannonEntropy p.toPMF := by
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  rw [ksEntropy_twoSidedShift, ksEntropy_twoSidedShift, ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (shannonEntropy_nonneg _) hl.le) (mul_nonneg (shannonEntropy_nonneg _) hl.le),
    mul_left_inj' hl.ne'] at h
  rcases (shannonEntropy_nonneg p.toPMF).eq_or_lt with hz | hp
  · left
    obtain ⟨a, rfl⟩ := point_mass p hz.symm
    obtain ⟨b, rfl⟩ := point_mass q (h.symm.trans hz.symm)
    rw [Measure.infinitePi_dirac (fun _ : ℤ => a), Measure.infinitePi_dirac (fun _ : ℤ => b)]
    refine ⟨fun _ _ => b, fun _ _ => a, ⟨measurable_const, by simp⟩,
      ⟨measurable_const, by simp⟩, ?_, ?_, .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩
    · simp [Filter.EventuallyEq]
    · simp [Filter.EventuallyEq]
  · exact Or.inr ⟨h, hp⟩

end Shift

public lemma marker (p : PMF A) (hp : 0 < shannonEntropy p) :
    ∃ a, 0 < (p a).toReal ∧ (p a).toReal < 1 := by
  obtain ⟨a, ha⟩ := p.support_nonempty
  refine ⟨a, ENNReal.toReal_pos ((p.mem_support_iff a).mp ha) (p.apply_ne_top a), ?_⟩
  rw [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal (p.apply_ne_top a) ENNReal.one_ne_top]
  apply (p.coe_le_one a).lt_of_ne
  intro h
  apply hp.ne' ((shannonEntropy_eq_zero_iff p).mpr ⟨a, ?_⟩)
  ext b
  by_cases hb : b = a
  · simpa [hb]
  · have h0 : b ∉ p.support := by rw [(p.apply_eq_one_iff a).mp h]; exact hb
    simp [PMF.pure_apply, hb, (p.apply_eq_zero_iff b).mpr h0]

private lemma atom_le (p : PMF A) {n : ℕ} (hn : 0 < n) {u : ℝ} {w : Fin n → A}
    (hw : w ∈ typicalWords p u n) :
    blockInputProb p w ≤ (2 : ℝ) ^ (-(n * (shannonEntropy p - u))) := by
  obtain ⟨hpos, h⟩ := (mem_filter.mp hw).2
  have h' := (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mp
    (show shannonEntropy p - u ≤ -Real.logb 2 (blockInputProb p w) / n by
      linarith [(abs_le.mp h).1])
  exact (Real.logb_le_iff_le_rpow one_lt_two hpos).mp (by linarith)

-- The additive term k allows extra linear constraints in the transportation problem.
public theorem typical_blocks (p : PMF A) (q : PMF B)
    (he : shannonEntropy p = shannonEntropy q) (hp : 0 < shannonEntropy p)
    (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ m ≤ n, (n : ℝ) - m ≤ δ * n ∧
      ∃ (R : Finset (Fin n → A)) (C : Finset (Fin m → B)) (d : ℝ),
        1 - δ ≤ ∑ x ∈ R, blockInputProb p x ∧ 1 - δ ≤ ∑ y ∈ C, blockInputProb q y ∧
        0 ≤ d ∧ (∀ x ∈ R, blockInputProb p x ≤ d) ∧ (C.card + (k : ℝ)) * d ≤ δ := by
  let H := shannonEntropy p
  let t := δ / 2
  let u := t * H / 4
  let m (n : ℕ) := ⌊(1 - t) * n⌋₊
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by unfold t; linarith
  have hH : 0 < H := hp
  have hu : 0 < u := by unfold u; positivity
  have hhu : 0 < H - u := by unfold u; nlinarith
  have hnat := tendsto_natCast_atTop_atTop (R := ℝ)
  have hm : Tendsto m atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_const_mul_atTop_of_pos (sub_pos.mpr ht')).mpr hnat)
  have small (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => (2 : ℝ) ^ (-(n * c))) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 one_lt_two).comp
      (tendsto_neg_atTop_atBot.comp ((tendsto_mul_const_atTop_of_pos hc).mpr hnat))
  have herr := (small (t * H / 2) (by positivity)).add ((small (H-u) hhu).const_mul (k : ℝ))
  simp only [mul_zero, add_zero] at herr
  filter_upwards [eventually_gt_atTop 0, hm.eventually (eventually_gt_atTop 0),
      ((tendsto_const_mul_atTop_of_pos ht).mpr hnat).eventually (eventually_ge_atTop 1),
      (finite_iid_typical_sets p hu).1.eventually (le_mem_nhds (by linarith : 1 - δ < 1)),
      hm.eventually ((finite_iid_typical_sets q hu).1.eventually
        (le_mem_nhds (by linarith : 1 - δ < 1))), herr.eventually (ge_mem_nhds hδ)] with
    n hn hm0 hlarge hR hC hsmall
  have hmn : (m n : ℝ) ≤ (1 - t) * n := Nat.floor_le (by positivity)
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hmt : (m n : ℝ) ≤ n := by nlinarith
  refine ⟨m n, by exact_mod_cast hmt, ?_, typicalWords p u n, typicalWords q u (m n),
    (2 : ℝ) ^ (-(n * (H-u))), hR, hC, by positivity, fun _ hx => atom_le p hn hx, ?_⟩
  · have hf : (1 - t) * n < (m n : ℝ) + 1 := Nat.lt_floor_add_one _
    unfold t at hf hlarge
    linarith
  · rw [add_mul]
    refine le_trans (add_le_add_left ?_ _) hsmall
    have hc := ((finite_iid_typical_sets q hu).2 _ hm0).1
    rw [← he] at hc
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    change (m n : ℝ) * (H + u) + -(n * (H - u)) ≤ -((n : ℝ) * (t * H / 2))
    have hsl := mul_le_mul_of_nonneg_right hmn (add_nonneg hH.le hu.le)
    unfold u at hsl ⊢
    linarith [show 0 ≤ t * t * H * (n : ℝ) by positivity]

end MathlibExt.Dynamics.Ornstein
