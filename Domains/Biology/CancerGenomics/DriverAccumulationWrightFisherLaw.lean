/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
public import Domains.Biology.PopulationGenetics.WrightFisherChain
public import Mathlib.MeasureTheory.Constructions.Pi

import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Path-law transition and error-class reduction for driver-accumulation Wright–Fisher

This module proves the two structural theorems of Beerenwinkel–Nowak (2007) connecting the
microscopic binary-genotype Wright–Fisher model and the macroscopic error-class chain:

1. `pathLaw_transition`: for every generation $t$, history event $A$, and next-generation count
   vector $b$, the Ionescu–Tulcea path law satisfies
   $\mathbb{P}((\omega_0, \dots, \omega_t) \in A, \, \omega_{t+1} = b) = \int_{\{(\omega_0, \dots,
   \omega_t) \in A\}} \operatorname{nextGenLaw}(P, N(t+1), \omega_t)(b) \, d\mathbb{P}$.
2. `genotypeClassCounts_offspring`: when $n > 0$ parent binary genotypes $z_a \in \{0, 1\}^d$ all
   have fewer than $k$ mutated drivers, the error-class histogram of $m > 0$ independent offspring
   drawn from `genotypeOffspringLaw` has the exact multinomial law `nextGenLaw` of the parent
   error-class counts.
-/

@[expose] public section

namespace WantedExt.Biology.DriverAccumulationWrightFisherWanted

open MeasureTheory ProbabilityTheory Finset
open Domains.Biology.CancerGenomics.DriverAccumulationWrightFisher
open scoped ENNReal BigOperators

/-- The class counts of independently sampled offspring: for a class `a r ∈ {0, …, k}` of each
of `m` offspring, the vector whose `j`-th entry is the number of offspring of class `j`. -/
def histogram (k m : ℕ) (a : Fin m → Fin (k + 1)) : Fin (k + 1) → ℕ :=
  fun j => (univ.filter fun r => a r = j).card

/-- The number of mutated driver genes of a binary genotype `g : Fin d → Bool`: the number of
genes `a` with `g a = true`. -/
def driverCount (d : ℕ) (g : Fin d → Bool) : ℕ :=
  (univ.filter fun a => g a = true).card

/-- The error class of a binary genotype: its number of mutated drivers when that is below `k`,
and `k` otherwise, that is, `min k (driverCount d g)`. -/
def errorClass (d k : ℕ) (g : Fin d → Bool) : Fin (k + 1) :=
  ⟨min k (driverCount d g), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

/-- The `k + 1` class counts of a population of `n` binary genotypes `z a`: the histogram of
their error classes. -/
def genotypeClassCounts (d k n : ℕ) (z : Fin n → Fin d → Bool) : Fin (k + 1) → ℕ :=
  histogram k n (fun a => errorClass d k (z a))

/-- The law of one offspring of a population of `n` binary genotypes `z a` under the parameters
`P`: a parent `a` is chosen with probability `(1 + s)^{c_a} / ∑_b (1 + s)^{c_b}`, where `c_a` is
the number of mutated drivers of `z a`, and each of its genes is then mutated independently with
probability `u`, with no back mutation (the child's gene is `z a gene || η gene` for independent
Bernoulli(`u`) draws `η gene`). -/
noncomputable def genotypeOffspringLaw (P : Params) (n : ℕ) (z : Fin n → Fin P.d → Bool) :
    Measure (Fin P.d → Bool) :=
  ∑ a : Fin n, ENNReal.ofReal
    ((1 + P.s) ^ driverCount P.d (z a) / ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b)) •
      Measure.map (fun η : Fin P.d → Bool => fun gene => z a gene || η gene)
        (Measure.pi fun _ : Fin P.d =>
          bernoulliMeasure true false (⟨P.u, P.u_pos.le, P.u_lt_one.le⟩ : unitInterval))

/-! ### Part 1: One-step transition of `pathLaw` -/

/-- **Transition of the driver-accumulation Wright–Fisher path law at every generation.** For
population sizes `N`, an initial state `m₀`, a generation `t`, a set `A` of histories of the
generations `0, …, t` and a state `b`, the probability under `pathLaw P N m₀` that the history
lies in `A` and generation `t + 1` equals `b` is the integral over the event that the history
lies in `A` of `nextGenLaw P (N (t + 1)) (ω t) b`, the probability that the next generation of
`N (t + 1)` cells is `b` given generation `t`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process",
https://doi.org/10.1371/journal.pcbi.0030225. -/
public theorem pathLaw_transition (P : Params) (N : ℕ → ℕ) (m₀ : Fin (P.k + 1) → ℕ) (t : ℕ)
    (A : Set (Fin (t + 1) → Fin (P.k + 1) → ℕ)) (b : Fin (P.k + 1) → ℕ) :
    pathLaw P N m₀ {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A ∧ ω (t + 1) = b} =
      ∫⁻ ω in {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A},
        nextGenLaw P (N (t + 1)) (ω t) b ∂pathLaw P N m₀ := by
  let S_t : Set (Π _ : Finset.Iic t, Fin (P.k + 1) → ℕ) :=
    {h | (fun r : Fin (t + 1) => h ⟨r.val, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 r.isLt)⟩) ∈ A}
  let S_succ : Set (Π _ : Finset.Iic (t + 1), Fin (P.k + 1) → ℕ) :=
    {h | (fun r : Fin (t + 1) => h ⟨r.val, Finset.mem_Iic.2 (Nat.le_of_lt r.isLt)⟩) ∈ A ∧
      h ⟨t + 1, Finset.mem_Iic.2 le_rfl⟩ = b}
  have hpre_succ :
      (Preorder.frestrictLe (π := fun _ => Fin (P.k + 1) → ℕ) (t + 1)) ⁻¹' S_succ =
        {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A ∧ ω (t + 1) = b} := by
    ext ω; rfl
  have hpre_t :
      (Preorder.frestrictLe (π := fun _ => Fin (P.k + 1) → ℕ) t) ⁻¹' S_t =
        {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A} := by
    ext ω; rfl
  have htraj_succ := Kernel.traj_map_frestrictLe_apply
    (X := fun _ => Fin (P.k + 1) → ℕ) (κ := driverKernel P N) 0 (t + 1) (fun _ => m₀)
  have htraj_t := Kernel.traj_map_frestrictLe_apply
    (X := fun _ => Fin (P.k + 1) → ℕ) (κ := driverKernel P N) 0 t (fun _ => m₀)
  have hmeas_S_succ : MeasurableSet S_succ := MeasurableSet.of_discrete
  have hmeas_S_t : MeasurableSet S_t := MeasurableSet.of_discrete
  have hLHS : pathLaw P N m₀ {ω | (fun r : Fin (t + 1) => ω r.val) ∈ A ∧ ω (t + 1) = b} =
      Kernel.partialTraj (X := fun _ => Fin (P.k + 1) → ℕ) (driverKernel P N) 0 (t + 1)
        (fun _ => m₀) S_succ := by
    rw [← hpre_succ, ← Measure.map_apply (Preorder.measurable_frestrictLe (t + 1)) hmeas_S_succ]
    change (Kernel.traj (X := fun _ => Fin (P.k + 1) → ℕ) (driverKernel P N) 0 (fun _ => m₀)).map
      (Preorder.frestrictLe (t + 1)) S_succ = _
    rw [htraj_succ]
  rw [hLHS, Kernel.partialTraj_succ_of_le (Nat.zero_le t),
    Kernel.map_apply' _ (measurable_IicProdIoc (X := fun _ => Fin (P.k + 1) → ℕ)) _ hmeas_S_succ]
  have hpre_prod :
      (IicProdIoc (X := fun _ => Fin (P.k + 1) → ℕ) t (t + 1)) ⁻¹' S_succ =
        S_t ×ˢ {MeasurableEquiv.piSingleton (X := fun _ => Fin (P.k + 1) → ℕ) t b} := by
    ext ⟨h, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff, S_succ, S_t]
    constructor
    · rintro ⟨hA, hb⟩
      refine ⟨?_, ?_⟩
      · have heq : (fun r : Fin (t + 1) =>
            IicProdIoc (X := fun _ => Fin (P.k + 1) → ℕ) t (t + 1) (h, y)
              ⟨r.val, Finset.mem_Iic.2 (Nat.le_succ_of_le (Nat.lt_succ_iff.1 r.isLt))⟩) =
            fun r : Fin (t + 1) => h ⟨r.val, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 r.isLt)⟩ := by
          funext r
          simp [IicProdIoc_def, Nat.lt_succ_iff.1 r.isLt]
        change (fun r : Fin (t + 1) => h ⟨r.val, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 r.isLt)⟩) ∈ A
        rwa [← heq]
      · funext ⟨i, hi⟩
        have hi_eq : i = t + 1 := by
          simp only [Finset.mem_Ioc] at hi
          omega
        subst hi_eq
        simpa [IicProdIoc_def, MeasurableEquiv.piSingleton] using hb
    · rintro ⟨hA, rfl⟩
      refine ⟨?_, ?_⟩
      · have heq : (fun r : Fin (t + 1) =>
            IicProdIoc (X := fun _ => Fin (P.k + 1) → ℕ) t (t + 1)
              (h, MeasurableEquiv.piSingleton (X := fun _ => Fin (P.k + 1) → ℕ) t b)
              ⟨r.val, Finset.mem_Iic.2 (Nat.le_succ_of_le (Nat.lt_succ_iff.1 r.isLt))⟩) =
            fun r : Fin (t + 1) => h ⟨r.val, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 r.isLt)⟩ := by
          funext r
          simp [IicProdIoc_def, Nat.lt_succ_iff.1 r.isLt]
        rw [heq]
        exact hA
      · simp [IicProdIoc_def, MeasurableEquiv.piSingleton]
  rw [hpre_prod, Kernel.comp_apply' _ _ _ (hmeas_S_t.prod (measurableSet_singleton _))]
  have hprod_eval : ∀ h : Π _ : Finset.Iic t, Fin (P.k + 1) → ℕ,
      (Kernel.id ×ₖ ((driverKernel P N t).map
        (MeasurableEquiv.piSingleton (X := fun _ => Fin (P.k + 1) → ℕ) t))) h
        (S_t ×ˢ {MeasurableEquiv.piSingleton (X := fun _ => Fin (P.k + 1) → ℕ) t b}) =
      S_t.indicator (fun h => nextGenLaw P (N (t + 1)) (h ⟨t, Finset.mem_Iic.2 le_rfl⟩) b) h := by
    intro h
    rw [Kernel.prod_apply, Measure.prod_prod, Kernel.id_apply,
      Measure.dirac_apply' _ hmeas_S_t,
      Kernel.map_apply' _ (MeasurableEquiv.measurable _) _ (measurableSet_singleton _)]
    have hpre_sing :
        (MeasurableEquiv.piSingleton (X := fun _ => Fin (P.k + 1) → ℕ) t) ⁻¹'
          {MeasurableEquiv.piSingleton (X := fun _ => Fin (P.k + 1) → ℕ) t b} = {b} := by
      ext y
      simp [(MeasurableEquiv.piSingleton t).injective.eq_iff]
    rw [hpre_sing]
    have hker : driverKernel P N t h {b} =
        nextGenLaw P (N (t + 1)) (h ⟨t, Finset.mem_Iic.2 le_rfl⟩) b := by
      change (nextGenLaw P (N (t + 1)) (h ⟨t, Finset.mem_Iic.2 le_rfl⟩)).toMeasure {b} = _
      exact PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)
    rw [hker]
    by_cases hh : h ∈ S_t <;> simp [hh]
  simp_rw [hprod_eval]
  rw [← htraj_t, lintegral_indicator hmeas_S_t]
  change ∫⁻ h in S_t, nextGenLaw P (N (t + 1)) (h ⟨t, Finset.mem_Iic.2 le_rfl⟩) b
      ∂((pathLaw P N m₀).map (Preorder.frestrictLe t)) = _
  rw [setLIntegral_map hmeas_S_t (measurable_of_countable _)
    (Preorder.measurable_frestrictLe t), hpre_t]
  rfl

/-! ### Part 2: Error-class reduction of the binary-genotype model -/

private lemma bernoulliMeasure_bool_singleton (p : unitInterval) (b : Bool) :
    bernoulliMeasure true false p {b} =
      if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
  cases b
  · rw [bernoulliMeasure_apply p (measurableSet_singleton false)]
    simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.2 p.2.2)]
    rfl
  · rw [bernoulliMeasure_apply p (measurableSet_singleton true)]
    simp only [↓reduceIte, Set.mem_singleton_iff, ENNReal.ofReal_eq_coe_nnreal p.2.1]
    rfl

private lemma pi_bernoulli_card_filter_eq {d : ℕ} (p : unitInterval) (S : Finset (Fin d))
    (r : ℕ) :
    (Measure.pi fun _ : Fin d => bernoulliMeasure true false p)
      {η : Fin d → Bool | (S.filter fun a => η a = true).card = r} =
      ENNReal.ofReal ((S.card.choose r : ℝ) * (p : ℝ) ^ r * (1 - (p : ℝ)) ^ (S.card - r)) := by
  classical
  have hset : {η : Fin d → Bool | (S.filter fun a => η a = true).card = r} =
      ⋃ T ∈ S.powersetCard r,
        Set.univ.pi fun a : Fin d =>
          if a ∈ S then (if a ∈ T then {true} else {false}) else Set.univ := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_powersetCard, Set.mem_univ_pi]
    constructor
    · intro hcard
      refine ⟨S.filter fun a => η a = true, ⟨filter_subset _ S, hcard⟩, fun a => ?_⟩
      split_ifs with ha hT
      · simp only [mem_filter] at hT; exact hT.2
      · simp only [mem_filter, ha, true_and] at hT
        cases h : η a <;> simp_all
      · trivial
    · rintro ⟨T, ⟨hTS, hTcard⟩, hη⟩
      have hfilt : S.filter (fun a => η a = true) = T := by
        ext a
        simp only [mem_filter]
        constructor
        · rintro ⟨haS, haT⟩
          have h1 := hη a
          simp only [haS, ↓reduceIte] at h1
          by_contra hnot
          simp [hnot, haT] at h1
        · intro haT
          have haS : a ∈ S := hTS haT
          have h1 := hη a
          simp only [haS, haT, ↓reduceIte, Set.mem_singleton_iff] at h1
          exact ⟨haS, h1⟩
      rw [hfilt, hTcard]
  have hdisj : Set.PairwiseDisjoint (↑(S.powersetCard r) : Set (Finset (Fin d)))
      (fun T => Set.univ.pi fun a : Fin d =>
        if a ∈ S then (if a ∈ T then {true} else {false}) else Set.univ) := by
    intro T₁ hT₁ T₂ hT₂ hne
    rw [Finset.mem_coe, mem_powersetCard] at hT₁ hT₂
    refine Set.disjoint_left.2 fun η h1 h2 => hne ?_
    ext a
    simp only [Set.mem_univ_pi] at h1 h2
    constructor
    · intro ha1
      have haS := hT₁.1 ha1
      have e1 := h1 a; simp only [haS, ha1, ↓reduceIte, Set.mem_singleton_iff] at e1
      have e2 := h2 a; simp only [haS, ↓reduceIte] at e2
      by_contra ha2; simp [ha2, e1] at e2
    · intro ha2
      have haS := hT₂.1 ha2
      have e2 := h2 a; simp only [haS, ha2, ↓reduceIte, Set.mem_singleton_iff] at e2
      have e1 := h1 a; simp only [haS, ↓reduceIte] at e1
      by_contra ha1; simp [ha1, e2] at e1
  rw [hset, measure_biUnion_finset hdisj fun T _ => MeasurableSet.of_discrete]
  have hterm : ∀ T ∈ S.powersetCard r,
      (Measure.pi fun _ : Fin d => bernoulliMeasure true false p)
        (Set.univ.pi fun a : Fin d =>
          if a ∈ S then (if a ∈ T then {true} else {false}) else Set.univ) =
        ENNReal.ofReal ((p : ℝ) ^ r * (1 - (p : ℝ)) ^ (S.card - r)) := by
    intro T hT
    rw [mem_powersetCard] at hT
    rw [Measure.pi_pi]
    have hprod_S : (∏ a : Fin d, bernoulliMeasure true false p
        (if a ∈ S then if a ∈ T then {true} else {false} else Set.univ)) =
        ∏ a ∈ S, bernoulliMeasure true false p (if a ∈ T then {true} else {false}) := by
      rw [← Finset.prod_subset (subset_univ S)]
      · refine Finset.prod_congr rfl fun a ha => by simp [ha]
      · intro a _ ha; simp [ha]
    rw [hprod_S, ← Finset.prod_inter_mul_prod_sdiff S T]
    have h1 : ∏ a ∈ S ∩ T, bernoulliMeasure true false p (if a ∈ T then {true} else {false}) =
        ENNReal.ofReal ((p : ℝ) ^ r) := by
      have hST : S ∩ T = T := inter_eq_right.2 hT.1
      rw [hST]
      calc ∏ a ∈ T, bernoulliMeasure true false p (if a ∈ T then {true} else {false})
          = ∏ _a ∈ T, ENNReal.ofReal (p : ℝ) :=
            Finset.prod_congr rfl fun a ha => by
              simp only [ha, ↓reduceIte]
              rw [bernoulliMeasure_bool_singleton]
              simp
        _ = ENNReal.ofReal (p : ℝ) ^ T.card := Finset.prod_const _
        _ = ENNReal.ofReal ((p : ℝ) ^ r) := by rw [hT.2, ENNReal.ofReal_pow p.2.1]
    have h2 : ∏ a ∈ S \ T, bernoulliMeasure true false p (if a ∈ T then {true} else {false}) =
        ENNReal.ofReal ((1 - (p : ℝ)) ^ (S.card - r)) := by
      calc ∏ a ∈ S \ T, bernoulliMeasure true false p (if a ∈ T then {true} else {false})
          = ∏ _a ∈ S \ T, ENNReal.ofReal (1 - (p : ℝ)) :=
            Finset.prod_congr rfl fun a ha => by
              have hnot : a ∉ T := (mem_sdiff.1 ha).2
              simp only [hnot, ↓reduceIte]
              rw [bernoulliMeasure_bool_singleton]
              simp
        _ = ENNReal.ofReal (1 - (p : ℝ)) ^ (S \ T).card := Finset.prod_const _
        _ = ENNReal.ofReal ((1 - (p : ℝ)) ^ (S.card - r)) := by
            rw [card_sdiff, inter_eq_left.2 hT.1, hT.2, ENNReal.ofReal_pow (sub_nonneg.2 p.2.2)]
    rw [h1, h2, ← ENNReal.ofReal_mul (pow_nonneg p.2.1 _)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_powersetCard, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

private lemma driverCount_or {d : ℕ} (g η : Fin d → Bool) :
    driverCount d (fun a => g a || η a) =
      driverCount d g + ((univ.filter fun a => g a = false).filter fun a => η a = true).card := by
  unfold driverCount
  have hdisj : Disjoint (univ.filter fun a => g a = true)
      ((univ.filter fun a => g a = false).filter fun a => η a = true) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    rw [h1] at h2
    cases h2.1
  rw [← card_union_of_disjoint hdisj]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_union, Bool.or_eq_true]
  cases g a <;> simp

private lemma map_errorClass_single_parent (P : Params) (g : Fin P.d → Bool)
    (hg : driverCount P.d g < P.k) (j : Fin (P.k + 1)) :
    Measure.map (errorClass P.d P.k)
      (Measure.map (fun η : Fin P.d → Bool => fun gene => g gene || η gene)
        (Measure.pi fun _ : Fin P.d =>
          bernoulliMeasure true false (⟨P.u, P.u_pos.le, P.u_lt_one.le⟩ : unitInterval))) {j} =
      ENNReal.ofReal (childClassProb P (errorClass P.d P.k g) j) := by
  classical
  set p_u : unitInterval := ⟨P.u, P.u_pos.le, P.u_lt_one.le⟩
  set S₀ : Finset (Fin P.d) := univ.filter fun a => g a = false
  have hS₀_card : S₀.card = P.d - driverCount P.d g := by
    have hdisj : Disjoint (univ.filter fun a => g a = true) S₀ := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [mem_filter, mem_univ, true_and, S₀] at h1 h2
      rw [h1] at h2; cases h2
    have hunion : (univ.filter fun a => g a = true) ∪ S₀ = univ := by
      ext a; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, S₀]
      cases g a <;> simp
    have hsum : driverCount P.d g + S₀.card = P.d := by
      unfold driverCount
      rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]
    omega
  have hi_val : (errorClass P.d P.k g : ℕ) = driverCount P.d g := by
    simp [errorClass, Nat.min_eq_right hg.le]
  rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton j)]
  set μ := Measure.pi fun _ : Fin P.d => bernoulliMeasure true false p_u
  have hpre : ((errorClass P.d P.k) ∘ fun η gene => g gene || η gene) ⁻¹' {j} =
      {η : Fin P.d → Bool |
        min P.k (driverCount P.d g + (S₀.filter fun a => η a = true).card) = j} := by
    ext η
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Fin.ext_iff, errorClass, driverCount_or]
    rfl
  rw [hpre]
  have hcard_le : ∀ η : Fin P.d → Bool, (S₀.filter fun a => η a = true).card ≤ S₀.card := fun η =>
    card_le_card (filter_subset _ S₀)
  have hunion : {η : Fin P.d → Bool |
        min P.k (driverCount P.d g + (S₀.filter fun a => η a = true).card) = j} =
      ⋃ r ∈ (Finset.range (S₀.card + 1)).filter
        (fun r => min P.k (driverCount P.d g + r) = j),
        {η : Fin P.d → Bool | (S₀.filter fun a => η a = true).card = r} := by
    ext η
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_range]
    constructor
    · intro h
      exact ⟨(S₀.filter fun a => η a = true).card, ⟨Nat.lt_succ_of_le (hcard_le η), h⟩, rfl⟩
    · rintro ⟨r, ⟨_, hr⟩, hcard⟩
      rwa [hcard]
  have hdisj : Set.PairwiseDisjoint
      (↑((Finset.range (S₀.card + 1)).filter
        (fun r => min P.k (driverCount P.d g + r) = j)) : Set ℕ)
      (fun r => {η : Fin P.d → Bool | (S₀.filter fun a => η a = true).card = r}) := by
    intro r₁ _ r₂ _ hne
    refine Set.disjoint_left.2 fun η h1 h2 => hne ?_
    simp only [Set.mem_ofPred_eq] at h1 h2
    exact h1.symm.trans h2
  rw [hunion, measure_biUnion_finset hdisj fun _ _ => MeasurableSet.of_discrete]
  dsimp only [μ]
  simp_rw [pi_bernoulli_card_filter_eq p_u S₀]
  rw [← ENNReal.ofReal_sum_of_nonneg fun r _ => by
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p_u.2.1 _))
      (pow_nonneg (sub_nonneg.2 p_u.2.2) _)]
  congr 1
  unfold childClassProb
  have hj_lt := j.isLt
  have hkd := P.k_le_d
  split_ifs with hjk hij
  · have hij' : driverCount P.d g ≤ (j : ℕ) := by
      simpa [Fin.le_iff_val_le_val, hi_val] using hij
    have hfilt : (Finset.range (S₀.card + 1)).filter
        (fun r => min P.k (driverCount P.d g + r) = (j : ℕ)) = {(j : ℕ) - driverCount P.d g} := by
      ext r
      simp only [mem_filter, mem_range, mem_singleton]
      omega
    rw [hfilt, Finset.sum_singleton, hS₀_card, hi_val]
    have he : P.d - driverCount P.d g - ((j : ℕ) - driverCount P.d g) = P.d - (j : ℕ) := by omega
    rw [he]
  · have hij' : ¬ driverCount P.d g ≤ (j : ℕ) := by
      simpa [Fin.le_iff_val_le_val, hi_val] using hij
    have hfilt : (Finset.range (S₀.card + 1)).filter
        (fun r => min P.k (driverCount P.d g + r) = (j : ℕ)) = ∅ := by
      ext r
      simp only [mem_filter, mem_range, notMem_empty, iff_false]
      omega
    rw [hfilt, Finset.sum_empty]
  · have hfilt : (Finset.range (S₀.card + 1)).filter
        (fun r => min P.k (driverCount P.d g + r) = (j : ℕ)) =
        Finset.Icc (P.k - driverCount P.d g) (P.d - driverCount P.d g) := by
      ext r
      simp only [mem_filter, mem_range, mem_Icc]
      omega
    rw [hfilt, reachTopProb, binomTail, hS₀_card, hi_val]

private lemma map_errorClass_genotypeOffspringLaw (P : Params) (n : ℕ)
    (z : Fin n → Fin P.d → Bool) (hn : 0 < n) (hz : ∀ a, driverCount P.d (z a) < P.k)
    (j : Fin (P.k + 1)) :
    Measure.map (errorClass P.d P.k) (genotypeOffspringLaw P n z) {j} =
      ENNReal.ofReal (classProb P (freq (genotypeClassCounts P.d P.k n z)) j) := by
  classical
  set c := genotypeClassCounts P.d P.k n z
  have hsum_c : ∑ i, c i = n := by
    simp only [c, genotypeClassCounts, histogram]
    rw [← Finset.card_biUnion (fun i _ i' _ hne => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2))]
    have hu : (Finset.univ : Finset (Fin (P.k + 1))).biUnion
        (fun i => univ.filter fun a : Fin n => errorClass P.d P.k (z a) = i) = univ := by
      ext a; simp
    rw [hu, card_univ, Fintype.card_fin]
  have hsum_c_ne : ∑ i, c i ≠ 0 := by omega
  have hsum_c_real : (∑ i, (c i : ℝ)) = (n : ℝ) := by exact_mod_cast hsum_c
  have hdenom : ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b) =
      (n : ℝ) * meanAbsoluteFitness P (freq c) := by
    have hgroup : ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b) =
        ∑ i : Fin (P.k + 1), (c i : ℝ) * (1 + P.s) ^ (i : ℕ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun b => errorClass P.d P.k (z b))
        (t := Finset.univ) (fun _ _ => mem_univ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hterm : ∀ b ∈ univ.filter (fun b : Fin n => errorClass P.d P.k (z b) = i),
          (1 + P.s) ^ driverCount P.d (z b) = (1 + P.s) ^ (i : ℕ) := by
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb
        have hval : driverCount P.d (z b) = (i : ℕ) := by
          rw [← hb]; simp [errorClass, Nat.min_eq_right (hz b).le]
        rw [hval]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      rfl
    rw [hgroup, meanAbsoluteFitness, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [freq, hsum_c_real]
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp [hn_ne]
  have hdenom_pos : 0 < ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b) := by
    rw [hdenom]
    have hmaf := one_le_meanAbsoluteFitness P (freq_nonneg c) (sum_freq hsum_c_ne)
    exact mul_pos (by exact_mod_cast hn) (lt_of_lt_of_le one_pos hmaf)
  unfold genotypeOffspringLaw
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton j),
    FunLike.coe_sum, Finset.sum_apply]
  have hterm : ∀ a : Fin n,
      (ENNReal.ofReal ((1 + P.s) ^ driverCount P.d (z a) /
          ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b)) •
        Measure.map (fun η : Fin P.d → Bool => fun gene => z a gene || η gene)
          (Measure.pi fun _ : Fin P.d =>
            bernoulliMeasure true false (⟨P.u, P.u_pos.le, P.u_lt_one.le⟩ : unitInterval)))
        (errorClass P.d P.k ⁻¹' {j}) =
      ENNReal.ofReal (((1 + P.s) ^ driverCount P.d (z a) /
          ∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b)) *
        childClassProb P (errorClass P.d P.k (z a)) j) := by
    intro a
    rw [smul_apply, smul_eq_mul,
      ← Measure.map_apply (measurable_of_countable _) (measurableSet_singleton j),
      map_errorClass_single_parent P (z a) (hz a) j,
      ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (by linarith [P.s_nonneg]) _) hdenom_pos.le)]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ =>
    mul_nonneg (div_nonneg (pow_nonneg (by linarith [P.s_nonneg]) _) hdenom_pos.le)
      (childClassProb_nonneg P _ _)]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun a => errorClass P.d P.k (z a))
    (t := Finset.univ) (fun _ _ => mem_univ _), classProb]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner : ∀ a ∈ univ.filter (fun a : Fin n => errorClass P.d P.k (z a) = i),
      (1 + P.s) ^ driverCount P.d (z a) / (∑ b : Fin n, (1 + P.s) ^ driverCount P.d (z b)) *
        childClassProb P (errorClass P.d P.k (z a)) j =
      (1 + P.s) ^ (i : ℕ) / ((n : ℝ) * meanAbsoluteFitness P (freq c)) *
        childClassProb P i j := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    have hval : driverCount P.d (z a) = (i : ℕ) := by
      rw [← ha]; simp [errorClass, Nat.min_eq_right (hz a).le]
    rw [hval, ha, hdenom]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  change (c i : ℝ) * ((1 + P.s) ^ (i : ℕ) / ((n : ℝ) * meanAbsoluteFitness P (freq c)) *
      childClassProb P i j) = _
  simp only [relFitness, freq, hsum_c_real]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hmaf_ne : meanAbsoluteFitness P (freq c) ≠ 0 :=
    (lt_of_lt_of_le one_pos
      (one_le_meanAbsoluteFitness P (freq_nonneg c) (sum_freq hsum_c_ne))).ne'
  field_simp [hn_ne, hmaf_ne]

private lemma card_histogram_eq (k : ℕ) : ∀ (m : ℕ) (m' : Fin (k + 1) → ℕ),
    ∑ j, m' j = m →
    ((univ.filter fun a : Fin m → Fin (k + 1) => histogram k m a = m').card : ℝ) =
      (m.factorial : ℝ) / ∏ j : Fin (k + 1), ((m' j).factorial : ℝ) := by
  intro m
  induction m with
  | zero =>
    intro m' hm'
    have hm'0 : m' = 0 := by
      ext j
      have := Finset.sum_eq_zero_iff.1 hm' j (mem_univ j)
      exact this
    subst hm'0
    have hfilt : (univ.filter fun a : Fin 0 → Fin (k + 1) => histogram k 0 a = 0) = univ := by
      ext a
      simp [histogram, funext_iff]
    rw [hfilt, card_univ, Fintype.card_fun, Fintype.card_fin]
    simp
  | succ m ih =>
    intro m' hm'
    -- Partition `a : Fin (m + 1) → Fin (k + 1)` by its last entry `j = a (Fin.last m)`
    have hpart :
        (univ.filter fun a : Fin (m + 1) → Fin (k + 1) => histogram k (m + 1) a = m').card =
        ∑ j : Fin (k + 1),
          (univ.filter fun a : Fin (m + 1) → Fin (k + 1) =>
            histogram k (m + 1) a = m' ∧ a (Fin.last m) = j).card := by
      rw [← card_biUnion (fun j₁ _ j₂ _ hne => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro a h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact hne (h1.2.symm.trans h2.2))]
      congr 1
      ext a
      simp
    have hterm : ∀ j : Fin (k + 1),
        ((univ.filter fun a : Fin (m + 1) → Fin (k + 1) =>
          histogram k (m + 1) a = m' ∧ a (Fin.last m) = j).card : ℝ) =
        (m' j : ℝ) * (m.factorial : ℝ) / ∏ l : Fin (k + 1), ((m' l).factorial : ℝ) := by
      intro j
      by_cases hmj : m' j = 0
      · have hempty : (univ.filter fun a : Fin (m + 1) → Fin (k + 1) =>
            histogram k (m + 1) a = m' ∧ a (Fin.last m) = j) = ∅ := by
          ext a
          simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          rintro ⟨hhist, hlast⟩
          have hpos : 0 < histogram k (m + 1) a j :=
            card_pos.2 ⟨Fin.last m, mem_filter.2 ⟨mem_univ _, hlast⟩⟩
          rw [hhist, hmj] at hpos
          exact Nat.lt_irrefl 0 hpos
        rw [hempty, card_empty, hmj]
        simp
      · set m'' : Fin (k + 1) → ℕ := Function.update m' j (m' j - 1)
        have hm''_sum : ∑ l, m'' l = m := by
          have h1 : ∑ l, m'' l + 1 = ∑ l, m' l := by
            rw [← Finset.add_sum_erase _ _ (mem_univ j),
              ← Finset.add_sum_erase _ _ (mem_univ j)]
            have hrest : ∑ l ∈ univ.erase j, m'' l = ∑ l ∈ univ.erase j, m' l :=
              Finset.sum_congr rfl fun l hl => Function.update_of_ne (mem_erase.1 hl).1 _ _
            rw [hrest]
            simp only [m'', Function.update_self]
            omega
          omega
        have hbij : (univ.filter fun a : Fin (m + 1) → Fin (k + 1) =>
              histogram k (m + 1) a = m' ∧ a (Fin.last m) = j).card =
            (univ.filter fun a : Fin m → Fin (k + 1) => histogram k m a = m'').card := by
          refine Finset.card_bij (fun a _ => fun r : Fin m => a r.castSucc) ?_ ?_ ?_
          · intro a ha
            simp only [mem_filter, mem_univ, true_and] at ha ⊢
            rcases ha with ⟨hhist, hlast⟩
            ext l
            have hcard_split :
                histogram k (m + 1) a l =
                  histogram k m (fun r : Fin m => a r.castSucc) l +
                    if a (Fin.last m) = l then 1 else 0 := by
              simp only [histogram, Finset.card_filter, Fin.sum_univ_castSucc]
            rw [hhist, hlast] at hcard_split
            by_cases hlj : l = j
            · subst hlj
              simp only [↓reduceIte, m'', Function.update_self] at hcard_split ⊢
              omega
            · have hne : j ≠ l := Ne.symm hlj
              simp only [hne, ↓reduceIte, add_zero, m'', Function.update_of_ne hlj] at hcard_split ⊢
              exact hcard_split.symm
          · intro a₁ ha₁ a₂ ha₂ heq
            simp only [mem_filter, mem_univ, true_and] at ha₁ ha₂
            funext r
            refine Fin.lastCases ?_ (fun i => congrFun heq i) r
            exact ha₁.2.trans ha₂.2.symm
          · intro a ha
            simp only [mem_filter, mem_univ, true_and] at ha
            refine ⟨Fin.snoc a j, ?_, by funext r; simp⟩
            simp only [mem_filter, mem_univ, true_and, Fin.snoc_last, and_true]
            ext l
            have hcard_split :
                histogram k (m + 1) (Fin.snoc a j) l =
                  histogram k m a l + if j = l then 1 else 0 := by
              simp only [histogram, Finset.card_filter, Fin.sum_univ_castSucc,
                Fin.snoc_castSucc, Fin.snoc_last]
            rw [hcard_split, ha]
            by_cases hlj : l = j
            · subst hlj
              simp only [↓reduceIte, m'', Function.update_self]
              omega
            · have hne : j ≠ l := Ne.symm hlj
              simp only [hne, ↓reduceIte, add_zero, m'', Function.update_of_ne hlj]
        rw [hbij, ih m'' hm''_sum]
        have hprod_rel : ∏ l : Fin (k + 1), ((m' l).factorial : ℝ) =
            (m' j : ℝ) * ∏ l : Fin (k + 1), ((m'' l).factorial : ℝ) := by
          rw [← Finset.mul_prod_erase _ _ (mem_univ j),
            ← Finset.mul_prod_erase _ _ (mem_univ j)]
          have hrest : ∏ l ∈ univ.erase j, ((m'' l).factorial : ℝ) =
              ∏ l ∈ univ.erase j, ((m' l).factorial : ℝ) :=
            Finset.prod_congr rfl fun l hl => by
              simp only [m'', Function.update_of_ne (mem_erase.1 hl).1]
          rw [hrest]
          simp only [m'', Function.update_self]
          have hfac : ((m' j).factorial : ℝ) = (m' j : ℝ) * ((m' j - 1).factorial : ℝ) := by
            have h1 : m' j = (m' j - 1) + 1 := by omega
            have h1r : ((m' j - 1 : ℕ) : ℝ) + 1 = (m' j : ℝ) := by exact_mod_cast h1.symm
            conv_lhs => rw [h1, Nat.factorial_succ]
            push_cast
            rw [h1r]
          rw [hfac, mul_assoc]
        have hprod_pos : (0 : ℝ) < ∏ l : Fin (k + 1), ((m'' l).factorial : ℝ) :=
          Finset.prod_pos fun l _ => by exact_mod_cast Nat.factorial_pos (m'' l)
        have hmj_pos : (0 : ℝ) < (m' j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hmj
        rw [hprod_rel]
        field_simp [hprod_pos.ne', hmj_pos.ne']
    rw [hpart, Nat.cast_sum, Finset.sum_congr rfl fun j _ => hterm j,
      ← Finset.sum_div, ← Finset.sum_mul, show (∑ j : Fin (k + 1), (m' j : ℝ)) = ((m + 1 : ℕ) : ℝ)
        from by exact_mod_cast hm', Nat.factorial_succ]
    push_cast
    ring

/-- **Reduction of the binary-genotype model to error classes.** Let `n > 0` binary genotypes
`z a` each have fewer than `k` mutated drivers. Then the class counts of `m > 0` independent
offspring, each drawn from `genotypeOffspringLaw P n z`, have the law of the next generation of
`m` cells of the error-class model, `nextGenLaw P m` of the class counts of `z`.

Source: N. Beerenwinkel, T. Antal, D. Dingli, A. Traulsen, K. W. Kinzler, V. E. Velculescu,
B. Vogelstein and M. A. Nowak, "Genetic progression and the waiting time to cancer", PLoS
Computational Biology 3(11) (2007), e225, Methods, "Wright-Fisher process",
https://doi.org/10.1371/journal.pcbi.0030225. -/
public theorem genotypeClassCounts_offspring (P : Params) (n m : ℕ)
    (z : Fin n → Fin P.d → Bool) (hn : 0 < n) (hm : 0 < m)
    (hz : ∀ a, driverCount P.d (z a) < P.k) :
    Measure.map (genotypeClassCounts P.d P.k m)
        (Measure.pi fun _ : Fin m => genotypeOffspringLaw P n z) =
      (nextGenLaw P m (genotypeClassCounts P.d P.k n z)).toMeasure := by
  classical
  have _ := hm
  set c := genotypeClassCounts P.d P.k n z
  set θ := classProb P (freq c)
  have hsum_c : ∑ i, c i = n := by
    simp only [c, genotypeClassCounts, histogram]
    rw [← Finset.card_biUnion (fun i _ i' _ hne => by
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2))]
    have hu : (Finset.univ : Finset (Fin (P.k + 1))).biUnion
        (fun i => univ.filter fun a : Fin n => errorClass P.d P.k (z a) = i) = univ := by
      ext a; simp
    rw [hu, card_univ, Fintype.card_fin]
  have hsum_c_ne : ∑ i, c i ≠ 0 := by omega
  set ν := Measure.map (errorClass P.d P.k) (genotypeOffspringLaw P n z)
  have hν_sing : ∀ j : Fin (P.k + 1), ν {j} = ENNReal.ofReal (θ j) :=
    fun j => map_errorClass_genotypeOffspringLaw P n z hn hz j
  have hθ_nn : ∀ j, 0 ≤ θ j := classProb_nonneg P (freq_nonneg c)
  have hν_univ : ν Set.univ = 1 := by
    have hu : (⋃ j ∈ (Finset.univ : Finset (Fin (P.k + 1))), ({j} : Set (Fin (P.k + 1)))) =
        Set.univ := by ext j; simp
    rw [← hu, measure_biUnion_finset (fun i _ j _ hne => Set.disjoint_singleton.2 hne)
      (fun _ _ => measurableSet_singleton _)]
    simp_rw [hν_sing]
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hθ_nn j,
      sum_classProb_freq P hsum_c_ne, ENNReal.ofReal_one]
  have : IsFiniteMeasure (genotypeOffspringLaw P n z) := (isFiniteMeasure_iff _).2 <| by
    have htot : genotypeOffspringLaw P n z Set.univ = 1 := by
      simpa [ν, Measure.map_apply (measurable_of_countable _) MeasurableSet.univ] using hν_univ
    rw [htot]
    exact ENNReal.one_lt_top
  have : IsFiniteMeasure ν := (isFiniteMeasure_iff _).2 <| by
    rw [hν_univ]
    exact ENNReal.one_lt_top
  -- Push forward coordinatewise to `Measure.pi (fun _ : Fin m => ν)`
  have hpush : Measure.map (genotypeClassCounts P.d P.k m)
      (Measure.pi fun _ : Fin m => genotypeOffspringLaw P n z) =
      Measure.map (histogram P.k m) (Measure.pi fun _ : Fin m => ν) := by
    have hcomp : genotypeClassCounts P.d P.k m =
        (histogram P.k m) ∘
          (fun z' : Fin m → Fin P.d → Bool => fun r => errorClass P.d P.k (z' r)) :=
      rfl
    rw [hcomp, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    congr 1
    exact Measure.pi_map_pi fun _ => (measurable_of_countable _).aemeasurable
  rw [hpush]
  -- Two measures on the countable discrete type `Fin (P.k + 1) → ℕ` agree iff they match on `{m'}`
  refine Measure.ext_of_singleton fun m' => ?_
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton m'),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m'),
    nextGenLaw_apply P m hsum_c_ne m']
  by_cases hsum : ∑ j, m' j = m
  · have hpre : histogram P.k m ⁻¹' {m'} =
        ⋃ a ∈ univ.filter (fun a : Fin m → Fin (P.k + 1) => histogram P.k m a = m'), {a} := by
      ext a; simp
    rw [hpre, measure_biUnion_finset
        (fun a₁ _ a₂ _ hne => Set.disjoint_singleton.2 hne)
        (fun _ _ => measurableSet_singleton _)]
    have hterm : ∀ a ∈ univ.filter (fun a : Fin m → Fin (P.k + 1) => histogram P.k m a = m'),
        (Measure.pi fun _ : Fin m => ν) {a} =
          ENNReal.ofReal (∏ j : Fin (P.k + 1), θ j ^ m' j) := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      have hsing_pi : ({a} : Set (Fin m → Fin (P.k + 1))) = Set.univ.pi fun r => {a r} := by
        ext f; simp [funext_iff]
      rw [hsing_pi, Measure.pi_pi]
      simp_rw [hν_sing]
      rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => hθ_nn _]
      congr 1
      rw [← Finset.prod_fiberwise_of_maps_to (g := a) (t := Finset.univ) (fun _ _ => mem_univ _)]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hconst : ∏ r ∈ univ.filter (fun r => a r = j), θ (a r) =
          ∏ _r ∈ univ.filter (fun r => a r = j), θ j :=
        Finset.prod_congr rfl fun r hr => by
          simp only [mem_filter, mem_univ, true_and] at hr
          rw [hr]
      rw [hconst, Finset.prod_const, ← ha]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, card_histogram_eq P.k m m' hsum,
      ← ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)),
      multinomialReal_eq_factorial_div hsum]
  · have hempty : histogram P.k m ⁻¹' {m'} = ∅ := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro ha
      apply hsum
      rw [← ha]
      simp only [histogram]
      rw [← Finset.card_biUnion (fun i _ j _ hne => by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro r h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2))]
      have hu : (Finset.univ : Finset (Fin (P.k + 1))).biUnion
          (fun j => univ.filter fun r : Fin m => a r = j) = univ := by
        ext r; simp
      rw [hu, card_univ, Fintype.card_fin]
    rw [hempty, measure_empty, multinomialReal_of_sum_ne hsum, ENNReal.ofReal_zero]

end WantedExt.Biology.DriverAccumulationWrightFisherWanted
