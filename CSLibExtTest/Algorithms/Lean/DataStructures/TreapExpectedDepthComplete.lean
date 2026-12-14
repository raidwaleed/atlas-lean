/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.TreapExpectedDepthComplete
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Tests for `CSLibExt.Algorithms.Lean.DataStructures.TreapExpectedDepthComplete`

Focused nonzero positive test for `key_tree_law_and_expected_depth` on $n = 2$ keys with i.i.d.
$\mathrm{Uniform}([0, 1])$ priorities (expected edge depth $H_1 + H_2 - 2 = \frac{1}{2} > 0$), plus
a negative boundary test showing that dropping `NoAtoms ν` breaks the expected depth formula.
-/

set_option autoImplicit false

@[expose] public section

open scoped ENNReal

namespace CSLibExtTest.Algorithms.Lean.DataStructures.TreapExpectedDepthComplete

open Cslib.Algorithms.Lean
open Cslib.Algorithms.Lean.Treap
open MeasureTheory ProbabilityTheory Set

/-- Positive nonzero test: for $n = 2$ keys $(0, 1)$ and i.i.d. Lebesgue-uniform priorities on
$[0, 1]$, `key_tree_law_and_expected_depth` yields exact key-tree law agreement and nonzero
expected edge depth $H_1 + H_2 - 2 = \frac{1}{2}$ in both models. -/
theorem test_key_tree_law_and_expected_depth_positive :
    let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let μ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 => ν)
    let keys : Fin 2 → ℕ := fun i => i.val
    let trees : (Fin 2 → ℝ) → Tree ℕ Unit := fun ω =>
      if ω 0 < ω 1 then
        .node .empty 0 () 0 (.node .empty 1 () 1 .empty)
      else
        .node (.node .empty 0 () 1 .empty) 1 () 0 .empty
    (∀ tree : BinaryTree ℕ,
      μ {ω | Tree.keyTree (trees ω) = tree} =
        ((TimeM.uniformPermutation (List.ofFn keys)).map
          BinarySearchTree.fromList) tree) ∧
    (∫⁻ ω, (edgeDepth (keys 0) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) = ENNReal.ofReal (1 / 2) ∧
    TimeM.expectedTime
      (fun xs => ({ ret := (), time := edgeDepth (keys 0) (BinarySearchTree.fromList xs) }
        : TimeM ℕ Unit))
      (TimeM.uniformPermutation (List.ofFn keys)) = ENNReal.ofReal (1 / 2) := by
  intro ν μ keys trees
  have : IsProbabilityMeasure ν := ⟨by
    simp [ν, Real.volume_Icc]⟩
  have : NoAtoms ν := by
    refine NoAtoms.mk' fun s hs hpos => ?_
    let f : ℝ → ℝ := fun x => (ν (s ∩ Iic x)).toReal
    have hdiff : ∀ a b : ℝ, a ≤ b → f b - f a ≤ b - a ∧ 0 ≤ f b - f a := fun a b hab => by
      have hunion : s ∩ Iic b = (s ∩ Iic a) ∪ (s ∩ Ioc a b) := by
        ext y; simp only [mem_inter_iff, mem_union, mem_Iic, mem_Ioc]; constructor
        · rintro ⟨hys, hyb⟩
          rcases le_or_gt y a with hya | hya
          · exact Or.inl ⟨hys, hya⟩
          · exact Or.inr ⟨hys, hya, hyb⟩
        · rintro (⟨hys, hya⟩ | ⟨hys, _, hyb⟩)
          · exact ⟨hys, hya.trans hab⟩
          · exact ⟨hys, hyb⟩
      have hdisj : Disjoint (s ∩ Iic a) (s ∩ Ioc a b) := by
        rw [disjoint_left]; intro y hy1 hy2; exact not_lt.mpr hy1.2 hy2.2.1
      have hadd : ν (s ∩ Iic b) = ν (s ∩ Iic a) + ν (s ∩ Ioc a b) := by
        rw [hunion, measure_union hdisj (hs.inter measurableSet_Ioc)]
      have hfin_a : ν (s ∩ Iic a) ≠ ⊤ := measure_ne_top ν _
      have hfin_ab : ν (s ∩ Ioc a b) ≠ ⊤ := measure_ne_top ν _
      have hle_ab : ν (s ∩ Ioc a b) ≤ ENNReal.ofReal (b - a) := by
        calc ν (s ∩ Ioc a b) ≤ ν (Ioc a b) := measure_mono inter_subset_right
          _ ≤ volume (Ioc a b) := Measure.restrict_le_self _
          _ = ENNReal.ofReal (b - a) := Real.volume_Ioc
      have htoReal : f b = f a + (ν (s ∩ Ioc a b)).toReal := by
        dsimp only [f]; rw [hadd, ENNReal.toReal_add hfin_a hfin_ab]
      have hbound : (ν (s ∩ Ioc a b)).toReal ≤ b - a := by
        calc (ν (s ∩ Ioc a b)).toReal ≤ (ENNReal.ofReal (b - a)).toReal :=
              ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_ab
          _ = b - a := ENNReal.toReal_ofReal (sub_nonneg.mpr hab)
      exact ⟨by linarith, by linarith [ENNReal.toReal_nonneg (a := ν (s ∩ Ioc a b))]⟩
    have hf_cont : Continuous f := by
      refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
      rcases le_total x y with hxy | hyx
      · obtain ⟨h1, h2⟩ := hdiff x y hxy
        rw [abs_sub_comm, abs_of_nonneg h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
        exact h1
      · obtain ⟨h1, h2⟩ := hdiff y x hyx
        rw [abs_of_nonneg h2, abs_of_nonneg (sub_nonneg.mpr hyx)]
        exact h1
    have hf0 : f 0 = 0 := by
      have h0 : ν (s ∩ Iic 0) = 0 := by
        have hsub : (s ∩ Iic (0 : ℝ)) ∩ Icc 0 1 ⊆ {0} := fun y hy =>
          mem_singleton_iff.mpr (le_antisymm hy.1.2 hy.2.1)
        rw [Measure.restrict_apply (hs.inter measurableSet_Iic)]
        exact measure_mono_null hsub Real.volume_singleton
      simp [f, h0]
    have hf1 : f 1 = (ν s).toReal := by
      have h1 : ν (s ∩ Iic 1) = ν s := by
        rw [Measure.restrict_apply (hs.inter measurableSet_Iic), Measure.restrict_apply hs]
        congr 1; ext y; simp only [mem_inter_iff, mem_Iic, mem_Icc]; tauto
      simp [f, h1]
    have hpos_real : 0 < (ν s).toReal := ENNReal.toReal_pos (ne_of_gt hpos) (measure_ne_top ν s)
    have hmem : (ν s).toReal / 2 ∈ Icc (f 0) (f 1) := by
      rw [hf0, hf1]; constructor <;> linarith
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
      hf_cont.continuousOn hmem
    refine ⟨s ∩ Iic x, inter_subset_left, ?_, ?_⟩
    · by_contra hzero
      have h0 : ν (s ∩ Iic x) = 0 := le_antisymm (not_lt.mp hzero) zero_le
      have : f x = 0 := by simp [f, h0]
      linarith
    · refine (ENNReal.toReal_lt_toReal (measure_ne_top ν _) (measure_ne_top ν _)).mp ?_
      change f x < (ν s).toReal
      linarith
  have : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  have hkeys : StrictMono keys := fun a b hab => hab
  have hMeas : ∀ i : Fin 2, Measurable (fun ω : Fin 2 → ℝ => ω i) := fun i =>
    measurable_pi_apply i
  have hLaw : ∀ i : Fin 2, Measure.map (fun ω : Fin 2 → ℝ => ω i) μ = ν := fun i =>
    (measurePreserving_eval (fun _ : Fin 2 => ν) i).map_eq
  have hIndep : iIndepFun (fun i (ω : Fin 2 → ℝ) => ω i) μ :=
    iIndepFun_pi (fun _ => aemeasurable_id)
  have hValid : ∀ᵐ ω ∂μ, Tree.Valid (trees ω) := by
    refine Filter.Eventually.of_forall fun ω => ?_
    dsimp only [trees]
    split_ifs <;>
      exact ⟨by simp [Tree.Ordered, Tree.AllNodes], by simp [Tree.HeapOrdered, Tree.AllNodes]⟩
  have hne_ae : ∀ᵐ ω : Fin 2 → ℝ ∂μ, ω 0 ≠ ω 1 := by
    rw [Filter.Eventually, mem_ae_iff]
    have heq : {ω : Fin 2 → ℝ | ω 0 ≠ ω 1}ᶜ =
        (fun ω : Fin 2 → ℝ => (ω 0, ω 1)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by
      ext ω; simp
    rw [heq]
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} := isClosed_diagonal.measurableSet
    have hind : IndepFun (fun ω : Fin 2 → ℝ => ω 0) (fun ω : Fin 2 → ℝ => ω 1) μ :=
      hIndep.indepFun (by decide)
    have hmap : Measure.map (fun ω : Fin 2 → ℝ => (ω 0, ω 1)) μ = ν.prod ν := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map
        (hMeas 0).aemeasurable (hMeas 1).aemeasurable).mp hind, hLaw 0, hLaw 1]
    rw [← Measure.map_apply ((hMeas 0).prodMk (hMeas 1)) hdiag, hmap, Measure.prod_apply hdiag]
    simp
  have hEntries : ∀ᵐ ω ∂μ, ∀ (key : ℕ) (priority : ℕ),
      Tree.MemNode key () priority (trees ω) ↔
        ∃ i : Fin 2, key = keys i ∧ priority = priorityRank (fun j => ω j) i := by
    filter_upwards [hne_ae] with ω hne key pr
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hr0 : priorityRank ω 0 = 0 := by
        unfold priorityRank
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; fin_cases j <;> simp [hlt.le]
      have hr1 : priorityRank ω 1 = 1 := by
        unfold priorityRank
        have hfilt : (Finset.univ.filter fun j : Fin 2 => ω j < ω 1) = {0} := by
          ext j; fin_cases j <;> simp [hlt]
        rw [hfilt]; rfl
      simp only [trees, hlt, ↓reduceIte, Tree.MemNode, false_or, or_false, Fin.exists_fin_two,
        keys, Fin.val_zero, Fin.val_one, hr0, hr1, true_and]
    · have hnot : ¬ ω 0 < ω 1 := not_lt.mpr hgt.le
      have hr0 : priorityRank ω 0 = 1 := by
        unfold priorityRank
        have hfilt : (Finset.univ.filter fun j : Fin 2 => ω j < ω 0) = {1} := by
          ext j; fin_cases j <;> simp [hgt]
        rw [hfilt]; rfl
      have hr1 : priorityRank ω 1 = 0 := by
        unfold priorityRank
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; fin_cases j <;> simp [hgt.le]
      simp only [trees, hnot, ↓reduceIte, Tree.MemNode, false_or, or_false, Fin.exists_fin_two,
        keys, Fin.val_zero, Fin.val_one, hr0, hr1, true_and]
  have hmain := key_tree_law_and_expected_depth 2 (by omega) keys hkeys μ ν
    (fun i ω => ω i) hMeas hLaw hIndep trees hValid hEntries
  have hharm : ((harmonic (0 + 1) + harmonic (2 - 0) - 2 : ℚ) : ℝ) = 1 / 2 := by
    have h1 : harmonic 1 = 1 := by simp [harmonic]
    have h2 : harmonic 2 = 3 / 2 := by
      rw [harmonic_succ, h1]; norm_num
    rw [show 0 + 1 = 1 from rfl, show 2 - 0 = 2 from rfl, h1, h2]
    norm_num
  have hk0 := hmain.2 0
  rw [Fin.val_zero, hharm] at hk0
  exact ⟨hmain.1, hk0.1, hk0.2⟩

/-- Negative boundary test: dropping `NoAtoms ν` (using the atomic Dirac law `ν = dirac 0` on
`Ω = Unit` with $n = 2$ keys) makes every priority rank equal to `0`, allowing a valid deterministic
treap whose key `0` has expected edge depth `0 ≠ 1 / 2 = H₁ + H₂ - 2`. -/
theorem test_boundary_atomic_law_breaks_expected_depth :
    let ν : Measure ℝ := Measure.dirac 0
    let μ : Measure Unit := Measure.dirac ()
    let keys : Fin 2 → ℕ := fun i => i.val
    let priorities : Fin 2 → Unit → ℝ := fun _ _ => 0
    let trees : Unit → Tree ℕ Unit := fun _ =>
      .node .empty 0 () 0 (.node .empty 1 () 0 .empty)
    (∀ i, Measurable (priorities i)) ∧
    (∀ i, Measure.map (priorities i) μ = ν) ∧
    iIndepFun priorities μ ∧
    (∀ᵐ ω ∂μ, Tree.Valid (trees ω)) ∧
    (∀ᵐ ω ∂μ, ∀ (key : ℕ) (priority : ℕ),
      Tree.MemNode key () priority (trees ω) ↔
        ∃ i : Fin 2, key = keys i ∧
          priority = priorityRank (fun j => priorities j ω) i) ∧
    (∫⁻ ω, (edgeDepth (keys 0) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) ≠
      ENNReal.ofReal ((harmonic (0 + 1) + harmonic (2 - 0) - 2 : ℚ) : ℝ) := by
  intro ν μ keys priorities trees
  have hMeas : ∀ i, Measurable (priorities i) := fun _ => measurable_const
  have hLaw : ∀ i, Measure.map (priorities i) μ = ν := fun _ => by
    ext s hs
    simp [μ, ν, priorities, Measure.dirac_apply' _ hs]
  have hIndep : iIndepFun priorities μ := by
    classical
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hdir : ∀ A : Set Unit, MeasurableSet A → μ A = if () ∈ A then 1 else 0 := fun A hA => by
      simp [μ, Measure.dirac_apply' _ hA, Set.indicator_apply]
    rw [hdir _ (Finset.measurableSet_biInter S fun i hi => measurable_const (hsets i hi))]
    have hprod : ∏ i ∈ S, μ (priorities i ⁻¹' sets i) =
        ∏ i ∈ S, (if (0 : ℝ) ∈ sets i then (1 : ℝ≥0∞) else 0) :=
      Finset.prod_congr rfl fun i hi => by
        rw [hdir _ (measurable_const (hsets i hi))]; rfl
    rw [hprod]
    split_ifs with h
    · have hall : ∀ i ∈ S, (0 : ℝ) ∈ sets i := by simpa [priorities] using h
      symm
      exact Finset.prod_eq_one fun i hi => by simp [hall i hi]
    · have hall : ¬ ∀ i ∈ S, (0 : ℝ) ∈ sets i := fun h' => h (by simpa [priorities] using h')
      push Not at hall
      obtain ⟨i, hiS, hi0⟩ := hall
      symm
      exact Finset.prod_eq_zero hiS (by simp [hi0])
  have hValid : ∀ᵐ ω ∂μ, Tree.Valid (trees ω) :=
    Filter.Eventually.of_forall fun _ =>
      ⟨by simp [trees, Tree.Ordered, Tree.AllNodes],
       by simp [trees, Tree.HeapOrdered, Tree.AllNodes]⟩
  have hEntries : ∀ᵐ ω ∂μ, ∀ (key : ℕ) (priority : ℕ),
      Tree.MemNode key () priority (trees ω) ↔
        ∃ i : Fin 2, key = keys i ∧
          priority = priorityRank (fun j => priorities j ω) i := by
    refine Filter.Eventually.of_forall fun _ key pr => ?_
    have hr : ∀ i : Fin 2, priorityRank (fun _ : Fin 2 => (0 : ℝ)) i = 0 := fun i => by
      unfold priorityRank
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _; simp
    simp only [trees, priorities, hr, Tree.MemNode, false_or, or_false, Fin.exists_fin_two,
      keys, Fin.val_zero, Fin.val_one, true_and]
  have hne : (∫⁻ ω, (edgeDepth (keys 0) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) ≠
      ENNReal.ofReal ((harmonic (0 + 1) + harmonic (2 - 0) - 2 : ℚ) : ℝ) := by
    have hL : (∫⁻ ω, (edgeDepth (keys 0) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) = 0 := by
      simp [μ, trees, keys, Tree.keyTree, edgeDepth]
    have hR : ((harmonic (0 + 1) + harmonic (2 - 0) - 2 : ℚ) : ℝ) = 1 / 2 := by
      have h1 : harmonic 1 = 1 := by simp [harmonic]
      have h2 : harmonic 2 = 3 / 2 := by rw [harmonic_succ, h1]; norm_num
      rw [show 0 + 1 = 1 from rfl, show 2 - 0 = 2 from rfl, h1, h2]
      norm_num
    rw [hL, hR]
    intro heq
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact ne_of_lt hpos heq
  exact ⟨hMeas, hLaw, hIndep, hValid, hEntries, hne⟩

end CSLibExtTest.Algorithms.Lean.DataStructures.TreapExpectedDepthComplete
