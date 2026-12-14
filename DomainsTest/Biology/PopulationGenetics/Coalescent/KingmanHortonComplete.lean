/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.KingmanHortonComplete
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for `KingmanHortonComplete`

Positive nonzero tests for `kingman_whiteNoise_shape_law` and `kingman_rootHorton` (plus the
resulting Corollary 17 via `whiteNoise_rootHorton_of_kingman`), together with a negative boundary
test showing `SameShapeLaw` genuinely fails at $n = 3$ when `[NoAtoms μ]` is dropped
($\mu = \delta_0$).
-/

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.KingmanHortonComplete

open Domains.Biology.PopulationGenetics.Coalescent.KingmanHorton
open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Combinatorics.Horton
open WantedExt.Biology.PopulationGenetics.Coalescent.KingmanHortonWanted
open Cslib.Algorithms.Lean MeasureTheory

/-- Uniform probability measure on $[0, 1]$, which is atomless. -/
private noncomputable def unif01 : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private instance : IsProbabilityMeasure unif01 := by
  refine ⟨?_⟩
  simp [unif01, Real.volume_Icc]

private instance : NoAtoms unif01 := by
  refine NoAtoms.mk' fun s hs hpos => ?_
  let f : ℝ → ℝ := fun x => (unif01 (s ∩ Set.Iic x)).toReal
  have hfin : ∀ t : Set ℝ, unif01 t ≠ ⊤ := fun t => measure_ne_top unif01 t
  have hlip : ∀ a b : ℝ, a ≤ b → |f b - f a| ≤ b - a := by
    intro a b hab
    have hsub : s ∩ Set.Iic a ⊆ s ∩ Set.Iic b :=
      Set.inter_subset_inter_right s (Set.Iic_subset_Iic.mpr hab)
    have hmono : f a ≤ f b := ENNReal.toReal_mono (hfin _) (measure_mono hsub)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    have hdiff : s ∩ Set.Iic b ⊆ (s ∩ Set.Iic a) ∪ Set.Ioc a b := by
      intro x hx
      by_cases hxa : x ≤ a
      · exact Or.inl ⟨hx.1, hxa⟩
      · exact Or.inr ⟨lt_of_not_ge hxa, hx.2⟩
    have hle : unif01 (s ∩ Set.Iic b) ≤ unif01 (s ∩ Set.Iic a) + unif01 (Set.Ioc a b) :=
      (measure_mono hdiff).trans (measure_union_le _ _)
    have hle_r : f b ≤ f a + (unif01 (Set.Ioc a b)).toReal := by
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin _, hfin _⟩) hle
      rwa [ENNReal.toReal_add (hfin _) (hfin _)] at this
    have hvol : (unif01 (Set.Ioc a b)).toReal ≤ b - a := by
      have h1 : unif01 (Set.Ioc a b) ≤ volume (Set.Ioc a b) := Measure.restrict_le_self _
      have h2 := ENNReal.toReal_mono (by simp [Real.volume_Ioc]) h1
      simp only [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at h2
      exact h2
    linarith
  have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]
    intro x _ ε hε
    refine ⟨ε, hε, fun y _ hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    rcases le_total x y with hle | hle
    · exact (hlip x y hle).trans_lt (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hxy)
    · rw [abs_sub_comm]
      exact (hlip y x hle).trans_lt
        (by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hxy; exact hxy)
  have hf0 : f 0 = 0 := by
    have h0 : unif01 (s ∩ Set.Iic 0) ≤ volume ({0} : Set ℝ) := by
      calc unif01 (s ∩ Set.Iic 0)
          = volume ((s ∩ Set.Iic 0) ∩ Set.Icc 0 1) :=
            Measure.restrict_apply (hs.inter measurableSet_Iic)
        _ ≤ volume ({0} : Set ℝ) := measure_mono fun x hx =>
            Set.mem_singleton_iff.mpr (le_antisymm hx.1.2 hx.2.1)
    have hzero : unif01 (s ∩ Set.Iic 0) = 0 := le_antisymm (h0.trans (by simp)) bot_le
    simp [f, hzero]
  have hf1 : f 1 = (unif01 s).toReal := by
    have h1 : unif01 (s ∩ Set.Iic 1) = unif01 s := by
      rw [unif01, Measure.restrict_apply (hs.inter measurableSet_Iic), Measure.restrict_apply hs]
      congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
      exact ⟨fun ⟨⟨hxs, _⟩, hx⟩ => ⟨hxs, hx⟩, fun ⟨hxs, hx⟩ => ⟨⟨hxs, hx.2⟩, hx⟩⟩
    simp [f, h1]
  have hs_pos : 0 < (unif01 s).toReal := ENNReal.toReal_pos hpos.ne' (hfin s)
  have hmem : (unif01 s).toReal / 2 ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0, hf1]; exact ⟨by linarith, by linarith⟩
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  refine ⟨s ∩ Set.Iic c, Set.inter_subset_left, ?_, ?_⟩
  · by_contra h0
    have hzeq : unif01 (s ∩ Set.Iic c) = 0 := le_antisymm (not_lt.mp h0) bot_le
    have : f c = 0 := by simp [f, hzeq]
    linarith
  · rw [← ENNReal.toReal_lt_toReal (hfin _) (hfin _)]
    change f c < (unif01 s).toReal
    linarith

/-- Positive test: `kingman_whiteNoise_shape_law` holds for `unif01` at $n = 1, 2, 3$. -/
example : SameShapeLaw unif01 1 ∧ SameShapeLaw unif01 2 ∧ SameShapeLaw unif01 3 :=
  ⟨kingman_whiteNoise_shape_law unif01 1,
   kingman_whiteNoise_shape_law unif01 2,
   kingman_whiteNoise_shape_law unif01 3⟩

/-- Positive test: `kingman_rootHorton` yields positive constants $c_j$, the triangular ODE
densities $g_j$ with $g_1(0) = 1$, $g_2(0) = 0$, ratio bounds $c_1 / c_2 \in [2, 4]$, and a
root-Horton exponent $R \in [2, 4]$. -/
example :
    ∃ (c : ℕ → ℝ) (g : ℕ → ℝ → ℝ) (R : ℝ),
      0 < c 1 ∧ g 1 0 = 1 ∧ g 2 0 = 0 ∧
      c 1 / c 2 ∈ Set.Icc 2 4 ∧ R ∈ Set.Icc 2 4 ∧ RootLaw c R := by
  obtain ⟨c, g, R, hconc, hg1, hg2, _, _, hrat, hR, hlaw⟩ := kingman_rootHorton
  refine ⟨c, g, R, (hconc 1 Nat.one_pos).1, ?_, hg2 2 le_rfl, hrat 1 Nat.one_pos, hR, hlaw⟩
  have h1 := hg1 0 (Set.mem_Ici.mpr le_rfl)
  norm_num at h1
  exact h1

/-- Positive test: combining `kingman_whiteNoise_shape_law` and `kingman_rootHorton` with
`whiteNoise_rootHorton_of_kingman` establishes Corollary 17 for `unif01`. -/
example :
    ∃ (c : ℕ → ℝ) (R : ℝ),
      (∀ j, 0 < j →
        Concentrates (fun n => Measure.pi fun _ : Fin n => unif01)
          (fun _ w => noiseFraction j w) (c (j + 1) / c 2)) ∧
      R ∈ Set.Icc 2 4 ∧ RootLaw (fun j => c (j + 1) / c 2) R := by
  obtain ⟨c, _, R, hconc, _, _, _, _, _, hR, hlaw⟩ := kingman_rootHorton
  obtain ⟨hwn, hpr⟩ := whiteNoise_rootHorton_of_kingman (kingman_whiteNoise_shape_law unif01)
    (fun j hj => (hconc j hj).1) (fun j hj => (hconc j hj).2) hlaw
  exact ⟨c, R, hwn, hR, hpr⟩

/-- The balanced 4-leaf tree shape `((•, •), (•, •))`. -/
private def balanced4 : Shape :=
  fork (fork leaf leaf) (fork leaf leaf)

/-- The caterpillar 4-leaf tree shape `(•, (•, (•, •)))`. -/
private def caterpillar4 : Shape :=
  fork leaf (fork leaf (fork leaf leaf))

/-- Helper invariant distinguishing `balanced4` from `caterpillar4`: the minimum depth of a leaf. -/
private def minLeafDepthDrawing : PlaneTree Unit → ℕ
  | .leaf _ => 0
  | .node l r => min (minLeafDepthDrawing l) (minLeafDepthDrawing r) + 1

private lemma minLeafDepthDrawing_swap {s t : PlaneTree Unit} (h : PlaneTree.Swap s t) :
    minLeafDepthDrawing s = minLeafDepthDrawing t := by
  induction h with
  | root l r => simp [minLeafDepthDrawing, min_comm]
  | left _ _ ih => simp [minLeafDepthDrawing, ih]
  | right _ _ ih => simp [minLeafDepthDrawing, ih]

private def minLeafDepth : Shape → ℕ :=
  Quot.lift minLeafDepthDrawing (fun _ _ h => minLeafDepthDrawing_swap h)

private lemma balanced4_ne_caterpillar4 : balanced4 ≠ caterpillar4 := by
  intro h
  have hdep := congrArg minLeafDepth h
  simp [minLeafDepth, balanced4, caterpillar4, fork, leaf, shape, minLeafDepthDrawing] at hdep

/-- A concrete 4-leaf ranked coalescent history producing `balanced4`:
merge `{0, 1}`, then `{1, 2}` (which are the remaining two leaves), then `{0, 1}`. -/
private def balancedHistory4 : RankedHistory 4
  | ⟨0, _⟩ => ⟨({(0 : Fin 4), 1} : Finset (Fin 4)), by simp⟩
  | ⟨1, _⟩ => ⟨({(1 : Fin 3), 2} : Finset (Fin 3)), by simp⟩
  | ⟨2, _⟩ => ⟨({(0 : Fin 2), 1} : Finset (Fin 2)), by simp⟩

private lemma kingmanShape_balancedHistory4 : kingmanShape balancedHistory4 = balanced4 := by
  simp [kingmanShape, joinHistory, balancedHistory4, mergePair, balanced4]
  rfl

/-- Negative boundary test: dropping `[NoAtoms μ]` in `kingman_whiteNoise_shape_law` makes
`SameShapeLaw μ 3` genuinely fail for the probability measure $\mu = \delta_0$. -/
example : ¬ SameShapeLaw (Measure.dirac (0 : ℝ)) 3 := by
  intro hsame
  have heq := hsame {balanced4}
  -- On the Kingman side, `balancedHistory4` witnesses strictly positive probability.
  have hking_pos :
      (0 : ENNReal) < randomJoining 4 {h | kingmanShape h ∈ ({balanced4} : Set Shape)} := by
    have hmem :
        balancedHistory4 ∈ {h : RankedHistory 4 | kingmanShape h ∈ ({balanced4} : Set Shape)} :=
      kingmanShape_balancedHistory4
    have hle : randomJoining 4 {balancedHistory4} ≤
        randomJoining 4 {h | kingmanShape h ∈ ({balanced4} : Set Shape)} :=
      measure_mono (Set.singleton_subset_iff.mpr hmem)
    have hsing : randomJoining 4 {balancedHistory4} =
        ((∏ k ∈ Finset.Icc 2 4, k.choose 2 : ℕ) : ENNReal)⁻¹ :=
      randomJoining_singleton_eq_inv 4 balancedHistory4
    have hsing_pos : (0 : ENNReal) < randomJoining 4 {balancedHistory4} := by
      rw [hsing]
      have hne : ((∏ k ∈ Finset.Icc 2 4, k.choose 2 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
      exact ENNReal.inv_pos.mpr hne
    exact lt_of_lt_of_le hsing_pos hle
  -- On the white-noise side, `extendedShape [0, 0, 0] = caterpillar4 ≠ balanced4`, so every sample
  -- in the event has some nonzero coordinate, which has probability 0 under `Measure.pi (dirac 0)`.
  have hext : extendedShape (List.ofFn (fun _ : Fin 3 => (0 : ℝ))) = caterpillar4 := by
    have hlist : List.ofFn (fun _ : Fin 3 => (0 : ℝ)) = [0, 0, 0] := by
      simp [List.ofFn_succ]
    rw [hlist]
    simp [extendedShape, CartesianTree.build, CartesianTree.buildFuel,
      CartesianTree.listMin, CartesianTree.splitAtFirst, completeValleys, caterpillar4]
  have hsub : {w : Fin 3 → ℝ | extendedShape (List.ofFn w) ∈ ({balanced4} : Set Shape)} ⊆
      ⋃ i : Fin 3,
        Set.univ.pi (Function.update (fun _ : Fin 3 => (Set.univ : Set ℝ)) i ({0}ᶜ)) := by
    intro w hw
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_pi, Set.mem_univ, forall_true_left, not_exists] at h
    have hw0 : w = fun _ : Fin 3 => (0 : ℝ) := by
      ext i
      have hi := h i
      by_contra hne
      apply hi
      intro j
      by_cases hij : j = i
      · subst hij; simp [hne]
      · simp [hij]
    subst hw0
    exact balanced4_ne_caterpillar4.symm (hext.symm.trans hw)
  have hwn_zero : (Measure.pi fun _ : Fin 3 => Measure.dirac (0 : ℝ))
      {w : Fin 3 → ℝ | extendedShape (List.ofFn w) ∈ ({balanced4} : Set Shape)} = 0 := by
    refine le_antisymm ?_ bot_le
    calc (Measure.pi fun _ : Fin 3 => Measure.dirac (0 : ℝ)) _
        ≤ (Measure.pi fun _ : Fin 3 => Measure.dirac (0 : ℝ))
            (⋃ i : Fin 3, Set.univ.pi
              (Function.update (fun _ : Fin 3 => (Set.univ : Set ℝ)) i ({0}ᶜ))) :=
          measure_mono hsub
      _ ≤ ∑ i : Fin 3, (Measure.pi fun _ : Fin 3 => Measure.dirac (0 : ℝ))
            (Set.univ.pi (Function.update (fun _ : Fin 3 => (Set.univ : Set ℝ)) i ({0}ᶜ))) :=
          measure_iUnion_fintype_le _ _
      _ = ∑ i : Fin 3, ∏ j : Fin 3,
            Measure.dirac (0 : ℝ)
              (Function.update (fun _ : Fin 3 => (Set.univ : Set ℝ)) i ({0}ᶜ) j) := by
          simp_rw [Measure.pi_pi]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp [Measure.dirac_apply' _ (MeasurableSet.singleton (0 : ℝ)).compl]
  rw [hwn_zero] at heq
  exact hking_pos.ne' heq

end DomainsTest.Biology.PopulationGenetics.Coalescent.KingmanHortonComplete
