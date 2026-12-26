/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.BernoulliShiftTwoSided
public import MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy
import MathlibExt.Dynamics.Ornstein.Limit
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-!
# Isomorphism of two-sided Bernoulli shifts

The zero-entropy case reduces to point masses. Otherwise, successive couplings predict
in both directions with summable errors. Taking a common weak limit of the two streams
before passing to the limit of the rules makes inversion immediate: almost every pair
is on the graphs of both maps, with the coordinates interchanged for the second map.
-/

namespace MathlibExt.Dynamics.KolmogorovSinaiWanted

open MeasureTheory Filter
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy MathlibExt.Dynamics.Ergodic.BernoulliShift
open MathlibExt.Dynamics.Ornstein
open scoped ENNReal

section Maps

variable {A B Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [Finite A] [Finite B] [MeasurableSingletonClass A] [MeasurableSingletonClass B]

private theorem read_stream (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Ω → ℤ → A) (Y : Ω → ℤ → B) (f : ℕ → Rule A B)
    (herr : ∀ j i, μ.real {z | (f j).atSite i (X z) ≠ Y z i} ≤ 3 * (1 / 2 : ℝ) ^ j) :
    ∃ F : (ℤ → A) → ℤ → B, Measurable F ∧ F ∘ X =ᵐ[μ] Y ∧
      F ∘ twoSidedShift = twoSidedShift ∘ F := by
  let _ : TopologicalSpace A := ⊥
  let _ : TopologicalSpace B := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  let _ : DiscreteTopology B := ⟨rfl⟩
  let _ : Nonempty B := ⟨Y (Classical.choice (nonempty_of_isProbabilityMeasure μ)) 0⟩
  let F (x : ℤ → A) (i : ℤ) := limUnder atTop (fun j => (f j).atSite i x)
  refine ⟨F, Measurable.of_eval fun i => ?_, ?_, ?_⟩
  · have hf (j) : StronglyMeasurable ((f j).atSite i) :=
      ((f j).continuous_atSite i).stronglyMeasurable
    exact (StronglyMeasurable.limUnder (l := atTop) hf).measurable
  · have h (i : ℤ) : ∀ᵐ z ∂μ, F (X z) i = Y z i := by
      let E (j : ℕ) := {z | (f j).atSite i (X z) ≠ Y z i}
      have hsum : ∑' j, μ (E j) ≠ ∞ := by
        have hs := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
          (by norm_num)).mul_left 3
        refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum (g := fun j =>
          ENNReal.ofReal (3 * (1 / 2 : ℝ) ^ j)) (fun j => ?_)) (lt_top_iff_ne_top.mpr
          hs.tsum_ofReal_ne_top))
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ (E j))]
        exact ENNReal.ofReal_le_ofReal (herr j i)
      filter_upwards [ae_eventually_notMem hsum] with z hz
      exact (tendsto_nhds_of_eventually_eq (hz.mono fun _ he => not_not.mp he)).limUnder_eq
    filter_upwards [ae_all_iff.mpr h] with z hz using funext hz
  · funext x i
    simp only [Function.comp_apply, twoSidedShift_apply, F, Rule.atSite]
    congr 1
    funext j
    apply congrArg (f j).read
    funext k
    congr 1
    omega

omit [Finite A] [Finite B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
private lemma factors {μ : Measure Ω} {p : Measure A} {q : Measure B}
    {X : Ω → A} {Y : Ω → B} {F : A → B} (hx : MeasurePreserving X μ p)
    (hy : MeasurePreserving Y μ q) (hf : Measurable F) (he : F ∘ X =ᵐ[μ] Y) :
    MeasurePreserving F p q := by
  refine ⟨hf, ?_⟩
  rw [← hx.map_eq, Measure.map_map hf hx.measurable]
  exact (hy.congr (hf.comp hx.measurable) he.symm).map_eq

omit [Finite B] [MeasurableSingletonClass B] in
private lemma inverse {μ : Measure Ω} {p : Measure (ℤ → A)}
    {X : Ω → ℤ → A} {Y : Ω → B} {F : (ℤ → A) → B} {G : B → ℤ → A}
    (hx : MeasurePreserving X μ p) (hf : Measurable F) (hg : Measurable G)
    (he : F ∘ X =ᵐ[μ] Y) (he' : G ∘ Y =ᵐ[μ] X) : G ∘ F =ᵐ[p] id := by
  have h (i : ℤ) : ∀ᵐ x ∂p, G (F x) i = x i := by
    rw [← hx.map_eq]
    apply (ae_map_iff hx.measurable.aemeasurable (p := fun x => G (F x) i = x i)
      (measurableSet_eq_fun ((measurable_pi_apply i).comp (hg.comp hf))
        (measurable_pi_apply i))).mpr
    filter_upwards [he, he'] with z hz hz'
    exact congrFun ((congrArg G hz).trans hz') i
  filter_upwards [ae_all_iff.mpr h] with x hx using funext hx

end Maps

/-- **Ornstein's isomorphism theorem.** Two invertible Bernoulli schemes with the same
Kolmogorov–Sinai entropy are measure-theoretically isomorphic modulo null sets: if the two-sided
shifts on `ℤ → S` and `ℤ → S'` with product measures `p^ℤ` and `q^ℤ` have equal entropy, they
are `IsIsomorphicMod0` (isomorphism as in O. Sarig, *Lecture Notes on Ergodic Theory*,
Definition 1.3). With `ksEntropy_eq_of_isIsomorphicMod0`, entropy is a complete invariant of
Bernoulli schemes (Sarig, introduction to Chapter 4 and its closing notes; D. Ornstein, 1970).
The isomorphism cannot in general be an everywhere conjugacy: the uniform scheme on 4 letters and
`(1/2, 1/8, 1/8, 1/8, 1/8)` have equal entropy but different numbers of fixed points. The schemes
are two-sided: for one-sided shifts equal entropy does not suffice. -/
public theorem ornstein_isomorphism {S S' : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [Fintype S'] [MeasurableSpace S'] [MeasurableSingletonClass S']
    (p : Measure S) [IsProbabilityMeasure p] (q : Measure S') [IsProbabilityMeasure q]
    (h : ksEntropy (Measure.infinitePi fun _ : ℤ => p) (twoSidedShift : (ℤ → S) → ℤ → S) =
      ksEntropy (Measure.infinitePi fun _ : ℤ => q) (twoSidedShift : (ℤ → S') → ℤ → S')) :
    IsIsomorphicMod0 (Measure.infinitePi fun _ : ℤ => p) (twoSidedShift : (ℤ → S) → ℤ → S)
      (Measure.infinitePi fun _ : ℤ => q) (twoSidedShift : (ℤ → S') → ℤ → S') := by
  rcases entropy_cases p q h with h0 | ⟨he, hp⟩
  · exact h0
  obtain ⟨μ, f, g, hx, hy, hf, hg⟩ := coupling p q he hp
  obtain ⟨F, hF, hFX, hFs⟩ := read_stream μ Prod.fst Prod.snd f hf
  obtain ⟨G, hG, hGY, hGs⟩ := read_stream μ Prod.snd Prod.fst g hg
  exact ⟨F, G, factors hx hy hF hFX, factors hy hx hG hGY, inverse hx hF hG hFX hGY,
    inverse hy hG hF hGY hFX, .of_forall (congrFun hFs), .of_forall (congrFun hGs)⟩

end MathlibExt.Dynamics.KolmogorovSinaiWanted
