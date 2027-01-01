/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Instances.RealVectorSpace

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Homotopy.Lifting
import MathlibExt.MeasureTheory.Integral.CurveIntegral.StarConvexPoincare

/-!
# Poincaré lemma for 1-forms on simply connected open sets

As in Mathlib, a `1`-form is a map `ω : E → E →L[𝕜] F`, a potential of `ω` on a set `s` is a map
`f : E → F` with `HasFDerivAt f (ω a) a` at every `a ∈ s`, and `ω` is closed on an open set `s`
when it is real-differentiable on `s` with symmetric derivative there,
`fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ s`. Differentiability is part of the condition:
`fderiv` is zero where `ω` is not differentiable, so symmetry alone says nothing there. Mathlib
proves that a closed form with values in a complete space is exact
on an open convex set (`Convex.exists_forall_hasFDerivAt_of_fderiv_symmetric`), and its
`Mathlib/MeasureTheory/Integral/CurveIntegral/Poincare.lean` names simply connected open sets as
the next step. Here we take it.

If every point of an open simply connected set `U` has a neighbourhood on which `ω` has a
potential, then `ω` has a potential on all of `U`. The proof builds the covering space of germs
of local potentials of `ω`. Choose a potential `g i` on a ball around each `i ∈ U`. Any two of them
differ by a constant on the intersection of their balls, which is convex
(`IsOpen.is_const_of_fderiv_eq_zero`), so these differences are the coordinate changes of a fibre
bundle over `U` (`FiberBundleCore`) whose fibre is `F` with the discrete topology: in the chart `i`,
the constant `c` stands for the germ of `c + g i`. The projection of this bundle to `U` is a
covering map (`FiberBundle.isCoveringMap`). Since `U` is simply connected and locally path
connected, the identity of `U` lifts to a continuous section
(`IsCoveringMap.existsUnique_continuousMap_lifts`), and the values of its germs form a potential:
near each point they agree with one of the local potentials plus a constant.

## Main results

* `IsSimplyConnected.exists_forall_hasFDerivAt_of_forall_exists_nhds`: local potentials on an
  open simply connected set give a potential on the whole set.
* `IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric`: a real-differentiable closed
  `1`-form with values in a complete space on an open simply connected set is exact.
* `IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`: a real `1`-form
  with values in a complete space that is `Cⁿ`, `n ≥ 1` (so real-differentiable), with symmetric
  derivative on an open simply connected set has a `Cⁿ⁺¹` potential there.
-/

public section

open Filter Function Metric Set Topology

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Gluing on a simply connected space.** Let `X` be a simply connected, locally path connected
space, `F` an additive commutative group, and, for each `i : X`, let `V i` be an open set
containing `i` and `g i : X → F` a function. If each difference `g i - g j` is constant near each
point of `V i ∩ V j`, then there is a function `f : X → F` that, near each `x`, differs from `g x`
by a constant. -/
private lemma exists_eventually_eq_const_add {X F : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [AddCommGroup F] {V : X → Set X}
    (hV : ∀ i, IsOpen (V i)) (hmem : ∀ i, i ∈ V i) {g : X → X → F}
    (hg : ∀ i j, ∀ x ∈ V i ∩ V j, ∀ᶠ y in 𝓝 x, g i y - g j y = g i x - g j x) :
    ∃ f : X → F, ∀ x, ∃ c, ∀ᶠ y in 𝓝 x, f y = c + g x y := by
  let : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  let Z : FiberBundleCore X X F :=
    { baseSet := V
      isOpen_baseSet := hV
      indexAt := id
      mem_baseSet_at := hmem
      coordChange := fun i j x c => c + (g i x - g j x)
      coordChange_self := by simp
      continuousOn_coordChange := fun i j p hp => by
        refine ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq ?_)
        filter_upwards [continuousAt_fst.eventually (hg i j p.1 hp.1),
          continuousAt_snd.eventually ((isOpen_discrete {p.2}).mem_nhds rfl)] with q h₁ h₂
        rw [h₁, show q.2 = p.2 from h₂]
      coordChange_comp := fun i j k x _ c => by abel }
  obtain ⟨x₀⟩ : Nonempty X := inferInstance
  obtain ⟨L, ⟨-, hL⟩, -⟩ := (FiberBundle.isCoveringMap (F := F) (E := Z.Fiber))
    |>.existsUnique_continuousMap_lifts (ContinuousMap.id X) x₀ ⟨x₀, (0 : F)⟩ rfl
  have hL' : ∀ y, (L y).1 = y := congrFun hL
  let s : X → F := fun y => (L y).2
  refine ⟨fun y => s y + g (L y).1 (L y).1, fun x => ⟨(Z.localTriv x (L x)).2, ?_⟩⟩
  have hc : ContinuousAt (fun y => (Z.localTriv x (L y)).2) x :=
    continuousAt_snd.comp (((Z.localTriv x).continuousAt
      (show (L x).1 ∈ V x from (hL' x).symm ▸ hmem x)).comp L.continuous.continuousAt)
  filter_upwards [hc.eventually ((isOpen_discrete {_}).mem_nhds rfl)] with y hy
  rw [← show _ = _ from hy]
  change _ = s y + (g (L y).1 (L y).1 - g x (L y).1) + g x y
  rw [hL' y]
  abel

/-- **Local potentials on simply connected sets.** Let `U` be an open simply connected subset of a
real normed space `E` (Mathlib's topological `IsSimplyConnected`), and let `ω : E → E →L[𝕜] F`,
where `𝕜` is `ℝ` or `ℂ` and `E` and `F` are normed spaces over `𝕜`. If every point `x ∈ U` has a
neighbourhood `t` on which `ω` has a potential, that is, some `f : E → F` with derivative (over
`𝕜`) `ω a` at every `a ∈ t`, then some `f : E → F` has derivative `ω a` at every `a ∈ U`.

Derived here: the projection to `U` of the space of germs of local potentials is a covering map,
through which the identity of `U` lifts. -/
theorem IsSimplyConnected.exists_forall_hasFDerivAt_of_forall_exists_nhds [NormedSpace ℝ E]
    {U : Set E} {ω : E → E →L[𝕜] F} (hU : IsOpen U) (hUs : IsSimplyConnected U)
    (hloc : ∀ x ∈ U, ∃ t ∈ 𝓝 x, ∃ f : E → F, ∀ a ∈ t, HasFDerivAt f (ω a) a) :
    ∃ f : E → F, ∀ a ∈ U, HasFDerivAt f (ω a) a := by
  have := hUs.simplyConnectedSpace
  have := hU.locallyPathConnectedSpace
  have hball : ∀ x : U, ∃ r > 0, ∃ g : E → F, ∀ a ∈ ball (x : E) r, HasFDerivAt g (ω a) a := by
    intro x
    obtain ⟨t, ht, g, hg⟩ := hloc x x.2
    obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.mp ht
    exact ⟨r, hr, g, fun a ha => hg a (hrt ha)⟩
  choose r hr g hg using hball
  obtain ⟨f, hf⟩ := exists_eventually_eq_const_add
    (V := fun i : U => (↑) ⁻¹' ball (i : E) (r i)) (g := fun i y => g i y)
    (fun i => isOpen_ball.preimage continuous_subtype_val) (fun i => mem_ball_self (hr i))
    fun i j x hx => by
      have hB : IsOpen (ball (i : E) (r i) ∩ ball (j : E) (r j)) := isOpen_ball.inter isOpen_ball
      have hd : ∀ a ∈ ball (i : E) (r i) ∩ ball (j : E) (r j),
          HasFDerivAt (fun y => g i y - g j y) (0 : E →L[𝕜] F) a := fun a ha => by
        simpa using (hg i a ha.1).fun_sub (hg j a ha.2)
      filter_upwards [continuousAt_subtype_val.eventually (hB.mem_nhds hx)] with y hy
      exact hB.is_const_of_fderiv_eq_zero
        ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
        (fun a ha => (hd a ha).differentiableAt.differentiableWithinAt)
        (fun a ha => (hd a ha).fderiv) hy hx
  refine ⟨extend (↑) f 0, fun a ha => ?_⟩
  obtain ⟨c, hc⟩ := hf ⟨a, ha⟩
  rw [nhds_subtype, eventually_comap] at hc
  refine ((hg ⟨a, ha⟩ a (mem_ball_self (hr _))).const_add c).congr_of_eventuallyEq ?_
  filter_upwards [hc, hU.mem_nhds ha] with b hb hbU
  exact (Subtype.val_injective.extend_apply f 0 ⟨b, hbU⟩).trans (hb ⟨b, hbU⟩ rfl)

/-- **Poincaré lemma on simply connected open sets.** Let `U` be an open simply connected subset
of a real normed space `E` (Mathlib's topological `IsSimplyConnected`), and let
`ω : E → E →L[𝕜] F`, where `𝕜` is `ℝ` or `ℂ`, `E` and `F` are normed spaces over `𝕜` and `F`
is a complete real normed space, be real-differentiable on `U` with symmetric derivative,
`fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ U`. Then some `f : E → F` has derivative (over
`𝕜`) `ω a` at every `a ∈ U`.

Derived here from local exactness near each point
(`IsOpen.exists_mem_nhds_forall_hasFDerivAt_of_fderiv_symmetric`, Mathlib's case of open convex
sets applied on balls) and `IsSimplyConnected.exists_forall_hasFDerivAt_of_forall_exists_nhds`. -/
theorem IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric [NormedSpace ℝ E]
    [NormedSpace ℝ F] [CompleteSpace F] {U : Set E} {ω : E → E →L[𝕜] F} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) (hω : DifferentiableOn ℝ ω U)
    (hdω : ∀ a ∈ U, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) :
    ∃ f : E → F, ∀ a ∈ U, HasFDerivAt f (ω a) a := by
  refine hUs.exists_forall_hasFDerivAt_of_forall_exists_nhds hU fun x hx => ?_
  obtain ⟨t, ht, -, f, hf⟩ := hU.exists_mem_nhds_forall_hasFDerivAt_of_fderiv_symmetric hω hdω hx
  exact ⟨t, ht, f, hf⟩

/-- **Smooth potentials on simply connected open sets.** Let `U` be an open simply connected
subset of a real normed space `E` (Mathlib's topological `IsSimplyConnected`), and let
`ω : E → E →L[ℝ] F`, with `F` complete, be `Cⁿ` on `U` for some `n ≥ 1`, `n ∈ ℕ∞`, with
symmetric derivative, `fderiv ℝ ω a x y = fderiv ℝ ω a y x` for `a ∈ U`. Then there is a
`Cⁿ⁺¹` map `f : E → F` on `U` with derivative `ω a` at every `a ∈ U`.

Derived here from `IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric`. -/
theorem IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {U : Set E} {ω : E → E →L[ℝ] F} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) {n : ℕ∞} (hn : 1 ≤ n) (hω : ContDiffOn ℝ n ω U)
    (hdω : ∀ a ∈ U, ∀ x y, fderiv ℝ ω a x y = fderiv ℝ ω a y x) :
    ∃ f : E → F, ContDiffOn ℝ (n + 1) f U ∧ ∀ a ∈ U, HasFDerivAt f (ω a) a := by
  obtain ⟨f, hf⟩ := hUs.exists_forall_hasFDerivAt_of_fderiv_symmetric hU
    (hω.differentiableOn (by exact_mod_cast Order.one_le_iff_ne_zero.mp hn)) hdω
  refine ⟨f, ?_, hf⟩
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨fun a ha ↦ (hf a ha).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact hω.congr fun a ha ↦ (hf a ha).fderiv
