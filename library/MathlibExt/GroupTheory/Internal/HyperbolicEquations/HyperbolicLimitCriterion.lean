/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.FiniteStageProfile

/-!
# A tree criterion for factorization over hyperbolic groups

The tree criterion concerns a word-hyperbolic target, with torsion allowed. A terminal group fixes
a vertex in every action without inversions on a countable simplicial tree with finite edge
stabilizers. The terminal groups quantified over in this criterion live in `Type`, and the real
trees live in the universe of the target. Tameness requires a nonempty real tree and uniform
bounds on tripod stabilizers and on the commutators of small motions of both ends of an arc.

The factorization argument is related to R. Weidmann and C. Reinfeldt, *Makanin–Razborov diagrams
for hyperbolic groups*, Ann. Math. Blaise Pascal 26 (2019), §7, and D. Groves and M. Hull,
*Homomorphisms to acylindrically hyperbolic groups I: Equationally noetherian groups and families*,
arXiv:1704.03491, §§5–6. This formalisation makes no claim of independence or priority.

Files below are given by their Lean module basenames.

## 1. Stable quotients and real trees

For a divergent sequence of homomorphisms to a group with a hyperbolic word metric, the stable
quotient acts on a real tree. Some element fixes no point. Tripod stabilizers have bounded size,
and the pairs of isometries that move both ends of a segment by less than a hundredth of its
length have boundedly many commutator values. The path operations on interval systems are used
on the graphs of return maps.

Main statements: `exists_limitAction`, `Control.encard_arc_of_unstable`.
Files: Conjugators (existing), IndependentGenerators (existing), RealTree (existing), LimitTree
(existing), RealTree, StableKernel, RealTreeStability, StableLimitAction.
Needed for: Separating actions on a line from the other possible limit actions.

## 2. Kernels and the line case

A critical kernel either fails finite determination or is realized by a sequence whose quotient
has a non-finitely generated abelian subgroup. Each critical kernel lies in a maximal one. A limit
action preserving an isometric line gives factorization; abelian subgroups in the hyperbolic
target are finitely generated.

Main statements: `Critical.exists_maximal`, `LimitAction.factorsThroughLimit_of_line`,
`smallAbelian_of_hyperbolic`.
Files: AbelianStableKernel, Shortening, CriticalKernel, LimitGerm, LineLimitAction, LargeLimit,
ShortLimitAction, CentralizerGrowth.
Needed for: Identifying which sequences need a shortening argument.

## 3. Deformations of actions

The sublinear subgroup records displacements negligible at the chosen scale. The line and
recurrent cases give deformations respecting specified subgroups up to conjugacy. Compatible
pieces of an action can be organized into a simplicial decomposition.

Main statements: `sublinear`, `shrinks_of_recurrent_mod_kernel`, `decomposed_of_pieces`.
Files: LimitCentralizer, SublinearGerm, SublinearSplittings, DiagonalShrink, SublinearShortening,
TreeShrink, AxialDeformation, RecurrentMarking, AxialTwists, FiniteKernelMarking, AxialShortening,
ExtensionShrink, TreeResolution, ActionSkeleton, GeometricResolution.
Needed for: Expressing strict shortening by a condition on displacements and marked subgroups.

## 4. Simultaneous minimization

For a maximal critical kernel in a free group of finite rank, a refinable collection of markings
is incompatible with a local shortening rule for every divergent limit action considered by the
criterion. Finite tests suffice to express the relevant simultaneous conjugacy conditions.

Main statements: `Link.finite_test`, `Refinable.contradiction`, `exists_shortRule_of_test`.
Files: RelativeMinimum, RelativePresentation, InternalRelativeClass, LinkedFrame, JointMinimum,
JointResolution, FiniteShortRule.
Needed for: Applying the same minimality test when the marking depends on the limiting action.

## 5. Centralizers and compatible shortening

Labels on subgroups track conjugations across an edge. Under the support, countability and
decomposition hypotheses of the shortening theorem, the labelled deformations supply its strict
improvement even when a marked subgroup is not finitely generated.

Main statements: `coherent_of_flags`, `Supported.shorter_of_decomposed`.
Files: CarrierLabels, FiniteIndexTransport, DiagonalAssignments, LabelCocycle, GuardedLink,
GuardedCentralizer, GuardedTransport, LabelGlue, LabelTwist, LabelAxis, LabelResolution,
CoherentShrink, GuardedResolution.
Needed for: Reducing the remaining problem to finding supported markings and refinements.

## 6. From lifting problems to finite presentations relative to subgroups

An approximate representation satisfies each multiplication equation eventually. Assembling
compatible lifts on a finite marking gives support in the presentation by stages. A step records
generation, reduction and assembly, so that a second family of steps permits refinement.

Main statements: `Assembles.supported`, `Step`, `AdmitsSteps.refine`.
Files: ApproximationNet, RefinementStep, PresentationStage, PresentationSymbols, PresentationLift,
AssemblyCriterion, AssemblyStep, TestableSubgroups, NetAlignment, AssemblyRefinement.
Needed for: Producing the required finite families from vertex data.

## 7. Assembly on simplicial trees

For actions without inversions on simplicial trees, capture of the testable subgroups and relative
finite generation of the edge groups allow steps at vertices to be assembled. Stable quotients
over the hyperbolic target have a uniform bound on the orders of finite subgroups.

Main statements: `step_of_action`, `assembly_of_split`, `bounded_of_realized`.
Files: NetEdge, CosetSwitch, TreeSection, NetTree, TreeAssembly, FiniteSeeds, StepComposition,
SimplicialGate, FirstHit, OrbitEdges, CyclicSubtree, FiniteTreeCore, AbelianTree, AssemblyProfile,
ProfileRestriction, SplittingAssembly, CaptureCriterion, LimitFiniteSubgroups.
Needed for: Using finite-edge accessibility and reducing the marking problem to terminal groups.

## 8. Profiles and transverse families

A transverse family here consists of closed convex pieces with pairwise intersections of size at
most one. The conditions in `TreePieces` also require countability, invariance, contact with the
minimal part, a finite cover of each segment there and the specified stabilizer actions. The
family gives an incidence tree. Profiles on the individual groups control which elliptic subgroups
may be marked.

Main statements: `profile_quotient`, `profile_axial`, `TreePieces.indexed`, `TreePieces.skeleton`.
Files: RelativeDescent, SkeletonCases, StableArcs, TransverseIncidence, TransverseCover,
TransverseAction, SkeletonCapture, QuotientAssembly, KernelSteps, QuotientProfile,
PresentedProfile, VirtualPresentation, LimitVirtual, LineImage, LineReflections, LineProfile,
PieceClasses, TreePieces.
Needed for: Passing from the types of the pieces to one marking of the whole quotient.

## 9. Factorization under the tree hypothesis

Suppose that in every tame isometric action under consideration of a finitely generated terminal
group, each nontrivial minimal part has such a family. For any sequence of maps from a finitely
generated group into the word-hyperbolic target, almost every map kills the entire stable kernel
for the given ultrafilter.

Main statements: `TreePieces.profile`, `terminal_profiles`, `factorsThroughLimit_of_treePieces`.
Files: PieceProfile, SkeletonProfile, FiniteStageProfile, HyperbolicLimitCriterion.
Needed for: Deducing factorization once the family of pieces has been constructed.

## Pages

The following declarations are made public where they already live, so this proof can use them
without a second copy.

From `RealTree`:

`distance_across_overlap` in the internal RealTree is a local copy of the private
`dist_eq_of_concat` in the original RealTree.

- `dist_add_dist_eq_trans`: Betweenness along nested segments is used in several restrictions.
- `gromovProduct_eq_of_dist_le`: The fixed-point test needs the product at a cut.
- `eq_of_dist_add_dist_eq`: Different charts must agree on a cut of given length.
- `gromovProduct_eq_of_dist_add_dist_eq`: Tripod calculations use this identity.
- `eq_of_le_gromovProduct`: The midpoint argument needs uniqueness at a fixed radius.

From `LimitTree`:

- `exists_minDisp_le`: Shortening compares each basepoint with the optimum.
- `exists_minDisp`: Divergence uses a minimizing basepoint for each map.
- `mem_stableKernel`: The quotient arguments use almost-everywhere equality.

From `Conjugators`:

- `centralizes_closure`: Tests on generators must also hold on their subgroup.
- `CentralBounds.central_index`: The centralizer labels need a finite index bound.
- `CentralBounds.exists_infinite_order`: This supplies a cyclic subgroup to test.
- `CentralBounds.infinite_closure`: Distinct torsion samples test the size bound.
- `exists_centralBounds`: Several arguments need the same uniform constant.
- `CentralBounds`: This packages the shared hypotheses on centralizers.
- `commute_factorial`: Line actions require a common exponent for translations.
- `encard_le_of_collisions`: Stabilizer estimates use repetitions in finite samples.
- `collision`: The two indices must be ordered when taking differences of powers.
- `commute_inv_mul_of_commutator_eq`: A repeated commutator gives a commuting element.
- `encard_le_mul_of_fibres`: This bounds the number of arc stabilizer elements.

From `IndependentGenerators`:

- `avoid`: Sections need sample points outside a countable exceptional set.
- `map_lineMap`: Reading a germ requires transporting an interpolated coordinate.
- `motions`: The same generated group controls the saturation of the marked set.
- `slack_pos`: Open edges must represent interior occurrences of the original maps.
- `Forest.integrate`: Reusing the forest potential avoids a second construction.
- `Path.mono`: The same path is used with a larger set of allowed edges.
- `Path.replace`: Reusing edge substitution avoids duplicating the path argument.
- `Path.trans`: Paths in the return graph use the existing concatenation rule.
- `Path.symm`: The return graph needs reversal of the same undirected paths.
- `single`: The original one-edge path also works in the graph of return labels.
-/

@[expose] public section

open MathlibExt.GroupTheory.TreeAction.Internal

open Group (stableKernel mem_stableKernel)
open MathlibExt.GroupTheory.TreeAction

universe u v

open Filter Set Metric
open scoped Pointwise

namespace MathlibExt.GroupTheory.HyperbolicLimitFactorization

open StableKernel.Internal Shortening.Internal BestvinaPaulin.Internal

variable {Γ : Type u} {G : Type v} [Group Γ] [Group G] {ι : Type*} {κ : Type} [Finite ι]
  [Finite κ]

variable (pieces : ∀ (V : Type) [Group V] [Group.FG V] (T : Type u)
  [MetricSpace T] [MulAction V T] [IsIsometricSMul V T],
  IsTerminal V → Tame V T → ∀ {Y : Set T}, MinimalPart V Y →
    (∃ a ∈ Y, ∃ b ∈ Y, a ≠ b) → ∃ C, TreePieces V Y C)

include pieces in
private theorem skeleton_of_terminal (V : Type) [Group V] [Group.FG V] (T : Type u)
    [MetricSpace T] [MulAction V T] [IsIsometricSMul V T]
    (ht : IsTerminal V) (ha : Tame V T) : Skeleton V T := by
  by_cases hf : ∃ x : T, ∀ g : V, g • x = x
  · obtain ⟨x, hx⟩ := hf
    exact skeleton_of_fixed hx
  · obtain ⟨Y, hy, hne⟩ := ha.minimal_part hf
    obtain ⟨C, hc⟩ := pieces V T ht ha hy hne
    exact hc.skeleton hy ha

private theorem finite_terminal_splitting (P : Group.Generators Γ ι) {δ : ℝ}
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    {α : Type v} [Finite α] {K : Subgroup (FreeGroup α)} [K.Normal] (hr : Realized Γ K) :
    ∃ (X : Type v) (_ : MulAction (FreeGroup α ⧸ K) X) (D : SimpleGraph X),
      IsFiniteEdgeSplitting (FreeGroup α ⧸ K) X D ∧ Captures (⊤ : Subgroup (FreeGroup α ⧸ K)) X ∧
        ∀ x : X, Group.FG (MulAction.stabilizer (FreeGroup α ⧸ K) x) ∧
          IsTerminal (MulAction.stabilizer (FreeGroup α ⧸ K) x) := by
  obtain ⟨X, hX, D, hs, hterm⟩ := finite_accessibility _ (bounded_of_realized hP hr)
  exact ⟨X, hX, D, hs, captures_finite_edges hs.2.1 hs.2.2.1 hs.2.2.2.2, hterm⟩

include pieces

omit [Finite κ] in
private theorem first_of_terminal (P : Group.Generators Γ ι) {δ : ℝ}
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    {K : Subgroup (FreeGroup κ)} [K.Normal] (hr : Realized Γ K)
    (T : Type u) [MetricSpace T] [MulAction (FreeGroup κ ⧸ K) T]
    [IsIsometricSMul (FreeGroup κ ⧸ K) T] (ht : Tame (FreeGroup κ ⧸ K) T)
    (B : Subgroup (FreeGroup κ ⧸ K)) [Group.FG B] (hB : IsTerminal B) :
    FirstProfile B (Elliptic (FreeGroup κ ⧸ K) T) := by
  have : IsIsometricSMul B T := ⟨fun g => Isometry.of_dist_eq fun a b =>
    dist_smul (g : FreeGroup κ ⧸ K) a b⟩
  have hf := RelativeFG.of_fg ((Group.fg_iff_subgroup_fg B).mp inferInstance)
  by_cases h : ∃ t : T, ∀ b : B, b • t = t
  · obtain ⟨t, ht'⟩ := h
    have he : B ∈ Elliptic (FreeGroup κ ⧸ K) T := ⟨t, fun g hg => ht' ⟨g, hg⟩⟩
    exact ⟨complete_fixed he hf, fun _ => hereditary_fixed he⟩
  obtain ⟨Y, hY, hne⟩ := (ht.subgroup B).minimal_part h
  obtain ⟨C, hc⟩ := pieces B T hB (ht.subgroup B) hY hne
  exact hc.profile ht (detects_of_realized hP hr) (small_commutators_of_realized hP hr) hf hY

private theorem exists_assembly (P : Group.Generators Γ ι) {δ : ℝ}
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    {K : Subgroup (FreeGroup κ)} [K.Normal] (hr : Realized Γ K)
    (T : Type u) [MetricSpace T] [MulAction (FreeGroup κ ⧸ K) T]
    [IsIsometricSMul (FreeGroup κ ⧸ K) T] (ht : Tame (FreeGroup κ ⧸ K) T) :
    ∃ M, Step (⊤ : Subgroup (FreeGroup κ ⧸ K)) M ∧ AdmitsSteps M ∧
      Pieces (FreeGroup κ ⧸ K) M ∧ M ⊆ Elliptic (FreeGroup κ ⧸ K) T := by
  obtain ⟨X, hX, D, hd, hc, hp⟩ := finite_terminal_splitting P hP hr
  refine assembly_of_split (detects_of_realized hP hr) hd hp hc (fun x => ?_)
  have := (hp x).1
  exact terminal_profiles (detects_of_realized hP hr) (bounded_of_realized hP hr)
    (fun B hB h => first_of_terminal pieces P hP hr T ht B h) _ (hp x).2

private theorem exists_refining_families (P : Group.Generators Γ ι) {δ : ℝ}
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    {K : Subgroup (FreeGroup κ)} [K.Normal] (hr : Realized Γ K) :
    ∃ D, Refinable K D ∧ ∀ (T : Type u) [MetricSpace T] [MulAction (FreeGroup κ ⧸ K) T]
      [IsIsometricSMul (FreeGroup κ ⧸ K) T], Tame (FreeGroup κ ⧸ K) T →
      ∃ H ∈ D, Supported K H ∧ (images K H).Countable ∧
        Pieces (FreeGroup κ ⧸ K) (images K H) ∧ images K H ⊆ Elliptic (FreeGroup κ ⧸ K) T := by
  refine ⟨_, good_refinable K (exists_usable (detects_of_realized hP hr)), ?_⟩
  intro T hmet ha hi ht
  obtain ⟨M, hm, hsteps, hp, he⟩ := exists_assembly pieces P hP hr T ht
  refine ⟨pullMarks K M, allows_pull (fun _ => hsteps.refine), hm.top.supported hm.finite, ?_⟩
  rw [images_pull]
  exact ⟨hm.finite.countable, hp, he⟩

private theorem no_maximal_critical (P : Group.Generators Γ ι) {δ : ℝ}
    (hP : @IsDeltaHyperbolic Γ P.normedGroup.toPseudoMetricSpace δ)
    {K : Subgroup (FreeGroup κ)} (hm : Maximal (Critical Γ) K) : False := by
  have : Countable (FreeGroup κ) := countable_of_fg inferInstance
  have hr := realized_of_maximal hm
  have : K.Normal := by
    obtain ⟨ω, φ, rfl⟩ := hr
    infer_instance
  obtain ⟨D, hd, hD⟩ := exists_refining_families pieces P hP hr
  apply hd.contradiction hP hm
  intro ω φ hK hdiv T hmet hact hi hT _
  subst K
  have ht : Tame (FreeGroup κ ⧸ stableKernel ω φ) T :=
    ⟨⟨hT.base.choose⟩, hT.tree, hT.control⟩
  obtain ⟨H, hh, hs, hc, hp, he⟩ := hD T ht
  refine hs.shorter_of_decomposed hh hP rfl hdiv hT ?_
  exact decomposed_of_pieces (fun V _ _ _ _ => skeleton_of_terminal pieces V T) hc he ht hp

-- The tree hypothesis implies almost-everywhere factorization for finite-rank free sources.
private theorem factorsThroughLimit_free (hΓ : Group.IsHyperbolic Γ)
    (ω : Ultrafilter ℕ) (φ : ℕ → FreeGroup κ →* Γ) : FactorsThroughLimit ω φ := by
  obtain ⟨ι, hι, P, δ, hP⟩ := hΓ
  by_contra hn
  have hc : Critical Γ (stableKernel ω φ) := Or.inl (bad_of_not_factors hn)
  obtain ⟨K, -, hm⟩ := hc.exists_maximal
  exact no_maximal_critical pieces P hP hm

-- Under the tree hypothesis, for a finitely generated source and a word-hyperbolic target,
-- almost all terms of a sequence of homomorphisms kill its stable kernel.
theorem factorsThroughLimit_of_treePieces (hΓ : Group.IsHyperbolic Γ) (hG : Group.FG G)
    (ω : Ultrafilter ℕ) (φ : ℕ → G →* Γ) : FactorsThroughLimit ω φ := by
  obtain ⟨κ, hκ, π, hπ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp hG
  exact factorsThroughLimit_of_comp hπ (factorsThroughLimit_free pieces hΓ ω _)

end MathlibExt.GroupTheory.HyperbolicLimitFactorization
