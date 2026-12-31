/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.WeakDual

import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Sequences

/-!
# Dense primal coordinates on compact subsets of the weak dual

A chosen family with dense range in a seminormed space determines the relative
weak-star topology on any compact subset of its dual. A countable such family
also gives coordinatewise subsequence extraction with its limit in the subset.

The compact-set results work over any nontrivially normed field. Over a proper scalar field,
Mathlib supplies weak-star compactness of norm-bounded weak-star closed sets.

## References

The coordinate model is credited to [J. B. Conway, *A Course in Functional Analysis*
(2nd ed., Springer, 1990, Chapter V, proof of Theorem 5.1)][conway1990functional]
(not read; unverified).
-/

@[expose] public section

open Filter Set Topology
open scoped Topology

namespace WeakDual

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {K : Set (WeakDual 𝕜 E)}

/-- Over a nontrivially normed field, evaluation on a dense family in a seminormed space embeds
a weak-star compact subset of its dual as a closed subset of the product of scalar spaces. -/
theorem isClosedEmbedding_eval_denseRange_of_isCompact {I : Type*} {x : I → E}
    (hK : IsCompact K) (hx : DenseRange x) :
    IsClosedEmbedding (fun f : K ↦ fun i ↦ f.1 (x i)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun f : K ↦ fun i ↦ f.1 (x i)) :=
    continuous_pi fun i ↦ (eval_continuous (x i)).comp continuous_subtype_val
  have hinj : Function.Injective (fun f : K ↦ fun i ↦ f.1 (x i)) := by
    intro f g hfg
    apply Subtype.ext
    exact DFunLike.ext'_iff.mpr <| (map_continuous f.1).ext_on hx (map_continuous g.1)
      (Set.eqOn_range.mpr hfg)
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap hcont hinj fun s hs ↦
    (hs.isCompact.image hcont).isClosed

/-- Over a nontrivially normed field, convergence along any filter in a weak-star compact subset
of the dual is equivalent to convergence at each evaluation from a dense primal family. -/
theorem tendsto_iff_tendsto_eval_denseRange_of_isCompact {I X : Type*} {x : I → E}
    {l : Filter X} (hK : IsCompact K) (hx : DenseRange x) (f : X → K) (g : K) :
    Tendsto f l (𝓝 g) ↔ ∀ i, Tendsto (fun a ↦ (f a).1 (x i)) l (𝓝 (g.1 (x i))) :=
  (isClosedEmbedding_eval_denseRange_of_isCompact hK hx).tendsto_nhds_iff.trans tendsto_pi_nhds

/-- Over a nontrivially normed field, let a net be eventually in a weak-star compact set along
a nontrivial filter. Convergence on a dense primal family recovers a unique weak-star limit
in the set with those values. -/
theorem existsUnique_weakStarLimit_of_tendsto_denseRange_of_isCompact
    {I X : Type*} {x : I → E} {l : Filter X} [l.NeBot]
    (hK : IsCompact K) (hx : DenseRange x)
    {f : X → WeakDual 𝕜 E} (hf : ∀ᶠ a in l, f a ∈ K) {z : I → 𝕜}
    (h : ∀ i, Tendsto (fun a ↦ f a (x i)) l (𝓝 (z i))) :
    ∃! u : K, Tendsto f l (𝓝 u.1) ∧ ∀ i, u.1 (x i) = z i := by
  let τ : K → I → 𝕜 := fun u i ↦ u.1 (x i)
  have he : IsClosedEmbedding τ := isClosedEmbedding_eval_denseRange_of_isCompact hK hx
  have hprod : Tendsto (fun a i ↦ f a (x i)) l (𝓝 z) := tendsto_pi_nhds.mpr h
  have hmem : ∀ᶠ a in l, (fun i ↦ f a (x i)) ∈ Set.range τ :=
    hf.mono fun a ha ↦ ⟨⟨f a, ha⟩, rfl⟩
  obtain ⟨u, hu⟩ := he.isClosed_range.mem_of_tendsto hprod hmem
  have hcoords (i : I) : u.1 (x i) = z i := congrFun hu i
  classical
  let lift (a : X) : K := if ha : f a ∈ K then ⟨f a, ha⟩ else u
  have heq : (fun a ↦ (lift a).1) =ᶠ[l] f := hf.mono fun a ha ↦ by simp [lift, ha]
  have hlift (i : I) : Tendsto (fun a ↦ (lift a).1 (x i)) l (𝓝 (u.1 (x i))) := by
    rw [hcoords i]
    have hvalue : (fun a ↦ f a (x i)) =ᶠ[l] fun a ↦ (lift a).1 (x i) :=
      heq.symm.mono fun _ ha ↦ congrArg (fun v : WeakDual 𝕜 E ↦ v (x i)) ha
    exact Tendsto.congr' hvalue (h i)
  have hlim := (tendsto_iff_tendsto_eval_denseRange_of_isCompact hK hx lift u).mpr hlift
  have hlim_val : Tendsto (fun a ↦ (lift a).1) l (𝓝 u.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hlim
  refine ⟨u, ⟨Tendsto.congr' heq hlim_val, hcoords⟩, fun v hv ↦ he.injective ?_⟩
  exact funext fun i ↦ (hv.2 i).trans (hcoords i).symm

/-- Over a proper nontrivially normed field, let a weak-dual net be eventually in an operator-norm
bounded set along a nontrivial filter. Convergent evaluations on a dense primal family determine
a unique weak-star limit in the weak-star closure of that set with those values. -/
theorem existsUnique_weakStarLimit_of_tendsto_denseRange_of_isBounded [ProperSpace 𝕜]
    {I X : Type*} {x : I → E} {l : Filter X} [l.NeBot]
    (hb : Bornology.IsBounded K) (hx : DenseRange x)
    {f : X → WeakDual 𝕜 E} (hf : ∀ᶠ a in l, f a ∈ K) {z : I → 𝕜}
    (h : ∀ i, Tendsto (fun a ↦ f a (x i)) l (𝓝 (z i))) :
    ∃! u : closure K, Tendsto f l (𝓝 u.1) ∧ ∀ i, u.1 (x i) = z i :=
  existsUnique_weakStarLimit_of_tendsto_denseRange_of_isCompact
    (isCompact_of_bounded_of_closed (isBounded_closure hb) isClosed_closure) hx
    (hf.mono fun _ ha ↦ subset_closure ha) h

/-- Over a proper nontrivially normed field, every sequence in a norm-bounded weak-star closed
subset has a subsequence converging in that subset and at every evaluation from a chosen dense
primal sequence. -/
theorem exists_subseq_tendsto_eval_denseSeq_of_isBounded_of_isClosed [ProperSpace 𝕜]
    {x : ℕ → E} (hb : Bornology.IsBounded K) (hc : IsClosed K) (hx : DenseRange x)
    (f : ℕ → K) :
    ∃ (g : K) (s : ℕ → ℕ), StrictMono s ∧
      (∀ n, Tendsto (fun k ↦ (f (s k)).1 (x n)) atTop (𝓝 (g.1 (x n)))) ∧
      Tendsto (f ∘ s) atTop (𝓝 g) := by
  let τ : K → ℕ → 𝕜 := fun g n ↦ g.1 (x n)
  have hK : IsCompact K := isCompact_of_bounded_of_closed hb hc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have he : IsClosedEmbedding τ := isClosedEmbedding_eval_denseRange_of_isCompact hK hx
  have himage : IsCompact (Set.range τ) := isCompact_range he.continuous
  obtain ⟨p, hp, s, hs, hlim⟩ :=
    himage.isSeqCompact (x := τ ∘ f) fun n ↦ Set.mem_range_self (f n)
  obtain ⟨g, rfl⟩ := hp
  have hcoords (n : ℕ) : Tendsto (fun k ↦ (f (s k)).1 (x n)) atTop (𝓝 (g.1 (x n))) :=
    tendsto_pi_nhds.mp hlim n
  exact ⟨g, s, hs, hcoords,
    (tendsto_iff_tendsto_eval_denseRange_of_isCompact hK hx (f ∘ s) g).mpr hcoords⟩

end WeakDual
