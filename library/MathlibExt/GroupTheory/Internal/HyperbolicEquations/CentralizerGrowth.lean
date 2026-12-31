/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HyperbolicGroup.Conjugators
public import MathlibExt.GroupTheory.HyperbolicGroup.Internal.Segments
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.LargeLimit
public import MathlibExt.GroupTheory.Internal.HyperbolicEquations.StableKernel
public import MathlibExt.Topology.MetricSpace.Internal.HyperbolicEquations.RealTreeStability

/-!
# Finite generation of abelian subgroups in a hyperbolic group
-/

@[expose] public section

open Metric Set

namespace MathlibExt.GroupTheory.Shortening.Internal

open StableKernel.Internal BestvinaPaulin.Internal

-- Every abelian subgroup in a group with a hyperbolic word metric from a finite generating
-- family is finitely generated.
theorem smallAbelian_of_hyperbolic {G ι : Type*} [Group G] [Finite ι]
    {P : Group.Generators G ι} {δ : ℝ}
    (h : @IsDeltaHyperbolic G P.normedGroup.toPseudoMetricSpace δ) : SmallAbelian G := by
  obtain ⟨B, hb⟩ := Group.Generators.exists_centralBounds h
  intro A hA
  by_cases hf : (A : Set G).Finite
  · exact (Subgroup.fg_iff _).mpr ⟨_, Subgroup.closure_eq A, hf⟩
  have hc : (Subgroup.centralizer (A : Set G) : Set G).Infinite := by
    exact fun hfin => hf (hfin.subset fun x hx =>
      Subgroup.mem_centralizer_iff.mpr fun y hy => (hA y hy x hx).eq)
  obtain ⟨x, hx, hi⟩ := hb.exists_infinite_order hf hc
  let a : A := ⟨x, hx⟩
  have : (Subgroup.zpowers a).FiniteIndex := hb.index A hc a fun hfin =>
    hi ((isOfFinOrder_iff_pow_eq_one.mp hfin).elim fun n hn =>
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn.1, congrArg Subtype.val hn.2⟩)
  exact (Group.fg_iff_subgroup_fg _).mp (fg_of_finiteIndex (Subgroup.zpowers a))

end MathlibExt.GroupTheory.Shortening.Internal
