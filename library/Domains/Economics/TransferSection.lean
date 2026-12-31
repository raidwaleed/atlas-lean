/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ContingentCommodityEconomy
public import Domains.Economics.Consumer.BudgetSetCompact
public import Domains.Economics.Exchange.CompetitiveEquilibrium
public import MathlibExt.Geometry.Manifold.Instances.Grassmannian
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Extended excess demand with a transfer plane

A commodity is a good at a node. We use `none` for date zero and `some r` for state `r` at
date one. Plans and prices have the coordinatewise order. We pass to Euclidean space for
orthogonal projection and represent matrices by their columns.
-/

@[expose] public section

noncomputable section

open Set MathlibExt.Economics

namespace TransferSection

/-- **Two-period real-asset economy with a distinguished consumer.** There are finitely many
consumers, at least one, `L ≥ 1` goods at each node, `s ≥ 2` states and `1 ≤ J < s` assets.
Each consumer has a strictly positive endowment and a continuous, strictly increasing,
strictly concave utility on the nonnegative orthant of dimension `L * (1 + s)`. Deliveries
are arbitrary real bundles, with no rank condition on their values.

Source: the repository page `extended-excess-demand-with-a-transfer-plane.md` credits
[D. Duffie and W. Shafer, *Equilibrium in incomplete markets: I. A basic model of generic
existence*][duffie1985equilibrium] (not read; unverified) for the economic setting. -/
structure Economy (I : Type*) [Fintype I] (L s J : ℕ) extends
    ContingentCommodityEconomy I (Fin s) L true where
  /-- There are at least two states at date one. -/
  two_le_states : 2 ≤ s
  /-- There is at least one real asset. -/
  one_le_assets : 1 ≤ J
  /-- There are fewer assets than states. -/
  assets_lt_states : J < s
  /-- Each consumer has a positive endowment in every contingent commodity. -/
  endowment_pos : ∀ i c, 0 < endowment i c
  /-- Utilities are continuous on the consumption set. -/
  continuous : ∀ i, ContinuousOn (utility i) (Ici 0)
  /-- A coordinatewise increase with at least one strict increase raises utility. -/
  increasing : ∀ i, StrictMonoOn (utility i) (Ici 0)
  /-- Utilities are strictly concave on the consumption set. -/
  concave : ∀ i, StrictConcaveOn ℝ (Ici 0) (utility i)
  /-- `delivery r j` is the bundle delivered by asset `j` in state `r`. -/
  delivery : Fin s → Fin J → Fin L → ℝ
  /-- The consumer who faces no transfer constraint. -/
  exempt : I

/-- The open price simplex: strictly positive contingent prices summing to one. -/
abbrev Price (L s : ℕ) :=
  {p : Fin L × Option (Fin s) → ℝ // (∀ c, 0 < p c) ∧ ∑ c, p c = 1}

variable {I : Type*} [Fintype I] {L s J : ℕ}

/-- The value of a bundle in state `r`, using only that state's date-one prices. -/
def stateValue (p : Price L s) (r : Fin s) (y : Fin L → ℝ) : ℝ :=
  (fun l => p.val (l, some r)) ⬝ᵥ y

/-- The commodity hyperplane `D` of vectors whose coordinates sum to zero. -/
def zeroSum (L s : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin L × Option (Fin s))) :=
  LinearMap.ker (∑ c : Fin L × Option (Fin s), (EuclideanSpace.proj (𝕜 := ℝ) c).toLinearMap)

/-- The subspace represented by `M`, in Euclidean coordinates for orthogonal projection. -/
def plane (M : RealGrassmannian J s) : Submodule ℝ (EuclideanSpace ℝ (Fin s)) :=
  (M : Submodule ℝ (Fin s → ℝ)).comap (WithLp.linearEquiv 2 ℝ (Fin s → ℝ)).toLinearMap

namespace Economy

variable (E : Economy I L s J) (p : Price L s) (M : RealGrassmannian J s)

/-- The nonnegative plans costing at most the value of consumer `i`'s endowment. Unless `i`
is the distinguished consumer, the vector of state values of net trades must also lie in `M`.
There are no separate date-zero or statewise budget inequalities. -/
def budget (i : I) : Set (Fin L × Option (Fin s) → ℝ) :=
  Consumer.nonnegBudgetSet p.val (p.val ⬝ᵥ E.endowment i) ∩
    {x | i ≠ E.exempt → (fun r => stateValue p r fun l =>
      x (l, some r) - E.endowment i (l, some r)) ∈ (M : Submodule ℝ (Fin s → ℝ))}

/-- A utility-maximizing plan in consumer `i`'s budget at the given prices and transfer plane. -/
def demand (i : I) : {x // x ∈ E.budget p M i ∧ IsMaxOn (E.utility i) (E.budget p M i) x} := by
  have hne : (E.budget p M i).Nonempty := by
    refine ⟨E.endowment i, ⟨E.endowment_nonneg i, le_rfl⟩, fun _ => ?_⟩
    simp only [stateValue, sub_self, dotProduct_zero']
    exact (M : Submodule ℝ (Fin s → ℝ)).zero_mem
  have hc : IsCompact (E.budget p M i) := by
    refine (Consumer.isCompact_nonnegBudgetSet p.property.1).inter_right ?_
    have ht : Continuous fun x : Fin L × Option (Fin s) → ℝ => fun r =>
        stateValue p r fun l => x (l, some r) - E.endowment i (l, some r) :=
      continuous_pi fun r => continuous_const.dotProduct (continuous_pi fun l =>
        (continuous_apply (l, some r)).sub continuous_const)
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      (M : Submodule ℝ (Fin s → ℝ)).isClosed_of_finiteDimensional.preimage ht
  exact Classical.indefiniteDescription _ (hc.exists_isMaxOn hne
    ((E.continuous i).mono fun _ hx => hx.1.1))

/-- The state-payoff matrix `V(p₁)` by columns. Entry `(r,j)` values the physical delivery of
asset `j` in state `r` at the date-one prices for that state. -/
def payoff (j : Fin J) : EuclideanSpace ℝ (Fin s) :=
  WithLp.toLp 2 fun r => stateValue p r (E.delivery r j)

/-- The orthogonal projection onto `D` of aggregate demand minus aggregate endowment. -/
def projectedDemand : zeroSum L s :=
  (zeroSum L s).orthogonalProjectionOnto (WithLp.toLp 2
    (E.toExchangeEconomy.allocationExcess fun i => (E.demand p M i).val))

/-- **Extended excess demand with a transfer plane.** In a two-period real-asset `Economy`
with strictly positive endowments and continuous, strictly increasing, strictly concave
utilities on the nonnegative orthant, let `p` be a strictly positive normalized price and
`M` a `J`-plane. All consumers maximize utility under the present-value budget. All except
the distinguished consumer must keep their state transfers in `M`.

The first component projects the sum of individual net demands orthogonally onto `D`, the
zero-sum commodity hyperplane. The second has columns `v - P_M v` in the orthogonal
complement of `M`, where `P_M` is orthogonal projection and `v` ranges over the columns
of the state-payoff matrix at date-one prices. -/
def sectionValue : ↥(zeroSum L s) × (Fin J → ↥((plane M)ᗮ)) :=
  (E.projectedDemand p M, fun j =>
    ⟨E.payoff p j - (plane M).starProjection (E.payoff p j),
      (plane M).sub_starProjection_mem_orthogonal _⟩)

/-- **Fixed-target excess demand.** The arguments `(p, M, B)` form the incidence space:
`p` is in the open price simplex, `M` is a `J`-plane, and each of the `J` columns of `B`
lies in `M`, equivalently `im B ⊆ M`. The first component is the projected aggregate excess
demand of `sectionValue`. The second is `B - V(p₁)`, so the target is the fixed product of
`D` and the space of real `s`-by-`J` matrices. -/
def fixedValue (B : Fin J → ↥(plane M)) : ↥(zeroSum L s) × (Fin J → EuclideanSpace ℝ (Fin s)) :=
  (E.projectedDemand p M, fun j => (B j).val - E.payoff p j)

/-- At every strictly positive normalized price and transfer plane of a two-period real-asset
`Economy`, the extended section vanishes exactly when an incident matrix makes the fixed-target
map vanish. No independence of the asset payoff columns is needed. -/
theorem fixed_target_equivalence :
    E.sectionValue p M = 0 ↔ ∃ B, E.fixedValue p M B = 0 := by
  constructor
  · intro h
    refine ⟨fun j => (plane M).orthogonalProjectionOnto (E.payoff p j), ?_⟩
    have hz := congrArg Prod.fst h
    refine Prod.ext hz ?_
    funext j
    have hj := congrArg (fun y => (y.2 j).val) h
    change E.payoff p j - (plane M).starProjection (E.payoff p j) = 0 at hj
    exact sub_eq_zero.mpr (sub_eq_zero.mp hj).symm
  · rintro ⟨B, h⟩
    have hz := congrArg Prod.fst h
    refine Prod.ext hz ?_
    funext j
    apply Subtype.ext
    have hj := congrArg (fun y => y.2 j) h
    change (B j).val - E.payoff p j = 0 at hj
    have hmem : E.payoff p j ∈ plane M := (sub_eq_zero.mp hj) ▸ (B j).property
    exact sub_eq_zero.mpr ((plane M).starProjection_eq_self_iff.mpr hmem).symm

end Economy

end TransferSection
