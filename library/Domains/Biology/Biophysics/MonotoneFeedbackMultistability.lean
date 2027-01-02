/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.MonotoneFeedbackEquilibria
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Perfect

import MathlibExt.Analysis.ODE.TubeBootstrap
import MathlibExt.LinearAlgebra.Matrix.DotProductNorm
import MathlibExt.LinearAlgebra.Matrix.SylvesterEquation
import MathlibExt.MeasureTheory.Measure.PointwiseHolderImages
import Mathlib.Analysis.Asymptotics.Prod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.Topology.Algebra.Order.Polynomial
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-!
# Generic convergence of monotone positive feedback loops

Close a monotone single-input single-output system `ẋ = f(x, u)`, `y = h(x)` with a non-degenerate
input-to-state characteristic `kX` by the positive feedback `u = y`. If the input/output
characteristic `kY = h ∘ kX` has non-degenerate fixed points, the closed loop is strongly monotone
and its trajectories are bounded, then almost every trajectory converges to an equilibrium `kX u`
with `kY u = u` and `kY'(u) < 1`.

## Main results

* `HasNondegenerateFixedPoints`: at its fixed points in `U` the map is differentiable within `U`,
  with derivative different from `1`.
* `ae_tendsto_stableEquilibrium`: almost every closed-loop trajectory converges to an equilibrium
  that corresponds to a fixed point `u` with `kY'(u) < 1`.

## Implementation notes

The closed loop is a semiflow on the closed state space, continuous in time and in the initial
point. The state space need not be convex or open, so the argument uses the order only between
points of the state space.

*Almost every trajectory converges.* For a strongly monotone semiflow with bounded orbits, limit
sets are unordered, and for `x < y` with nonconvergent orbits every limit point of `x` lies below
every limit point of `y`. Equilibria correspond to fixed points of `kY`, which are isolated because
`kY' ≠ 1` there, so an orbit whose limit points are all equilibria converges. The nonconvergent
points are therefore covered by countably many sets in which no two points differ by an interior
vector of the cone. A line in an interior direction meets the closure of such a set at most once,
so the set is null by Fubini's theorem.

*Equilibria with `kY'(u) > 1` attract a null set.* Monotonicity makes `kX` continuous within `U`;
differentiating `f(kX u, u) = 0` gives `det (-A) = det (-B) * (1 - kY'(u))`, where `A` and `B` are
the linearizations of the closed and open loops at `kX u`. An equilibrium of a `C¹` field with
linearization `L` attracts a null set if `det (-L) < 0`: a quadratic form from a shifted Lyapunov
equation grows along differences of solutions that stay near the equilibrium, so no two of their
initial points differ by a vector on which it is positive. For the open loop at the constant input
`u` the whole state space, which has positive measure, is attracted, and `det B ≠ 0`, so
`det (-B) > 0`; hence `det (-A) < 0` and the closed-loop basin is null.

## References

* D. Angeli, E. D. Sontag, *Multi-stability in monotone input/output systems*, Systems Control
  Lett. 51 (2004) 185–202, Theorem 3 (arXiv:q-bio/0309002).
* D. Angeli, J. E. Ferrell Jr., E. D. Sontag, *Detection of multistability, bifurcations, and
  hysteresis in a large class of biological positive-feedback systems*, Proc. Natl. Acad. Sci. USA
  101 (2004) 1822–1827.
* M. W. Hirsch, *Stability and convergence in strongly monotone dynamical systems*, J. Reine
  Angew. Math. 383 (1988) 1–53, for the generic convergence of strongly monotone flows.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.MonotoneFeedbackMultistabilityWanted

open MeasureTheory Filter Topology
open MathlibExt.Dynamics.MonotoneFeedbackEquilibria

variable {n : ℕ}

/-- A map `k` has non-degenerate fixed points on `U`: at every `u ∈ U` with `k u = u`, `k` is
differentiable within `U` and its derivative `k'(u)` within `U` is not `1`. -/
def HasNondegenerateFixedPoints (U : Set ℝ) (k : ℝ → ℝ) : Prop :=
  ∀ u ∈ U, k u = u → DifferentiableWithinAt ℝ k U u ∧ derivWithin k U u ≠ 1

section Helpers

open Set Metric Asymptotics

section Semiflow

variable {E : Type*} [NormedAddCommGroup E] {K X : Set E} {Φ : ℝ → E → E}

/-- `Φ` is a continuous semiflow on the closed set `X` with bounded orbits that is strongly monotone
for the order `x ≤ y ↔ y - x ∈ K`, where `K` is closed, pointed and closed under addition. -/
private structure IsStrongSemiflow (K X : Set E) (Φ : ℝ → E → E) : Prop where
  closed_cone : IsClosed K
  zero_mem : (0 : E) ∈ K
  add_mem : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K
  pointed : ∀ a, a ∈ K → -a ∈ K → a = 0
  closed_space : IsClosed X
  map_zero : ∀ x ∈ X, Φ 0 x = x
  map_mem : ∀ t, 0 ≤ t → ∀ x ∈ X, Φ t x ∈ X
  map_add : ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → ∀ x ∈ X, Φ (t + s) x = Φ s (Φ t x)
  continuousOn : ContinuousOn (fun p : ℝ × E => Φ p.1 p.2) (Ici 0 ×ˢ X)
  bounded : ∀ x ∈ X, ∃ R, ∀ t, 0 ≤ t → ‖Φ t x‖ ≤ R
  strong : ∀ x ∈ X, ∀ y ∈ X, y - x ∈ K → x ≠ y → ∀ t, 0 < t → Φ t y - Φ t x ∈ interior K

/-- `p` belongs to the `ω`-limit set of the orbit of `x`. -/
private def IsLimitPt (Φ : ℝ → E → E) (x p : E) : Prop :=
  MapClusterPt p atTop fun t => Φ t x

private theorem isLimitPt_iff {x p : E} : IsLimitPt Φ x p ↔
    ∃ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop ∧ Tendsto (fun t => Φ t x) U (𝓝 p) :=
  mapClusterPt_iff_ultrafilter

private theorem IsLimitPt.eq_of_tendsto {x a p : E} (ha : IsLimitPt Φ x a)
    (h : Tendsto (fun t => Φ t x) atTop (𝓝 p)) : a = p := by
  obtain ⟨U, hU, hUa⟩ := isLimitPt_iff.1 ha
  exact tendsto_nhds_unique hUa (h.mono_left hU)

private theorem IsLimitPt.exists_time {x p : E} (hp : IsLimitPt Φ x p) {W : E → Prop}
    (hW : ∀ᶠ z in 𝓝 p, W z) (T : ℝ) : ∃ t, T ≤ t ∧ W (Φ t x) := by
  obtain ⟨t, h1, h2⟩ := ((mapClusterPt_iff_frequently.1 hp _ hW).and_eventually
    (eventually_ge_atTop T)).exists
  exact ⟨t, h2, h1⟩

namespace IsStrongSemiflow

private theorem trans (S : IsStrongSemiflow K X Φ) {a b c : E} (h1 : b - a ∈ K) (h2 : c - b ∈ K) :
    c - a ∈ K := by
  have := S.add_mem _ h2 _ h1
  rwa [sub_add_sub_cancel] at this

private theorem antisymm (S : IsStrongSemiflow K X Φ) {a b : E} (h1 : b - a ∈ K) (h2 : a - b ∈ K) :
    a = b := by
  have := S.pointed _ h1 (by rwa [neg_sub])
  exact (sub_eq_zero.1 this).symm

private theorem zero_notMem_interior [NormedSpace ℝ E] (S : IsStrongSemiflow K X Φ) {d : E}
    (hd0 : d ≠ 0) :
    (0 : E) ∉ interior K := by
  intro h
  have h1 : Tendsto (fun c : ℝ => c • d) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun c : ℝ => c • d := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hK := isOpen_interior.mem_nhds h
  have h2 : Tendsto (fun c : ℝ => -(c • d)) (𝓝[>] 0) (𝓝 0) := by simpa using h1.neg
  obtain ⟨c, ⟨hc1, hc2⟩, hc0⟩ :=
    (((h1.eventually hK).and (h2.eventually hK)).and self_mem_nhdsWithin).exists
  have hc0 : 0 < c := hc0
  have := S.pointed (c • d) (interior_subset hc1) (interior_subset hc2)
  exact hd0 ((smul_eq_zero.1 this).resolve_left hc0.ne')

private theorem mono (S : IsStrongSemiflow K X Φ) {x y : E} (hx : x ∈ X) (hy : y ∈ X)
    (h : y - x ∈ K)
    {t : ℝ} (ht : 0 ≤ t) : Φ t y - Φ t x ∈ K := by
  rcases eq_or_ne x y with rfl | hne
  · simpa using S.zero_mem
  rcases ht.eq_or_lt with rfl | ht
  · rwa [S.map_zero x hx, S.map_zero y hy]
  · exact interior_subset (S.strong x hx y hy h hne t ht)

private theorem continuousOn_orbit (S : IsStrongSemiflow K X Φ) {x : E} (hx : x ∈ X) :
    ContinuousOn (fun t => Φ t x) (Ici 0) :=
  S.continuousOn.comp (f := fun t : ℝ => (t, x)) (by fun_prop) fun _ ht => ⟨ht, hx⟩

private theorem continuousOn_time (S : IsStrongSemiflow K X Φ) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (Φ t) X :=
  S.continuousOn.comp (f := fun x : E => (t, x)) (by fun_prop) fun _ hx => ⟨ht, hx⟩

private theorem mem_of_tendsto (S : IsStrongSemiflow K X Φ) {x p : E} (hx : x ∈ X) {l : Filter ℝ}
    [l.NeBot] (hl : l ≤ atTop) (h : Tendsto (fun t => Φ t x) l (𝓝 p)) : p ∈ X :=
  S.closed_space.mem_of_tendsto h
    (((eventually_ge_atTop 0).filter_mono hl).mono fun t ht => S.map_mem t ht x hx)

private theorem mem_of_isLimitPt (S : IsStrongSemiflow K X Φ) {x p : E} (hx : x ∈ X)
    (h : IsLimitPt Φ x p) : p ∈ X := by
  obtain ⟨U, hU, hUp⟩ := isLimitPt_iff.1 h
  exact S.mem_of_tendsto hx hU hUp

private theorem tendsto_shift (S : IsStrongSemiflow K X Φ) {x p : E} (hx : x ∈ X) {l : Filter ℝ}
    [l.NeBot] (hl : l ≤ atTop) (h : Tendsto (fun t => Φ t x) l (𝓝 p)) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t => Φ (t + s) x) l (𝓝 (Φ s p)) := by
  have h0 : ∀ᶠ t in l, 0 ≤ t := (eventually_ge_atTop 0).filter_mono hl
  have h1 : Tendsto (fun t => Φ t x) l (𝓝[X] p) :=
    tendsto_nhdsWithin_iff.2 ⟨h, h0.mono fun t ht => S.map_mem t ht x hx⟩
  have h2 : Tendsto (Φ s) (𝓝[X] p) (𝓝 (Φ s p)) :=
    S.continuousOn_time hs p (S.mem_of_tendsto hx hl h)
  exact (h2.comp h1).congr' (h0.mono fun t ht => (S.map_add s hs t ht x hx).symm)

private theorem exists_tendsto_ultrafilter [ProperSpace E] (S : IsStrongSemiflow K X Φ) {x : E}
    (hx : x ∈ X) (U : Ultrafilter ℝ) (hU : (U : Filter ℝ) ≤ atTop) :
    ∃ p, Tendsto (fun t => Φ t x) U (𝓝 p) := by
  obtain ⟨R, hR⟩ := S.bounded x hx
  have h : ∀ᶠ t in (U : Filter ℝ), Φ t x ∈ closedBall (0 : E) R :=
    ((eventually_ge_atTop 0).filter_mono hU).mono fun t ht => by simpa using hR t ht
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0 : E) R).ultrafilter_le_nhds
    (U.map fun t => Φ t x) (tendsto_principal.2 h)
  exact ⟨p, hp⟩

private theorem exists_isLimitPt [ProperSpace E] (S : IsStrongSemiflow K X Φ) {x : E} (hx : x ∈ X) :
    ∃ p, IsLimitPt Φ x p := by
  obtain ⟨p, hp⟩ := S.exists_tendsto_ultrafilter hx (Ultrafilter.of atTop) (Ultrafilter.of_le _)
  exact ⟨p, isLimitPt_iff.2 ⟨_, Ultrafilter.of_le _, hp⟩⟩

private theorem exists_tendsto_of_unique [ProperSpace E] (S : IsStrongSemiflow K X Φ) {x : E}
    (hx : x ∈ X) (h : ∀ p q, IsLimitPt Φ x p → IsLimitPt Φ x q → p = q) :
    ∃ p, Tendsto (fun t => Φ t x) atTop (𝓝 p) := by
  obtain ⟨R, hR⟩ := S.bounded x hx
  obtain ⟨p, hp⟩ := S.exists_isLimitPt hx
  exact ⟨p, (isCompact_closedBall (0 : E) R).tendsto_nhds_of_unique_mapClusterPt
    ((eventually_ge_atTop 0).mono fun t ht => by simpa using hR t ht) fun q _ hq => h q p hq hp⟩

private theorem isLimitPt_map (S : IsStrongSemiflow K X Φ) {x p : E} (hx : x ∈ X)
    (h : IsLimitPt Φ x p) {s : ℝ} (hs : 0 ≤ s) : IsLimitPt Φ x (Φ s p) := by
  obtain ⟨U, hU, hUp⟩ := isLimitPt_iff.1 h
  refine isLimitPt_iff.2 ⟨U.map fun t => t + s,
    (tendsto_atTop_add_const_right atTop s tendsto_id).mono_left hU, ?_⟩
  exact tendsto_map'_iff.2 (S.tendsto_shift hx hU hUp hs)

private theorem map_eq_of_tendsto (S : IsStrongSemiflow K X Φ) {x p q : E} (hx : x ∈ X) {s : ℝ}
    (hs : 0 ≤ s) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    (hp : Tendsto (fun t => Φ t x) U (𝓝 p))
    (hq : Tendsto (fun t => Φ t x) (U.map fun t => t + -s) (𝓝 q)) : Φ s q = p := by
  have hV : ((U.map fun t => t + -s : Ultrafilter ℝ) : Filter ℝ) ≤ atTop :=
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id).mono_left hU
  have h3 : Tendsto (fun t => Φ (t + -s + s) x) U (𝓝 (Φ s q)) :=
    tendsto_map'_iff.1 (S.tendsto_shift hx hV hq hs)
  simp only [neg_add_cancel_right] at h3
  exact tendsto_nhds_unique h3 hp

private theorem exists_isLimitPt_map [ProperSpace E] (S : IsStrongSemiflow K X Φ) {x p : E}
    (hx : x ∈ X) (h : IsLimitPt Φ x p) {s : ℝ} (hs : 0 ≤ s) :
    ∃ q, IsLimitPt Φ x q ∧ Φ s q = p := by
  obtain ⟨U, hU, hUp⟩ := isLimitPt_iff.1 h
  have hV : ((U.map fun t => t + -s : Ultrafilter ℝ) : Filter ℝ) ≤ atTop :=
    (tendsto_atTop_add_const_right atTop (-s) tendsto_id).mono_left hU
  obtain ⟨q, hq⟩ := S.exists_tendsto_ultrafilter hx _ hV
  exact ⟨q, isLimitPt_iff.2 ⟨_, hV, hq⟩, S.map_eq_of_tendsto hx hs hU hUp hq⟩

private theorem isClosed_limitPt (x : E) : IsClosed {p | IsLimitPt Φ x p} :=
  isClosed_setOfPred_clusterPt

private theorem isCompact_limitPt [ProperSpace E] (S : IsStrongSemiflow K X Φ) {x : E}
    (hx : x ∈ X) :
    IsCompact {p | IsLimitPt Φ x p} := by
  obtain ⟨R, hR⟩ := S.bounded x hx
  refine (isCompact_closedBall (0 : E) R).of_isClosed_subset (isClosed_limitPt x) fun p hp => ?_
  obtain ⟨U, hU, hUp⟩ := isLimitPt_iff.1 hp
  exact isClosed_closedBall.mem_of_tendsto hUp
    (((eventually_ge_atTop 0).filter_mono hU).mono fun t ht => by simpa using hR t ht)

/-- Convergence criterion: an orbit that moves up in the order at some time converges. -/
private theorem exists_tendsto_of_lt [ProperSpace E] (S : IsStrongSemiflow K X Φ) {x : E}
    (hx : x ∈ X)
    {T : ℝ} (hT : 0 < T) (h : Φ T x - x ∈ K) (hne : x ≠ Φ T x) :
    ∃ p, Tendsto (fun t => Φ t x) atTop (𝓝 p) := by
  have hTx := S.map_mem T hT.le x hx
  have h1 : Φ (1 + T) x - Φ 1 x ∈ interior K := by
    have := S.strong x hx _ hTx h hne 1 one_pos
    rwa [← S.map_add 1 zero_le_one T hT.le x hx, add_comm T 1] at this
  have hcont : ContinuousAt (fun r => Φ (1 + r) x - Φ 1 x) T := by
    have h2 : ContinuousAt (fun t => Φ t x) (1 + T) :=
      (S.continuousOn_orbit hx).continuousAt (Ici_mem_nhds (by linarith))
    have h3 : ContinuousAt (fun r : ℝ => Φ (1 + r) x) T :=
      ContinuousAt.comp (f := fun r : ℝ => 1 + r) (g := fun t => Φ t x) h2 (by fun_prop)
    exact h3.sub continuousAt_const
  obtain ⟨ε, hε, hball⟩ :=
    Metric.eventually_nhds_iff.1 (hcont.eventually (isOpen_interior.mem_nhds h1))
  obtain ⟨η, hη, hηε, hηT⟩ : ∃ η > 0, η < ε ∧ η ≤ T / 2 :=
    ⟨min (ε / 2) (T / 2), by positivity, (min_le_left _ _).trans_lt (by linarith),
      min_le_right _ _⟩
  have hstep : ∀ r, |r - T| ≤ η → ∀ t, 1 ≤ t → Φ (t + r) x - Φ t x ∈ K := by
    intro r hr t ht
    have hr0 : 0 ≤ r := by linarith [(abs_le.1 hr).1]
    have h2 : Φ (1 + r) x - Φ 1 x ∈ K :=
      interior_subset (hball (by rw [Real.dist_eq]; exact hr.trans_lt hηε))
    have h3 := S.mono (S.map_mem 1 zero_le_one x hx) (S.map_mem (1 + r) (by linarith) x hx) h2
      (t := t - 1) (by linarith)
    rwa [← S.map_add (t - 1) (by linarith) (1 + r) (by linarith) x hx,
      ← S.map_add (t - 1) (by linarith) 1 zero_le_one x hx,
      show 1 + r + (t - 1) = t + r by ring, show 1 + (t - 1) = t by ring] at h3
  have hiter : ∀ r, |r - T| ≤ η → ∀ k : ℕ, ∀ t, 1 ≤ t → Φ (t + k * r) x - Φ t x ∈ K := by
    intro r hr k
    have hr0 : 0 ≤ r := by linarith [(abs_le.1 hr).1]
    induction k with
    | zero => intro t _; simpa using S.zero_mem
    | succ k ih =>
      intro t ht
      have h2 := hstep r hr (t + k * r) (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hr0])
      rw [show t + ((k + 1 : ℕ) : ℝ) * r = t + k * r + r by push_cast; ring]
      exact S.trans (ih t ht) h2
  have hlarge : ∀ R, T ^ 2 / η ≤ R → ∀ t, 1 ≤ t → Φ (t + R) x - Φ t x ∈ K := by
    intro R hR t ht
    have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
    set k := ⌈R / T⌉₊
    have hk1 : R / T ≤ k := Nat.le_ceil _
    have hk2 : (k : ℝ) < R / T + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk0 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk1
    have hkT : R ≤ k * T := (div_le_iff₀ hT).1 hk1
    have hkT2 : k * T < R + T := by
      have := mul_lt_mul_of_pos_right hk2 hT
      rwa [add_mul, div_mul_cancel₀ _ hT.ne', one_mul] at this
    have hRη : T ^ 2 ≤ R * η := (div_le_iff₀ hη).1 hR
    have hTk : T ≤ k * η := by
      have h4 : T * T ≤ T * (k * η) := by
        nlinarith [mul_le_mul_of_nonneg_right hkT hη.le]
      exact le_of_mul_le_mul_left h4 hT
    have h3 : |R / k - T| ≤ η := by
      rw [abs_le]
      constructor
      · have : T - η ≤ R / k := by
          rw [le_div_iff₀ hk0]
          linarith
        linarith
      · have : R / k ≤ T := by
          rw [div_le_iff₀ hk0]
          linarith
        linarith
    have h5 := hiter (R / k) h3 k t ht
    rwa [mul_div_cancel₀ R hk0.ne'] at h5
  have hle : ∀ p q, IsLimitPt Φ x p → IsLimitPt Φ x q → q - p ∈ K := by
    intro p q hp hq
    obtain ⟨U, hU, hUp⟩ := isLimitPt_iff.1 hp
    obtain ⟨V, hV, hVq⟩ := isLimitPt_iff.1 hq
    have h2 : ∀ t, 1 ≤ t → q - Φ t x ∈ K := by
      intro t ht
      refine S.closed_cone.mem_of_tendsto (hVq.sub_const (Φ t x)) ?_
      filter_upwards [(eventually_ge_atTop (t + T ^ 2 / η)).filter_mono hV] with t' ht'
      have := hlarge (t' - t) (by linarith) t ht
      rwa [add_sub_cancel] at this
    refine S.closed_cone.mem_of_tendsto (hUp.const_sub q) ?_
    filter_upwards [(eventually_ge_atTop 1).filter_mono hU] with t ht using h2 t ht
  exact S.exists_tendsto_of_unique hx fun p q hp hq => S.antisymm (hle p q hp hq) (hle q p hq hp)

/-- If the orbits of `x < y` have the same limit along one ultrafilter of times, then that limit is
a rest point. -/
private theorem fixed_of_common_limit (S : IsStrongSemiflow K X Φ) {x y p : E} (hx : x ∈ X)
    (hy : y ∈ X) (h : y - x ∈ K) (hne : x ≠ y) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    (hxp : Tendsto (fun t => Φ t x) U (𝓝 p)) (hyp : Tendsto (fun t => Φ t y) U (𝓝 p)) :
    ∀ s, 0 ≤ s → Φ s p = p := by
  have hp : p ∈ X := S.mem_of_tendsto hx hU hxp
  have h1 := S.strong x hx y hy h hne 1 one_pos
  have hc : ∀ z ∈ X, ContinuousAt (fun r : ℝ => Φ (1 + r) z) 0 := by
    intro z hz
    have h2 : ContinuousAt (fun t => Φ t z) (1 + 0) :=
      (S.continuousOn_orbit hz).continuousAt (Ici_mem_nhds (by norm_num))
    exact ContinuousAt.comp (f := fun r : ℝ => 1 + r) (g := fun t => Φ t z) h2 (by fun_prop)
  have e1 : ∀ᶠ r in 𝓝 (0 : ℝ), Φ 1 y - Φ (1 + r) x ∈ interior K :=
    (continuousAt_const.sub (hc x hx)).eventually (isOpen_interior.mem_nhds (by simpa using h1))
  have e2 : ∀ᶠ r in 𝓝 (0 : ℝ), Φ (1 + r) y - Φ 1 x ∈ interior K :=
    ((hc y hy).sub continuousAt_const).eventually (isOpen_interior.mem_nhds (by simpa using h1))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  have hsmall : ∀ s, 0 ≤ s → s < ε → Φ s p = p := by
    intro s hs hsε
    obtain ⟨h2, h3⟩ := hball (y := s) (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg hs])
    have h1s : 0 ≤ 1 + s := by linarith
    have h4 : p - Φ s p ∈ K := by
      refine S.closed_cone.mem_of_tendsto (hyp.sub (S.tendsto_shift hx hU hxp hs)) ?_
      filter_upwards [(eventually_ge_atTop 1).filter_mono hU] with t ht
      have := S.mono (S.map_mem (1 + s) h1s x hx) (S.map_mem 1 zero_le_one y hy)
        (interior_subset h2) (t := t - 1) (by linarith)
      rwa [← S.map_add (t - 1) (by linarith) 1 zero_le_one y hy,
        ← S.map_add (t - 1) (by linarith) (1 + s) h1s x hx,
        show 1 + (t - 1) = t by ring, show 1 + s + (t - 1) = t + s by ring] at this
    have h5 : Φ s p - p ∈ K := by
      refine S.closed_cone.mem_of_tendsto ((S.tendsto_shift hy hU hyp hs).sub hxp) ?_
      filter_upwards [(eventually_ge_atTop 1).filter_mono hU] with t ht
      have := S.mono (S.map_mem 1 zero_le_one x hx) (S.map_mem (1 + s) h1s y hy)
        (interior_subset h3) (t := t - 1) (by linarith)
      rwa [← S.map_add (t - 1) (by linarith) 1 zero_le_one x hx,
        ← S.map_add (t - 1) (by linarith) (1 + s) h1s y hy,
        show 1 + (t - 1) = t by ring, show 1 + s + (t - 1) = t + s by ring] at this
    exact S.antisymm h4 h5
  intro s hs
  obtain ⟨k, hk⟩ := exists_nat_gt (s / ε)
  have hk0 : (0 : ℝ) < k := (by positivity : 0 ≤ s / ε).trans_lt hk
  have h6 : Φ (s / k) p = p := hsmall _ (by positivity) (by
    rw [div_lt_iff₀ hk0]
    rwa [div_lt_iff₀ hε, mul_comm] at hk)
  have h7 : ∀ m : ℕ, Φ (m * (s / k)) p = p := by
    intro m
    induction m with
    | zero => simpa using S.map_zero p hp
    | succ m ih =>
      rw [show ((m + 1 : ℕ) : ℝ) * (s / k) = m * (s / k) + s / k by push_cast; ring,
        S.map_add (s / k) (by positivity) (m * (s / k)) (by positivity) p hp, ih, h6]
  have := h7 k
  rwa [mul_div_cancel₀ s hk0.ne'] at this

/-- Limit sets are unordered. -/
private theorem eq_of_isLimitPt [NormedSpace ℝ E] [ProperSpace E]
    (S : IsStrongSemiflow K X Φ) {x a b : E} (hx : x ∈ X)
    (ha : IsLimitPt Φ x a) (hb : IsLimitPt Φ x b) (hab : b - a ∈ K) : a = b := by
  by_contra hne
  have h1 := S.strong a (S.mem_of_isLimitPt hx ha) b (S.mem_of_isLimitPt hx hb) hab hne 1 one_pos
  have hc : Continuous fun z : E × E => z.2 - z.1 := by fun_prop
  have hev : ∀ᶠ z in 𝓝 (Φ 1 a, Φ 1 b), z.2 - z.1 ∈ interior K :=
    hc.continuousAt.eventually (isOpen_interior.mem_nhds h1)
  rw [nhds_prod_eq] at hev
  obtain ⟨W1, hW1, W2, hW2, hW⟩ := eventually_prod_iff.1 hev
  obtain ⟨t1, ht1, ht1W⟩ := (S.isLimitPt_map hx ha zero_le_one).exists_time hW1 0
  obtain ⟨t2, ht2, ht2W⟩ := (S.isLimitPt_map hx hb zero_le_one).exists_time hW2 (t1 + 1)
  have h2 : Φ t2 x - Φ t1 x ∈ interior K := hW ht1W ht2W
  have h3 : Φ (t2 - t1) (Φ t1 x) = Φ t2 x := by
    rw [← S.map_add (t2 - t1) (by linarith) t1 ht1 x hx, add_sub_cancel]
  obtain ⟨p, hp⟩ := S.exists_tendsto_of_lt (S.map_mem t1 ht1 x hx) (T := t2 - t1) (by linarith)
    (by rw [h3]; exact interior_subset h2) (by
      rw [h3]
      intro h
      rw [← h, sub_self] at h2
      exact S.zero_notMem_interior (sub_ne_zero.2 hne) h2)
  have hp' : Tendsto (fun t => Φ t x) atTop (𝓝 p) := by
    have h4 : Tendsto (fun t => Φ (t1 + t) x) atTop (𝓝 p) :=
      hp.congr' ((eventually_ge_atTop 0).mono fun t ht => (S.map_add t ht t1 ht1 x hx).symm)
    refine (h4.comp (tendsto_atTop_add_const_right atTop (-t1) tendsto_id)).congr fun t => ?_
    simp
  exact hne ((ha.eq_of_tendsto hp').trans (hb.eq_of_tendsto hp').symm)

private theorem shift_le_forward (S : IsStrongSemiflow K X Φ) {x y : E} (hx : x ∈ X) (hy : y ∈ X)
    {T s : ℝ} (hT : 0 ≤ T) (hs : 0 ≤ s) (h : Φ T y - Φ (T + s) x ∈ K) {t : ℝ} (ht : T ≤ t) :
    Φ t y - Φ (t + s) x ∈ K := by
  have h1 : 0 ≤ t - T := by linarith
  have := S.mono (S.map_mem (T + s) (by linarith) x hx) (S.map_mem T hT y hy) h h1
  rwa [← S.map_add (t - T) h1 T hT y hy, ← S.map_add (t - T) h1 (T + s) (by linarith) x hx,
    show T + (t - T) = t by ring, show T + s + (t - T) = t + s by ring] at this

/-- If the orbits of `x < y` have different limits along one ultrafilter of times, then for every
`τ` the orbit of `y` eventually dominates every shift by at most `τ` of the orbit of `x`. -/
private theorem exists_shift_le [NormedSpace ℝ E] [ProperSpace E]
    (S : IsStrongSemiflow K X Φ) {x y a b : E} (hx : x ∈ X)
    (hy : y ∈ X) (h : y - x ∈ K) {U : Ultrafilter ℝ} (hU : (U : Filter ℝ) ≤ atTop)
    (hxa : Tendsto (fun t => Φ t x) U (𝓝 a)) (hyb : Tendsto (fun t => Φ t y) U (𝓝 b))
    (hab : a ≠ b) (τ : ℝ) :
    ∃ T, 0 ≤ T ∧ ∀ s, 0 ≤ s → s ≤ τ → Φ T y - Φ (T + s) x ∈ K := by
  let P : ℝ → Prop := fun τ => ∃ T, 0 ≤ T ∧ ∀ s, 0 ≤ s → s ≤ τ → Φ T y - Φ (T + s) x ∈ K
  have hP0 : P 0 := ⟨0, le_rfl, fun s h0 h1 => by
    obtain rfl : s = 0 := le_antisymm h1 h0
    rwa [add_zero, S.map_zero x hx, S.map_zero y hy]⟩
  have hPmono : ∀ τ τ', τ' ≤ τ → P τ → P τ' := fun τ τ' hle ⟨T, hT, hs⟩ =>
    ⟨T, hT, fun s h0 h1 => hs s h0 (h1.trans hle)⟩
  by_contra hcon
  have hcon : ¬ P τ := hcon
  let A : Set ℝ := {r | 0 ≤ r ∧ P r}
  have hA0 : (0 : ℝ) ∈ A := ⟨le_rfl, hP0⟩
  have hAb : BddAbove A :=
    ⟨τ, fun r hr => le_of_not_gt fun hlt => hcon (hPmono r τ hlt.le hr.2)⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sSup A := ⟨_, rfl⟩
  have hσ0 : 0 ≤ σ := hσ ▸ le_csSup hAb hA0
  have hlt : ∀ s, s < σ → P s := fun s hs => by
    obtain ⟨r, hr, hsr⟩ := exists_lt_of_lt_csSup ⟨0, hA0⟩ (hσ ▸ hs)
    exact hPmono r s hsr.le hr.2
  have hV : ((U.map fun t => t + -1 : Ultrafilter ℝ) : Filter ℝ) ≤ atTop :=
    (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).mono_left hU
  obtain ⟨a', ha'⟩ := S.exists_tendsto_ultrafilter hx _ hV
  obtain ⟨b', hb'⟩ := S.exists_tendsto_ultrafilter hy _ hV
  have haa : Φ 1 a' = a := S.map_eq_of_tendsto hx zero_le_one hU hxa ha'
  have hbb : Φ 1 b' = b := S.map_eq_of_tendsto hy zero_le_one hU hyb hb'
  have haX := S.mem_of_tendsto hx hU hxa
  have ha'X := S.mem_of_tendsto hx hV ha'
  have hb'X := S.mem_of_tendsto hy hV hb'
  have hle : ∀ s, 0 ≤ s → P s → b' - Φ s a' ∈ K := by
    rintro s hs ⟨T, hT, hTs⟩
    refine S.closed_cone.mem_of_tendsto (hb'.sub (S.tendsto_shift hx hV ha' hs)) ?_
    filter_upwards [(eventually_ge_atTop T).filter_mono hV] with t ht
    exact S.shift_le_forward hx hy hT hs (hTs s hs le_rfl) ht
  have hleσ : ∀ s, 0 ≤ s → s ≤ σ → b' - Φ s a' ∈ K := by
    intro s hs hsσ
    rcases hsσ.lt_or_eq with h1 | h1
    · exact hle s hs (hlt s h1)
    rcases hs.eq_or_lt with h2 | h2
    · exact hle s hs (h2 ▸ hP0)
    have : (𝓝[Ico 0 s] s).NeBot := right_nhdsWithin_Ico_neBot h2
    have h3 : Tendsto (fun r => Φ r a') (𝓝[Ico 0 s] s) (𝓝 (Φ s a')) :=
      (S.continuousOn_orbit ha'X s hs).mono Ico_subset_Ici_self
    refine S.closed_cone.mem_of_tendsto (h3.const_sub b') ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hle r hr.1 (hlt r (hr.2.trans_le hsσ))
  have hneq : ∀ s, 0 ≤ s → s ≤ σ → Φ s a' ≠ b' := by
    intro s hs hsσ heq
    have hca : IsLimitPt Φ x a' := isLimitPt_iff.2 ⟨_, hV, ha'⟩
    have hcb : IsLimitPt Φ x b' := heq ▸ S.isLimitPt_map hx hca hs
    have h0 := hleσ 0 le_rfl hσ0
    rw [S.map_zero a' ha'X] at h0
    have h1 := S.eq_of_isLimitPt hx hca hcb h0
    exact hab (by rw [← haa, ← hbb, h1])
  have hint : ∀ s ∈ Icc 0 σ, b - Φ s a ∈ interior K := by
    intro s hs
    have := S.strong _ (S.map_mem s hs.1 a' ha'X) b' hb'X (hleσ s hs.1 hs.2) (hneq s hs.1 hs.2) 1
      one_pos
    rwa [← S.map_add 1 zero_le_one s hs.1 a' ha'X, add_comm s 1,
      S.map_add s hs.1 1 zero_le_one a' ha'X, haa, hbb] at this
  let Q : E × E → ℝ → Prop := fun z s => z.1 ∈ X → 0 ≤ s → z.2 - Φ s z.1 ∈ interior K
  have hQ : ∀ s ∈ Icc 0 σ, ∀ᶠ w : (E × E) × ℝ in 𝓝 ((a, b), s), Q w.1 w.2 := by
    intro s hs
    have hc : ContinuousWithinAt (fun w : (E × E) × ℝ => w.1.2 - Φ w.2 w.1.1)
        {w | 0 ≤ w.2 ∧ w.1.1 ∈ X} ((a, b), s) := by
      refine ContinuousWithinAt.sub (by fun_prop) ?_
      have h1 : ContinuousWithinAt (fun p : ℝ × E => Φ p.1 p.2) (Ici 0 ×ˢ X) (s, a) :=
        S.continuousOn (s, a) ⟨hs.1, haX⟩
      exact ContinuousWithinAt.comp (f := fun w : (E × E) × ℝ => (w.2, w.1.1))
        (x := ((a, b), s)) h1 (by fun_prop) (fun w hw => ⟨hw.1, hw.2⟩)
    have h2 := hc.eventually (isOpen_interior.mem_nhds (hint s hs))
    rw [eventually_nhdsWithin_iff] at h2
    exact h2.mono fun w hw h1 h2 => hw ⟨h2, h1⟩
  have hQσ : ∀ᶠ s in 𝓝 σ, ∀ᶠ w : (E × E) × ℝ in 𝓝 ((a, b), s), Q w.1 w.2 := by
    have h1 := (hQ σ ⟨hσ0, le_rfl⟩).eventually_nhds
    have h2 : Continuous fun s : ℝ => ((a, b), s) := by fun_prop
    exact (h2.tendsto σ).eventually h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hQσ
  have hall : ∀ s ∈ Icc 0 (σ + ε / 2), ∀ᶠ w : (E × E) × ℝ in 𝓝 ((a, b), s), Q w.1 w.2 := by
    intro s hs
    rcases le_total s σ with h1 | h1
    · exact hQ s ⟨hs.1, h1⟩
    · exact hball (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [hs.2])
  have hev := isCompact_Icc.eventually_forall_of_forall_eventually hall
  have hpair : Tendsto (fun t => (Φ t x, Φ t y)) U (𝓝 (a, b)) := hxa.prodMk_nhds hyb
  obtain ⟨t, ht, ht0⟩ :=
    ((hpair.eventually hev).and ((eventually_ge_atTop 0).filter_mono hU)).exists
  have hbig : σ + ε / 2 ∈ A := ⟨by linarith, t, ht0, fun s h0 h1 => by
    have h2 : Φ t y - Φ s (Φ t x) ∈ K :=
      interior_subset (ht s ⟨h0, h1⟩ (S.map_mem t ht0 x hx) h0)
    rwa [← S.map_add s h0 t ht0 x hx] at h2⟩
  have := le_csSup hAb hbig
  rw [← hσ] at this
  linarith

/-- Limit set dichotomy: for `x < y`, if the limit set of `x` contains a point that is not at rest
and that of `y` has two points, then the whole limit set of `x` lies below that of `y`. -/
private theorem limitPt_le [NormedSpace ℝ E] [ProperSpace E]
    (S : IsStrongSemiflow K X Φ) {x y : E} (hx : x ∈ X)
    (hy : y ∈ X) (h : y - x ∈ K) (hne : x ≠ y)
    (hfix : ∃ p, IsLimitPt Φ x p ∧ ∃ s, 0 ≤ s ∧ Φ s p ≠ p)
    (hny : ∃ c d, IsLimitPt Φ y c ∧ IsLimitPt Φ y d ∧ c ≠ d) {a b : E} (ha : IsLimitPt Φ x a)
    (hb : IsLimitPt Φ y b) : b - a ∈ K := by
  obtain ⟨p, hp, s0, hs0, hps⟩ := hfix
  obtain ⟨U, hU, hUp⟩ := isLimitPt_iff.1 hp
  obtain ⟨q, hUq⟩ := S.exists_tendsto_ultrafilter hy U hU
  have hpq : p ≠ q := by
    intro hpq
    exact hps (S.fixed_of_common_limit hx hy h hne hU hUp (hpq ▸ hUq) s0 hs0)
  have hpX := S.mem_of_tendsto hx hU hUp
  have hqX := S.mem_of_tendsto hy hU hUq
  have hq : IsLimitPt Φ y q := isLimitPt_iff.2 ⟨U, hU, hUq⟩
  have h1 : ∀ s, 0 ≤ s → q - Φ s p ∈ K := by
    intro s hs
    obtain ⟨T, hT, hTs⟩ := S.exists_shift_le hx hy h hU hUp hUq hpq s
    refine S.closed_cone.mem_of_tendsto (hUq.sub (S.tendsto_shift hx hU hUp hs)) ?_
    filter_upwards [(eventually_ge_atTop T).filter_mono hU] with t ht
    exact S.shift_le_forward hx hy hT hs (hTs s hs le_rfl) ht
  have hsub : ∀ c, IsLimitPt Φ p c → IsLimitPt Φ x c := by
    intro c hc
    obtain ⟨V, hV, hVc⟩ := isLimitPt_iff.1 hc
    exact (isClosed_limitPt (Φ := Φ) x).mem_of_tendsto hVc
      (((eventually_ge_atTop 0).filter_mono hV).mono fun t ht => S.isLimitPt_map hx hp ht)
  have h2 : ∀ c, IsLimitPt Φ p c → q - c ∈ K := by
    intro c hc
    obtain ⟨V, hV, hVc⟩ := isLimitPt_iff.1 hc
    exact S.closed_cone.mem_of_tendsto (hVc.const_sub q)
      (((eventually_ge_atTop 0).filter_mono hV).mono fun t ht => h1 t ht)
  have h3 : ∀ c, IsLimitPt Φ p c → c ≠ q := by
    intro c hc hcq
    have h0 := h1 0 le_rfl
    rw [S.map_zero p hpX] at h0
    exact hpq (S.eq_of_isLimitPt hx hp (hcq ▸ hsub c hc) h0)
  have hsurj : ∀ z ∈ X, ∀ c, IsLimitPt Φ z c → ∀ s, 0 ≤ s → ∃ c', IsLimitPt Φ z c' ∧ c' ∈ X ∧
      Φ s c' = c := by
    intro z hz c hc s hs
    obtain ⟨c', hc', heq⟩ := S.exists_isLimitPt_map hz hc hs
    exact ⟨c', hc', S.mem_of_isLimitPt hz hc', heq⟩
  have h4 : ∀ c, IsLimitPt Φ p c → Φ 1 q - c ∈ interior K := by
    intro c hc
    obtain ⟨c', hc', hc'X, rfl⟩ := hsurj p hpX c hc 1 zero_le_one
    exact S.strong c' hc'X q hqX (h2 c' hc') (h3 c' hc') 1 one_pos
  have h5 : ∀ᶠ z in 𝓝 (Φ 1 q), ∀ c ∈ {c | IsLimitPt Φ p c}, z - c ∈ interior K := by
    refine (S.isCompact_limitPt hpX).eventually_forall_of_forall_eventually fun c hc => ?_
    have hc' : Continuous fun w : E × E => w.1 - w.2 := by fun_prop
    exact hc'.continuousAt.eventually (isOpen_interior.mem_nhds (h4 c hc))
  obtain ⟨t0, ht0, h6⟩ := (S.isLimitPt_map hy hq zero_le_one).exists_time h5 0
  have h7 : ∀ c d, IsLimitPt Φ p c → IsLimitPt Φ y d → d - c ∈ K := by
    intro c d hc hd
    obtain ⟨V, hV, hVd⟩ := isLimitPt_iff.1 hd
    refine S.closed_cone.mem_of_tendsto (hVd.sub_const c) ?_
    filter_upwards [(eventually_ge_atTop t0).filter_mono hV] with t ht
    have htt : 0 ≤ t - t0 := by linarith
    obtain ⟨c', hc', hc'X, rfl⟩ := hsurj p hpX c hc (t - t0) htt
    have := S.mono hc'X (S.map_mem t0 ht0 y hy) (interior_subset (h6 c' hc')) htt
    rwa [← S.map_add (t - t0) htt t0 ht0 y hy, add_sub_cancel] at this
  obtain ⟨c, hc⟩ := S.exists_isLimitPt hpX
  have h8 : ∀ d, IsLimitPt Φ y d → c ≠ d := by
    intro d hd hcd
    obtain ⟨c1, c2, hc1, hc2, hc12⟩ := hny
    have hcy : IsLimitPt Φ y c := hcd ▸ hd
    exact hc12 ((S.eq_of_isLimitPt hy hcy hc1 (h7 c c1 hc hc1)).symm.trans
      (S.eq_of_isLimitPt hy hcy hc2 (h7 c c2 hc hc2)))
  have h9 : ∀ d, IsLimitPt Φ y d → d - Φ 1 c ∈ interior K := by
    intro d hd
    obtain ⟨d', hd', hd'X, rfl⟩ := hsurj y hy d hd 1 zero_le_one
    exact S.strong c (S.mem_of_isLimitPt hpX hc) d' hd'X (h7 c d' hc hd') (h8 d' hd') 1 one_pos
  have h10 : ∀ᶠ z in 𝓝 (Φ 1 c), ∀ d ∈ {d | IsLimitPt Φ y d}, d - z ∈ interior K := by
    refine (S.isCompact_limitPt hy).eventually_forall_of_forall_eventually fun d hd => ?_
    have hc' : Continuous fun w : E × E => w.2 - w.1 := by fun_prop
    exact hc'.continuousAt.eventually (isOpen_interior.mem_nhds (h9 d hd))
  obtain ⟨t1, ht1, h11⟩ := (S.isLimitPt_map hx (hsub c hc) zero_le_one).exists_time h10 0
  obtain ⟨V, hV, hVa⟩ := isLimitPt_iff.1 ha
  refine S.closed_cone.mem_of_tendsto (hVa.const_sub b) ?_
  filter_upwards [(eventually_ge_atTop t1).filter_mono hV] with t ht
  have htt : 0 ≤ t - t1 := by linarith
  obtain ⟨b', hb', hb'X, rfl⟩ := hsurj y hy b hb (t - t1) htt
  have := S.mono (S.map_mem t1 ht1 x hx) hb'X (interior_subset (h11 b' hb')) htt
  rwa [← S.map_add (t - t1) htt t1 ht1 x hx, add_sub_cancel] at this

/-- An orbit whose limit points are isolated rest points converges. -/
private theorem exists_tendsto_of_isolated [ProperSpace E] (S : IsStrongSemiflow K X Φ) {x : E}
    (hx : x ∈ X) (hfix : ∀ p, IsLimitPt Φ x p → ∀ s, 0 ≤ s → Φ s p = p)
    (hiso : ∀ p ∈ X, (∀ s, 0 ≤ s → Φ s p = p) →
      ∃ r > 0, ∀ q ∈ X, (∀ s, 0 ≤ s → Φ s q = q) → dist q p < r → q = p) :
    ∃ p, Tendsto (fun t => Φ t x) atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := S.exists_isLimitPt hx
  obtain ⟨r, hr, hr'⟩ := hiso p (S.mem_of_isLimitPt hx hp) (hfix p hp)
  have key : ∀ q, IsLimitPt Φ x q → q = p := by
    intro q hq
    by_contra hqp
    have hqr : r ≤ dist q p :=
      le_of_not_gt fun h => hqp (hr' q (S.mem_of_isLimitPt hx hq) (hfix q hq) h)
    have hfreq : ∃ᶠ t in atTop, Φ t x ∈ sphere p (r / 2) := by
      rw [frequently_atTop]
      intro T
      obtain ⟨t1, ht1, h1⟩ := hp.exists_time (ball_mem_nhds p (half_pos hr)) (max T 0)
      obtain ⟨t2, ht2, h2⟩ := hq.exists_time (ball_mem_nhds q (half_pos hr)) t1
      have ho : ContinuousOn (fun t => Φ t x) (Icc t1 t2) :=
        (S.continuousOn_orbit hx).mono fun t ht => (le_max_right T 0).trans (ht1.trans ht.1)
      have hc : ContinuousOn (fun t => dist (Φ t x) p) (Icc t1 t2) :=
        continuous_dist.comp_continuousOn (ho.prodMk continuousOn_const)
      have h1' : dist (Φ t1 x) p < r / 2 := h1
      have h2' : dist (Φ t2 x) q < r / 2 := h2
      have h3 : r / 2 ∈ Icc (dist (Φ t1 x) p) (dist (Φ t2 x) p) := by
        refine ⟨h1'.le, ?_⟩
        have h4 := dist_triangle q (Φ t2 x) p
        rw [dist_comm q (Φ t2 x)] at h4
        linarith
      obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc ht2 hc h3
      exact ⟨t, (le_max_left T 0).trans (ht1.trans ht.1), hteq⟩
    obtain ⟨z, hz, hzc⟩ := (isCompact_sphere p (r / 2)).exists_mapClusterPt_of_frequently hfreq
    have hzd : dist z p = r / 2 := hz
    have hzp := hr' z (S.mem_of_isLimitPt hx hzc) (hfix z hzc) (by rw [hzd]; linarith)
    rw [hzp, dist_self] at hzd
    linarith
  exact S.exists_tendsto_of_unique hx fun a b ha hb => (key a ha).trans (key b hb).symm

end IsStrongSemiflow

end Semiflow

section Null

/-- A set is null if no difference of two of its points lies in the open set `O`, where `O` contains
an open half-line from `0`: each line in that direction meets the closure at most once. -/
private theorem volume_eq_zero_of_sub_notMem {S O : Set (Fin n → ℝ)} (hO : IsOpen O) {w : Fin n → ℝ}
    (hw : ∀ s : ℝ, 0 < s → s • w ∈ O) (hS : ∀ y ∈ S, ∀ z ∈ S, y - z ∉ O) : volume S = 0 := by
  have hC : ∀ y ∈ closure S, ∀ z ∈ closure S, y - z ∉ O := by
    intro y hy z hz hyz
    have h1 : (y, z) ∈ closure (S ×ˢ S) := by
      rw [closure_prod_eq]
      exact ⟨hy, hz⟩
    have hcont : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 - p.2 := by fun_prop
    obtain ⟨p, hp1, hp2⟩ := mem_closure_iff.1 h1 _ (hO.preimage hcont) hyz
    exact hS p.1 hp2.1 p.2 hp2.2 hp1
  have hae : ∀ᵐ y ∂(volume : Measure (Fin n → ℝ)), y ∈ (closure S)ᶜ := by
    refine ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ (Fin n → ℝ) w)
      (volume : Measure ℝ) volume isClosed_closure.measurableSet.compl fun y => ?_
    have hsub : {t : ℝ | y + t • w ∈ closure S}.Subsingleton := by
      have hlt : ∀ t1 t2 : ℝ, y + t1 • w ∈ closure S → y + t2 • w ∈ closure S → ¬ t1 < t2 := by
        intro t1 t2 h1 h2 h12
        refine hC _ h2 _ h1 ?_
        rw [add_sub_add_left_eq_sub, ← sub_smul]
        exact hw _ (sub_pos.2 h12)
      intro t1 h1 t2 h2
      exact le_antisymm (not_lt.1 (hlt t2 t1 h2 h1)) (not_lt.1 (hlt t1 t2 h1 h2))
    rw [ae_iff]
    refine measure_mono_null (fun t ht => ?_) (hsub.measure_zero volume)
    simpa using ht
  refine measure_mono_null subset_closure ?_
  rw [ae_iff] at hae
  exact measure_mono_null (fun y hy => by simpa using hy) hae

/-- Generic convergence: if the rest points are isolated, then the points whose orbit does not
converge form a null set. They are covered by countably many sets that contain no two points `y`,
`z` with `y - z` in the interior of the cone. -/
private theorem IsStrongSemiflow.volume_not_tendsto {K X : Set (Fin n → ℝ)}
    {Φ : ℝ → (Fin n → ℝ) → Fin n → ℝ} (S : IsStrongSemiflow K X Φ) {w : Fin n → ℝ}
    (hw : ∀ s : ℝ, 0 < s → s • w ∈ interior K)
    (hiso : ∀ p ∈ X, (∀ s, 0 ≤ s → Φ s p = p) →
      ∃ r > 0, ∀ q ∈ X, (∀ s, 0 ≤ s → Φ s q = q) → dist q p < r → q = p) :
    volume {x | x ∈ X ∧ ¬ ∃ p, Tendsto (fun t => Φ t x) atTop (𝓝 p)} = 0 := by
  let B := TopologicalSpace.countableBasis (Fin n → ℝ)
  let I : Set (Set (Fin n → ℝ) × Set (Fin n → ℝ)) :=
    {q | q ∈ B ×ˢ B ∧ ∀ b ∈ q.1, ∀ a ∈ q.2, a - b ∉ K}
  have hI : I.Countable := ((TopologicalSpace.countable_countableBasis _).prod
    (TopologicalSpace.countable_countableBasis _)).mono fun q hq => hq.1
  let N : Set (Fin n → ℝ) × Set (Fin n → ℝ) → Set (Fin n → ℝ) := fun q =>
    {x | x ∈ X ∧ (¬ ∃ p, Tendsto (fun t => Φ t x) atTop (𝓝 p)) ∧
      (∃ b ∈ q.1, IsLimitPt Φ x b) ∧ ∃ a ∈ q.2, IsLimitPt Φ x a}
  have htwo : ∀ x ∈ X, (¬ ∃ p, Tendsto (fun t => Φ t x) atTop (𝓝 p)) →
      ∃ c d, IsLimitPt Φ x c ∧ IsLimitPt Φ x d ∧ c ≠ d := by
    intro x hx hnc
    by_contra hcon
    push Not at hcon
    exact hnc (S.exists_tendsto_of_unique hx hcon)
  have hcover : {x | x ∈ X ∧ ¬ ∃ p, Tendsto (fun t => Φ t x) atTop (𝓝 p)} ⊆ ⋃ q ∈ I, N q := by
    rintro x ⟨hx, hnc⟩
    obtain ⟨c, d, hc, hd, hcd⟩ := htwo x hx hnc
    obtain ⟨b, a, hb, ha, hab⟩ : ∃ b a, IsLimitPt Φ x b ∧ IsLimitPt Φ x a ∧ a - b ∉ K := by
      by_cases h1 : d - c ∈ K
      · exact ⟨d, c, hd, hc, fun h2 => hcd (S.antisymm h1 h2)⟩
      · exact ⟨c, d, hc, hd, h1⟩
    have hcont : Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 - z.1 := by fun_prop
    have hopen := (S.closed_cone.preimage hcont).isOpen_compl
    obtain ⟨W1, hW1, W2, hW2, hW⟩ :=
      mem_nhds_prod_iff.1 (hopen.mem_nhds (x := (b, a)) hab)
    obtain ⟨B1, hB1, hbB1, hB1W⟩ :=
      (TopologicalSpace.isBasis_countableBasis _).mem_nhds_iff.1 hW1
    obtain ⟨B2, hB2, haB2, hB2W⟩ :=
      (TopologicalSpace.isBasis_countableBasis _).mem_nhds_iff.1 hW2
    refine mem_iUnion₂.2 ⟨(B1, B2), ⟨⟨hB1, hB2⟩, fun b' hb' a' ha' => ?_⟩, hx, hnc,
      ⟨b, hbB1, hb⟩, ⟨a, haB2, ha⟩⟩
    exact hW (mk_mem_prod (hB1W hb') (hB2W ha'))
  refine measure_mono_null hcover ((measure_biUnion_null_iff hI).2 fun q hq => ?_)
  refine volume_eq_zero_of_sub_notMem isOpen_interior hw ?_
  rintro y ⟨hy, hyn, -, a, haq, ha⟩ z ⟨hz, hzn, ⟨b, hbq, hb⟩, -⟩ hyz
  obtain ⟨c, d, hc, hd, hcd⟩ := htwo y hy hyn
  have hne : z ≠ y := by
    rintro rfl
    rw [sub_self] at hyz
    exact S.zero_notMem_interior (sub_ne_zero.2 hcd) hyz
  have hzfix : ∃ p, IsLimitPt Φ z p ∧ ∃ s, 0 ≤ s ∧ Φ s p ≠ p := by
    by_contra hcon
    push Not at hcon
    exact hzn (S.exists_tendsto_of_isolated hz hcon hiso)
  exact hq.2 b hbq a haq
    (S.limitPt_le hz hy (interior_subset hyz) hne hzfix ⟨c, d, hc, hd, hcd⟩ hb ha)

end Null

section Solutions

variable {G : (Fin n → ℝ) → Fin n → ℝ} {ξ η : Fin n → ℝ} {x y : ℝ → Fin n → ℝ}

private theorem solution_zero (h : IsSolution (fun z _ => G z) ξ x) : x 0 = ξ := by
  simpa using h.2 0 le_rfl

private theorem solution_hasDerivWithinAt (hG : Continuous G) (h : IsSolution (fun z _ => G z) ξ x)
    {t : ℝ} (ht : 0 ≤ t) : HasDerivWithinAt x (G (x t)) (Ici 0) t := by
  have hc : Continuous fun s => G (x s) := hG.comp h.1
  have h1 : HasDerivAt (fun t => ξ + ∫ s in (0 : ℝ)..t, G (x s)) (G (x t)) t :=
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add ξ
  exact h1.hasDerivWithinAt.congr (fun s hs => h.2 s hs) (h.2 t ht)

private theorem solution_hasDerivAt (hG : Continuous G) (h : IsSolution (fun z _ => G z) ξ x)
    {t : ℝ} (ht : 0 < t) : HasDerivAt x (G (x t)) t :=
  (solution_hasDerivWithinAt hG h ht.le).hasDerivAt (Ici_mem_nhds ht)

private theorem solution_hasDerivWithinAt_Ici (hG : Continuous G)
    (h : IsSolution (fun z _ => G z) ξ x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (G (x t)) (Ici t) t :=
  (solution_hasDerivWithinAt hG h ht).mono (Ici_subset_Ici.2 ht)

private theorem exists_lipschitzOnWith_closedBall (hG : ContDiff ℝ 1 G) (R : ℝ) :
    ∃ L, LipschitzOnWith L G (closedBall 0 R) :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _)
    hG.locallyLipschitz.locallyLipschitzOn

private theorem solution_unique (hG : ContDiff ℝ 1 G) (hx : IsSolution (fun z _ => G z) ξ x)
    (hy : IsSolution (fun z _ => G z) ξ y) {t : ℝ} (ht : 0 ≤ t) : x t = y t := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    hx.1.continuousOn
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := t)).exists_bound_of_continuousOn
    hy.1.continuousOn
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall hG (max C D)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => G)
    (s := fun _ => closedBall 0 (max C D)) (K := L) (a := 0) (b := t) (fun _ _ => hL)
    hx.1.continuousOn (fun s hs => solution_hasDerivWithinAt_Ici hG.continuous hx hs.1)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact (hC s (Ico_subset_Icc_self hs)).trans (le_max_left _ _))
    hy.1.continuousOn (fun s hs => solution_hasDerivWithinAt_Ici hG.continuous hy hs.1)
    (fun s hs => by
      rw [mem_closedBall_zero_iff]
      exact (hD s (Ico_subset_Icc_self hs)).trans (le_max_right _ _))
    (by rw [solution_zero hx, solution_zero hy]) ⟨ht, le_rfl⟩

private theorem solution_shift (hG : Continuous G) (h : IsSolution (fun z _ => G z) ξ x) {s : ℝ}
    (hs : 0 ≤ s) : IsSolution (fun z _ => G z) (x s) (fun t => x (t + s)) := by
  have hc : Continuous fun s => G (x s) := hG.comp h.1
  refine ⟨h.1.comp (continuous_id.add continuous_const), fun t ht => ?_⟩
  change x (t + s) = x s + ∫ r in (0 : ℝ)..t, G (x (r + s))
  rw [intervalIntegral.integral_comp_add_right (f := fun r => G (x r)) s, zero_add,
    h.2 (t + s) (by linarith), h.2 s hs, add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]

/-- Continuous dependence of solutions on time and on the initial point. -/
private theorem continuousOn_solutions (hG : ContDiff ℝ 1 G) {X : Set (Fin n → ℝ)}
    {ψ : ℝ → (Fin n → ℝ) → Fin n → ℝ}
    (hψ : ∀ ξ ∈ X, IsSolution (fun z _ => G z) ξ fun t => ψ t ξ) :
    ContinuousOn (fun p : ℝ × (Fin n → ℝ) => ψ p.1 p.2) (Ici 0 ×ˢ X) := by
  rintro ⟨t0, ξ0⟩ ⟨ht0, hξ0⟩
  have ht0 : 0 ≤ t0 := ht0
  have hξ0 : ξ0 ∈ X := hξ0
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := t0 + 1)).exists_bound_of_continuousOn
    (hψ ξ0 hξ0).1.continuousOn
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall hG (C + 1)
  have key : ∀ ξ ∈ X, dist ξ0 ξ * Real.exp (L * (t0 + 1)) < 1 → ∀ t ∈ Icc 0 (t0 + 1),
      dist (ψ t ξ0) (ψ t ξ) ≤ dist ξ0 ξ * Real.exp (L * (t0 + 1)) := by
    intro ξ hξ hlt t ht
    have h1 := MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap (v := fun _ => G)
      (f := fun t => ψ t ξ0) (g := fun t => ψ t ξ) (g' := fun t => G (ψ t ξ)) (K := L)
      (ε := 0) (δ := dist ξ0 ξ) (margin := 1) (T := t0 + 1) le_rfl one_pos
      (by rwa [gronwallBound_ε0])
      (fun s hs => hL.mono (closedBall_subset_closedBall' (by
        rw [dist_zero_right]
        linarith [hC s hs])))
      (hψ ξ0 hξ0).1.continuousOn
      (fun s hs => solution_hasDerivWithinAt_Ici hG.continuous (hψ ξ0 hξ0) hs.1)
      (hψ ξ hξ).1.continuousOn
      (fun s hs _ => ⟨solution_hasDerivWithinAt_Ici hG.continuous (hψ ξ hξ) hs.1,
        by rw [dist_self]⟩)
      (by rw [solution_zero (hψ ξ0 hξ0), solution_zero (hψ ξ hξ)]) t ht
    refine h1.2.trans ?_
    rw [gronwallBound_ε0]
    gcongr
    exact ht.2
  have hc1 : Continuous fun p : ℝ × (Fin n → ℝ) => dist ξ0 p.2 * Real.exp (L * (t0 + 1)) := by
    fun_prop
  have hc2 : Continuous fun p : ℝ × (Fin n → ℝ) => dist (ψ p.1 ξ0) (ψ t0 ξ0) :=
    ((hψ ξ0 hξ0).1.comp continuous_fst).dist continuous_const
  have hlim : Tendsto (fun p : ℝ × (Fin n → ℝ) =>
      dist ξ0 p.2 * Real.exp (L * (t0 + 1)) + dist (ψ p.1 ξ0) (ψ t0 ξ0))
      (𝓝[Ici 0 ×ˢ X] (t0, ξ0)) (𝓝 0) := by
    have h : Tendsto (fun p : ℝ × (Fin n → ℝ) =>
        dist ξ0 p.2 * Real.exp (L * (t0 + 1)) + dist (ψ p.1 ξ0) (ψ t0 ξ0)) (𝓝 (t0, ξ0))
        (𝓝 (dist ξ0 ξ0 * Real.exp (L * (t0 + 1)) + dist (ψ t0 ξ0) (ψ t0 ξ0))) :=
      (hc1.add hc2).tendsto (t0, ξ0)
    rw [dist_self, dist_self, zero_mul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝[Ici 0 ×ˢ X] (t0, ξ0),
      dist ξ0 p.2 * Real.exp (L * (t0 + 1)) < 1 :=
    nhdsWithin_le_nhds (hc1.continuousAt.eventually (Iio_mem_nhds (by simp)))
  have hev2 : ∀ᶠ p : ℝ × (Fin n → ℝ) in 𝓝[Ici 0 ×ˢ X] (t0, ξ0), p.1 < t0 + 1 :=
    nhdsWithin_le_nhds (continuous_fst.continuousAt.eventually (Iio_mem_nhds (by simp)))
  refine tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim)
  filter_upwards [hev1, hev2, self_mem_nhdsWithin] with p h1 h2 h3
  have h4 := key p.2 h3.2 h1 p.1 ⟨h3.1, h2.le⟩
  have h5 := dist_triangle_left (ψ p.1 p.2) (ψ t0 ξ0) (ψ p.1 ξ0)
  linarith

/-- Initial points of bounded solutions are controlled by later values. -/
private theorem dist_le_backward (hG : Continuous G) (hx : IsSolution (fun z _ => G z) ξ x)
    (hy : IsSolution (fun z _ => G z) η y) {R : ℝ} {L : NNReal}
    (hL : LipschitzOnWith L G (closedBall 0 R)) (hxR : ∀ t, 0 ≤ t → ‖x t‖ ≤ R)
    (hyR : ∀ t, 0 ≤ t → ‖y t‖ ≤ R) {N : ℝ} (hN : 0 ≤ N) :
    dist ξ η ≤ dist (x N) (y N) * Real.exp (L * N) := by
  have hd : ∀ {ζ : Fin n → ℝ} {z : ℝ → Fin n → ℝ}, IsSolution (fun z _ => G z) ζ z →
      ∀ t ∈ Ico 0 N, HasDerivWithinAt (fun t => z (N - t)) (-G (z (N - t))) (Ici t) t := by
    intro ζ z hz t ht
    exact ((solution_hasDerivAt hG hz (sub_pos.2 ht.2)).comp_const_sub N t).hasDerivWithinAt
  have h1 := dist_le_of_trajectories_ODE_of_mem (v := fun _ z => -G z)
    (s := fun _ => closedBall 0 R) (K := L) (f := fun t => x (N - t)) (g := fun t => y (N - t))
    (a := 0) (b := N) (δ := dist (x N) (y N)) (fun _ _ => hL.neg)
    (hx.1.comp (continuous_const.sub continuous_id)).continuousOn (hd hx)
    (fun t ht => by simpa using hxR (N - t) (by linarith [ht.2]))
    (hy.1.comp (continuous_const.sub continuous_id)).continuousOn (hd hy)
    (fun t ht => by simpa using hyR (N - t) (by linarith [ht.2]))
    (by simp) N ⟨hN, le_rfl⟩
  simpa [solution_zero hx, solution_zero hy] using h1

end Solutions

section Unstable

open Matrix

/-- If `det (-A) < 0`, then `A` has a complex eigenvalue with positive real part. -/
private theorem exists_spectrum_re_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : (-A).det < 0) :
    ∃ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), 0 < μ.re := by
  have h0 : A.charpoly.eval 0 < 0 := by
    rw [Matrix.eval_charpoly]
    simpa using hA
  have hn : Nonempty (Fin n) := by
    by_contra hcon
    have : IsEmpty (Fin n) := not_nonempty_iff.1 hcon
    rw [Matrix.det_isEmpty] at hA
    linarith
  have hdeg : 0 < A.charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim]
    exact_mod_cast Fintype.card_pos
  have htop := A.charpoly.tendsto_atTop_of_leadingCoeff_nonneg hdeg
    (by rw [A.charpoly_monic.leadingCoeff]; exact zero_le_one)
  obtain ⟨b, hb1, hb0⟩ := ((htop.eventually_gt_atTop 0).and (eventually_gt_atTop 0)).exists
  obtain ⟨l, hl, hl0⟩ := intermediate_value_Icc hb0.le
    (A.charpoly.continuous.continuousOn) ⟨h0.le, hb1.le⟩
  have hlpos : 0 < l := hl.1.lt_of_ne (by
    rintro rfl
    exact h0.ne hl0)
  refine ⟨algebraMap ℝ ℂ l, ?_, by simpa using hlpos⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map]
  have hroot : A.charpoly.IsRoot l := hl0
  exact hroot.map _

/-- A shift `γ > 0` such that no two eigenvalues of `A - γ` add up to `0` and `A - γ` keeps an
eigenvalue with positive real part. -/
private theorem exists_shift {A : Matrix (Fin n) (Fin n) ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) (hμre : 0 < μ.re) :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ a ∈ spectrum ℂ ((A - γ • 1).map (algebraMap ℝ ℂ)),
        ∀ b ∈ spectrum ℂ ((A - γ • 1).map (algebraMap ℝ ℂ)), a + b ≠ 0) ∧
      ∃ ν ∈ spectrum ℂ ((A - γ • 1).map (algebraMap ℝ ℂ)), 0 < ν.re := by
  set σA := spectrum ℂ (A.map (algebraMap ℝ ℂ)) with hσA
  have hfin : (σA ×ˢ σA).Finite := (Matrix.finite_spectrum _).prod (Matrix.finite_spectrum _)
  obtain ⟨γ, ⟨hγ0, hγμ⟩, hγS⟩ := (Set.Ioo_infinite hμre).exists_notMem_finite
    (hfin.image fun p : ℂ × ℂ => (p.1 + p.2).re / 2)
  have hmap : (A - γ • 1).map (algebraMap ℝ ℂ) =
      A.map (algebraMap ℝ ℂ) - algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) γ := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hmem (a : ℂ) : a ∈ spectrum ℂ ((A - γ • 1).map (algebraMap ℝ ℂ)) ↔ a + γ ∈ σA := by
    rw [hmap, ← spectrum.sub_singleton_eq, Set.mem_sub]
    constructor
    · rintro ⟨x, hx, y, rfl, rfl⟩
      rwa [sub_add_cancel]
    · intro h
      exact ⟨a + γ, h, γ, rfl, by ring⟩
  refine ⟨γ, hγ0, fun a ha b hb hab => hγS ⟨(a + γ, b + γ), ⟨(hmem a).1 ha, (hmem b).1 hb⟩, ?_⟩,
    μ - γ, (hmem _).2 (by simpa using hμ), by simp; linarith⟩
  have h1 : (a + b).re = 0 := by rw [hab, Complex.zero_re]
  simp only [Complex.add_re, Complex.ofReal_re] at h1 ⊢
  linarith

private theorem norm_sq_le_dotProduct_self (w : Fin n → ℝ) : ‖w‖ ^ 2 ≤ w ⬝ᵥ w := by
  have hnn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have h : ‖w‖ ≤ Real.sqrt (w ⬝ᵥ w) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => w j * w j) (fun j _ => mul_self_nonneg (w j))
      (Finset.mem_univ i)
  calc ‖w‖ ^ 2 ≤ Real.sqrt (w ⬝ᵥ w) ^ 2 := by gcongr
    _ = w ⬝ᵥ w := Real.sq_sqrt hnn

/-- Near an equilibrium the quadratic form `P` of the shifted Lyapunov equation grows exponentially
along differences of solutions, so it is not positive on the difference of the initial points of two
solutions that stay near the equilibrium. -/
private theorem exists_radius_quadratic_nonpos {G : (Fin n → ℝ) → Fin n → ℝ} (hG : ContDiff ℝ 1 G)
    {x₀ : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : HasFDerivAt G (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) x₀)
    {P : Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} (hP : Pᵀ = P) (hγ : 0 < γ)
    (hBP : (A - γ • 1)ᵀ * P + P * (A - γ • 1) = 1) :
    ∃ r > 0, ∀ ξ η x y, IsSolution (fun z _ => G z) ξ x → IsSolution (fun z _ => G z) η y →
      (∀ t, 0 ≤ t → x t ∈ ball x₀ r) → (∀ t, 0 ≤ t → y t ∈ ball x₀ r) →
      ¬ 0 < (ξ - η) ⬝ᵥ (P *ᵥ (ξ - η)) := by
  set B : Matrix (Fin n) (Fin n) ℝ := A - γ • 1 with hB
  set Kp : ℝ := ‖LinearMap.toContinuousLinearMap (Matrix.toLin' P)‖ with hKp
  set m : ℝ := (Fintype.card (Fin n) : ℝ) with hm
  have hKp0 : 0 ≤ Kp := norm_nonneg _
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨κ, hκ0, hκK⟩ : ∃ κ > 0, 2 * (m * Kp * κ) ≤ 1 := by
    refine ⟨1 / (2 * (m * Kp + 1)), by positivity, ?_⟩
    rw [mul_one_div, mul_div_assoc', div_le_one (by positivity)]
    linarith
  have hPw (w : Fin n → ℝ) : ‖P *ᵥ w‖ ≤ Kp * ‖w‖ := by
    have := (LinearMap.toContinuousLinearMap (Matrix.toLin' P)).le_opNorm w
    simpa [hKp, Matrix.toLin'_apply] using this
  have hstrict := hG.contDiffAt.hasStrictFDerivAt hA one_ne_zero
  obtain ⟨r, hr, hrem⟩ := Metric.eventually_nhds_iff.1 (hstrict.isLittleO.def hκ0)
  have hrem' : ∀ a ∈ ball x₀ r, ∀ b ∈ ball x₀ r,
      ‖G a - G b - A *ᵥ (a - b)‖ ≤ κ * ‖a - b‖ := by
    intro a ha b hb
    have := hrem (y := (a, b)) (by
      rw [Prod.dist_eq]
      exact max_lt ha hb)
    simpa [Matrix.toLin'_apply] using this
  have hgrowth : ∀ a ∈ ball x₀ r, ∀ b ∈ ball x₀ r,
      2 * γ * ((a - b) ⬝ᵥ (P *ᵥ (a - b))) ≤ 2 * ((P *ᵥ (a - b)) ⬝ᵥ (G a - G b)) := by
    intro a ha b hb
    have hr1 := hrem' a ha b hb
    set w := a - b with hw
    set q := G a - G b - A *ᵥ w with hq
    have hdecomp : G a - G b = B *ᵥ w + γ • w + q := by
      rw [hq, hB, sub_mulVec, smul_mulVec, one_mulVec]
      abel
    have hkey : w ⬝ᵥ w = 2 * ((P *ᵥ w) ⬝ᵥ (B *ᵥ w)) := by
      rw [← dotProduct_transpose_mul_add_mul_mulVec hP, hBP, one_mulVec]
    have hVw : w ⬝ᵥ (P *ᵥ w) = (P *ᵥ w) ⬝ᵥ w := dotProduct_comm _ _
    have hrb : |(P *ᵥ w) ⬝ᵥ q| ≤ m * Kp * κ * ‖w‖ ^ 2 := by
      calc |(P *ᵥ w) ⬝ᵥ q| ≤ m * ‖P *ᵥ w‖ * ‖q‖ :=
            abs_dotProduct_le_card_mul_norm_mul_norm _ _
        _ ≤ m * (Kp * ‖w‖) * (κ * ‖w‖) := by
            gcongr
            exact hPw w
        _ = m * Kp * κ * ‖w‖ ^ 2 := by ring
    have hnorm := norm_sq_le_dotProduct_self w
    have habs := abs_le.1 hrb
    have hsq : 2 * (m * Kp * κ) * ‖w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hκK (sq_nonneg ‖w‖)
      linarith
    rw [hdecomp, dotProduct_add, dotProduct_add, dotProduct_smul, smul_eq_mul, hVw]
    nlinarith
  refine ⟨r, hr, fun ξ η x y hx hy hxr hyr hpos => ?_⟩
  set V : ℝ → ℝ := fun t => (x t - y t) ⬝ᵥ (P *ᵥ (x t - y t)) with hV
  have hVcont : Continuous V := by
    have h1 := hx.1
    have h2 := hy.1
    simp only [hV, dotProduct, mulVec]
    fun_prop
  have hVd : ∀ t, 0 < t →
      HasDerivAt V (2 * ((P *ᵥ (x t - y t)) ⬝ᵥ (G (x t) - G (y t)))) t := by
    intro t ht
    have h1 := (solution_hasDerivAt hG.continuous hx ht).sub
      (solution_hasDerivAt hG.continuous hy ht)
    have h2 : HasDerivAt (fun t => P *ᵥ (x t - y t)) (P *ᵥ (G (x t) - G (y t))) t :=
      (LinearMap.toContinuousLinearMap (Matrix.toLin' P)).hasFDerivAt.comp_hasDerivAt t h1
    have h12 : HasDerivAt (fun s => (x - y) s ⬝ᵥ (P *ᵥ (x s - y s)))
        ((G (x t) - G (y t)) ⬝ᵥ (P *ᵥ (x t - y t)) +
          (x - y) t ⬝ᵥ (P *ᵥ (G (x t) - G (y t)))) t := by
      simp only [dotProduct, ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 h1 i).mul (hasDerivAt_pi.1 h2 i)
    refine h12.congr_deriv ?_
    have h3 : (x t - y t) ⬝ᵥ (P *ᵥ (G (x t) - G (y t))) =
        (P *ᵥ (x t - y t)) ⬝ᵥ (G (x t) - G (y t)) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hP]
    have h4 := dotProduct_comm (G (x t) - G (y t)) (P *ᵥ (x t - y t))
    simp only [Pi.sub_apply] at *
    linarith
  have hmono : MonotoneOn (fun t => Real.exp (-(2 * γ * t)) * V t) (Ici 0) := by
    have hd : ∀ t, 0 < t → HasDerivAt (fun t => Real.exp (-(2 * γ * t)) * V t)
        (Real.exp (-(2 * γ * t)) * (2 * ((P *ᵥ (x t - y t)) ⬝ᵥ (G (x t) - G (y t))) -
          2 * γ * V t)) t := by
      intro t ht
      have h1 : HasDerivAt (fun t : ℝ => -(2 * γ * t)) (-(2 * γ)) t := by
        simpa using ((hasDerivAt_id' t).const_mul (2 * γ)).fun_neg
      refine (h1.exp.mul (hVd t ht)).congr_deriv ?_
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ?_ ?_
    · intro t ht
      rw [interior_Ici] at ht
      exact (hd t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht : 0 < t := ht
      rw [(hd t ht).deriv]
      exact mul_nonneg (Real.exp_pos _).le
        (sub_nonneg.2 (hgrowth _ (hxr t ht.le) _ (hyr t ht.le)))
  have hbound : ∀ t, 0 ≤ t → V t ≤ m * (Kp * (2 * r)) * (2 * r) := by
    intro t ht
    have h1 : ‖x t - y t‖ ≤ 2 * r := by
      rw [← dist_eq_norm]
      have h2 := dist_triangle_right (x t) (y t) x₀
      have h3 : dist (x t) x₀ < r := hxr t ht
      have h4 : dist (y t) x₀ < r := hyr t ht
      linarith
    calc V t ≤ |(x t - y t) ⬝ᵥ (P *ᵥ (x t - y t))| := le_abs_self _
      _ ≤ m * ‖x t - y t‖ * ‖P *ᵥ (x t - y t)‖ := abs_dotProduct_le_card_mul_norm_mul_norm _ _
      _ ≤ m * ‖x t - y t‖ * (Kp * ‖x t - y t‖) := by
          gcongr
          exact hPw _
      _ = m * (Kp * ‖x t - y t‖) * ‖x t - y t‖ := by ring
      _ ≤ m * (Kp * (2 * r)) * (2 * r) := by gcongr
  have hV0 : V 0 = (ξ - η) ⬝ᵥ (P *ᵥ (ξ - η)) := by
    simp only [hV, solution_zero hx, solution_zero hy]
  have hlim : Tendsto (fun t => Real.exp (-(2 * γ * t)) * (m * (Kp * (2 * r)) * (2 * r))) atTop
      (𝓝 0) := by
    have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * γ))).mul_const
      (m * (Kp * (2 * r)) * (2 * r))
    simpa [Function.comp_def] using h1
  have hle : V 0 ≤ 0 := by
    refine ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht => ?_)
    have h1 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos _).le)
  rw [hV0] at hle
  linarith

/-- The basin of an equilibrium of a `C¹` field with linearization `A` is null if `det (-A) < 0`. -/
private theorem volume_basin_eq_zero {G : (Fin n → ℝ) → Fin n → ℝ} (hG : ContDiff ℝ 1 G)
    {x₀ : Fin n → ℝ} {A : (Fin n → ℝ) →L[ℝ] Fin n → ℝ} (hA : HasFDerivAt G A x₀)
    (hdet : LinearMap.det (-(A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) < 0) {S : Set (Fin n → ℝ)}
    (hS : ∀ ξ ∈ S, ∃ x, IsSolution (fun z _ => G z) ξ x ∧ Tendsto x atTop (𝓝 x₀)) :
    volume S = 0 := by
  set M : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)
    with hM
  have hMA : LinearMap.toContinuousLinearMap (Matrix.toLin' M) = A := by
    ext1 v
    simp [hM]
  have hdetM : (-M).det < 0 := by
    rw [hM, ← map_neg, LinearMap.det_toMatrix']
    exact hdet
  obtain ⟨μ, hμ, hμre⟩ := exists_spectrum_re_pos hdetM
  obtain ⟨γ, hγ0, hsum, ν, hν, hνre⟩ := exists_shift hμ hμre
  obtain ⟨P, hP, hBP⟩ := exists_transpose_mul_add_mul_eq hsum (D := 1) transpose_one
  obtain ⟨v, hv⟩ := exists_dotProduct_mulVec_pos hP hBP hν hνre
  obtain ⟨r, hr, hnonpos⟩ := exists_radius_quadratic_nonpos hG (hMA ▸ hA) hP hγ0 hBP
  -- the points whose solution stays in the ball for all times form a null set
  have hnull : volume {ξ | ∃ x, IsSolution (fun z _ => G z) ξ x ∧
      ∀ t, 0 ≤ t → x t ∈ ball x₀ r} = 0 := by
    refine volume_eq_zero_of_sub_notMem (O := {w | 0 < w ⬝ᵥ (P *ᵥ w)}) (w := v) ?_ ?_ ?_
    · refine isOpen_lt continuous_const ?_
      simp only [dotProduct, mulVec]
      fun_prop
    · intro s hs
      change 0 < (s • v) ⬝ᵥ (P *ᵥ (s • v))
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      positivity
    · rintro ξ ⟨x, hx, hxr⟩ η ⟨y, hy, hyr⟩
      exact hnonpos ξ η x y hx hy hxr hyr
  -- exhaust the basin
  choose! X hX hXlim using hS
  let T : ℕ → Set (Fin n → ℝ) := fun N =>
    {ξ | ξ ∈ S ∧ (∀ t, 0 ≤ t → ‖X ξ t‖ ≤ N) ∧ ∀ t, (N : ℝ) ≤ t → X ξ t ∈ ball x₀ r}
  have hcover : S ⊆ ⋃ N, T N := by
    intro ξ hξ
    obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 ((hXlim ξ hξ).eventually (ball_mem_nhds x₀ hr))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := t₀)).exists_bound_of_continuousOn
      (hX ξ hξ).1.continuousOn
    obtain ⟨N, hN⟩ := exists_nat_ge (max t₀ (max C (‖x₀‖ + r)))
    have hN1 : t₀ ≤ N := (le_max_left _ _).trans hN
    have hN2 : C ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hN3 : ‖x₀‖ + r ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
    refine mem_iUnion.2 ⟨N, hξ, fun t ht => ?_, fun t ht => ht₀ t (hN1.trans ht)⟩
    rcases le_total t t₀ with h | h
    · exact (hC t ⟨ht, h⟩).trans hN2
    · have h1 : dist (X ξ t) x₀ < r := ht₀ t h
      rw [dist_eq_norm] at h1
      have h2 := norm_le_norm_add_norm_sub' (X ξ t) x₀
      linarith
  refine measure_mono_null hcover (measure_iUnion_null fun N => ?_)
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall hG (N : ℝ)
  have hback : ∀ ξ ∈ T N, ∀ η ∈ T N,
      dist ξ η ≤ dist (X ξ N) (X η N) * Real.exp (L * N) := fun ξ hξ η hη =>
    dist_le_backward hG.continuous (hX ξ hξ.1) (hX η hη.1) hL hξ.2.1 hη.2.1 (Nat.cast_nonneg N)
  have himage : volume ((fun ξ => X ξ N) '' T N) = 0 := by
    refine measure_mono_null ?_ hnull
    rintro _ ⟨ξ, hξ, rfl⟩
    refine ⟨fun t => X ξ (t + N), solution_shift hG.continuous (hX ξ hξ.1) (Nat.cast_nonneg N),
      fun t ht => hξ.2.2 (t + N) (by linarith)⟩
  have hinj : InjOn (fun ξ => X ξ N) (T N) := by
    intro ξ hξ η hη h
    have h1 := hback ξ hξ η hη
    have h2 : X ξ N = X η N := h
    rw [h2, dist_self, zero_mul] at h1
    exact dist_le_zero.1 h1
  have hinv := hinj.leftInvOn_invFunOn
  have hsub : T N ⊆ Function.invFunOn (fun ξ => X ξ N) (T N) '' ((fun ξ => X ξ N) '' T N) := by
    intro ξ hξ
    exact ⟨X ξ N, ⟨ξ, hξ, rfl⟩, hinv hξ⟩
  refine measure_mono_null hsub (PointwiseHolderImages.volume_image_null himage ?_)
  rintro _ ⟨ξ, hξ, rfl⟩
  refine ⟨⟨Real.exp (L * N), (Real.exp_pos _).le⟩, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with b hb
  obtain ⟨η, hη, rfl⟩ := hb
  have h1 := hback ξ hξ η hη
  rw [hinv hξ, hinv hη]
  change dist ξ η ≤ Real.exp (L * N) * dist (X ξ N) (X η N)
  rwa [mul_comm]

end Unstable

section Characteristic

private theorem cone_zero_mem {K : Set (Fin n → ℝ)} (hK : IsPositivityCone K) :
    (0 : Fin n → ℝ) ∈ K := by
  obtain ⟨a, ha⟩ := hK.nonempty
  simpa using hK.smul_mem 0 le_rfl a ha

private theorem cone_add_mem {K : Set (Fin n → ℝ)} (hK : IsPositivityCone K)
    {a b : Fin n → ℝ} (ha : a ∈ K) (hb : b ∈ K) : a + b ∈ K := by
  have h1 := hK.smul_mem 2 zero_le_two _
    (hK.convex ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num))
  rw [smul_add, smul_smul, smul_smul] at h1
  norm_num at h1
  exact h1

/-- A positivity cone is normal: for some `c > 0`, `c * ‖a‖ ≤ ‖a + b‖` for all `a`, `b` in it. -/
private theorem cone_exists_mul_norm_le {K : Set (Fin n → ℝ)} (hK : IsPositivityCone K) :
    ∃ c > 0, ∀ a ∈ K, ∀ b ∈ K, c * ‖a‖ ≤ ‖a + b‖ := by
  have hcomp : IsCompact (K ∩ sphere 0 1) := (isCompact_sphere 0 1).inter_left hK.closed
  obtain ⟨c, hc, hcK⟩ : ∃ c > 0, ∀ a ∈ K ∩ sphere 0 1, c ≤ infDist (-a) K := by
    rcases (K ∩ sphere 0 1).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    have hcont : Continuous fun a : Fin n → ℝ => infDist (-a) K :=
      (continuous_infDist_pt K).comp continuous_neg
    obtain ⟨a, ha, hmin⟩ := hcomp.exists_isMinOn h hcont.continuousOn
    refine ⟨infDist (-a) K, ?_, fun b hb => hmin hb⟩
    refine (hK.closed.notMem_iff_infDist_pos hK.nonempty).1 fun hneg => ?_
    have h1 := hK.pointed a ha.1 hneg
    have h2 := ha.2
    rw [h1, mem_sphere, dist_self] at h2
    exact zero_ne_one h2
  refine ⟨c, hc, fun a ha b hb => ?_⟩
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have h1 := hcK (‖a‖⁻¹ • a) ⟨hK.smul_mem _ (by positivity) a ha, by
    rw [mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna.ne']⟩
  have h2 := h1.trans (infDist_le_dist_of_mem (hK.smul_mem ‖a‖⁻¹ (by positivity) b hb))
  rw [dist_eq_norm, ← neg_add', norm_neg, ← smul_add, norm_smul, norm_inv, norm_norm,
    inv_mul_eq_div, le_div_iff₀ hna] at h2
  exact h2

variable {sys : IOSystem n} {kX : ℝ → Fin n → ℝ}

private theorem isInput_const {U : Set ℝ} {u : ℝ} (hu : u ∈ U) : IsInput U fun _ => u :=
  ⟨measurable_const, fun _ => ⟨|u|, fun _ _ => le_rfl⟩, fun _ _ => hu⟩

private theorem isClosed_stateSpace (sys : IOSystem n) : IsClosed sys.X :=
  sys.closure_interior ▸ isClosed_closure

/-- The only equilibrium in `X` for the constant input `u ∈ U` is `kX u`. -/
private theorem eq_characteristic (hk : sys.IsNondegenerateCharacteristic kX) {u : ℝ}
    (hu : u ∈ sys.U)
    {x : Fin n → ℝ} (hx : x ∈ sys.X) (heq : sys.f x u = 0) : x = kX u := by
  have hSol : IsSolution (fun y _ => sys.f y u) x (fun _ => x) :=
    ⟨continuous_const, fun t _ => by simp [heq]⟩
  have hEq : (fun _ : ℝ => x) =ᶠ[atTop] fun t => sys.φ t x fun _ => u :=
    (eventually_ge_atTop 0).mono
      (sys.unique x hx _ (isInput_const hu) _ hSol fun _ _ => hx)
  exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds ((hk u hu).2.2.2.1 x hx) hEq

private theorem characteristic_mono (hmono : sys.IsMonotone)
    (hk : sys.IsNondegenerateCharacteristic kX)
    {u v : ℝ} (hu : u ∈ sys.U) (hv : v ∈ sys.U) (huv : u ≤ v) : kX v - kX u ∈ sys.K := by
  have hx := (hk u hu).1
  refine sys.cone.closed.mem_of_tendsto
    (((hk v hv).2.2.2.1 _ hx).sub ((hk u hu).2.2.2.1 _ hx)) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact hmono.1 _ hx _ hx _ _ (isInput_const hv) (isInput_const hu)
    (by rw [sub_self]; exact cone_zero_mem sys.cone) (fun _ _ => huv) t ht

/-- The input-to-state characteristic is continuous on `U`. -/
private theorem characteristic_continuousWithinAt (hmono : sys.IsMonotone)
    (hk : sys.IsNondegenerateCharacteristic kX) {u₀ : ℝ} (hu₀ : u₀ ∈ sys.U) :
    ContinuousWithinAt kX sys.U u₀ := by
  obtain ⟨c, hc, hcK⟩ := cone_exists_mul_norm_le sys.cone
  have h1 : ∃ C, ∀ᶠ u in 𝓝[sys.U] u₀, u₀ ≤ u → ‖kX u - kX u₀‖ ≤ C := by
    by_cases h : ∃ u₁ ∈ sys.U, u₀ < u₁
    · obtain ⟨u₁, hu₁, hlt⟩ := h
      refine ⟨‖kX u₁ - kX u₀‖ / c, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with u hu hu1 hle
      rw [le_div_iff₀ hc, mul_comm]
      have := hcK _ (characteristic_mono hmono hk hu₀ hu hle) _
        (characteristic_mono hmono hk hu hu₁ (le_of_lt hu1))
      rwa [sub_add_sub_cancel'] at this
    · refine ⟨0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu hle
      have : u = u₀ := le_antisymm (le_of_not_gt fun h' => h ⟨u, hu, h'⟩) hle
      simp [this]
  have h2 : ∃ C, ∀ᶠ u in 𝓝[sys.U] u₀, u ≤ u₀ → ‖kX u - kX u₀‖ ≤ C := by
    by_cases h : ∃ u₁ ∈ sys.U, u₁ < u₀
    · obtain ⟨u₁, hu₁, hlt⟩ := h
      refine ⟨‖kX u₀ - kX u₁‖ / c, ?_⟩
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hlt)] with u hu hu1 hle
      rw [le_div_iff₀ hc, mul_comm, norm_sub_rev]
      have := hcK _ (characteristic_mono hmono hk hu hu₀ hle) _
        (characteristic_mono hmono hk hu₁ hu (le_of_lt hu1))
      rwa [sub_add_sub_cancel] at this
    · refine ⟨0, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu hle
      have : u = u₀ := le_antisymm hle (le_of_not_gt fun h' => h ⟨u, hu, h'⟩)
      simp [this]
  obtain ⟨C₁, hC₁⟩ := h1
  obtain ⟨C₂, hC₂⟩ := h2
  have hC : ∀ᶠ u in 𝓝[sys.U] u₀, kX u ∈ closedBall (kX u₀) (max C₁ C₂) := by
    filter_upwards [hC₁, hC₂] with u a b
    rw [mem_closedBall, dist_eq_norm]
    rcases le_total u₀ u with h | h
    · exact (a h).trans (le_max_left _ _)
    · exact (b h).trans (le_max_right _ _)
  refine (isCompact_closedBall _ _).tendsto_nhds_of_unique_mapClusterPt hC fun p _ hp => ?_
  obtain ⟨W, hW, hWp⟩ := mapClusterPt_iff_ultrafilter.1 hp
  have hWU : ∀ᶠ u in (W : Filter ℝ), u ∈ sys.U := hW self_mem_nhdsWithin
  have hpX : p ∈ sys.X :=
    (isClosed_stateSpace sys).mem_of_tendsto hWp (hWU.mono fun u hu => (hk u hu).1)
  have hid : Tendsto (fun u : ℝ => u) W (𝓝 u₀) := hW.trans nhdsWithin_le_nhds
  refine eq_characteristic hk hu₀ hpX ?_
  have hlim : Tendsto (fun u => Function.uncurry sys.f (kX u, u)) W
      (𝓝 (Function.uncurry sys.f (p, u₀))) :=
    (sys.contDiff_f.continuous.tendsto _).comp (hWp.prodMk_nhds hid)
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (hWU.mono fun u hu => ((hk u hu).2.1).symm))

/-- The linearizations `A` of the closed loop and `B` of the open loop at the equilibrium of a fixed
point `u₀` of `kY` satisfy `det (-B) ≠ 0` and `det (-A) = det (-B) * (1 - kY'(u₀))`. -/
private theorem det_closedLoop (hmono : sys.IsMonotone) (hk : sys.IsNondegenerateCharacteristic kX)
    {u₀ : ℝ} (hu₀ : u₀ ∈ sys.U) (hfix : sys.h (kX u₀) = u₀) (hacc : AccPt u₀ (𝓟 sys.U)) :
    ∃ A B : (Fin n → ℝ) →L[ℝ] Fin n → ℝ,
      HasFDerivAt (fun x => sys.f x (sys.h x)) A (kX u₀) ∧
      HasFDerivAt (fun x => sys.f x u₀) B (kX u₀) ∧
      LinearMap.det (-(B : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) ≠ 0 ∧
      LinearMap.det (-(A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) =
        LinearMap.det (-(B : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) *
          (1 - derivWithin (sys.h ∘ kX) sys.U u₀) := by
  set x₀ := kX u₀ with hx₀
  set f' := fderiv ℝ (Function.uncurry sys.f) (x₀, u₀) with hf'
  have hf : HasFDerivAt (Function.uncurry sys.f) f' (x₀, u₀) :=
    (sys.contDiff_f.differentiable one_ne_zero _).hasFDerivAt
  set H := fderiv ℝ sys.h x₀ with hH
  have hh : HasFDerivAt sys.h H x₀ := (sys.contDiff_h.differentiable one_ne_zero _).hasFDerivAt
  set B : (Fin n → ℝ) →L[ℝ] Fin n → ℝ := f'.comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)
    with hB
  have hBd : HasFDerivAt (fun x => sys.f x u₀) B x₀ :=
    HasFDerivAt.comp (g := Function.uncurry sys.f) (f := fun x => (x, u₀)) x₀ hf
      (hasFDerivAt_prodMk_left x₀ u₀)
  set b : Fin n → ℝ := f' (0, 1) with hb
  have hf'eq : ∀ v s, f' (v, s) = B v + s • b := by
    intro v s
    have : (v, s) = (v, (0 : ℝ)) + s • ((0 : Fin n → ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul]
    rfl
  -- the Jacobian matrix and its inverse
  set J := stateJacobian sys.f x₀ u₀ with hJ
  have hJB : J = LinearMap.toMatrix' (B : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) := by
    ext i j
    rw [LinearMap.toMatrix'_apply, hJ, stateJacobian, hBd.fderiv]
    rfl
  have hJdet : IsUnit J.det := isUnit_iff_ne_zero.2 (hk u₀ hu₀).2.2.2.2
  have hBv : ∀ v, B v = J.mulVec v := by
    intro v
    rw [hJB, LinearMap.toMatrix'_mulVec]
    rfl
  set Bi : (Fin n → ℝ) →L[ℝ] Fin n → ℝ := LinearMap.toContinuousLinearMap (Matrix.toLin' J⁻¹)
    with hBi
  have hBi1 : ∀ v, Bi (B v) = v := by
    intro v
    simp [hBi, hBv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJdet]
  have hBi2 : ∀ v, B (Bi v) = v := by
    intro v
    simp [hBi, hBv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J hJdet]
  have hdetB : LinearMap.det (-(B : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) ≠ 0 := by
    rw [← LinearMap.det_toMatrix', map_neg, ← hJB, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hk u₀ hu₀).2.2.2.2
  -- the derivative of the characteristic
  have hcont := characteristic_continuousWithinAt hmono hk hu₀
  have hkd : HasDerivWithinAt kX (-Bi b) sys.U u₀ := by
    have hpair : Tendsto (fun u => (kX u, u)) (𝓝[sys.U] u₀) (𝓝 (x₀, u₀)) :=
      hcont.tendsto.prodMk_nhds nhdsWithin_le_nhds
    have h1 := (hf.isLittleO.comp_tendsto hpair)
    have h2 : (fun u => f' (kX u - x₀, u - u₀)) =o[𝓝[sys.U] u₀]
        fun u => (kX u - x₀, u - u₀) := by
      refine (h1.neg_left.congr' ?_ ?_)
      · filter_upwards [self_mem_nhdsWithin] with u hu
        have e1 : sys.f (kX u) u = 0 := (hk u hu).2.1
        have e2 : sys.f x₀ u₀ = 0 := (hk u₀ hu₀).2.1
        simp only [Function.comp_apply, Function.uncurry, e1, e2, sub_zero, zero_sub, neg_neg,
          Prod.mk_sub_mk]
      · exact Eventually.of_forall fun u => by simp
    have h3 : (fun u => kX u - x₀ + (u - u₀) • Bi b) =o[𝓝[sys.U] u₀]
        fun u => (kX u - x₀, u - u₀) := by
      refine ((Bi.isBigO_comp _ _).trans_isLittleO h2).congr_left fun u => ?_
      simp [hf'eq, hBi1]
    have h4 : (fun u => (kX u - x₀ + (u - u₀) • Bi b, (0 : ℝ))) =o[𝓝[sys.U] u₀]
        fun u => (kX u - x₀, u - u₀) := isLittleO_prod_left.2 ⟨h3, isLittleO_zero _ _⟩
    have h5 : (fun u => (kX u - x₀, u - u₀)) =O[𝓝[sys.U] u₀] fun u => u - u₀ := by
      refine h4.right_isBigO_sub.trans ?_
      refine IsBigO.of_bound (max ‖Bi b‖ 1) (Eventually.of_forall fun u => ?_)
      have e : (kX u - x₀, u - u₀) - (kX u - x₀ + (u - u₀) • Bi b, (0 : ℝ)) =
          (-((u - u₀) • Bi b), u - u₀) := by
        ext <;> simp
      rw [e, Prod.norm_def]
      refine max_le ?_ ?_
      · rw [norm_neg, norm_smul, mul_comm]
        gcongr
        exact le_max_left _ _
      · exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _)
    rw [hasDerivWithinAt_iff_isLittleO]
    refine (h3.trans_isBigO h5).congr_left fun u => ?_
    rw [smul_neg, sub_neg_eq_add]
  have hderiv : derivWithin (sys.h ∘ kX) sys.U u₀ = -H (Bi b) := by
    have h1 : HasDerivWithinAt (sys.h ∘ kX) (H (-Bi b)) sys.U u₀ :=
      HasFDerivAt.comp_hasDerivWithinAt u₀ hh hkd
    rw [h1.derivWithin hacc.uniqueDiffWithinAt, map_neg]
  -- the closed loop
  refine ⟨f'.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod H), B, ?_, hBd, hdetB, ?_⟩
  · have h1 : HasFDerivAt (fun x => (x, sys.h x)) ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod H)
        x₀ := (hasFDerivAt_id x₀).prodMk hh
    have h2 : HasFDerivAt (Function.uncurry sys.f) f' (x₀, sys.h x₀) := by rw [hfix]; exact hf
    exact HasFDerivAt.comp (g := Function.uncurry sys.f) (f := fun x => (x, sys.h x)) x₀ h2 h1
  · have h1 : -((f'.comp ((ContinuousLinearMap.id ℝ (Fin n → ℝ)).prod H) :
        (Fin n → ℝ) →L[ℝ] Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) =
        (-(B : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) ∘ₗ
          LinearMap.transvection (H : (Fin n → ℝ) →ₗ[ℝ] ℝ) (Bi b) := by
      refine LinearMap.ext fun v => ?_
      change -(f' (v, H v)) = -(B (v + H v • Bi b))
      rw [hf'eq, map_add, map_smul, hBi2]
    rw [h1, LinearMap.det_comp, LinearMap.transvection.det, hderiv, sub_neg_eq_add]
    rfl

private theorem cone_smul_mem_interior {K : Set (Fin n → ℝ)} (hK : IsPositivityCone K)
    {w : Fin n → ℝ} (hw : w ∈ interior K) {s : ℝ} (hs : 0 < s) : s • w ∈ interior K := by
  have h1 : (fun a : Fin n → ℝ => s • a) '' interior K ⊆ K := by
    rintro _ ⟨a, ha, rfl⟩
    exact hK.smul_mem s hs.le a (interior_subset ha)
  exact interior_maximal h1 (isOpenMap_smul₀ hs.ne' _ isOpen_interior) ⟨w, hw, rfl⟩

/-- Non-degenerate fixed points of `kY` give isolated closed-loop equilibria. -/
private theorem isolated_equilibria {sys : IOSystem n} {kX : ℝ → Fin n → ℝ}
    (hk : sys.IsNondegenerateCharacteristic kX) (hhU : ∀ x ∈ sys.X, sys.h x ∈ sys.U)
    (hfix : HasNondegenerateFixedPoints sys.U (sys.h ∘ kX)) {p : Fin n → ℝ} (hp : p ∈ sys.X)
    (hp0 : sys.f p (sys.h p) = 0) :
    ∃ r > 0, ∀ q ∈ sys.X, sys.f q (sys.h q) = 0 → dist q p < r → q = p := by
  by_contra hcon
  push Not at hcon
  have hkh : ∀ q ∈ sys.X, sys.f q (sys.h q) = 0 → kX (sys.h q) = q := fun q hq hq0 =>
    (eq_characteristic hk (hhU q hq) hq hq0).symm
  have hY : ∀ q ∈ sys.X, sys.f q (sys.h q) = 0 → (sys.h ∘ kX) (sys.h q) = sys.h q :=
    fun q hq hq0 => congrArg sys.h (hkh q hq hq0)
  obtain ⟨hdiff, hne⟩ := hfix _ (hhU p hp) (hY p hp hp0)
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hdiff.hasDerivWithinAt
  choose q hqX hq0 hqd hqp using fun m : ℕ => hcon (1 / ((m : ℝ) + 1)) (by positivity)
  have hqlim : Tendsto q atTop (𝓝 p) := tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun m => (hqd m).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hvne : ∀ m, sys.h (q m) ≠ sys.h p := fun m heq =>
    hqp m (by rw [← hkh _ (hqX m) (hq0 m), heq, hkh p hp hp0])
  have hvlim : Tendsto (fun m => sys.h (q m)) atTop (𝓝[sys.U \ {sys.h p}] (sys.h p)) :=
    tendsto_nhdsWithin_iff.2 ⟨(sys.contDiff_h.continuous.tendsto p).comp hqlim,
      Eventually.of_forall fun m => ⟨hhU _ (hqX m), hvne m⟩⟩
  refine hne (tendsto_nhds_unique (hslope.comp hvlim) (tendsto_const_nhds.congr fun m => ?_))
  rw [Function.comp_apply, slope_def_field, hY _ (hqX m) (hq0 m), hY p hp hp0,
    div_self (sub_ne_zero.2 (hvne m))]

/-- The closed-loop basin of the equilibrium of a fixed point `u₀` with `kY'(u₀) > 1` is null. -/
private theorem volume_basin_of_one_lt {sys : IOSystem n} (hmono : sys.IsMonotone)
    {kX : ℝ → Fin n → ℝ}
    (hk : sys.IsNondegenerateCharacteristic kX) (hU : Preperfect sys.U) {u₀ : ℝ}
    (hu₀ : u₀ ∈ sys.U) (hfix : sys.h (kX u₀) = u₀)
    (hlt : 1 < derivWithin (sys.h ∘ kX) sys.U u₀) {S : Set (Fin n → ℝ)}
    (hS : ∀ ξ ∈ S, ∃ x, IsSolution (fun z _ => sys.f z (sys.h z)) ξ x ∧
      Tendsto x atTop (𝓝 (kX u₀))) : volume S = 0 := by
  have hFc : ContDiff ℝ 1 fun x => sys.f x (sys.h x) :=
    sys.contDiff_f.comp (contDiff_id.prodMk sys.contDiff_h)
  have hGc : ContDiff ℝ 1 fun x => sys.f x u₀ :=
    sys.contDiff_f.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨A, B, hA, hB, hB0, hdet⟩ := det_closedLoop hmono hk hu₀ hfix (hU u₀ hu₀)
  have hBpos : 0 < LinearMap.det (-(B : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ)) := by
    by_contra hcon
    have hX0 : volume sys.X = 0 := volume_basin_eq_zero hGc hB
      (lt_of_le_of_ne (not_lt.1 hcon) hB0) fun ξ hξ =>
        ⟨fun t => sys.φ t ξ fun _ => u₀, (sys.solution ξ hξ _ (isInput_const hu₀)).1,
          (hk u₀ hu₀).2.2.2.1 ξ hξ⟩
    have hne : (interior sys.X).Nonempty := by
      rw [← closure_nonempty_iff, sys.closure_interior]
      exact ⟨_, (hk u₀ hu₀).1⟩
    exact (isOpen_interior.measure_pos volume hne).ne'
      (measure_mono_null interior_subset hX0)
  refine volume_basin_eq_zero hFc hA ?_ hS
  rw [hdet]
  exact mul_neg_of_pos_of_neg hBpos (by linarith)

end Characteristic

end Helpers

/-- **Generic convergence of the positive feedback loop** (Angeli–Sontag 2004, Theorem 3, second
part). Let `sys` be a single-input single-output system (positivity cone `K`, state space `X` equal
to the closure of its interior, `C¹` vector field `f` and output map `h`, and a solution map `φ`
giving, for every `ξ ∈ X` and every input `u`, the unique solution from `ξ` on `[0, ∞)` that stays
in `X`) that is monotone, with a non-degenerate input-to-state characteristic `kX` on `U`; assume
`h(X) ⊆ U` and that `U` has no isolated points, so that the derivative `kY'(u)` of `kY = h ∘ kX`
within `U` is determined by `kY` on `U`, and let `ψ t ξ` be the solution map of the closed loop
`ẋ = f(x, h(x))`: for `ξ ∈ X`, `t ↦ ψ t ξ` is a solution on `[0, ∞)` that stays in `X`. Suppose
`kY` has non-degenerate fixed points on `U` (derivatives within `U`), the closed loop is strongly
monotone (for `ξ₁, ξ₂ ∈ X`, `ξ₁ - ξ₂ ∈ K` and `ξ₁ ≠ ξ₂` imply `ψ t ξ₁ - ψ t ξ₂ ∈ int K` for every
`t > 0`), and every closed-loop trajectory from `X` is bounded. Then for Lebesgue-almost every
`ξ ∈ X` there is a fixed point `u ∈ U` of `kY` with `kY'(u) < 1` such that `ψ t ξ → kX u` as
`t → ∞`.

Source: D. Angeli, E. D. Sontag, Systems Control Lett. 51 (2004) 185–202, Theorem 3
(arXiv:q-bio/0309002). -/
theorem ae_tendsto_stableEquilibrium (sys : IOSystem n) (hmono : sys.IsMonotone)
    {kX : ℝ → Fin n → ℝ} (hk : sys.IsNondegenerateCharacteristic kX)
    (hhU : ∀ x ∈ sys.X, sys.h x ∈ sys.U) (hU : Preperfect sys.U)
    (ψ : ℝ → (Fin n → ℝ) → Fin n → ℝ)
    (hψ : ∀ ξ ∈ sys.X, IsSolution (fun x _ => sys.f x (sys.h x)) ξ (fun t => ψ t ξ) ∧
      ∀ t, 0 ≤ t → ψ t ξ ∈ sys.X)
    (hfix : HasNondegenerateFixedPoints sys.U (sys.h ∘ kX))
    (hstrong : ∀ ξ₁ ∈ sys.X, ∀ ξ₂ ∈ sys.X, ξ₁ - ξ₂ ∈ sys.K → ξ₁ ≠ ξ₂ →
      ∀ t, 0 < t → ψ t ξ₁ - ψ t ξ₂ ∈ interior sys.K)
    (hbdd : ∀ ξ ∈ sys.X, Bornology.IsBounded (Set.range fun t : Set.Ici (0 : ℝ) => ψ t ξ)) :
    ∀ᵐ ξ ∂(volume.restrict sys.X), ∃ u ∈ sys.U, sys.h (kX u) = u ∧
      derivWithin (sys.h ∘ kX) sys.U u < 1 ∧ Tendsto (fun t => ψ t ξ) atTop (𝓝 (kX u)) := by
  have hFc : ContDiff ℝ 1 fun x => sys.f x (sys.h x) :=
    sys.contDiff_f.comp (contDiff_id.prodMk sys.contDiff_h)
  have hXc := isClosed_stateSpace sys
  -- the closed loop is a strongly monotone semiflow with bounded trajectories
  have S : IsStrongSemiflow sys.K sys.X ψ :=
    { closed_cone := sys.cone.closed
      zero_mem := cone_zero_mem sys.cone
      add_mem := fun a ha b hb => cone_add_mem sys.cone ha hb
      pointed := sys.cone.pointed
      closed_space := hXc
      map_zero := fun x hx => solution_zero (hψ x hx).1
      map_mem := fun t ht x hx => (hψ x hx).2 t ht
      map_add := fun s hs t ht x hx => by
        rw [add_comm]
        exact solution_unique hFc (solution_shift hFc.continuous (hψ x hx).1 ht)
          (hψ _ ((hψ x hx).2 t ht)).1 hs
      continuousOn := continuousOn_solutions hFc fun ξ hξ => (hψ ξ hξ).1
      bounded := fun x hx => by
        obtain ⟨R, hR⟩ := (hbdd x hx).exists_norm_le
        exact ⟨R, fun t ht => hR _ ⟨⟨t, ht⟩, rfl⟩⟩
      strong := fun x hx y hy h hne t ht => hstrong y hy x hx h hne.symm t ht }
  -- the rest points of the closed loop are its equilibria, which are isolated
  have hrest : ∀ p ∈ sys.X, (∀ s, 0 ≤ s → ψ s p = p) → sys.f p (sys.h p) = 0 := by
    intro p hp hs
    have h1 := solution_hasDerivAt hFc.continuous (hψ p hp).1 one_pos
    have h2 : HasDerivAt (fun t => ψ t p) 0 1 := (hasDerivAt_const 1 p).congr_of_eventuallyEq
      (mem_of_superset (Ici_mem_nhds one_pos) fun t ht => hs t ht)
    have h3 : sys.f (ψ 1 p) (sys.h (ψ 1 p)) = 0 := h1.unique h2
    rwa [hs 1 zero_le_one] at h3
  obtain ⟨w, hw⟩ := sys.cone.interior_nonempty
  have hnull := S.volume_not_tendsto
    (fun s hs => cone_smul_mem_interior sys.cone hw hs) fun p hp hpr => by
      obtain ⟨r, hr, hr'⟩ := isolated_equilibria hk hhU hfix hp (hrest p hp hpr)
      exact ⟨r, hr, fun q hq hqr => hr' q hq (hrest q hq hqr)⟩
  let Eq : Set (Fin n → ℝ) := {p | p ∈ sys.X ∧ sys.f p (sys.h p) = 0}
  have hEq : Eq.Countable := by
    have : DiscreteTopology Eq := discreteTopology_subtype_iff'.2 fun p hp => by
      obtain ⟨r, hr, hr'⟩ := isolated_equilibria hk hhU hfix hp.1 hp.2
      refine ⟨Metric.ball p r, Metric.isOpen_ball, Set.Subset.antisymm ?_ ?_⟩
      · rintro q ⟨hq1, hq2⟩
        exact hr' q hq2.1 hq2.2 hq1
      · rintro q rfl
        exact ⟨Metric.mem_ball_self hr, hp⟩
    exact Set.countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := Eq))
  -- the basins of the unstable equilibria are null
  let N : (Fin n → ℝ) → Set (Fin n → ℝ) := fun p =>
    {ξ | ξ ∈ sys.X ∧ 1 < derivWithin (sys.h ∘ kX) sys.U (sys.h p) ∧
      Tendsto (fun t => ψ t ξ) atTop (𝓝 p)}
  have hkh : ∀ p ∈ Eq, kX (sys.h p) = p := fun p hp =>
    (eq_characteristic hk (hhU p hp.1) hp.1 hp.2).symm
  have hN : volume (⋃ p ∈ Eq, N p) = 0 := by
    refine (measure_biUnion_null_iff hEq).2 fun p hp => ?_
    by_cases hlt : 1 < derivWithin (sys.h ∘ kX) sys.U (sys.h p)
    · refine volume_basin_of_one_lt hmono hk hU (hhU p hp.1) (congrArg sys.h (hkh p hp)) hlt
        fun ξ hξ => ⟨_, (hψ ξ hξ.1).1, ?_⟩
      rw [hkh p hp]
      exact hξ.2.2
    · have hemp : N p = ∅ := Set.eq_empty_of_forall_notMem fun ξ hξ => hlt hξ.2.1
      rw [hemp, measure_empty]
  rw [ae_restrict_iff' hXc.measurableSet, ae_iff]
  refine measure_mono_null (fun ξ hξ => ?_) (measure_union_null hnull hN)
  obtain ⟨hξX, hξn⟩ := Classical.not_imp.1 hξ
  by_cases hconv : ∃ p, Tendsto (fun t => ψ t ξ) atTop (𝓝 p)
  · right
    obtain ⟨p, hp⟩ := hconv
    have hpX : p ∈ sys.X := S.mem_of_tendsto hξX le_rfl hp
    have hprest : ∀ s, 0 ≤ s → ψ s p = p := fun s hs =>
      tendsto_nhds_unique (S.tendsto_shift hξX le_rfl hp hs)
        (hp.comp (tendsto_atTop_add_const_right atTop s tendsto_id))
    have hpE : p ∈ Eq := ⟨hpX, hrest p hpX hprest⟩
    have hYp : sys.h (kX (sys.h p)) = sys.h p := congrArg sys.h (hkh p hpE)
    refine Set.mem_iUnion₂.2 ⟨p, hpE, hξX, ?_, hp⟩
    refine lt_of_le_of_ne (not_lt.1 fun hlt => hξn ⟨sys.h p, hhU p hpX, hYp, hlt, ?_⟩)
      (hfix _ (hhU p hpX) hYp).2.symm
    rwa [hkh p hpE]
  · exact Or.inl ⟨hξX, hconv⟩

end WantedExt.Biology.Biophysics.MonotoneFeedbackMultistabilityWanted
