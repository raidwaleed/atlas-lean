/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.Cadlag
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Process.Predictable
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Pathwise uniqueness in stochastic jump kinetics

Time is nonnegative and one event mark lies in the real unit interval. A single marked
counting measure drives both copy-number paths. The common and residual jumps are selected
using the states just before each event.
-/

@[expose] public section

open MeasureTheory Filter Set Topology Function
open scoped NNReal ENNReal

namespace Domains.Biology.SystemsBiology.JumpKinetics

noncomputable section

variable {D R : ℕ}

/-- Copy numbers of `D` species. -/
abbrev State (D : ℕ) := Fin D → ℕ

/-- Drift of species `i` for the signed stoichiometric convention in which reaction `r`
changes the state by the negative of column `r`. -/
def speciesDrift (S : Fin D → Fin R → ℤ) (w : State D → Fin R → ℝ) (x : State D) (i : Fin D) : ℝ :=
  -∑ r, (S i r : ℝ) * w x r

/-- Let `v = lᵀx`, `u = ‖x+y‖₁`, `d = x−y`, and `F` be the drift. Require positive weights
of minimum one, `A,B,β₁,L > 0`, `β₂ ≥ 0`, and the following for all states `x,y`:

* `lᵀF(x) ≤ A + αv`;
* half the rate-weighted sum of squared changes in `v` is at most `B + β₁v + β₂v²`;
* the sum of absolute rate differences weighted by squared column norms is at most
  `L(1+u)‖d‖`;
* `d · (F(x) − F(y)) ≤ (M + μu)‖d‖²`.

Unsubscripted norms are Euclidean. There is no sign restriction on `α,M,μ`. -/
def Bounds (S : Fin D → Fin R → ℤ) (w : State D → Fin R → ℝ) (l : Fin D → ℝ)
    (A α B β₁ β₂ L M μ : ℝ) : Prop :=
  (∀ i, 1 ≤ l i) ∧ (∃ i, l i = 1) ∧ 0 < A ∧ 0 < B ∧ 0 < β₁ ∧ 0 ≤ β₂ ∧ 0 < L ∧
  ∀ x y : State D,
    let v := ∑ i, l i * (x i : ℝ)
    let u := ∑ i, ((x i : ℝ) + y i)
    let d := fun i => (x i : ℝ) - y i
    let d₂ := ∑ i, d i ^ 2
    (∑ i, l i * speciesDrift S w x i) ≤ A + α * v ∧
    (∑ r, (∑ i, l i * (S i r : ℝ)) ^ 2 * w x r) / 2 ≤ B + β₁ * v + β₂ * v ^ 2 ∧
    (∑ r, (∑ i, (S i r : ℝ) ^ 2) * |w x r - w y r|) ≤ L * (1 + u) * Real.sqrt d₂ ∧
    (∑ i, d i * (speciesDrift S w x i - speciesDrift S w y i)) ≤ (M + μ * u) * d₂

/-- Total intensity for the coupled pair: for each reaction count the common rate once
and the absolute difference once. -/
def totalRate (w : State D → Fin R → ℝ) (x y : State D) : ℝ :=
  ∑ r, max (w x r) (w y r)

/-- Reaction `r` occupies a band of width `max (w x r) (w y r)` in cumulative rate units.
Its first part has width `min (w x r) (w y r)` and fires on both paths. The rest, of width
`|w x r − w y r|`, fires only on the path of higher rate. This predicate selects the first
path's reactions. The lower endpoint of each band is excluded and the upper one included. -/
def fires (w : State D → Fin R → ℝ) (x y : State D) (z : ℝ) (r : Fin R) : Prop :=
  let u := z * totalRate w x y
  let lo := ∑ j ∈ Finset.Iio r, max (w x j) (w y j)
  let cut := lo + min (w x r) (w y r)
  (lo < u ∧ u ≤ cut) ∨
    (w y r < w x r ∧ cut < u ∧ u ≤ cut + |w x r - w y r|)

/-- The sum of the selected stoichiometric entries in coordinate `i`, evaluated at the
left limits. Subtract this quantity for the first path; interchange paths for the second. -/
def selected (S : Fin D → Fin R → ℤ) (w : State D → Fin R → ℝ)
    (X Y : ℝ≥0 → State D) (i : Fin D) (p : ℝ≥0 × ℝ) : ℝ := by
  classical
  exact ∑ r, if fires w (leftLim X p.1) (leftLim Y p.1) p.2 r then (S i r : ℝ) else 0

/-- The time and mark window for the jumps up to and including `t`, after time zero. -/
def window (t : ℝ≥0) : Set (ℝ≥0 × ℝ) := Ioc 0 t ×ˢ Icc 0 1

/-- The coordinate form of the coupled jump equation for the first path `X`. It is
càdlàg. For every time `t` and species `i`, the selected stoichiometric entry is integrable
over `(0,t] × [0,1]`, and subtracting its integral against `J` from `X 0 i` gives `X t i`. -/
def JumpEquation (S : Fin D → Fin R → ℤ) (w : State D → Fin R → ℝ)
    (J : Measure (ℝ≥0 × ℝ)) (X Y : ℝ≥0 → State D) : Prop :=
  IsCadlag X ∧ ∀ (t : ℝ≥0) (i : Fin D), IntegrableOn (selected S w X Y i) (window t) J ∧
    (X t i : ℝ) = (X 0 i : ℝ) - ∫ p in window t, selected S w X Y i p ∂J

private theorem same_left {X Y : ℝ≥0 → State D} (hx : IsCadlag X) (hy : IsCadlag Y)
    {b : ℝ≥0} (h : ∀ t < b, X t = Y t) {s : ℝ≥0} (hs : s ∈ Ioc 0 b) :
    leftLim X s = leftLim Y s := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs.1⟩
  have he : X =ᶠ[𝓝[<] s] Y := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact h t (lt_of_lt_of_le ht hs.2)
  exact tendsto_nhds_unique ((hx.tendsto_nhdsLT_leftLim s).congr' he)
    (hy.tendsto_nhdsLT_leftLim s)

private theorem extend_equality {S : Fin D → Fin R → ℤ} {w : State D → Fin R → ℝ}
    {J : Measure (ℝ≥0 × ℝ)} {X Y : ℝ≥0 → State D}
    (hx : JumpEquation S w J X Y) (hy : JumpEquation S w J Y X) (h₀ : X 0 = Y 0)
    {b : ℝ≥0} (h : ∀ t < b, X t = Y t) : X b = Y b := by
  funext i
  suffices (X b i : ℝ) = (Y b i : ℝ) by exact_mod_cast this
  rw [(hx.2 b i).2, (hy.2 b i).2, h₀]
  apply congrArg (_ - ·)
  refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Icc) ?_
  intro p hp
  have he : leftLim X p.1 = leftLim Y p.1 := same_left hx.1 hy.1 h hp.1
  unfold selected
  rw [he]

/-- For any common marked measure, two càdlàg copy-number paths satisfying the two
thinned jump equations with identical initial values agree at every nonnegative time. -/
theorem eq_of_jumpEquations {S : Fin D → Fin R → ℤ} {w : State D → Fin R → ℝ}
    {J : Measure (ℝ≥0 × ℝ)} {X Y : ℝ≥0 → State D}
    (hx : JumpEquation S w J X Y) (hy : JumpEquation S w J Y X) (h₀ : X 0 = Y 0) : X = Y := by
  let B := {t | X t ≠ Y t}
  by_contra hne
  have hb : B.Nonempty := by
    by_contra hem
    exact hne (funext fun t => by_contra fun h => hem ⟨t, h⟩)
  let b := sInf B
  have hl : ∀ t < b, X t = Y t := by
    intro t ht
    by_contra h
    exact ht.not_ge (csInf_le (OrderBot.bddBelow B) h)
  have he : X b = Y b := extend_equality hx hy h₀ hl
  have hxr : ∀ᶠ t in 𝓝[>] b, X t = X b :=
    hx.1.isRightContinuous b ((isOpen_discrete {X b}).mem_nhds (mem_singleton _))
  have hyr : ∀ᶠ t in 𝓝[>] b, Y t = Y b :=
    hy.1.isRightContinuous b ((isOpen_discrete {Y b}).mem_nhds (mem_singleton _))
  obtain ⟨c, hbc, hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hxr.and hyr)
  obtain ⟨t, ht, htc⟩ := exists_lt_of_csInf_lt hb hbc
  have hbt : b < t := lt_of_le_of_ne (csInf_le (OrderBot.bddBelow B) ht) (by
    intro hbt
    exact ht (hbt ▸ he))
  obtain ⟨hxt, hyt⟩ := hc ⟨hbt, htc⟩
  exact ht (hxt.trans (he.trans hyt.symm))

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Coupling on a filtered probability space. The paths are adapted, càdlàg, and solve
the two jump equations with the same marked counting measure. Counts on bounded windows
are finite, integer-valued and adapted. The last equality specifies the stochastic intensity
by integration against every nonnegative predictable test with measurable mark dependence:
the time rate is the sum of the larger propensities at the left limits and the mark measure
is Lebesgue measure on `[0,1]`. Only positive times and marks in `[0,1]` are used. -/
def Coupled (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (S : Fin D → Fin R → ℤ)
    (w : State D → Fin R → ℝ) (J : Ω → Measure (ℝ≥0 × ℝ)) (X Y : Ω → ℝ≥0 → State D) : Prop :=
  (∀ t, Measurable[ℱ t] (fun ω => X ω t) ∧ Measurable[ℱ t] (fun ω => Y ω t)) ∧
  (∀ t B, MeasurableSet B → B ⊆ window t → Measurable[ℱ t] (fun ω => J ω B)) ∧
  (∀ᵐ ω ∂P, ∀ t B, MeasurableSet B → B ⊆ window t → ∃ n : ℕ, J ω B = n) ∧
  (∀ᵐ ω ∂P, JumpEquation S w (J ω) (X ω) (Y ω) ∧ JumpEquation S w (J ω) (Y ω) (X ω)) ∧
  ∀ (t : ℝ≥0) (H : (ℝ≥0 × Ω) × ℝ → ℝ≥0∞),
    Measurable[ℱ.predictable.prod inferInstance] H →
    (∫⁻ ω, ∫⁻ p in window t, H ((p.1, ω), p.2) ∂J ω ∂P) =
      ∫⁻ ω, ∫⁻ s in Ioc (0 : ℝ) (t : ℝ), ∫⁻ z in Icc (0 : ℝ) 1,
        H ((s.toNNReal, ω), z) * ENNReal.ofReal (totalRate w
          (leftLim (X ω) s.toNNReal) (leftLim (Y ω) s.toNNReal)) ∂volume ∂volume ∂P

/-- **Pathwise uniqueness for stochastic jump kinetics.** For a fixed integer stoichiometric
matrix and nonnegative propensities satisfying both weighted growth and both Lipschitz
bounds, two copy-number processes coupled by the common minimum rates and residual rates
and starting in the same state coincide almost surely at all times simultaneously.

The probability normalization, nonnegativity and four bounds are retained to match the
model. The argument works path by path for any common driver: equal left limits give
identical thinned increments, without using those hypotheses or a moment estimate.

Source: Stefan Engblom, "On the Stability of Stochastic Jump Kinetics", Applied Mathematics 05
(2014), 3217–3239, <https://doi.org/10.4236/am.2014.519300>; numbering as in arXiv:1202.3892:
Assumption 4.1 and Theorem 4.8 (not read; unverified). -/
theorem pathwise_uniqueness (P : Measure Ω) [_hP : IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (S : Fin D → Fin R → ℤ) (w : State D → Fin R → ℝ)
    (l : Fin D → ℝ) (A α B β₁ β₂ L M μ : ℝ) (_hw : ∀ x r, 0 ≤ w x r)
    (_hb : Bounds S w l A α B β₁ β₂ L M μ) (J : Ω → Measure (ℝ≥0 × ℝ))
    (X Y : Ω → ℝ≥0 → State D) (h : Coupled P ℱ S w J X Y)
    (h₀ : ∀ᵐ ω ∂P, X ω 0 = Y ω 0) : ∀ᵐ ω ∂P, ∀ t, X ω t = Y ω t := by
  filter_upwards [h.2.2.2.1, h₀] with ω hω hi
  exact congrFun (eq_of_jumpEquations hω.1 hω.2 hi)

end

end Domains.Biology.SystemsBiology.JumpKinetics
