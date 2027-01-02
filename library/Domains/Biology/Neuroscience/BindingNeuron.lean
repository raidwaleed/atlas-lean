/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.PoissonFutureReward
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Threshold-two binding neuron with delayed inhibition

Each row of input gaps starts at an output spike, when the excitatory store is empty.
Only the remaining travel time of the inhibitory impulse carries over. Times and gaps use
one common unit, and the Poisson rate is per unit time.

Model: ATLAS, *Non-Markovian interspike intervals of an inhibitory binding neuron with
delayed feedback*, binding neuron and feedback line conventions.
-/

@[expose] public section

namespace Domains.Biology.Neuroscience.BindingNeuron

open MeasureTheory ProbabilityTheory
open ProbabilityTheory.PoissonFutureReward (epoch)

/-- The pair of input arrivals numbered `k` and `k + 1` (starting at zero) can trigger a
spike: the gap is shorter than the storage time `τ` and inhibition at time `s` does not
separate the two arrivals. At a tie inhibition precedes the input. Only the first qualifying
pair in an interval fires. -/
def fires (τ s : ℝ) (e : ℕ → ℝ) (k : ℕ) : Prop :=
  e (k + 1) < τ ∧ ¬ (epoch k e < s ∧ s ≤ epoch (k + 1) e)

/-- Remaining travel time after a spike at elapsed time `t`. A busy line ignores the spike;
if the old impulse has arrived, the new spike starts a full delay `Δ`. -/
noncomputable def advance (Δ s t : ℝ) : ℝ := if t < s then s - t else Δ

/-- If the remaining travel time is in $(0,\Delta]$ and the interval lasts $t>0$, the
remaining travel time at the next spike also lies in $(0,\Delta]$. -/
theorem advance_mem {Δ s t : ℝ} (hs : s ∈ Set.Ioc 0 Δ) (ht : 0 < t) :
    advance Δ s t ∈ Set.Ioc 0 Δ := by
  rcases hs with ⟨h, h'⟩
  unfold advance
  split
  · exact ⟨sub_pos.mpr ‹t < s›, (sub_le_self s ht.le).trans h'⟩
  · exact ⟨h.trans_le h', le_rfl⟩

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A realization of the stationary interval sequence `T` with input rate `r`, storage time
`τ` and delay `Δ`. Each row supplies fresh independent exponential gaps up to the first
firing pair. The unused suffix plays no role. Stationarity is required of the observed
intervals, not of a process that includes the hidden clock. -/
structure StationaryOutput (P : Measure Ω) (r τ Δ : ℝ) (T : ℕ → Ω → ℝ) where
  /-- `gaps i 0` is the wait from the preceding spike to the first input of interval `i`. -/
  gaps : ℕ → ℕ → Ω → ℝ
  /-- Time to inhibition at the start of each interval. -/
  clock : ℕ → Ω → ℝ
  /-- Each output interval is measurable. -/
  mT : ∀ i, Measurable (T i)
  /-- Each initial residual time is measurable. -/
  mC : ∀ i, Measurable (clock i)
  /-- Each gap is measurable. -/
  mE : ∀ i j, Measurable (gaps i j)
  /-- Exponential input gaps of rate `r`. -/
  expo : ∀ i j, HasLaw (gaps i j) (expMeasure r) P
  /-- Joint independence, both within and across rows. -/
  indep : iIndepFun (fun ij : ℕ × ℕ => gaps ij.1 ij.2) P
  /-- The initial residual time is independent of the entire array of future inputs. -/
  fresh : IndepFun (clock 0) (fun ω (ij : ℕ × ℕ) => gaps ij.1 ij.2 ω) P
  /-- Almost surely at every step the line is occupied, advances according to `advance`,
  and the interval ends at the second arrival of the first qualifying pair. -/
  state : ∀ᵐ ω ∂P, ∀ i, clock i ω ∈ Set.Ioc 0 Δ ∧
    clock (i + 1) ω = advance Δ (clock i ω) (T i ω) ∧
    ∃ k, let e := fun j => gaps i j ω
         fires τ (clock i ω) e k ∧ (∀ j < k, ¬fires τ (clock i ω) e j) ∧
           T i ω = epoch (k + 1) e
  /-- Every forward shift preserves the law of the whole output sequence. -/
  stationary : ∀ h : ℕ, P.map (fun ω i => T (h + i) ω) = P.map (fun ω i => T i ω)

/-- In a sequence of real random variables under a probability measure `P`, some Borel event
of interval `n + 1` admits no measurable probability based only on intervals `1,…,n` that
integrates to its joint probability with every Borel event of intervals `0,…,n`. For `n = 0`
the proposed predictor has empty input and is constant. -/
def usesFirst (P : Measure Ω) (T : ℕ → Ω → ℝ) (n : ℕ) : Prop :=
  ∃ B : Set ℝ, MeasurableSet B ∧
    ¬∃ k : (Fin n → ℝ) → ℝ, Measurable k ∧ (∀ x, k x ∈ Set.Icc 0 1) ∧
      ∀ D : Set (Fin (n + 1) → ℝ), MeasurableSet D →
        let A := {ω | (fun j : Fin (n + 1) => T j.val ω) ∈ D}
        (∫ ω in A, k (fun j => T (j.val + 1) ω) ∂P) = P.real (A ∩ {ω | T (n + 1) ω ∈ B})

end Domains.Biology.Neuroscience.BindingNeuron
