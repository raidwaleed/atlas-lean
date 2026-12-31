/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.AntitheticIntegralFeedback
public import Mathlib.Logic.Relation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Unimolecular network data and conditions on the jump rates

The jump chain and its independent exponential clocks represent the process on
`𝒮 × ℕ × ℕ`. At a nonnegative time `stateAt` uses the state of the first holding interval
containing that time, or the initial state if there is none.
Under the theorem's hypotheses, the time-`t` law from every state of `𝒮 × ℕ × ℕ` converges
to the stationary law, which is therefore the only stationary law on that space.

The limits here retain the constant input `b = S w₀` and actuation gain `k` in the stationary
mean equations `A m + b + k z e₁ = 0` and `m_ℓ = μ/θ`. The displayed limits in Briat, Gupta
and Khammash (2016), Theorem 2, omit these terms. For unit immigration and degradation at
set point three and unit gain, the required mean controller count is two, not three.
-/

@[expose] public noncomputable section

namespace WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted

open MeasureTheory ProbabilityTheory Filter Topology Matrix

variable {d K : ℕ}

/-- One open-loop step: a reaction with positive propensity at `x` fires. -/
def OpenLoop.Step (net : OpenLoop d K) (x y : Fin (d + 1) → ℕ) : Prop :=
  ∃ j, 0 < net.prop j x ∧ y = shift x (net.ζ j)

/-- The stoichiometry matrix `S`, whose column `j` is `ζ j`. -/
def OpenLoop.stoichMatrix (net : OpenLoop d K) : Matrix (Fin (d + 1)) (Fin K) ℝ :=
  fun i j => (net.ζ j i : ℝ)

/-- `A` is Hurwitz stable: every complex eigenvalue of `A` has negative real part. -/
def IsHurwitz {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) : Prop :=
  ∀ (z : ℂ) (v : m → ℂ), v ≠ 0 → (A.map (↑)) *ᵥ v = z • v → z.re < 0

/-- The stationary mean of `Z_1`: `-(μ/θ + (A⁻¹ b)_ℓ)/(k A⁻¹ ℓ 0)`, the value of `z` for which,
for invertible `A` with `k ≠ 0` and `(A⁻¹)_{ℓ,0} ≠ 0`, the solution `m` of
`0 = A m + b + k z e_1` has `m_ℓ = μ/θ` (with `b = S w₀`). -/
noncomputable def limZ1 (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (b : Fin (d + 1) → ℝ)
    (μ θ k : ℝ) (ℓ : Fin (d + 1)) : ℝ :=
  -(μ / θ + (A⁻¹ *ᵥ b) ℓ) / (k * A⁻¹ ℓ 0)

/-- The stationary mean of `X`: `-A⁻¹ (b + k z e_1)`, for invertible `A` the solution `m` of
`0 = A m + b + k z e_1` (with `b = S w₀` and `e_1` the actuated species, index `0`). -/
noncomputable def limX (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (b : Fin (d + 1) → ℝ)
    (k z : ℝ) : Fin (d + 1) → ℝ :=
  -(A⁻¹ *ᵥ (b + (k * z) • Pi.single 0 1))

namespace Internal

abbrev CountVec (d : ℕ) := Fin (d + 1) → ℕ
abbrev State (d : ℕ) := CountVec d × ℕ × ℕ
abbrev Vec (d : ℕ) := Fin (d + 1) → ℝ

def realVec (x : CountVec d) : Vec d := fun i => x i

def size (p : State d) : ℝ := (∑ i, (p.1 i : ℝ)) + p.2.1 + p.2.2

-- The network, controller and witnesses of all hypotheses of the unimolecular theorem.
structure Problem (d K : ℕ) where
  net : OpenLoop d K
  S : Set (CountVec d)
  W : Matrix (Fin K) (Fin (d + 1)) ℝ
  w : Fin K → ℝ
  ℓ : Fin (d + 1)
  μ : ℝ
  θ : ℝ
  η : ℝ
  k : ℝ
  ne : S.Nonempty
  closed : ∀ x ∈ S, ∀ y, net.Step x y → y ∈ S
  act : ∀ x ∈ S, Function.update x 0 (x 0 + 1) ∈ S
  irr : ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen net.Step x y
  lin : ∀ j, ∀ x ∈ S, net.prop j x = ∑ i, W j i * x i + w j
  hw : ∀ j, 0 ≤ w j
  hur : IsHurwitz (net.stoichMatrix * W)
  ctrl : (net.stoichMatrix * W)⁻¹ ℓ 0 ≠ 0
  hμ : 0 < μ
  hθ : 0 < θ
  hη : 0 < η
  hk : 0 < k
  c : ℝ
  v : Vec d
  hc : 0 < c
  hv : ∀ i, 0 < v i
  neg : ∀ j, (v ᵥ* (net.stoichMatrix * W + c • (1 : Matrix _ _ ℝ))) j < 0
  acc : v ⬝ᵥ (net.stoichMatrix *ᵥ w) / (c * v ℓ) < μ / θ

namespace Problem

variable (P : Problem d K)

abbrev A := P.net.stoichMatrix * P.W
abbrev b := P.net.stoichMatrix *ᵥ P.w
abbrev q := closedLoopRate P.net P.μ P.θ P.η P.k P.ℓ
abbrev space : Set (State d) := P.S ×ˢ Set.univ

end Problem

variable {σ : Type} [DecidableEq σ] (q : σ → σ → ℝ)

-- Off-diagonal rates; self-transitions do not contribute to the generator.
def edge (x y : σ) := if y = x then 0 else q x y

-- The generator applied to a real observable, evaluated one state at a time.
def gen (f : σ → ℝ) (x : σ) := ∑' y, edge q x y * (f y - f x)

-- Nonnegative, finitely supported off-diagonal rows with positive exit rates.
structure Rates : Prop where
  nn : ∀ x y, 0 ≤ edge q x y
  fin : ∀ x, (Function.support (edge q x)).Finite
  pos : ∀ x, 0 < totalRate q x

-- A closed communicating class with a drift bound controlling the exit rate and a proper cost.
structure Drift (Λ : Set σ) (w : σ → ℝ) : Prop extends Rates q where
  ne : Λ.Nonempty
  closed : ∀ x ∈ Λ, ∀ y, 0 < edge q x y → y ∈ Λ
  irr : ∀ x ∈ Λ, ∀ y ∈ Λ, Relation.ReflTransGen (fun i j => 0 < edge q i j) x y
  nonneg : ∀ x, 0 ≤ w x
  proper : ∀ C : ℝ, {x | w x ≤ C}.Finite
  foster : ∃ V : σ → ℝ, (∀ x, 0 ≤ V x) ∧ ∃ C : ℝ, ∀ x ∈ Λ,
    gen q V x + totalRate q x + w x ≤ C

-- A probability law with finite mean exit rate, balanced fluxes and communicating support.
structure Balance (π : σ → ℝ) : Prop extends Rates q where
  prob : HasSum π 1
  nnπ : ∀ x, 0 ≤ π x
  rate : Summable (fun x => π x * totalRate q x)
  flow : ∀ y, HasSum (fun x => π x * edge q x y) (π y * totalRate q y)
  irr : ∀ x, 0 < π x → ∀ y, 0 < π y → Relation.ReflTransGen (fun i j => 0 < edge q i j) x y

end Internal

end WantedExt.Biology.Biophysics.AntitheticIntegralFeedbackWanted
