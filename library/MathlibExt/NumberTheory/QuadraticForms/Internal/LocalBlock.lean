/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.LocalProfile
public import MathlibExt.NumberTheory.QuadraticForms.Internal.MarkOrbits
public import MathlibExt.NumberTheory.QuadraticForms.Internal.TransferMask
import Mathlib.Tactic.FinCases

/-!
# From local tables and auxiliary primes to admissible residuals

A block brings together the data for one ternary lattice. Local masks are periodic in
the desired norm. They include both the orbit test and every prime dividing the ternary
determinant. The auxiliary-prime masks can then be intersected with them separately.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

local notation "Vec3" => Fin 3 → ℤ
local notation "Gram3" => Matrix (Fin 3) (Fin 3) ℤ

/- All finite data used to check the local hypotheses for one ternary stage. -/
structure LocalBlock where
  /- Canonical extensions. -/
  keys : Keys
  /- The discriminant grid for the stage. -/
  grid : MarkGrid
  /- Solution tables at the primes of the determinant. -/
  tables : List LocalTable
  /- Linear changes of variables. -/
  profiles : List Profile
  /- The primes at which the local conditions are imposed. -/
  primes : List ℕ

namespace LocalBlock

/- Test positivity of the determinant, symmetry, evenness of the diagonal and inclusion of
all prime divisors of the determinant. -/
def basic (B : LocalBlock) : Bool :=
  let T := B.keys.stage.T
  let d := Receiver.det T
  decide (0 < d) &&
    (Receiver.every fun i => decide (2 ∣ T i i) &&
      Receiver.every fun j => decide (T i j = T j i)) &&
    (List.range (d.toNat+1)).all fun p =>
      decide (¬p.Prime ∨ ¬(p : ℤ) ∣ d ∨ p ∈ B.primes)

/- The table obligations from the separate computations. -/
def valid (B : LocalBlock) : Prop :=
  B.basic = true ∧ B.grid.check B.keys.stage.T = true ∧
    B.tables.all (fun L => L.check B.keys.stage.T) = true ∧
    B.profiles.all (fun P => P.check B.keys.stage.T B.tables) = true

/- Locate a certified translation for the three pairings. -/
def locate (B : LocalBlock) (b : Vec3) : Option Profile :=
  B.profiles.find? (fun P => Receiver.every fun i => decide (P.b i = b i))

/- The intersection of the local conditions at a fixed fourth coordinate. -/
def localMask (B : LocalBlock) (A : Extension) (w : ℤ) (width : ℕ) : ℕ :=
  if B.grid.accepts A.b w then
    match B.locate A.b with
    | none => 0
    | some P => Mask.inter width (P.atPrime B.tables A w width) B.primes
  else 0

variable {B : LocalBlock} {A : Extension}

/- Extract symmetry, parity and the exhaustive list of primes from the basic test. -/
theorem basic_sound (h : B.basic = true) (ha : A.T = B.keys.stage.T) :
    0 < A.T.det ∧ A.T.IsSymm ∧ (∀ i, 2 ∣ A.T i i) ∧
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ A.T.det → p ∈ B.primes := by
  simp only [basic, ← ha, Receiver.det_eq, Bool.and_eq_true, Receiver.every_iff,
    decide_eq_true_eq] at h
  refine ⟨h.1.1, ?_, fun i => (h.1.2 i).1, ?_⟩
  · ext i j
    exact (h.1.2 j).2 i
  · intro p hp hv
    have hle := Int.le_of_dvd h.1.1 hv
    have hm := List.all_eq_true.mp h.2 p (List.mem_range.mpr (by omega))
    exact ((of_decide_eq_true hm).resolve_left (not_not.mpr hp)).resolve_left (not_not.mpr hv)

/- A set bit provides the integral local points and the required single mark orbit. -/
theorem local_sound (h : B.valid) (ha : A.T = B.keys.stage.T) {w : ℤ} {m width : ℕ}
    (hm : (B.localMask A w width).testBit (m % width) = true) :
    A.locallySoluble m w ∧ A.uniqueMark w := by
  obtain ⟨hd, hs, he, hp⟩ := basic_sound h.1 ha
  obtain ⟨_, hg, ht, hc⟩ := h
  rw [← ha] at hg ht hc
  unfold localMask at hm
  split at hm
  next hw =>
    refine ⟨?_, MarkGrid.unique hg hd.ne' hs he hw⟩
    intro p hprime hv
    cases hf : B.locate A.b with
    | none => simp [hf] at hm
    | some P =>
      rw [hf] at hm
      unfold locate at hf
      have hmem := List.mem_of_find?_eq_some hf
      have hb := List.find?_some hf
      simp only [Receiver.every_iff, decide_eq_true_eq] at hb
      exact Profile.atPrime_sound (List.all_eq_true.mp hc P hmem) (funext hb) hs ht
        (Mask.of_inter hm p (hp p hprime.out hv))
  next => simp at hm

/- For a valid matching block, a local-mask hit, a negative residual and a passing transfer
test give an admissible residual. -/
theorem admissible (h : B.valid) (ha : A.T = B.keys.stage.T) {w : ℤ} {m width : ℕ}
    (hm : (B.localMask A w width).testBit (m % width) = true) (hneg : A.residual m w < 0)
    (ht : Mask.transfers B.keys.stage A.T.det (A.residual m w)) :
    Extension.admissibleResidual B.keys.stage A m w := by
  obtain ⟨hl, hu⟩ := local_sound h ha hm
  exact ⟨hneg, hl, hu, ht⟩

end LocalBlock

end NumberTheory.QuadraticForms.Internal
