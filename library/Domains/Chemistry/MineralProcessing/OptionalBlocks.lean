/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Function
public import MathlibExt.LinearAlgebra.Matrix.PartialIncidence
import Mathlib.Tactic.FinCases

/-!
# Optional block extraction in two periods

Blocks A, B and C have indices 0, 1 and 2. Periods 1 and 2 have start times 0 and 1.
A block may be omitted. Geomechanical feasibility is an input predicate on plans.
-/

@[expose] public section

namespace Domains.Chemistry.MineralProcessing.OptionalBlocks

/-- An assignment of A, B and C to start times 0 or 1, with `none` for omission. -/
abbrev Plan := Fin 3 → Option (Fin 2)

/-- Natural entries indexed first by block and then by start time. -/
abbrev Rows := Fin 3 → Fin 2 → ℕ

/-- Mark the assigned start of each extracted block with one and every other entry with zero.
The block rows are the columns of `Matrix.partialIncidence`. -/
def encode (a : Plan) : Rows := fun i t => Matrix.partialIncidence a ℕ t i

/-- Read the first column containing a one, or omit the block if neither entry is one. -/
def decode (b : Rows) : Plan := fun i =>
  if b i 0 = 1 then some 0 else if b i 1 = 1 then some 1 else none

/-- Each row has sum at most one. For natural entries this allows just `00`, `10` and `01`. -/
def binary (b : Rows) : Prop := ∀ i, b i 0 + b i 1 ≤ 1

/-- A block is selected when its row sums to one. -/
def selected (b : Rows) (i : Fin 3) : Prop := b i 0 + b i 1 = 1

/-- B cannot start at time zero, and its time-one entry is bounded by A's time-zero entry. -/
def orderOK (b : Rows) : Prop := b 1 0 = 0 ∧ b 1 1 ≤ b 0 0

private lemma row_spec {b : Rows} (hb : binary b) (i : Fin 3) :
    (∀ t, encode (decode b) i t = b i t) ∧ (selected b i ↔ ∃! t, b i t = 1) ∧
      ∀ t, decode b i = some t → b i 1 = t.val := by
  have hi := hb i
  have cases : b i 0 = 0 ∧ b i 1 = 0 ∨ b i 0 = 1 ∧ b i 1 = 0 ∨ b i 0 = 0 ∧ b i 1 = 1 := by
    omega
  rcases cases with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;>
    simp [encode, Matrix.partialIncidence, decode, selected, ExistsUnique, h₀, h₁]

private lemma start_order {b : Rows} (hb : binary b) :
    orderOK b ↔ (selected b 1 → selected b 0 ∧ b 0 1 + 1 ≤ b 1 1) := by
  have hA := hb 0
  have hB := hb 1
  unfold orderOK selected
  omega

private lemma plan_spec (a : Plan) : binary (encode a) ∧ decode (encode a) = a := by
  have h (i : Fin 3) : encode a i 0 + encode a i 1 ≤ 1 ∧ decode (encode a) i = a i := by
    cases hi : a i with
    | none => simp [decode, encode, Matrix.partialIncidence, hi]
    | some t => fin_cases t <;> simp [decode, encode, Matrix.partialIncidence, hi]
  exact ⟨fun i => (h i).1, funext fun i => (h i).2⟩

private lemma order_encode (a : Plan) :
    orderOK (encode a) ↔ ∀ t, a 1 = some t → ∃ s < t, a 0 = some s := by
  by_cases hA : a 0 = some 0 <;> by_cases hB : a 1 = some 1 <;>
    simp [orderOK, encode, Matrix.partialIncidence, hA, hB]

variable (w : Fin 3 → ℝ) (K : Fin 2 → ℝ) (P : Plan → Prop)

/-- Plans satisfying the supplied predicate `P`, strict precedence of A before B if B is
extracted, and the bounds `K t` on total tonnage assigned to each time `t`. -/
def plans : Set Plan :=
  {a | P a ∧ (∀ t, a 1 = some t → ∃ s < t, a 0 = some s) ∧
    ∀ t, (∑ i, if a i = some t then w i else 0) ≤ K t}

/-- Binary arrays with at most one start per block, the two restrictions on B, total
weighted starts at each time `t` bounded by `K t`, and `P` satisfied by the decoded plan. -/
def rows : Set Rows :=
  {b | binary b ∧ orderOK b ∧ (∀ t, (∑ i, w i * b i t) ≤ K t) ∧ P (decode b)}

private theorem correspondence :
    Set.BijOn encode (plans w K P) (rows w K P) ∧
    Set.InvOn decode encode (plans w K P) (rows w K P) := by
  have mem (a : Plan) : encode a ∈ rows w K P ↔ a ∈ plans w K P := by
    have load (t : Fin 2) : (∑ i, w i * encode a i t) = ∑ i, if a i = some t then w i else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : a i = some t <;> simp [encode, Matrix.partialIncidence, hi]
    simp only [rows, plans, Set.mem_ofPred_eq, (plan_spec a).1, true_and, order_encode,
      load, (plan_spec a).2, and_comm, and_left_comm]
  have inv : Set.InvOn decode encode (plans w K P) (rows w K P) :=
    ⟨fun a _ => (plan_spec a).2, fun b hb => funext fun i => funext (row_spec hb.1 i).1⟩
  refine ⟨inv.bijOn (fun a ha => (mem a).mpr ha) ?_, inv⟩
  intro b hb
  apply (mem (decode b)).mp
  rwa [inv.right hb]

/-- For blocks A, B and C (indices 0, 1 and 2) with positive real tonnages `w` and two
nonnegative real capacities `K`, let `P` be any geomechanical predicate on assignments.
Assign each block to period 1, period 2 or neither. Subject to `P`, both tonnage bounds
and A preceding B whenever B is extracted, marking each assigned period by a one gives a
bijection onto the binary arrays with row sums at most one, B's first entry zero, B's second
entry at most A's first, each column's tonnage within capacity, and `P` on the decoded plan.
The inverse reads a zero row as omission and the unique one in any other row as its period.

In any binary array with those row bounds, a selected block has exactly one start and
conversely. Its second entry gives its start time (0 or 1). The two restrictions on B are
equivalent to requiring, if B is selected, that A is selected and starts at least one unit
before B. The model bounds `_hw` and `_hK` are not needed for the correspondence, which
preserves the loads exactly. The optional-block result is derived here.

Source: [O. Koné, C. Artigues, P. Lopez and M. Mongeau, *Event-based MILP models for
resource-constrained project scheduling problems* (author version, §1.1, p. 4, (1), and
§2.1, p. 5, (4), (6) and the expression after (9))][kone2011eventbasedauthor]
(not read; unverified), for the mandatory start and precedence conventions only. -/
theorem encode_bijOn (_hw : ∀ i, 0 < w i) (_hK : ∀ t, 0 ≤ K t) :
    Set.BijOn encode (plans w K P) (rows w K P) ∧
    Set.LeftInvOn decode encode (plans w K P) ∧ Set.RightInvOn decode encode (rows w K P) ∧
    (∀ b, binary b → (orderOK b ↔ (selected b 1 → selected b 0 ∧ b 0 1 + 1 ≤ b 1 1))) ∧
    (∀ b, binary b → ∀ i, (selected b i ↔ ∃! t, b i t = 1) ∧
      ∀ t, decode b i = some t → b i 1 = t.val) :=
  let h := correspondence w K P
  ⟨h.1, h.2.left, h.2.right, fun _ hb => start_order hb, fun _ hb i => (row_spec hb i).2⟩

end Domains.Chemistry.MineralProcessing.OptionalBlocks
