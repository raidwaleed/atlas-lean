/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.BinaryGateNetwork
public import CSLibExt.Languages.Synchronous.ConstructiveCircuits
public import Cslib.Computability.Circuit.Boolean.Basic
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The complete network of a Boolean equation system

`CircuitExpr.and` already expands conjunction into negation and disjunction. Positions
refer to this syntax tree, not to expressions identified by their Boolean functions.
Variable references point to equation roots, so feedback needs no recursive evaluation.
-/

@[expose] public section

namespace Cslib.Languages.Synchronous.OccurrenceNetwork

variable {ι ν α : Type*}

/-- Gate positions in an expression. `outer` marks an entire right side, where an atom
needs an identity gate. In a compound expression `none` is the top gate and `some`
descends to a child, with distinct tags for the two disjuncts. -/
def Position : CircuitExpr ι ν → Bool → Type
  | .input _, outer | .var _, outer => if outer then Unit else Empty
  | .not e, _ => Option (Position e false)
  | .or e f, _ => Option (Position e false ⊕ Position f false)

/-- Every finite expression has finitely many positions, even over infinite name types. -/
instance instFintypePosition : (e : CircuitExpr ι ν) → (outer : Bool) → Fintype (Position e outer)
  | .input _, false | .var _, false => inferInstanceAs (Fintype Empty)
  | .input _, true | .var _, true => inferInstanceAs (Fintype Unit)
  | .not e, _ => by
    letI := instFintypePosition e false
    exact inferInstanceAs (Fintype (Option (Position e false)))
  | .or e f, _ => by
    letI := instFintypePosition e false
    letI := instFintypePosition f false
    exact inferInstanceAs (Fintype (Option (Position e false ⊕ Position f false)))

/-- The position of the root gate of a whole right side. -/
def topGate : (e : CircuitExpr ι ν) → Position e true
  | .input _ | .var _ => ()
  | .not _ | .or _ _ => none

/-- A gate operation with its drivers, in argument order. -/
inductive Instruction (α : Type*) where
  /-- Identity at a bare input or variable right side. -/
  | copy (a : α)
  /-- Unary negation. -/
  | neg (a : α)
  /-- Binary disjunction, with possibly equal drivers. -/
  | disj (a b : α)

/-- Driver of an argument occurrence in a given address space. An atom names its input
copy or variable root; a compound argument names its top gate. -/
def source (input : ι → α) (root : ν → α) : (e : CircuitExpr ι ν) →
    (Position e false → α) → α
  | .input i, _ => input i
  | .var v, _ => root v
  | .not _, addr | .or _ _, addr => addr none

/-- At each position in an expression, give its operation and drivers. `addr` embeds the
local positions in the address space of the surrounding equation system. -/
def connect (input : ι → α) (root : ν → α) : (e : CircuitExpr ι ν) → (outer : Bool) →
    (Position e outer → α) → Position e outer → Instruction α
  | .input i, _, _, _ => .copy (input i)
  | .var v, _, _, _ => .copy (root v)
  | .not e, _, addr, p => match p with
    | none => .neg (source input root e (addr ∘ some))
    | some i => connect input root e false (addr ∘ some) i
  | .or e f, _, addr, p => match p with
    | none => .disj (source input root e (addr ∘ some ∘ Sum.inl))
        (source input root f (addr ∘ some ∘ Sum.inr))
    | some (.inl i) => connect input root e false (addr ∘ some ∘ Sum.inl) i
    | some (.inr j) => connect input root f false (addr ∘ some ∘ Sum.inr) j

variable (C : Circuit ι ν)

/-- A gate is specified by its equation and its position in that right side. -/
abbrev Gate := Σ v, Position (C v) true

/-- The gate representing variable `v`. -/
def root (v : ν) : Gate C := ⟨v, topGate (C v)⟩

/-- The operation and incoming drivers at a gate. A driver is an input copy or a gate. -/
def instruction (g : Gate C) : Instruction (ι ⊕ Gate C) :=
  connect Sum.inl (Sum.inr ∘ root C) (C g.1) true (fun p => .inr ⟨g.1, p⟩) g.2

/-- An identity or negation has one argument position and a disjunction has two. -/
def Instruction.arity : Instruction α → ℕ
  | .copy _ | .neg _ => 1
  | .disj _ _ => 2

/-- The driver of a particular incoming wire, indexed by its argument position. -/
def Instruction.driver : (op : Instruction α) → Fin op.arity → α
  | .copy a, _ | .neg a, _ => a
  | .disj a b, i => if i.val = 0 then a else b

/-- The identity or Boolean operation applied to the current incoming wire bits. -/
def Instruction.fire : (op : Instruction α) → (Fin op.arity → Bool) → Bool
  | .copy _, x => x ⟨0, Nat.zero_lt_one⟩
  | .neg _, x => Circuits.Boolean.interpretation .not x
  | .disj _ _, x => Circuits.Boolean.interpretation .or x

/-- Each argument position at each gate has its own wire, even for repeated drivers. -/
abbrev Wire := Σ g : Gate C, Fin (instruction C g).arity

/-- The delay coordinates: input copies, gate occurrences and argument wires. -/
abbrev Slot := ι ⊕ Gate C ⊕ Wire C

/-- A binary state assigns a bit to every delay coordinate. -/
abbrev State := Slot C → Bool

/-- **Complete network of a Boolean equation system.** For the finite circuit `C` and
fixed input `a`, this is the excitation vector at any binary state `x`. Input copies
request their assigned bits. Every negation and disjunction occurrence has a gate, as
does each atomic right side (identity). Gates read their current incoming wire bits.
Each argument wire reads the current bit of its input copy, referenced variable root,
or child gate. Repeated arguments have distinct wires. `CircuitExpr.and` expands before
indexing. Neither feedback nor empty input or equation sets are excluded. The same
coordinate rules also define a map without finiteness assumptions.

Source: [T. R. Shiple, *Formal Analysis of Synchronous Circuits* (UCB/ERL M96/76,
§§2.3.1–2.3.2, Definitions 2.1 and 2.3, and §2.7.1,
pp. 92–95)][shiple1996formal] (not read; unverified), for background on the model. -/
def completeNetwork (a : ι → Bool) (x : State C) : State C
  | .inl i => a i
  | .inr (.inl g) => (instruction C g).fire fun i => x (.inr (.inr ⟨g, i⟩))
  | .inr (.inr ⟨g, i⟩) =>
    Sum.elim (fun j => x (.inl j)) (fun k => x (.inr (.inl k))) ((instruction C g).driver i)

/-- Numbering all delay coordinates by `Fin m` presents the complete network as a
`BinaryGateNetwork` when the input count is positive. -/
def asBinaryGateNetwork {n m : ℕ} (D : Circuit (Fin n) ν) (hn : 0 < n) (e : Slot D ≃ Fin m) :
    Circuits.BinaryGateNetwork n m where
  inputs_pos := hn
  gates_pos := (e (.inl ⟨0, hn⟩)).pos
  excitation i ab := completeNetwork D ab.1 (ab.2 ∘ e) (e.symm i)

variable [Fintype ι] [Fintype ν]

/-- The total number `m` of binary coordinates of the finite circuit's complete network. -/
def size : ℕ := Fintype.card (Slot C)

/-- The number of coordinates is the input count plus the gate count plus the total
arity. There are `2 ^ size C` binary states. With no inputs and no equations there are
zero coordinates and exactly one state. Derived from `Fintype.card_sum`, `Fintype.card_sigma`
and `Nat.card_fun`. -/
theorem excitation_coordinates :
    size C = Fintype.card ι + Fintype.card (Gate C) + ∑ g, (instruction C g).arity ∧
    Nat.card (State C) = 2 ^ size C ∧
    (IsEmpty ι → IsEmpty ν → size C = 0 ∧ Nat.card (State C) = 1) := by
  have count : Nat.card (State C) = 2 ^ size C := by
    rw [State, Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card]
    rfl
  refine ⟨?_, count, ?_⟩
  · simp only [size, Slot, Wire, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
      Nat.add_assoc]
  · intro hι hν
    have hzero : size C = 0 := Fintype.card_eq_zero_iff.mpr inferInstance
    exact ⟨hzero, by rw [count, hzero, pow_zero]⟩

end Cslib.Languages.Synchronous.OccurrenceNetwork
