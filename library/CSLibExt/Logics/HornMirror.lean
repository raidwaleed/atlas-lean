/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.HalpernShohamHorn
public import Mathlib.Computability.Primrec.List

/-! # Order reversal for Horn formulas of Halpern–Shoham logic

`NonemptyInterval.dual` swaps the endpoints in the reversed order, retaining punctual
intervals. We mirror the labels in `Relation.Holds` and in both kinds of modality.
For structural codes the operation is a finite relabeling of a prefix word.
-/

@[expose] public section

namespace Cslib.Logic.HalpernShohamHorn

variable {Atom T : Type*} [LinearOrder T]

/-- Reverse the direction of the order. Containment is unchanged, and the two kinds of
endpoint sharing exchange roles without changing their bar status. -/
def Relation.mirror : Relation → Relation
  | .after => .afterBar
  | .afterBar => .after
  | .begins => .ends
  | .ends => .begins
  | .beginsBar => .endsBar
  | .endsBar => .beginsBar
  | .during => .during
  | .duringBar => .duringBar
  | .later => .laterBar
  | .laterBar => .later
  | .overlaps => .overlapsBar
  | .overlapsBar => .overlaps

/-- Relabel all modal operators in a literal, preserving their kinds and the final atom
or truth constant. -/
def Literal.mirror : Literal Atom → Literal Atom
  | .top => .top
  | .bottom => .bottom
  | .atom p => .atom p
  | .diamond r l => .diamond r.mirror l.mirror
  | .box r l => .box r.mirror l.mirror

/-- Mirror every literal, including every premise and conclusion of a global clause. -/
def Formula.mirror : Formula Atom → Formula Atom
  | .literal l => .literal l.mirror
  | .clause ps l => .clause (ps.map Literal.mirror) l.mirror
  | .and φ ψ => .and φ.mirror ψ.mirror

/-! ## Truth under order reversal -/

/-- Mathlib's `NonemptyInterval.dual` is a bijection, and reversing an interval again in
the dual order returns the original interval, even for coincident endpoints. -/
theorem interval_reversal (T : Type*) [LinearOrder T] :
    Function.Bijective (NonemptyInterval.dual (α := T)) ∧
      ∀ i : NonemptyInterval T, i.dual.dual = i :=
  ⟨NonemptyInterval.dual.bijective, fun _ => rfl⟩

/-- Mirroring a label twice restores the label. -/
@[simp] theorem Relation.mirror_mirror (r : Relation) : r.mirror.mirror = r := by
  cases r <;> rfl

/-- Each endpoint test agrees with its mirror on the reversed intervals in the same
comparison mode. Both `after` and `afterBar` test the length of the target. -/
theorem Relation.holds_iff_mirror (r : Relation) (m : Comparison) (i j : NonemptyInterval T) :
    r.Holds m i j ↔ r.mirror.Holds m i.dual j.dual := by
  cases r <;> cases m <;>
    simp [Holds, Comparison.rel, mirror, and_comm, and_left_comm, and_assoc, eq_comm]

/-- Transport the comparison mode with the label, allowing nonuniform semantics. -/
def Semantics.mirror (s : Semantics) : Semantics := fun r => s r.mirror

/-- In the dual order an atom holds on the image of its old valuation set. -/
def Valuation.mirror (V : Valuation T Atom) : Valuation Tᵒᵈ Atom :=
  fun p => NonemptyInterval.dual '' V p

/-- A literal and its mirror have the same truth value at corresponding intervals for
any choice of comparison modes and any valuation. -/
theorem Literal.satisfiesAt_iff_mirror (s : Semantics) (V : Valuation T Atom)
    (l : Literal Atom) (i : NonemptyInterval T) :
    l.SatisfiesAt s V i ↔ l.mirror.SatisfiesAt s.mirror V.mirror i.dual := by
  induction l generalizing i with
  | top | bottom => rfl
  | atom p => simp [SatisfiesAt, mirror, Valuation.mirror, Equiv.image_eq_preimage_symm]
  | diamond r l ih =>
    simp only [SatisfiesAt, mirror, Semantics.mirror, Relation.mirror_mirror]
    exact NonemptyInterval.dual.exists_congr fun j =>
      and_congr (r.holds_iff_mirror (s r) i j) (ih j)
  | box r l ih =>
    simp only [SatisfiesAt, mirror, Semantics.mirror, Relation.mirror_mirror]
    exact NonemptyInterval.dual.forall_congr fun j =>
      imp_congr (r.holds_iff_mirror (s r) i j) (ih j)

/-- On any linear order a Horn formula holds at an interval exactly when its mirror holds
at the reversed interval under the transported semantics and valuation. Global clauses
quantify over the entire interval space, including when the list of premises is empty. -/
theorem Formula.satisfiesAt_iff_mirror (s : Semantics) (V : Valuation T Atom)
    (φ : Formula Atom) (i : NonemptyInterval T) :
    φ.SatisfiesAt s V i ↔ φ.mirror.SatisfiesAt s.mirror V.mirror i.dual := by
  induction φ with
  | literal l => exact l.satisfiesAt_iff_mirror s V i
  | clause ps l =>
    simp only [SatisfiesAt, mirror, List.forall_mem_map]
    exact NonemptyInterval.dual.forall_congr fun j =>
      imp_congr (forall_congr' fun p => forall_congr' fun _ => p.satisfiesAt_iff_mirror s V j)
        (l.satisfiesAt_iff_mirror s V j)
  | and φ ψ ih jh => exact and_congr ih jh

/-! ## Involution and box occurrences -/

private theorem Literal.mirror_mirror (l : Literal Atom) : l.mirror.mirror = l := by
  induction l <;> simp_all [mirror]

/-- Mirroring twice is the identity on Horn formulas, with the premise order intact. -/
theorem Formula.mirror_mirror (φ : Formula Atom) : φ.mirror.mirror = φ := by
  induction φ with
  | literal l => rw [mirror, mirror, l.mirror_mirror]
  | clause ps l =>
    have inv : Function.Involutive (Literal.mirror (Atom := Atom)) := Literal.mirror_mirror
    rw [mirror, mirror, List.map_involutive_iff.mpr inv ps, l.mirror_mirror]
  | and φ ψ ih jh => rw [mirror, mirror, ih, jh]

/-- A box occurs in a literal, possibly below diamonds. -/
def Literal.HasBox : Literal Atom → Prop
  | .box _ _ => True
  | .diamond _ l => l.HasBox
  | .top | .bottom | .atom _ => False

/-- A box occurs in a formula if it occurs in any literal, including a premise. -/
def Formula.HasBox : Formula Atom → Prop
  | .literal l => l.HasBox
  | .clause ps l => (∃ p ∈ ps, p.HasBox) ∨ l.HasBox
  | .and φ ψ => φ.HasBox ∨ ψ.HasBox

private theorem Literal.mirror_hasBox_iff (l : Literal Atom) : l.mirror.HasBox ↔ l.HasBox := by
  induction l <;> simp_all [mirror, HasBox]

/-- The mirror of a Horn formula has a box exactly when the original formula has one. -/
theorem Formula.mirror_hasBox_iff (φ : Formula Atom) : φ.mirror.HasBox ↔ φ.HasBox := by
  induction φ <;> simp_all [mirror, HasBox, List.mem_map, Literal.mirror_hasBox_iff]

/-- Mirroring preserves and reflects membership in the diamond-only Horn fragment. -/
theorem Formula.mirror_inFragment_diamonds_iff (φ : Formula Atom) :
    φ.mirror.InFragment .diamonds ↔ φ.InFragment .diamonds := by
  have hl (l : Literal Atom) : l.mirror.InFragment .diamonds ↔ l.InFragment .diamonds := by
    induction l <;> simp_all [Literal.mirror, Literal.InFragment]
  induction φ <;> simp_all [mirror, InFragment]

/-! ## Structural coding -/

/-- The twelve relation codes. Code zero is fixed by mirroring, so it can also pad a
nonmodal token. -/
def Relation.index : Relation ≃ Fin 12 where
  toFun
    | .during => 0 | .duringBar => 1 | .after => 2 | .afterBar => 3
    | .begins => 4 | .ends => 5 | .beginsBar => 6 | .endsBar => 7
    | .later => 8 | .laterBar => 9 | .overlaps => 10 | .overlapsBar => 11
  invFun i := match i.val with
    | 0 => .during | 1 => .duringBar | 2 => .after | 3 => .afterBar
    | 4 => .begins | 5 => .ends | 6 => .beginsBar | 7 => .endsBar
    | 8 => .later | 9 => .laterBar | 10 => .overlaps | _ => .overlapsBar
  left_inv r := by cases r <;> rfl
  right_inv := by decide

/-- Constructor tag, atom index or premise count, and relation label. -/
abbrev Token := ℕ × ℕ × Fin 12

/-- Only the relation field of a token is subject to order reversal. -/
def mirrorToken (t : Token) : Token :=
  (t.1, t.2.1, Relation.index (Relation.index.symm t.2.2).mirror)

/-- A total operation on natural numbers, with the empty word used if list decoding fails. -/
def mirrorCode (n : ℕ) : ℕ :=
  Encodable.encode (((Encodable.decode n : Option (List Token)).getD []).map mirrorToken)

variable [Encodable Atom]

/-- Prefix word for a literal: zero or more modal tokens followed by a constant or atom. -/
def Literal.tokens : Literal Atom → List Token
  | .top => [(0, 0, 0)]
  | .bottom => [(1, 0, 0)]
  | .atom p => [(2, Encodable.encode p, 0)]
  | .diamond r l => (3, 0, Relation.index r) :: l.tokens
  | .box r l => (4, 0, Relation.index r) :: l.tokens

/-- Prefix words for formulas store the number of premises in the clause header. A
conjunction always has two children, in left-to-right order. -/
def Formula.tokens : Formula Atom → List Token
  | .literal l => (5, 0, 0) :: l.tokens
  | .clause ps l => (6, ps.length, 0) :: (ps.flatMap Literal.tokens ++ l.tokens)
  | .and φ ψ => (7, 0, 0) :: (φ.tokens ++ ψ.tokens)

/-- Code a Horn formula as a natural number by encoding its structural prefix word. -/
def Formula.structuralCode (φ : Formula Atom) : ℕ := Encodable.encode φ.tokens

private theorem literal_prefix (l k : Literal Atom) (u v : List Token) :
    l.tokens ++ u = k.tokens ++ v ↔ l = k ∧ u = v := by
  induction l generalizing k with
  | top | bottom | atom => cases k <;> simp [Literal.tokens, Encodable.encode_inj]
  | diamond r l ih | box r l ih =>
    cases k <;> simp [Literal.tokens, ih, and_assoc]

private theorem premises_prefix (ps qs : List (Literal Atom)) (u v : List Token) :
    ps.length = qs.length ∧ ps.flatMap Literal.tokens ++ u = qs.flatMap Literal.tokens ++ v ↔
      ps = qs ∧ u = v := by
  induction ps generalizing qs with
  | nil => cases qs <;> simp
  | cons p ps ih =>
    cases qs with
    | nil => simp
    | cons q qs =>
      simp only [List.length_cons, Nat.succ.injEq, List.flatMap_cons, List.append_assoc,
        literal_prefix, List.cons.injEq]
      rw [and_left_comm, ih, and_assoc]

private theorem formula_prefix (φ ψ : Formula Atom) (u v : List Token) :
    φ.tokens ++ u = ψ.tokens ++ v ↔ φ = ψ ∧ u = v := by
  induction φ generalizing ψ u v with
  | literal => cases ψ <;> simp [Formula.tokens, literal_prefix]
  | clause ps l =>
    cases ψ <;> simp [Formula.tokens, premises_prefix, literal_prefix, and_assoc]
  | and φ χ ih jh =>
    cases ψ <;> simp [Formula.tokens, ih, jh, and_assoc]

/-- Structural codes distinguish all formulas, including clause boundaries and the
bracketing of conjunctions. -/
theorem Formula.structuralCode_injective :
    Function.Injective (Formula.structuralCode (Atom := Atom)) := by
  intro φ ψ h
  apply ((formula_prefix φ ψ [] []).mp _).1
  simpa using (Encodable.encode_injective h : φ.tokens = ψ.tokens)

private theorem mirror_literal_tokens (l : Literal Atom) :
    l.tokens.map mirrorToken = l.mirror.tokens := by
  induction l with
  | top | bottom | atom => rfl
  | diamond r l ih | box r l ih =>
    simp only [Literal.tokens, List.map_cons, ih, Literal.mirror]
    simp [mirrorToken]

/-- A single primitive recursive function on natural numbers computes the mirror on
structural codes, for any encodable alphabet. The atom codes and arities are unchanged. -/
theorem Formula.primrec_mirror : Nat.Primrec mirrorCode ∧
    ∀ φ : Formula Atom, mirrorCode φ.structuralCode = φ.mirror.structuralCode := by
  constructor
  · have step : Primrec mirrorToken :=
      Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        ((Primrec.dom_finite fun n => Relation.index (Relation.index.symm n).mirror).comp
          (Primrec.snd.comp Primrec.snd)))
    have read : Primrec fun n => (Encodable.decode n : Option (List Token)).getD [] :=
      Primrec.option_getD.comp Primrec.decode (Primrec.const [])
    exact Primrec.nat_iff.mp
      (Primrec.encode.comp (Primrec.list_map read (step.comp Primrec.snd).to₂))
  · intro φ
    have hw : φ.tokens.map mirrorToken = φ.mirror.tokens := by
      induction φ with
      | literal => simp only [Formula.tokens, mirror, List.map_cons, mirror_literal_tokens]; rfl
      | clause =>
        simp only [Formula.tokens, mirror, List.map_cons, List.map_append, List.map_flatMap,
          List.flatMap_map, List.length_map, mirror_literal_tokens]
        rfl
      | and φ ψ ih jh =>
        simp only [Formula.tokens, mirror, List.map_cons, List.map_append, ih, jh]
        rfl
    simp [mirrorCode, structuralCode, hw]

end Cslib.Logic.HalpernShohamHorn
