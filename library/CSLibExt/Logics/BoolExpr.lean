/-
Copyright (c) 2024 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

/-
Compatibility source port of `BoolExpr` from `Std/Tactic/BVDecide/Bitblast/BoolExpr/Basic.lean` in
leanprover/lean4 v4.36.0 (Lean FRO, Apache 2.0). Lean v4.37 replaced this generic type by the
`BVLogicalExpr` of `Std/Tactic/BVDecide/Bitblast/BVExpr/Basic.lean`, which still has `Gate`.
The declarations are kept, for the model-checking files whose statements use them; only the
implicit variables are now written out.
-/

module

public import Std.Tactic.BVDecide.Bitblast.BVExpr.Basic

/-!
# Boolean expressions over an arbitrary type of atoms

A generic Boolean expression `BoolExpr α` over atoms of type `α`, its evaluation
`BoolExpr.eval` under an assignment, and the predicates `BoolExpr.Sat` and `BoolExpr.Unsat`.
-/

@[expose] public section

namespace Std.Tactic.BVDecide

inductive BoolExpr (α : Type)
  | literal : α → BoolExpr α
  | const : Bool → BoolExpr α
  | not : BoolExpr α → BoolExpr α
  | gate : Gate → BoolExpr α → BoolExpr α → BoolExpr α
  | ite : BoolExpr α → BoolExpr α → BoolExpr α → BoolExpr α
  deriving DecidableEq, Hashable

namespace BoolExpr

variable {α : Type}

def toString [ToString α] : BoolExpr α → String
  | literal a => ToString.toString a
  | const b => ToString.toString b
  | not x => "!" ++ toString x
  | gate g x y => "(" ++ toString x ++ " " ++ g.toString ++ " " ++ toString y ++ ")"
  | ite d l r => "(if " ++ toString d ++ " " ++ toString l ++ " " ++ toString r ++ ")"

instance [ToString α] : ToString (BoolExpr α) := ⟨toString⟩

def eval (a : α → Bool) : BoolExpr α → Bool
  | .literal l => a l
  | .const b => b
  | .not x => !eval a x
  | .gate g x y => g.eval (eval a x) (eval a y)
  | .ite d l r => bif d.eval a then l.eval a else r.eval a

section Eval

variable {a : α → Bool}

@[simp] theorem eval_literal {l : α} : eval a (.literal l) = a l := rfl
@[simp] theorem eval_const {b : Bool} : eval a (.const b) = b := rfl
@[simp] theorem eval_not {x : BoolExpr α} : eval a (.not x) = !eval a x := rfl
@[simp] theorem eval_gate {g : Gate} {x y : BoolExpr α} :
    eval a (.gate g x y) = g.eval (eval a x) (eval a y) := rfl
@[simp] theorem eval_ite {d l r : BoolExpr α} :
    eval a (.ite d l r) = bif d.eval a then l.eval a else r.eval a := rfl

end Eval

def Sat (a : α → Bool) (x : BoolExpr α) : Prop := eval a x = true
def Unsat (x : BoolExpr α) : Prop := ∀ f, eval f x = false

theorem sat_and {x y : BoolExpr α} {a : α → Bool} (hx : Sat a x) (hy : Sat a y) :
    Sat a (BoolExpr.gate .and x y) := by
  simp only [Sat] at *
  simp [hx, hy, Gate.eval]

theorem sat_true {a : α → Bool} : Sat a (BoolExpr.const true : BoolExpr α) := rfl

end BoolExpr

end Std.Tactic.BVDecide
