/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.VecNotation

/-!
# Constants and pairs for partial application

Frey's polynomial completeness only asks for agreement where a polynomial is defined.
In particular, no equation is imposed on the realizer at inputs where the polynomial
is undefined. The partial operation returns `none` for an undefined application.
-/

@[expose] public section

namespace PartialPairing

variable {A : Type*}

/-- An application polynomial in `n` variables with parameters from `A`. -/
inductive Expr (A : Type*) (n : ℕ) where
  /-- A variable, indexed by its position. -/
  | arg (i : Fin n)
  /-- A constant parameter. -/
  | val (a : A)
  /-- Application of one polynomial to another. -/
  | ap (f x : Expr A n)

/-- Evaluate a polynomial at `v`. An application requires both subexpressions and the
application of their values to be defined. -/
def eval {n : ℕ} (op : A → A → Option A) (v : Fin n → A) : Expr A n → Option A
  | .arg i => some (v i)
  | .val a => some a
  | .ap f x => (eval op v f).bind fun a => (eval op v x).bind (op a)

/-- Apply `e` to the arguments from left to right. An undefined prefix makes the result
undefined. -/
def apps (op : A → A → Option A) (e : A) (args : List A) : Option A :=
  args.foldl (fun r b => r.bind fun f => op f b) (some e)

/-- In a partial combinatory algebra in Frey's sense, for each `n : ℕ` every polynomial in
`n + 1` variables has a realizer defined on all prefixes of length `n` and agreeing with
the polynomial whenever the polynomial is defined. Under this hypothesis there exist a
constant combinator `k`, a pairing combinator `p` and projections `l`, `r`. For all `a`, `b`,
`k` returns `a` and `p` returns a value projecting to `a` and `b`.

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*,
J. Pure Appl. Algebra 223(5) (2019), 2000–2014,
doi:10.1016/j.jpaa.2018.08.012 (not read; unverified).

Source: J. Frey, *Characterizing partitioned assemblies and realizability toposes*,
arXiv:1404.6997v2 (2018), after Definition 2.7, p. 6 (not read; unverified).

Source: J. van Oosten, *Realizability: An Introduction to its Categorical Side*, Elsevier,
2008, §1.1 (not read; unverified). -/
theorem pair_from_polynomial_completeness (op : A → A → Option A)
    (h : ∀ n (t : Expr A (n + 1)), ∃ e, ∀ v : Fin (n + 1) → A,
      (apps op e ((List.ofFn v).take n)).isSome ∧
      ∀ c, eval op v t = some c → apps op e (List.ofFn v) = some c) :
    ∃ k p l r : A, ∀ a b : A, apps op k [a, b] = some a ∧
      ∃ z, apps op p [a, b] = some z ∧ op l z = some a ∧ op r z = some b := by
  obtain ⟨k, hk⟩ := h 1 (.arg 0)
  obtain ⟨k', hk'⟩ := h 1 (.arg 1)
  obtain ⟨p, hp⟩ := h 2 (.ap (.ap (.arg 2) (.arg 0)) (.arg 1))
  have project (s : A) : ∃ q, ∀ z c, op z s = some c → op q z = some c := by
    obtain ⟨q, hq⟩ := h 0 (.ap (.arg 0) (.val s))
    exact ⟨q, fun z c hz => (hq ![z]).2 c hz⟩
  obtain ⟨l, hl⟩ := project k
  obtain ⟨r, hr⟩ := project k'
  refine ⟨k, p, l, r, fun a b => ?_⟩
  have ha : apps op k [a, b] = some a := (hk ![a, b]).2 a rfl
  have hb : apps op k' [a, b] = some b := (hk' ![a, b]).2 b rfl
  -- The two-argument prefix is the same for every choice of third argument.
  have hpair : (apps op p [a, b]).isSome := (hp ![a, b, k]).1
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hpair
  have select (s c : A) (hs : apps op s [a, b] = some c) : op z s = some c := by
    have he := (hp ![a, b, s]).2 c hs
    change (apps op p [a, b]).bind (fun w => op w s) = some c at he
    rw [hz] at he
    exact he
  exact ⟨ha, z, hz, hl z a (select k a ha), hr z b (select k' b hb)⟩

end PartialPairing
