/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.TheoryOfComputation.ConstraintSatisfaction
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The basic integer program of a homomorphism problem

For finite relational structures `I` and `A` over one signature, the basic integer program has
`0`/`1` variables that choose an image in `A` for every vertex of `I`, and a target tuple for
every relation tuple of `I`. Its solutions are the homomorphisms `I → A` in another form:

* in a solution each vertex and each relation tuple has exactly one variable equal to one, and
  the coordinate equations say that the chosen target tuple is the image of the relation tuple;
* a homomorphism gives a solution through the indicator functions of its values.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.PCSP

open MetaMathlibExt.Complexity.CSP

/-- **Solutions of the basic integer program for a homomorphism.** Given finite relational data
`I` and `A`, a solution has `0`/`1` variables `x v a` for vertices `v` of `I` and elements `a`
of `A`, and `y r s t` for a relation symbol `r`, a tuple `s` in the corresponding relation of
`I`, and a tuple `t` in the corresponding relation of `A`. They satisfy:

* for every vertex `v`, the sum of `x v a` over `a` is one;
* for every relation tuple `s`, the sum of `y r s t` over target tuples `t` is one;
* for every coordinate `i` and target element `a`, the sum over target tuples with `t[i] = a`
  equals `x (s[i]) a`.

Relation lists are treated as sets when summing over target tuples, so repeated encodings of the
same tuple do not create distinct variables.

Source: [A. Larrauri, *Ineffectiveness for Search and Undecidability of PCSP Meta-Problems*
(§2, (1))][larrauri2026ineffectiveness]. -/
def IsBasicIntegerProgramSolution (I A : FinRelStruct)
    (x : ℕ → ℕ → Fin 2) (y : ℕ → List ℕ → List ℕ → Fin 2) : Prop :=
  (∀ v, v < I.2.1 →
    (∑ a ∈ Finset.range A.2.1, (x v a : ℕ)) = 1) ∧
  (∀ r, r < I.1.length → ∀ s ∈ I.2.2.getD r [],
    (∑ t ∈ (A.2.2.getD r []).toFinset, (y r s t : ℕ)) = 1) ∧
  ∀ r, r < I.1.length → ∀ s ∈ I.2.2.getD r [],
    ∀ i, i < I.1.getD r 0 → ∀ a, a < A.2.1 →
      (∑ t ∈ (A.2.2.getD r []).toFinset.filter (fun t => t.getD i 0 = a),
        (y r s t : ℕ)) = (x (s.getD i 0) a : ℕ)

/-! ### Sums of `0`/`1` variables -/

private theorem exists_eq_one {α : Type*} {s : Finset α} {u : α → Fin 2}
    (h : ∑ i ∈ s, (u i : ℕ) = 1) : ∃ i ∈ s, u i = 1 := by
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  exact ⟨i, hi, Fin.eq_one_of_ne_zero _ fun h0 => hne (congrArg Fin.val h0)⟩

private theorem eq_of_eq_one {α : Type*} {s : Finset α} {u : α → Fin 2}
    (h : ∑ i ∈ s, (u i : ℕ) = 1) {i j : α} (hi : i ∈ s) (hj : j ∈ s)
    (hui : u i = 1) (huj : u j = 1) : i = j := by
  by_contra hij
  have hle := Finset.add_le_sum (f := fun k => (u k : ℕ)) (fun _ _ => Nat.zero_le _) hi hj hij
  simp [h, hui, huj] at hle

private theorem sum_ite_eq_val {α : Type*} [DecidableEq α] (s : Finset α) (b : α) :
    ∑ i ∈ s, ((if b = i then 1 else 0 : Fin 2) : ℕ) = if b ∈ s then 1 else 0 := by
  rw [← Finset.sum_ite_eq s b fun _ => 1]
  exact Finset.sum_congr rfl fun i _ => by split <;> rfl

/-! ### Solutions and homomorphisms -/

-- The vertex variables define the map. A target tuple chosen for `s` forces, through the
-- coordinate equations, the variable of each vertex `s[i]` at the value `t[i]`.
private theorem homExists_of_solution {I A : FinRelStruct} (hI : StructWellFormed I)
    (hA : TemplateWellFormed A) (hSig : I.1 = A.1) {x : ℕ → ℕ → Fin 2}
    {y : ℕ → List ℕ → List ℕ → Fin 2} (h : IsBasicIntegerProgramSolution I A x y) :
    HomExists I A := by
  obtain ⟨hx, hy, hxy⟩ := h
  choose! f hf hxf using fun v hv => exists_eq_one (hx v hv)
  refine ⟨f, fun v hv => Finset.mem_range.mp (hf v hv), hSig, fun r hr s hs => ?_⟩
  obtain ⟨t, ht, hyt⟩ := exists_eq_one (hy r hr s hs)
  have htA := List.mem_toFinset.mp ht
  obtain ⟨hsl, hsI⟩ := hI.2.2.2 r hr s hs
  obtain ⟨htl, htlt⟩ := hA.2.2.2 r (hSig ▸ hr) t htA
  rw [← hSig] at htl
  suffices hst : s.map f = t from hst ▸ htA
  refine List.ext_getElem (by rw [List.length_map, hsl, htl]) fun i hi hit => ?_
  have his : i < s.length := by simpa using hi
  rw [List.getElem_map]
  have hv := hsI _ (List.getElem_mem his)
  have ha := htlt _ (List.getElem_mem hit)
  have hsum := hxy r hr s hs i (hsl ▸ his) t[i] ha
  rw [List.getD_eq_getElem s 0 his] at hsum
  have htf : t ∈ (A.2.2.getD r []).toFinset.filter fun u => u.getD i 0 = t[i] :=
    Finset.mem_filter.mpr ⟨ht, List.getD_eq_getElem t 0 hit⟩
  have hle : (y r s t : ℕ) ≤ (x s[i] t[i] : ℕ) :=
    (Finset.single_le_sum (f := fun u => (y r s u : ℕ)) (fun _ _ => Nat.zero_le _) htf).trans_eq
      hsum
  have hxt : x s[i] t[i] = 1 := Fin.eq_one_of_ne_zero _ fun h0 => by
    simp [hyt, h0] at hle
  exact eq_of_eq_one (hx _ hv) (hf _ hv) (Finset.mem_range.mpr ha) (hxf _ hv) hxt

private theorem solution_of_isHom {I A : FinRelStruct} (hI : StructWellFormed I) {f : ℕ → ℕ}
    (hf : IsHom I A f) :
    IsBasicIntegerProgramSolution I A (fun v a => if f v = a then 1 else 0)
      (fun _ s t => if s.map f = t then 1 else 0) := by
  obtain ⟨hlt, -, hrel⟩ := hf
  refine ⟨fun v hv => ?_, fun r hr s hs => ?_, fun r hr s hs i hi a _ => ?_⟩
  · rw [sum_ite_eq_val, ite_eq_left (Finset.mem_range.mpr (hlt v hv))]
  · rw [sum_ite_eq_val, ite_eq_left (List.mem_toFinset.mpr (hrel r hr s hs))]
  · have his : i < s.length := (hI.2.2.2 r hr s hs).1 ▸ hi
    have hget : (s.map f).getD i 0 = f (s.getD i 0) := by
      rw [List.getD_eq_getElem _ 0 (by simpa using his), List.getD_eq_getElem s 0 his,
        List.getElem_map]
    rw [sum_ite_eq_val]
    simp only [Finset.mem_filter, List.mem_toFinset, hrel r hr s hs, hget, true_and]
    split <;> rfl

/-- **Feasibility of the basic integer program.** For well-formed finite relational structures
`I` and `A` over the same signature, the basic integer program has a `0`/`1` solution exactly
when there is a homomorphism `I → A`.

Source: [A. Larrauri, *Ineffectiveness for Search and Undecidability of PCSP Meta-Problems*
(§2, (1))][larrauri2026ineffectiveness]. -/
public theorem basicIntegerProgramFeasible_iff_homExists
    (I A : FinRelStruct) (_hI : StructWellFormed I) (_hA : TemplateWellFormed A)
    (_hSig : I.1 = A.1) :
    (∃ x y, IsBasicIntegerProgramSolution I A x y) ↔ HomExists I A := by
  constructor
  · rintro ⟨x, y, h⟩
    exact homExists_of_solution _hI _hA _hSig h
  · rintro ⟨f, hf⟩
    exact ⟨_, _, solution_of_isHom _hI hf⟩

end MetaMathlibExt.Complexity.PCSP
