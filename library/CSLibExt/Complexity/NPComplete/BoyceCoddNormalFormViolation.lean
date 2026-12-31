/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoyceCoddNormalFormViolationDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Databases.ClosureCertificates
import Mathlib.Data.List.Enum
import Mathlib.Data.List.GetD

/-!
# SAT reduces to BOYCE-CODD NORMAL FORM VIOLATION

This module proves `satDec_polyManyOneRed_boyceCoddNormalFormViolation`. Garey and Johnson name
HITTING SET as the source problem; the reduction here starts from satisfiability instead, by a
construction derived here.

Let `φ` be a CNF formula with clauses `c_0, …, c_{m-1}` and variables below `n`. The attributes are
the `2n` literals, one attribute `C_j` for each clause, and two attributes `T` and `S`. The scheme
`A'` consists of the literals that occur in `φ`, `T` and `S`. The dependencies are:

* `{x, ¬x} → A'` for every variable `x` that occurs in `φ`;
* `{ℓ} → {C_j}` for every literal `ℓ` of the clause `c_j`;
* `{C_0, …, C_{m-1}} → {T}`.

If an assignment satisfies `φ`, the occurring literals that it makes true derive `T` but not `S`,
which violates the normal form. Conversely, let `X ⊆ A'` be a violation. Then `X` does not contain
two opposite occurring literals, because they would derive all of `A'`. If some clause had no
literal in `X`, then `X` would derive no attribute of `A'` outside `X`. So `X` meets every clause,
and the assignment that makes `x` true exactly when `x ∈ X` satisfies `φ`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation

section Helpers

open Cslib.Databases Cslib.Logic.LegacyPL Cslib.Complexity.PolynomialEncoding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open PrimeAttributeName (attrs deps mem_attrs mem_deps)

/-! ### The reduction on decoded instances -/

/-- The attribute of a literal: `2x` for `¬x` and `2x + 1` for `x`. -/
private def lit (l : ℕ × Bool) : ℕ := 2 * l.1 + if l.2 = true then 1 else 0

/-- The names of the scheme: `T`, `S` and the literals that occur in `φ`. -/
private def scheme (n : ℕ) (φ : CNF) : List ℕ :=
  (2 * n + φ.length) :: (2 * n + φ.length + 1) :: φ.flatten.map lit

/-- The dependencies `{x, ¬x} → A'`, `{ℓ} → {C_j}` for `ℓ` in `c_j`, and
`{C_0, …, C_{m-1}} → {T}`. -/
private def dependencies (n : ℕ) (φ : CNF) : List (List ℕ × List ℕ) :=
  φ.flatten.map (fun l => ([lit l, lit (l.1, !l.2)], scheme n φ)) ++
    (φ.zipIdx.flatMap (fun p => p.1.map fun l => ([lit l], [2 * n + p.2])) ++
      [((List.range φ.length).map fun j => 2 * n + j, [2 * n + φ.length])])

/-- The instance built from a formula `φ` with variables below `n`. -/
private def reduce (n : ℕ) (φ : CNF) : BoyceCoddNormalFormViolationInstance :=
  (2 * n + φ.length + 2, dependencies n φ, scheme n φ)

private theorem lit_lt {n : ℕ} {l : ℕ × Bool} (h : l.1 < n) : lit l < 2 * n := by
  unfold lit
  split_ifs <;> omega

private theorem lit_injective : Function.Injective lit := by
  rintro ⟨x, b⟩ ⟨y, c⟩ h
  cases b <;> cases c <;> simp [lit] at h ⊢ <;> omega

private theorem mem_scheme {n : ℕ} {φ : CNF} {a : ℕ} :
    a ∈ scheme n φ ↔ a = 2 * n + φ.length ∨ a = 2 * n + φ.length + 1 ∨
      ∃ l ∈ φ.flatten, lit l = a := by
  simp only [scheme, List.mem_cons, List.mem_map]

/-- A name of the scheme is a literal or lies past the attributes `C_j`. -/
private theorem lt_or_le_of_mem_scheme {n : ℕ} {φ : CNF} (hφ : ∀ l ∈ φ.flatten, l.1 < n) {a : ℕ}
    (ha : a ∈ scheme n φ) : a < 2 * n ∨ 2 * n + φ.length ≤ a := by
  rcases mem_scheme.mp ha with rfl | rfl | ⟨l, hl, rfl⟩
  · exact Or.inr le_rfl
  · exact Or.inr (Nat.le_succ _)
  · exact Or.inl (lit_lt (hφ l hl))

private theorem forall_dependencies {n : ℕ} {φ : CNF} {P : List ℕ × List ℕ → Prop} :
    (∀ p ∈ dependencies n φ, P p) ↔
      (∀ l ∈ φ.flatten, P ([lit l, lit (l.1, !l.2)], scheme n φ)) ∧
      (∀ j (hj : j < φ.length), ∀ l ∈ φ[j], P ([lit l], [2 * n + j])) ∧
      P ((List.range φ.length).map fun j => 2 * n + j, [2 * n + φ.length]) := by
  simp only [dependencies, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.forall_mem_singleton, List.forall_mem_zipIdx']

private theorem wellFormed_reduce {n : ℕ} {φ : CNF} (hφ : ∀ l ∈ φ.flatten, l.1 < n) :
    WellFormed (reduce n φ) := by
  have hs : ∀ a ∈ scheme n φ, a < 2 * n + φ.length + 2 := by
    intro a ha
    rcases mem_scheme.mp ha with rfl | rfl | ⟨l, hl, rfl⟩
    · omega
    · omega
    · have := lit_lt (hφ l hl)
      omega
  refine ⟨forall_dependencies.mpr ⟨fun l hl => ⟨?_, hs⟩, fun j hj l hl => ⟨?_, ?_⟩, ?_, ?_⟩, hs⟩
  · have h₁ := lit_lt (hφ l hl)
    have h₂ : lit (l.1, !l.2) < 2 * n := lit_lt (hφ l hl)
    simp only [reduce, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    omega
  · have h₁ := lit_lt (hφ l (List.mem_flatten.mpr ⟨_, List.getElem_mem hj, hl⟩))
    simp only [reduce, List.forall_mem_singleton]
    omega
  · simp only [reduce, List.forall_mem_singleton]
    omega
  · simp only [reduce, List.forall_mem_map, List.mem_range]
    omega
  · simp only [reduce, List.forall_mem_singleton]
    omega

/-! ### Closures of sets of names -/

/-- A property of names that holds on `X` and is preserved by every dependency holds on the closure
of `X`. -/
private theorem closure_induction {N : ℕ} {F : List (List ℕ × List ℕ)} {X : Finset (Fin N)}
    {P : ℕ → Prop} (hF : ∀ p ∈ F, ∀ a ∈ p.1, a < N) (hX : ∀ a ∈ X, P a)
    (hP : ∀ p ∈ F, (∀ a ∈ p.1, P a) → ∀ a ∈ p.2, P a) :
    ∀ a ∈ attrClosure (deps N F) X, P a := by
  classical
  have h : attrClosure (deps N F) X ⊆ Finset.univ.filter fun a : Fin N => P a := by
    refine attrClosure_subset_of_closed (fun a ha => by simpa using hX a ha) fun g hg hl a ha => ?_
    obtain ⟨p, hp, rfl⟩ := mem_deps.mp hg
    have hl' : ∀ b ∈ p.1, P b := fun b hb => by
      simpa using hl ((mem_attrs (a := ⟨b, hF p hp b hb⟩)).mpr hb)
    simpa using hP p hp hl' a (mem_attrs.mp ha)
  exact fun a ha => by simpa using h ha

/-- The closure of `X` contains the right side of a dependency when it contains the left side. -/
private theorem closure_step {N : ℕ} {F : List (List ℕ × List ℕ)} {X : Finset (Fin N)}
    {p : List ℕ × List ℕ} (hp : p ∈ F)
    (hl : ∀ a : Fin N, (a : ℕ) ∈ p.1 → a ∈ attrClosure (deps N F) X) (a : Fin N)
    (ha : (a : ℕ) ∈ p.2) : a ∈ attrClosure (deps N F) X :=
  rhs_subset_attrClosure (g := ⟨attrs N p.1, attrs N p.2⟩) (mem_deps.mpr ⟨p, hp, rfl⟩)
    (fun b hb => hl b (mem_attrs.mp hb)) (mem_attrs.mpr ha)

private theorem feasible_iff {i : BoyceCoddNormalFormViolationInstance} :
    BoyceCoddNormalFormViolationFeasible i ↔ ∃ X : Finset (Fin i.1), X ⊆ attrs i.1 i.2.2 ∧
      (∃ s ∈ attrs i.1 i.2.2, s ∉ attrClosure (deps i.1 i.2.1) X) ∧
      ∃ t ∈ attrs i.1 i.2.2, t ∈ attrClosure (deps i.1 i.2.1) X ∧ t ∉ X := by
  unfold BoyceCoddNormalFormViolationFeasible
  rw [isBCNF_iff]
  simp only [IsBCNFViolation, Finset.mem_powerset, not_forall, not_not, exists_prop,
    Finset.not_subset, Finset.mem_inter]
  constructor
  · rintro ⟨X, -, hX, hs, t, ⟨ht, htS⟩, htX⟩
    exact ⟨X, hX, hs, t, htS, ht, htX⟩
  · rintro ⟨X, hX, hs, t, htS, ht, htX⟩
    exact ⟨X, hX, hX, hs, t, ⟨ht, htS⟩, htX⟩

/-! ### Correctness -/

/-- The literals made true by a satisfying assignment violate the normal form. -/
private theorem feasible_of_satisfies {n : ℕ} {φ : CNF} (hφ : ∀ l ∈ φ.flatten, l.1 < n)
    {v : ℕ → Bool} (hv : CNF.Satisfies v φ) :
    BoyceCoddNormalFormViolationFeasible (reduce n φ) := by
  classical
  obtain ⟨hwf, -⟩ := wellFormed_reduce hφ
  let N := 2 * n + φ.length + 2
  let X : Finset (Fin N) := Finset.univ.filter fun a => ∃ l ∈ φ.flatten, v l.1 = l.2 ∧ lit l = a
  have hX (a : Fin N) : a ∈ X ↔ ∃ l ∈ φ.flatten, v l.1 = l.2 ∧ lit l = a := by simp [X]
  have hdep := (forall_dependencies (n := n) (φ := φ)).mp fun p hp => hp
  refine feasible_iff.mpr ⟨X, fun a ha => ?_, ⟨⟨2 * n + φ.length + 1, by simp [reduce]⟩, ?_, ?_⟩,
    ⟨2 * n + φ.length, by simp [reduce]⟩, ?_, ?_, ?_⟩
  · obtain ⟨l, hl, -, h⟩ := (hX a).mp ha
    exact mem_attrs.mpr (mem_scheme.mpr (Or.inr (Or.inr ⟨l, hl, h⟩)))
  · exact mem_attrs.mpr (mem_scheme.mpr (Or.inr (Or.inl rfl)))
  · -- every derived name is a true literal, some `C_j` or `T`
    intro hs
    have h := closure_induction (P := fun a => (∃ l ∈ φ.flatten, v l.1 = l.2 ∧ lit l = a) ∨
      (2 * n ≤ a ∧ a ≤ 2 * n + φ.length)) (fun p hp => (hwf p hp).1)
      (fun a ha => Or.inl ((hX a).mp ha)) (forall_dependencies.mpr ⟨?_, ?_, ?_⟩) _ hs
    · rcases h with ⟨l, hl, -, h⟩ | h
      · have := lit_lt (hφ l hl)
        simp only at h
        omega
      · simp only at h
        omega
    · intro l hl h
      have true_of (k : ℕ × Bool) (hk : k.1 < n) (h : (∃ l ∈ φ.flatten, v l.1 = l.2 ∧
          lit l = lit k) ∨ (2 * n ≤ lit k ∧ lit k ≤ 2 * n + φ.length)) : v k.1 = k.2 := by
        rcases h with ⟨l, -, hl, he⟩ | h
        · obtain rfl := lit_injective he
          exact hl
        · have := lit_lt hk
          omega
      have h₁ := true_of l (hφ l hl) (h _ (by simp))
      have h₂ := true_of (l.1, !l.2) (hφ l hl) (h _ (by simp))
      simp [h₁] at h₂
    · intro j hj l hl _
      simp only [List.forall_mem_singleton]
      omega
    · intro _
      simp only [List.forall_mem_singleton]
      omega
  · exact mem_attrs.mpr (mem_scheme.mpr (Or.inl rfl))
  · refine closure_step hdep.2.2 (fun a ha => ?_) _ (by simp)
    obtain ⟨j, hj, hja⟩ := List.mem_map.mp ha
    have hj := List.mem_range.mp hj
    obtain ⟨l, hl, hvl⟩ := hv _ (List.getElem_mem hj)
    refine closure_step (hdep.2.1 j hj l hl) (fun b hb => ?_) _ (by simp [← hja])
    exact subset_attrClosure _ _ ((hX b).mpr
      ⟨l, List.mem_flatten.mpr ⟨_, List.getElem_mem hj, hl⟩, hvl, (List.mem_singleton.mp hb).symm⟩)
  · intro ht
    obtain ⟨l, hl, -, h⟩ := (hX _).mp ht
    have := lit_lt (hφ l hl)
    simp only at h
    omega

/-- A violation of the normal form gives a satisfying assignment. -/
private theorem satisfies_of_feasible {n : ℕ} {φ : CNF} (hφ : ∀ l ∈ φ.flatten, l.1 < n)
    (h : BoyceCoddNormalFormViolationFeasible (reduce n φ)) :
    ∃ v : ℕ → Bool, CNF.Satisfies v φ := by
  classical
  obtain ⟨hwf, -⟩ := wellFormed_reduce hφ
  obtain ⟨X, hXS, ⟨s, hsS, hs⟩, t, htS, ht, htX⟩ := feasible_iff.mp h
  have hdep := (forall_dependencies (n := n) (φ := φ)).mp fun p hp => hp
  let In : ℕ → Prop := fun a => ∃ b ∈ X, (b : ℕ) = a
  -- `X` contains no two opposite occurring literals
  have hcons (l : ℕ × Bool) (hl : l ∈ φ.flatten) (h₁ : In (lit l)) (h₂ : In (lit (l.1, !l.2))) :
      False := by
    refine hs (closure_step (hdep.1 l hl) (fun a ha => ?_) s (mem_attrs.mp hsS))
    apply subset_attrClosure
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | ha
    · obtain ⟨b, hb, hba⟩ := h₁
      exact Fin.ext (hba.trans ha.symm) ▸ hb
    · obtain ⟨b, hb, hba⟩ := h₂
      exact Fin.ext (hba.trans ha.symm) ▸ hb
  -- `X` meets every clause
  have hhit : ∀ j (hj : j < φ.length), ∃ l ∈ φ[j], In (lit l) := by
    by_contra hno
    have h := closure_induction
      (P := fun a => In a ∨ ∃ j, ∃ hj : j < φ.length, a = 2 * n + j ∧ ∃ l ∈ φ[j], In (lit l))
      (fun p hp => (hwf p hp).1) (fun a ha => Or.inl ⟨a, ha, rfl⟩)
      (forall_dependencies.mpr ⟨?_, ?_, ?_⟩) t ht
    · rcases h with ⟨b, hb, hbt⟩ | ⟨j, hj, hjt, -⟩
      · exact htX (Fin.ext hbt ▸ hb)
      · have := lt_or_le_of_mem_scheme hφ (mem_attrs.mp htS)
        omega
    · intro l hl h
      have lits (k : ℕ × Bool) (hk : k.1 < n) (h : In (lit k) ∨ ∃ j, ∃ hj : j < φ.length,
          lit k = 2 * n + j ∧ ∃ l ∈ φ[j], In (lit l)) : In (lit k) := by
        rcases h with h | ⟨j, -, hj, -⟩
        · exact h
        · have := lit_lt hk
          omega
      exact (hcons l hl (lits l (hφ l hl) (h _ (by simp)))
        (lits (l.1, !l.2) (hφ l hl) (h _ (by simp)))).elim
    · intro j hj l hl h
      simp only [List.forall_mem_singleton] at h ⊢
      refine Or.inr ⟨j, hj, rfl, l, hl, ?_⟩
      rcases h with h | ⟨i, -, hi, -⟩
      · exact h
      · have := lit_lt (hφ l (List.mem_flatten.mpr ⟨_, List.getElem_mem hj, hl⟩))
        omega
    · intro h
      refine (hno fun j hj => ?_).elim
      rcases h (2 * n + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩) with
        ⟨b, hb, hbj⟩ | ⟨i, hi, hij, h⟩
      · have := lt_or_le_of_mem_scheme hφ (mem_attrs.mp (hXS hb))
        omega
      · obtain rfl : j = i := by omega
        exact h
  refine ⟨fun x => decide (In (lit (x, true))), List.forall_mem_iff_getElem.mpr fun j hj => ?_⟩
  obtain ⟨⟨x, b⟩, hl, hIn⟩ := hhit j hj
  refine ⟨(x, b), hl, ?_⟩
  cases b with
  | true => exact decide_eq_true hIn
  | false =>
    exact decide_eq_false fun h =>
      hcons (x, false) (List.mem_flatten.mpr ⟨_, List.getElem_mem hj, hl⟩) hIn h

open MonotoneThreeSat (MonotoneThreeSatFeasible) in
private theorem reduce_correct {n : ℕ} {φ : CNF} (hφ : ∀ l ∈ φ.flatten, l.1 < n) :
    MonotoneThreeSatFeasible (n, φ) ↔ BoyceCoddNormalFormViolationFeasible (reduce n φ) := by
  constructor
  · rintro ⟨assign, -, h⟩
    exact feasible_of_satisfies hφ h
  · intro h
    obtain ⟨v, hv⟩ := satisfies_of_feasible hφ h
    refine ⟨(List.range n).map v, by simp, fun c hc => ?_⟩
    obtain ⟨l, hl, hvl⟩ := hv c hc
    have hln := hφ l (List.mem_flatten.mpr ⟨c, hc, hl⟩)
    refine ⟨l, hl, ?_⟩
    simpa [CNFLiteral.Satisfies, List.getD_eq_getElem?_getD, hln] using hvl

/-! ### Polynomial time -/

private theorem poly_reduce : PolyRaw fun s : ℕ × CNF => reduce s.1 s.2 := by
  unfold reduce dependencies scheme lit
  fun_prop

/-- The reduction on bit strings. Undecodable strings go to the malformed instance whose scheme
names the attribute `0` of the empty set of attributes. -/
private def convert (x : List Bool) : BoyceCoddNormalFormViolationInstance :=
  (bitDecode x).elim (0, [], [0]) fun s : ℕ × CNF => reduce s.1 s.2

private theorem poly_convert : IsPolyTime convert := by
  apply PolyRaw.decodeElim _ _ poly_reduce
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_list
      (polyCanonical_prod polyCanonical_nat polyCanonical_bool)))
  · open FrameLoop in
    exact polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_list
      (polyDecodable_prod polyDecodable_nat polyDecodable_bool)))

private theorem sat3Dec_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed Cslib.Complexity.Karp.sat3Dec
      boyceCoddNormalFormViolationDec := by
  obtain ⟨f, hf, he, wf⟩ := MonotoneThreeSat.exists_sat3Dec_reduction_wellFormed
  refine ⟨fun x => bitEncode (convert (f x)), (hf.comp poly_convert).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  rw [he x]
  unfold MonotoneThreeSat.monotoneThreeSatDec boyceCoddNormalFormViolationDec convert
  rw [bitDecode_bitEncode]
  cases hd : bitDecode (α := MonotoneThreeSat.MonotoneThreeSatInstance) (f x) with
  | none => simp [WellFormed]
  | some s =>
    obtain ⟨n, φ⟩ := s
    have hm := wf x _ hd
    have hφ : ∀ l ∈ φ.flatten, l.1 < n := fun l hl => by
      obtain ⟨c, hc, hl⟩ := List.mem_flatten.mp hl
      exact (hm c hc).2.1 l hl
    exact decide_eq_decide.mpr ⟨fun h => ⟨wellFormed_reduce hφ, (reduce_correct hφ).mp h.2⟩,
      fun h => ⟨hm, (reduce_correct hφ).mpr h.2⟩⟩

end Helpers

/-- **SAT reduces to BOYCE-CODD NORMAL FORM VIOLATION.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR29]; Beeri and Bernstein
(1979). -/
public theorem satDec_polyManyOneRed_boyceCoddNormalFormViolation :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boyceCoddNormalFormViolationDec :=
  Cslib.Complexity.Karp.satDec_polyManyOneRed_sat3Dec.trans sat3Dec_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.BoyceCoddNormalFormViolation
