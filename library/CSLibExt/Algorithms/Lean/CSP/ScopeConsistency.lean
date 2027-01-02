/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.CSP.StrongTwoConsistency
public import CSLibExt.MachineLearning.GraphicalModels.BucketEliminationCSP

/-!
# Strong k-consistency for constraints of arbitrary arity

An assignment gives `none` to every variable outside its support. This lets a partial solution
exist even if an unassigned variable has empty domain. Each constraint is a well-scoped Boolean
factor and is tested only when its scope is assigned. The network graph is `primalGraph` of
the factor list.

The ATLAS page *Strong k-consistency* distinguishes feasibility of a unary constraint from
node consistency of a domain, which requires every value to be allowed.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ArcConsistency

open Cslib.MachineLearning.GraphicalModels.BucketElimination
open Cslib.MachineLearning.GraphicalModels.BucketEliminationCSP (BoolSemiring)

/-- A constraint network on variables `X` with values in `D`. The finite domains, possibly
empty, are supplied separately. `none` marks an unassigned variable, not a domain value. -/
structure FactorNetwork (X D : Type*) where
  /-- One Boolean factor for each constraint, with its finite scope. -/
  factors : List (Factor (fun _ : X => Option D) BoolSemiring)
  /-- Each factor depends only on the values of its own variables. -/
  wellScoped : ∀ c ∈ factors, c.WellScoped

namespace FactorNetwork

variable {X D : Type*} (N : FactorNetwork X D) (dom : X → Finset D)

/-- Each assigned value belongs to its domain and every constraint whose scope is fully
assigned evaluates to true. -/
def IsPartialSolution (τ : X → Option D) : Prop :=
  (∀ x, ∀ a ∈ τ x, a ∈ dom x) ∧
    ∀ c ∈ N.factors, (∀ x ∈ c.scope, (τ x).isSome) → c.fn τ = 1

variable [DecidableEq X]

/-- At level one, each variable has a domain value satisfying all its unary constraints.
At level `j ≥ 2` every partial solution on `j - 1` distinct variables extends to any further
variable. Level zero is vacuous. -/
def KConsistent (j : ℕ) : Prop :=
  if j = 1 then
    ∀ x, ∃ a ∈ dom x, ∀ c ∈ N.factors, c.scope = {x} → c.fn (fun _ => some a) = 1
  else
    ∀ (S : Finset X) (τ : X → Option D), S.card + 1 = j → (∀ x, (τ x).isSome ↔ x ∈ S) →
      N.IsPartialSolution dom τ → ∀ y ∉ S,
        ∃ b ∈ dom y, N.IsPartialSolution dom (Function.update τ y (some b))

/-- Strong `k`-consistency requires `j`-consistency at every level up to and including `k`. -/
def StronglyKConsistent (k : ℕ) : Prop := ∀ j ≤ k, N.KConsistent dom j

/-- Unary feasibility is independent of how a value at `x` is padded outside `{x}`.
The chosen value must be in the domain of `x`, even when there are no unary constraints. -/
theorem kConsistent_one_iff : N.KConsistent dom 1 ↔
    ∀ x, ∃ a ∈ dom x, ∀ c ∈ N.factors, c.scope = {x} →
      ∀ τ : X → Option D, τ x = some a → c.fn τ = 1 := by
  rw [KConsistent, ite_eq_left rfl]
  constructor
  · intro h x
    obtain ⟨a, ha, hv⟩ := h x
    refine ⟨a, ha, ?_⟩
    intro c hc hs τ hτ
    refine Eq.trans (N.wellScoped c hc ?_) (hv c hc hs)
    intro y hy
    have hyx : y = x := Finset.mem_singleton.mp (hs ▸ (show y ∈ c.scope from hy))
    exact hyx.symm ▸ hτ
  · intro h x
    obtain ⟨a, ha, hv⟩ := h x
    exact ⟨a, ha, fun c hc hs => hv c hc hs _ rfl⟩

/-- Strong consistency at level `k` implies strong consistency at every lower level. -/
theorem StronglyKConsistent.mono {k m : ℕ} (h : N.StronglyKConsistent dom k) (hm : m ≤ k) :
    N.StronglyKConsistent dom m := fun j hj => h j (hj.trans hm)

variable (P : BinaryCSP X D)

/-- View every listed arc as a Boolean factor on its endpoints. Self-arcs have unary scope.
The factor reads optional values so it needs no choice of values in other domains. -/
def ofBinary : FactorNetwork X D where
  factors := P.arcs.map fun e =>
    { scope := {e.1, e.2}
      fn := fun τ => ⟨(τ e.1).any fun a => (τ e.2).any (P.allowed e.1 e.2 a)⟩ }
  wellScoped := by
    intro c hc
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
    intro τ σ h
    have h₁ := h e.1 (by simp)
    have h₂ := h e.2 (by simp)
    dsimp only
    rw [h₁, h₂]

/-- A binary network and its option-valued factors admit the same partial solutions,
including assignments that leave the endpoints of some arcs unset. -/
theorem isPartialSolution_ofBinary_iff (τ : X → Option D) :
    (ofBinary P).IsPartialSolution dom τ ↔ ArcConsistency.IsPartialSolution P dom τ := by
  apply and_congr_right
  intro _
  constructor
  · intro h e he a ha b hb
    have hv := h _ (List.mem_map_of_mem he) (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Option.isSome_of_mem ha
      · exact Option.isSome_of_mem hb)
    have ht := congrArg BoolSemiring.val hv
    simpa only [Option.mem_def.mp ha, Option.mem_def.mp hb, Option.any_some,
      BoolSemiring.toBool_one] using ht
  · intro h c hc hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs e.1 (by simp))
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hs e.2 (by simp))
    dsimp only
    rw [ha, hb, Option.any_some, Option.any_some, h e he a ha b hb]
    rfl

/-- At every level, extension for the factors of the listed arcs is equivalent to binary
`KConsistent`. No symmetry, reverse arcs or nonempty domains are required. -/
theorem kConsistent_ofBinary_iff (j : ℕ) :
    (ofBinary P).KConsistent dom j ↔ ArcConsistency.KConsistent P dom j := by
  by_cases hj : j = 1
  · subst j
    rw [KConsistent, ite_eq_left rfl, ArcConsistency.kConsistent_one_iff]
    constructor
    · intro h x
      obtain ⟨a, ha, htest⟩ := h x
      refine ⟨a, ha, fun he => ?_⟩
      exact congrArg BoolSemiring.val (htest _ (List.mem_map_of_mem he) (by simp))
    · intro h x
      obtain ⟨a, ha, htest⟩ := h x
      refine ⟨a, ha, ?_⟩
      intro c hc hs
      obtain ⟨⟨v, w⟩, he, rfl⟩ := List.mem_map.mp hc
      change ({v, w} : Finset X) = {x} at hs
      have hv : v = x := Finset.mem_singleton.mp (hs ▸ Finset.mem_insert_self v {w})
      have hw : w = x := Finset.mem_singleton.mp (hs ▸
        Finset.mem_insert_of_mem (b := v) (Finset.mem_singleton_self w))
      subst v w
      change BoolSemiring.mk (P.allowed x x a a) = 1
      rw [htest he]
      rfl
  · rw [KConsistent, ite_eq_right hj, ArcConsistency.KConsistent]
    simp only [isPartialSolution_ofBinary_iff]

/-- For the factors of a binary problem, strong consistency at any level agrees with the
binary definition, including when some domains are empty. -/
theorem stronglyKConsistent_ofBinary_iff (k : ℕ) :
    (ofBinary P).StronglyKConsistent dom k ↔ ArcConsistency.StronglyKConsistent P dom k := by
  simp only [StronglyKConsistent, ArcConsistency.StronglyKConsistent, kConsistent_ofBinary_iff]

/-- With nonempty, node-consistent domains, strong 2-consistency of the factors implies
consistency of every listed arc. The converse holds for symmetric constraints when the reverse
of each listed arc is also listed. -/
theorem binary_arc_consistency (hne : ∀ x, (dom x).Nonempty) (hnode : NodeConsistent P dom) :
    ((ofBinary P).StronglyKConsistent dom 2 → ∀ e ∈ P.arcs, ArcConsistent P dom e) ∧
    (Symmetric P → (∀ e ∈ P.arcs, e.swap ∈ P.arcs) →
      (∀ e ∈ P.arcs, ArcConsistent P dom e) → (ofBinary P).StronglyKConsistent dom 2) := by
  rw [stronglyKConsistent_ofBinary_iff]
  exact ⟨arcConsistent_of_stronglyKConsistent_two hnode, fun hs hr =>
    (arcConsistent_iff_stronglyKConsistent_two hs hr hnode hne).mp⟩

/-- Arc consistency need not give strong 2-consistency of the factors even for two variables
with full, node-consistent two-element domains. One example has symmetric constraints and a
missing reverse arc; the other has both arcs but asymmetric constraints. -/
theorem binary_arc_counterexamples :
    let fails := fun (P : BinaryCSP (Fin 2) (Fin 2)) (dom : Fin 2 → Finset (Fin 2)) =>
      (∀ x, dom x = Finset.univ) ∧ NodeConsistent P dom ∧
      (∀ e ∈ P.arcs, ArcConsistent P dom e) ∧ ¬ (ofBinary P).StronglyKConsistent dom 2
    (∃ P dom, fails P dom ∧ Symmetric P ∧ P.arcs = [(0, 1)]) ∧
    (∃ P dom, fails P dom ∧ ¬ Symmetric P ∧ P.arcs = [(0, 1), (1, 0)]) := by
  intro fails
  constructor
  · obtain ⟨Q, d, he, _, _, _, hd, hs, hn, ha, _, hk⟩ :=
      exists_symmetric_arcConsistent_not_kConsistent_two
    exact ⟨Q, d, ⟨hd, hn, ha, hk ∘ (stronglyKConsistent_ofBinary_iff d Q 2).mp⟩, hs, he⟩
  · obtain ⟨Q, d, he, _, _, _, hd, _, hs, hn, ha, _, hk⟩ :=
      exists_asymmetric_arcConsistent_not_kConsistent_two
    exact ⟨Q, d, ⟨hd, hn, ha, hk ∘ (stronglyKConsistent_ofBinary_iff d Q 2).mp⟩, hs, he⟩

/-- A single isolated variable with empty domain satisfies every listed arc vacuously but
fails 1-consistency. -/
theorem isolated_empty_domain :
    let d : Unit → Finset Unit := fun _ => ∅
    ∃ P : BinaryCSP Unit Unit, P.arcs = [] ∧ (∀ e ∈ P.arcs, ArcConsistent P d e) ∧
      ¬ (ofBinary P).KConsistent d 1 := by
  intro d
  refine ⟨⟨[], fun _ _ _ _ => true⟩, rfl, by simp, ?_⟩
  intro h
  obtain ⟨a, ha, _⟩ := (kConsistent_one_iff _ _).mp h ()
  exact Finset.notMem_empty a ha

end FactorNetwork

end Cslib.Algorithms.Lean.ArcConsistency
