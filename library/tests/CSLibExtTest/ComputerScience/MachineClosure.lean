/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.MachineClosure

/-!
# Tests for machine closure, finite invisible nondeterminism and internal continuity

* The closure of a set of behaviors is the set of behaviors all of whose finite prefixes are
  prefixes of behaviors in the set.
* The all-`false` sequence lies in the closure of the sequences that turn `true` at some time, but
  not in that set.
* Over the full state space with every step allowed: the specification whose `L` is everything is
  machine closed, and the one whose `L` asks the visible component to be always `false` is not,
  but is internally continuous.
* A specification with internal component `Unit` is fin; one whose initial internal component is
  an arbitrary natural number is not, and neither are the behaviors whose internal component counts
  up to some `k` and then stays at `k`, against the constant visible behavior: up to stuttering, the
  visible prefix of length one is the projection of a prefix of each of them.
* The specification whose internal component must eventually be `true` is not internally
  continuous.
-/

open Set Cslib Cslib.AbadiLamport

/-- The closure of a set of behaviors consists of the behaviors all of whose finite prefixes are
prefixes of behaviors in the set. -/
private theorem mem_behaviorClosure_iff {α : Type*} {X : Set (ℕ → α)} {σ : ℕ → α} :
    σ ∈ behaviorClosure X ↔ ∀ n, ∃ τ ∈ X, ∀ i < n, τ i = σ i := by
  simp only [behaviorClosure, ωLanguage.closure, mem_ofPred_eq]
  rw [ωSequence.isTopologicalBasis_cylinders.mem_closure_iff]
  constructor
  · intro h n
    obtain ⟨w, hw, hwX⟩ := h _ ⟨⟨σ⟩, n, rfl⟩ (by simp [ωSequence.cylinder_def])
    rw [ωSequence.cylinder_def] at hw
    exact ⟨w.get, hwX, fun i hi => hw i hi⟩
  · rintro h o ⟨xs, n, rfl⟩ hσ
    obtain ⟨τ, hτ, hτσ⟩ := h n
    rw [ωSequence.cylinder_def] at hσ
    refine ⟨⟨τ⟩, ?_, hτ⟩
    rw [ωSequence.cylinder_def]
    intro k hk
    exact (hτσ k hk).trans (hσ k hk)

/-- The sequence that is `false` before time `k` and `true` from time `k` on. -/
private def turnAt (k : ℕ) : ℕ → Bool := fun i => decide (k ≤ i)

/-- The all-`false` sequence lies in the closure of the sequences `turnAt k`. -/
example : (fun _ => false) ∈ behaviorClosure (range turnAt) := by
  rw [mem_behaviorClosure_iff]
  intro n
  refine ⟨turnAt n, mem_range_self n, fun i hi => ?_⟩
  simp [turnAt, hi]

/-- The all-`false` sequence is not one of the sequences `turnAt k`. -/
example : (fun _ => false) ∉ range turnAt := by
  rintro ⟨k, hk⟩
  have := congrFun hk k
  simp [turnAt] at this

/-! ### A visible-only specification over `Bool × Unit` with every step allowed -/

/-- The full state space over `Bool × Unit`. -/
private abbrev St₁ : Set (Bool × Unit) := univ

/-- Every step is allowed. -/
private def allSteps : St₁ → St₁ → Prop := fun _ _ => True

/-- The behaviors whose visible component is always `false`. -/
private def alwaysFalse : Set (ℕ → St₁) := {σ | ∀ i, (σ i).val.1 = false}

private lemma machineBehavior_allSteps (σ : ℕ → St₁) :
    Cslib.LTS.MachineBehavior allSteps univ ⟨σ⟩ :=
  ⟨mem_univ _, fun _ => Or.inl trivial⟩

/-- With `L` the set of all behaviors, the specification is machine closed. -/
example : IsMachineClosed St₁ univ allSteps univ := by
  ext σ
  simp only [mem_ofPred_eq, machineBehavior_allSteps, true_iff, mem_behaviorClosure_iff]
  exact fun n => ⟨σ, (mem_specificationProperty_iff ..).2 ⟨machineBehavior_allSteps σ,
    mem_univ _⟩, fun _ _ => rfl⟩

/-- With `L` the behaviors whose visible component is always `false`, the specification is not
machine closed: the constant behavior at `true` is a behavior of the state machine but not in the
closure of its property. -/
example : ¬IsMachineClosed St₁ univ allSteps alwaysFalse := by
  intro h
  have hM : (fun _ => (⟨(true, ()), mem_univ _⟩ : St₁)) ∈
      {σ : ℕ → St₁ | Cslib.LTS.MachineBehavior allSteps univ ⟨σ⟩} :=
    machineBehavior_allSteps _
  rw [h, mem_behaviorClosure_iff] at hM
  obtain ⟨τ, hτ, hτσ⟩ := hM 1
  have hτ0 := ((mem_specificationProperty_iff ..).1 hτ).2 0
  rw [hτσ 0 one_pos] at hτ0
  simp at hτ0

/-- The specification with `L` the behaviors whose visible component is always `false` is
internally continuous: its property is already closed. -/
example : IsInternallyContinuous St₁ univ allSteps alwaysFalse := by
  intro σ _ hσ
  rw [mem_behaviorClosure_iff] at hσ
  refine (mem_specificationProperty_iff ..).2 ⟨machineBehavior_allSteps σ, fun i => ?_⟩
  obtain ⟨τ, hτ, hτσ⟩ := hσ (i + 1)
  rw [← hτσ i (Nat.lt_succ_self i)]
  exact ((mem_specificationProperty_iff ..).1 hτ).2 i

/-! ### Finite invisible nondeterminism -/

/-- Removing stuttering steps commutes with an injective map, whatever the decidability
instances. -/
private lemma map_destutter_ne' {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {i₁ : DecidableRel fun a b : α => a ≠ b} {i₂ : DecidableRel fun a b : β => a ≠ b}
    {l : List α} {l' : List β} (hl : l.map f = l') :
    (@List.destutter _ (fun a b => a ≠ b) i₁ l).map f =
      @List.destutter _ (fun a b => a ≠ b) i₂ l' := by
  subst hl
  exact List.map_destutter fun _ _ _ _ => hf.ne_iff.symm

/-- A list without stuttering steps is unchanged by their removal, whatever the decidability
instance. -/
private lemma destutter_ne_of_isChain {α : Type*} {inst : DecidableRel fun a b : α => a ≠ b}
    {l : List α} (h : l.IsChain (· ≠ ·)) : @List.destutter _ (fun a b => a ≠ b) inst l = l :=
  List.destutter_of_isChain _ l h

/-- A nonempty list over `Unit` becomes `[()]` when its stuttering steps are removed, whatever
the decidability instance. -/
private lemma destutter_unit {inst : DecidableRel fun a b : Unit => a ≠ b} {l : List Unit}
    (hl : l ≠ []) : @List.destutter _ (fun a b => a ≠ b) inst l = [()] := by
  have hc := List.isChain_destutter (fun a b : Unit => a ≠ b) l
  have hne : l.destutter (fun a b : Unit => a ≠ b) ≠ [] := by
    rwa [Ne, List.destutter_eq_nil]
  generalize l.destutter (fun a b : Unit => a ≠ b) = d at hc hne ⊢
  match d, hc, hne with
  | [], _, hne => exact absurd rfl hne
  | [()], _, _ => rfl
  | () :: () :: _, hc, _ => simp at hc

/-- A specification whose internal component is `Unit` is fin: the visible components determine
each prefix. -/
example (F : Set St₁) (N : St₁ → St₁ → Prop) (L : Set (ℕ → St₁)) : IsFin St₁ F N L := by
  intro v _ n
  let f : St₁ → Bool := fun s => s.val.1
  have hf : Function.Injective f := by
    rintro ⟨⟨a, ⟨⟩⟩, _⟩ ⟨⟨b, ⟨⟩⟩, _⟩ (h : a = b)
    subst h
    rfl
  refine Set.Subsingleton.finite ?_
  rintro ρ₁ ⟨τ₁, -, m₁, h₁, rfl⟩ ρ₂ ⟨τ₂, -, m₂, h₂, rfl⟩
  apply (List.map_injective_iff.2 hf)
  calc _ = _ := map_destutter_ne' hf List.map_ofFn
    _ = _ := h₁
    _ = _ := h₂.symm
    _ = _ := (map_destutter_ne' hf List.map_ofFn).symm

/-- The full state space over `Unit × ℕ`. -/
private abbrev St₂ : Set (Unit × ℕ) := univ

/-- A specification whose initial internal component is an arbitrary natural number is not fin:
the prefixes of length one of its behaviors are infinitely many. -/
example : ¬IsFin St₂ univ (fun _ _ => True) univ := by
  intro h
  have hv : (fun _ => ()) ∈ visibleProperty St₂ univ (fun _ _ => True) univ := by
    rw [mem_visibleProperty_iff]
    refine ⟨fun _ => ⟨((), 0), mem_univ _⟩, (mem_specificationProperty_iff ..).2
      ⟨⟨mem_univ _, fun _ => Or.inl trivial⟩, mem_univ _⟩, ?_⟩
    exact Cslib.LTL.Word.stutterEquiv_refl Eq _
  refine (h _ hv 1).not_infinite (infinite_of_injective_forall_mem
    (f := fun k : ℕ => [(⟨((), k), mem_univ _⟩ : St₂)]) (fun a b hab => by simpa using hab)
    fun k => ?_)
  refine ⟨fun _ => ⟨((), k), mem_univ _⟩, (mem_specificationProperty_iff ..).2
    ⟨⟨mem_univ _, fun _ => Or.inl trivial⟩, mem_univ _⟩, 1, rfl, ?_⟩
  exact (destutter_ne_of_isChain (by simp)).symm

/-- The behavior whose internal component counts `0, 1, …, k` and then stays at `k`. -/
private def countTo (k : ℕ) : ℕ → St₂ := fun i => ⟨((), min i k), mem_univ _⟩

/-- The behaviors `countTo k` are not fin against the constant visible behavior: up to
stuttering, its prefix of length one is the projection of the prefix `(0, 1, …, k)` of
`countTo k`, for every `k`. -/
example : ¬IsFinProperty (range countTo) {fun _ => ()} := by
  intro h
  refine (h (fun _ => ()) rfl 1).not_infinite (infinite_of_injective_forall_mem
    (f := fun k : ℕ => List.ofFn fun i : Fin (k + 1) => countTo k i) (fun a b hab => ?_)
    fun k => ?_)
  · simpa using congrArg List.length hab
  · refine ⟨countTo k, mem_range_self k, k + 1, ?_, ?_⟩
    · rw [destutter_unit, destutter_unit] <;> simp
    · refine (destutter_ne_of_isChain (List.Pairwise.isChain ?_)).symm
      rw [List.pairwise_ofFn]
      intro i j hij hcount
      have := congrArg (fun s : St₂ => s.val.2) hcount
      simp only [countTo] at this
      omega

/-! ### A specification that is not internally continuous -/

/-- The full state space over `Unit × Bool`. -/
private abbrev St₃ : Set (Unit × Bool) := univ

/-- The behaviors whose internal component is `true` at some time. -/
private def eventuallyTrue : Set (ℕ → St₃) := {σ | ∃ i, (σ i).val.2 = true}

/-- The specification whose internal component must eventually be `true` is not internally
continuous: the behavior whose internal component is always `false` has a visible projection in
`O` and lies in the closure of the property, but not in the property. -/
example : ¬IsInternallyContinuous St₃ univ (fun _ _ => True) eventuallyTrue := by
  intro h
  have hσ := h (fun _ => ⟨((), false), mem_univ _⟩) ?_ ?_
  · obtain ⟨i, hi⟩ := ((mem_specificationProperty_iff ..).1 hσ).2
    simp at hi
  · rw [mem_visibleProperty_iff]
    exact ⟨fun _ => ⟨((), true), mem_univ _⟩, (mem_specificationProperty_iff ..).2
      ⟨⟨mem_univ _, fun _ => Or.inl trivial⟩, 0, rfl⟩, Cslib.LTL.Word.stutterEquiv_refl Eq _⟩
  · rw [mem_behaviorClosure_iff]
    intro n
    refine ⟨fun i => ⟨((), decide (n ≤ i)), mem_univ _⟩, (mem_specificationProperty_iff ..).2
      ⟨⟨mem_univ _, fun _ => Or.inl trivial⟩, n, by simp⟩, fun i hi => ?_⟩
    simp [hi]
