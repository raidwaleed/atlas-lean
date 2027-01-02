/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.StrategyLogic
import Mathlib.Order.KonigLemma

/-!
# Finite winning trees for teams with private observations

On a single path the length of an observation word identifies the round. Thus local opponents
can realize any compatible path. For a reachability objective we stop the team's unfolding at
the first target state. Only the possible next states, not the moves producing them, have to
form a finite set.

## References

* `CSLibExt.Logics.StrategyLogic`: `ConcurrentGame`, `Track`, `Strategy`, `Profile`, `play`
  and `play_succ` supply the game and play conventions.
* [The Mathlib Community, *Mathlib* (exists_seq_forall_proj_of_forall_finite)][mathlib-v4-36-0]
-/

@[expose] public section

namespace Cslib.Logic.StrategyLogic.ConcurrentGame

variable {Atom I A S : Type*} (G : ConcurrentGame Atom I A S) {B : Set I} {O : B → Type*}

/-- A legal history starting at the designated initial state, paired with its endpoint. -/
abbrev History := Σ s, G.Track G.initial s

/-- Local strategies for one side. Each player reads a word over its own alphabet. -/
abbrev LocalTuple (B : Set I) (A : Type*) (O : B → Type*) := (i : B) → List (O i) → A

/-- Possible next states when the team fixes its part of the joint move. -/
def successors (s : S) (b : B → A) : Set S :=
  {t | ∃ a : I → A, (∀ i : B, a i = b i) ∧ G.step s a = t}

variable {G} (o : (i : B) → S → O i) (σ : LocalTuple B A O)

/-- Chronological list of states of a track, including both endpoints. This extends
`Cslib.Logic.StrategyLogicImperfectInformationWanted.positions` from `Type` to the
independent universes of `ConcurrentGame`, so every game admits observation words. -/
def Track.states {s : S} : {t : S} → G.Track s t → List S
  | _, .singleton => [s]
  | t, .snoc p _ => p.states ++ [t]

/-- A team's move depends componentwise on the entire observation word. -/
def teamMove (w : List S) : B → A := fun i => σ i (w.map (o i))

variable {P : (Bᶜ : Set I) → Type*} (v : (i : (Bᶜ : Set I)) → S → P i)

open Classical in
/-- Assemble the two tuples into a profile on legal histories. -/
noncomputable def localProfile (τ : LocalTuple Bᶜ A P) : G.Profile G.initial :=
  fun i h => if hi : i ∈ B then σ ⟨i, hi⟩ (h.2.states.map (o ⟨i, hi⟩))
    else τ ⟨i, hi⟩ (h.2.states.map (v ⟨i, hi⟩))

/-- A compatible word starts at the initial state and respects the team at every round. -/
def Compatible (ρ : ωSequence S) : Prop :=
  ρ 0 = G.initial ∧ ∀ n, ρ (n + 1) ∈ G.successors (ρ n) (teamMove o σ (ρ.take (n + 1)))

/-- Every compatible sequence can be realized by local opponents. Their tuple can depend
on the sequence. This works for any opposing observations and needs no finite branching. -/
theorem compatible_realized {ρ : ωSequence S} (hρ : Compatible (G := G) o σ ρ) :
    ∃ τ : LocalTuple Bᶜ A P, play (localProfile (G := G) o σ v τ) = ρ := by
  choose a ha hs using hρ.2
  let τ : LocalTuple Bᶜ A P := fun i w => a (w.length - 1) i
  let p := localProfile (G := G) o σ v τ
  refine ⟨τ, ωSequence.ext fun n => ?_⟩
  suffices play p n = ρ n ∧ (playPrefix p n).2.states = ρ.take (n + 1) from this.1
  induction n with
  | zero => simp [p, playPrefix, Track.states, hρ.1]
  | succ n ih =>
    have moves : (fun i => p i (playPrefix p n)) = a n := by
      funext i
      by_cases hi : i ∈ B
      · simpa [p, localProfile, hi, ih.2, teamMove] using (ha n ⟨i, hi⟩).symm
      · simp [p, localProfile, hi, ih.2, τ]
    have step : play p (n + 1) = ρ (n + 1) := by rw [play_succ, moves, ih.1, hs]
    refine ⟨step, ?_⟩
    change (playPrefix p n).2.states ++ [play p (n + 1)] = _
    rw [ih.2, step, ωSequence.take_succ' (n + 1)]

/-- With no opponents the realizing tuple is the unique empty tuple. More generally,
`Pi.uniqueOfIsEmpty` gives one move and one local strategy tuple for either empty side. -/
theorem compatible_realized_unique (h : Bᶜ = (∅ : Set I)) {ρ : ωSequence S}
    (hρ : Compatible (G := G) o σ ρ) :
    ∃! τ : LocalTuple Bᶜ A P, play (localProfile (G := G) o σ v τ) = ρ := by
  obtain ⟨τ, hτ⟩ := compatible_realized o σ v hρ
  have : IsEmpty (Bᶜ : Set I) := Set.isEmpty_coe_sort.mpr h
  let u : Unique (LocalTuple Bᶜ A P) := Pi.uniqueOfIsEmpty _
  exact ⟨τ, hτ, fun τ' _ => (u.uniq τ').trans (u.uniq τ).symm⟩

variable (F : Set S)

/-- A winning team reaches the target against every local opposing tuple. -/
def Wins : Prop :=
  ∀ τ : LocalTuple Bᶜ A P, ∃ n, play (localProfile (G := G) o σ v τ) n ∈ F

/-- The least target time exists and is at most `D`. -/
def FirstVisitBy (ρ : ωSequence S) (D : ℕ) : Prop :=
  ∃ n ≤ D, ρ n ∈ F ∧ ∀ k < n, ρ k ∉ F

variable (b : G.History → B → A)

/-- A finite winning tree. The equivalence for a legal one-state extension includes
prefix closure and excludes all extensions after a target. Values of `b` outside the
nonleaves are immaterial. -/
structure IsWinningTree (T : Set G.History) : Prop where
  /-- Finitely many histories occur. -/
  finite : T.Finite
  /-- The tree contains the initial history. -/
  root : ⟨G.initial, .singleton⟩ ∈ T
  /-- Children are exactly the possible successors at nonterminal nodes. -/
  snoc_iff : ∀ (h : G.History) (t : S) (e : ∃ a, G.step h.1 a = t),
    ⟨t, h.2.snoc e⟩ ∈ T ↔ h ∈ T ∧ h.1 ∉ F ∧ t ∈ G.successors h.1 (b h)
  /-- Each component is constant on the player's information sets among nonleaves. -/
  uniform : ∀ h ∈ T, h.1 ∉ F → ∀ k ∈ T, k.1 ∉ F → ∀ i : B,
    h.2.states.map (o i) = k.2.states.map (o i) → b h i = b k i

variable {b} {T : Set G.History}

/-- A node is a leaf exactly at a target, since any team move extends to a joint move. -/
theorem IsWinningTree.leaf_iff (ht : IsWinningTree o F b T) {h : G.History} (hh : h ∈ T) :
    (¬∃ (t : S) (e : ∃ a, G.step h.1 a = t), ⟨t, h.2.snoc e⟩ ∈ T) ↔ h.1 ∈ F := by
  classical
  constructor
  · intro hleaf
    by_contra hn
    let a : I → A := fun i => if hi : i ∈ B then b h ⟨i, hi⟩ else G.nonemptyActions.some
    exact hleaf ⟨_, ⟨a, rfl⟩, (ht.snoc_iff h _ _).2
      ⟨hh, hn, a, fun i => by simp [a, i.property], rfl⟩⟩
  · rintro hf ⟨t, e, he⟩
    exact ((ht.snoc_iff h t e).1 he).2.1 hf

/-- A leaf ends at the first target visit: every earlier state of its track avoids `F`. -/
theorem IsWinningTree.leaf_first_visit (ht : IsWinningTree o F b T) {h : G.History} (hh : h ∈ T)
    (hleaf : ¬∃ (t : S) (e : ∃ a, G.step h.1 a = t), ⟨t, h.2.snoc e⟩ ∈ T) :
    h.1 ∈ F ∧ ∀ s ∈ h.2.states.dropLast, s ∉ F := by
  refine ⟨(ht.leaf_iff o F hh).mp hleaf, ?_⟩
  have avoids {s : S} (p : G.Track G.initial s) (hp : ⟨s, p⟩ ∈ T) (hn : s ∉ F) :
      ∀ t ∈ p.states, t ∉ F := by
    induction p with
    | singleton => simpa [Track.states] using hn
    | @snoc u t p e ih =>
      obtain ⟨hm, hu, _⟩ := (ht.snoc_iff ⟨u, p⟩ t e).mp hp
      intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact ih hm hu x h
      · exact List.mem_singleton.mp h ▸ hn
  obtain ⟨t, p⟩ := h
  cases p with
  | singleton => simp [Track.states]
  | @snoc u t p e =>
    obtain ⟨hm, hu, _⟩ := (ht.snoc_iff ⟨u, p⟩ t e).mp hh
    simpa only [Track.states, List.dropLast_concat] using avoids p hm hu

variable (b)

-- Stop before extending any target. A node at a fixed parent is determined by its endpoint,
-- so finite state branching suffices for the projections between consecutive levels.
private def stopped : {s : S} → G.Track G.initial s → Prop
  | _, .singleton => True
  | t, .snoc (t := s) p _ => stopped p ∧ s ∉ F ∧ t ∈ G.successors s (b ⟨s, p⟩)

private def level (n : ℕ) : Set G.History := {h | stopped F b h.2 ∧ h.2.steps = n}

private def back : G.History → G.History
  | ⟨_, .singleton⟩ => ⟨_, .singleton⟩
  | ⟨_, .snoc p _⟩ => ⟨_, p⟩

private theorem back_mem {n : ℕ} {h : G.History} (hh : h ∈ level F b (n + 1)) :
    back h ∈ level F b n ∧ (back h).1 ∉ F ∧ h.1 ∈ G.successors (back h).1 (b (back h)) ∧
    h.2.states = (back h).2.states ++ [h.1] := by
  obtain ⟨s, p⟩ := h
  cases p with
  | singleton => exact False.elim (Nat.noConfusion hh.2)
  | snoc p e => exact ⟨⟨hh.1.1, Nat.succ.inj hh.2⟩, hh.1.2.1, hh.1.2.2, rfl⟩

private theorem level_zero {h : G.History} (hh : h ∈ level F b 0) :
    h = ⟨G.initial, .singleton⟩ := by
  obtain ⟨s, p⟩ := h
  cases p with
  | singleton => rfl
  | snoc p e => exact False.elim (Nat.noConfusion hh.2)

private theorem finite_level (hfin : ∀ s (a : B → A), (G.successors s a).Finite) (n : ℕ) :
    (level F b n).Finite := by
  induction n with
  | zero => exact (Set.finite_singleton _).subset fun _ hh => level_zero F b hh
  | succ n ih =>
    apply Set.Finite.of_finite_fibers back
    · exact ih.subset (by rintro _ ⟨h, hh, rfl⟩; exact (back_mem F b hh).1)
    intro h _
    refine Set.Finite.of_injOn (f := Sigma.fst) ?_ ?_ (hfin h.1 (b h))
    · rintro x ⟨hx, hx'⟩
      change back x = h at hx'
      subst h
      exact (back_mem F b hx).2.2.1
    · rintro ⟨s, p⟩ ⟨hp, ep⟩ ⟨t, q⟩ ⟨hq, eq⟩ (rfl : s = t)
      have he := (show back ⟨s, p⟩ = h from ep).trans (Eq.symm eq)
      cases p <;> cases q <;> simp [level, Track.steps] at hp hq
      obtain ⟨rfl, rfl⟩ := Sigma.mk.inj he
      rfl

private theorem truncate_mem {h : G.History} {j : ℕ} (hh : h ∈ level F b j) (k : ℕ) :
    back^[k] h ∈ level F b (j - k) := by
  induction k generalizing j h with
  | zero => exact hh
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases j with
    | zero =>
      rw [level_zero F b hh]
      simpa only [Nat.zero_sub, back] using
        ih (j := 0) (h := ⟨G.initial, .singleton⟩) ⟨trivial, rfl⟩
    | succ j =>
      rw [Nat.succ_sub_succ]
      exact ih (back_mem F b hh).1

private theorem infinite_branch (hfin : ∀ s (a : B → A), (G.successors s a).Finite)
    (hinf : ¬ {h : G.History | stopped F b h.2}.Finite) :
    ∃ f : ℕ → G.History, (∀ n, f n ∈ level F b n) ∧ ∀ n, back (f (n + 1)) = f n := by
  have : ∀ n, Finite (level F b n) := fun n => (finite_level F b hfin n).to_subtype
  let π {i j : ℕ} (hij : i ≤ j) (x : level F b j) : level F b i :=
    ⟨back^[j - i] x.val, by simpa [Nat.sub_sub_self hij] using truncate_mem F b x.property (j - i)⟩
  -- A missing level would bound the depths, leaving only finitely many finite fibers.
  have : ∀ n, Nonempty (level F b n) := by
    intro n
    by_contra hn
    apply hinf
    apply Set.Finite.of_finite_fibers (fun h => h.2.steps)
    · apply (Set.finite_Iic n).subset
      rintro _ ⟨h, hh, rfl⟩
      exact le_of_not_ge fun hle => hn ⟨π hle ⟨h, hh, rfl⟩⟩
    · exact fun i _ => finite_level F b hfin i
  obtain ⟨f, hf⟩ := exists_seq_forall_proj_of_forall_finite (α := fun n => level F b n) π
    (by intro i x; exact Subtype.ext (by simp [π]))
    (by
      intro i j k hij hjk x
      apply Subtype.ext
      change back^[j - i] (back^[k - j] x.val) = back^[k - i] x.val
      rw [← Function.iterate_add_apply, show j - i + (k - j) = k - i by omega])
    (fun _ _ => Set.toFinite _)
  refine ⟨fun i => (f i).val, fun i => (f i).property, fun n => ?_⟩
  simpa [π] using congrArg Subtype.val (hf (Nat.le_succ n))

variable {b}

/-- Unfolding a winning tuple up to the first target produces a finite winning tree.
Finiteness is required only of the set of next states at a fixed team move. -/
theorem winningTree_of_wins (hfin : ∀ s (a : B → A), (G.successors s a).Finite)
    (hw : Wins (G := G) o σ v F) :
    ∃ T : Set G.History, IsWinningTree o F (fun h => teamMove o σ h.2.states) T := by
  let label : G.History → B → A := fun h => teamMove o σ h.2.states
  refine ⟨{h | stopped F label h.2}, ?_, trivial, fun _ _ _ => Iff.rfl, ?_⟩
  · by_contra hinf
    obtain ⟨f, hf, hback⟩ := infinite_branch F label hfin hinf
    have hzero := level_zero F label (hf 0)
    have step (n : ℕ) := back_mem F label (hf (n + 1))
    simp only [hback] at step
    let ρ : ωSequence S := fun n => (f n).1
    have word (n : ℕ) : (f n).2.states = ρ.take (n + 1) := by
      induction n with
      | zero =>
        rw [ωSequence.take_one]
        change _ = [(f 0).1]
        rw [hzero]
        rfl
      | succ n ih =>
        rw [(step n).2.2.2, hback, ih, ωSequence.take_succ' (n + 1)]
        rfl
    have hρ : Compatible (G := G) o σ ρ := by
      refine ⟨congrArg Sigma.fst hzero, fun n => ?_⟩
      rw [← word n]
      exact (step n).2.2.1
    obtain ⟨τ, hτ⟩ := compatible_realized o σ v hρ
    obtain ⟨n, hn⟩ := hw τ
    rw [hτ] at hn
    exact (step n).2.1 hn
  · intro h _ _ k _ _ i he
    exact congrArg (σ i) he

private theorem bound_of_agreement (ht : IsWinningTree o F b T)
    (agree : ∀ h ∈ T, h.1 ∉ F → ∀ i, teamMove o σ h.2.states i = b h i) :
    ∃ D : ℕ, ∀ {Q : (Bᶜ : Set I) → Type*} (w : (i : (Bᶜ : Set I)) → S → Q i)
      (τ : LocalTuple Bᶜ A Q), FirstVisitBy F (play (localProfile (G := G) o σ w τ)) D := by
  classical
  obtain ⟨D, hD⟩ := (ht.finite.image (fun h => h.2.steps)).bddAbove
  refine ⟨D, ?_⟩
  intro Q w τ
  let p := localProfile (G := G) o σ w τ
  have through (n : ℕ) (hn : ∀ k < n, play p k ∉ F) :
      playPrefix p n ∈ T ∧ (playPrefix p n).2.steps = n := by
    induction n with
    | zero => exact ⟨ht.root, rfl⟩
    | succ n ih =>
      obtain ⟨hm, hl⟩ := ih fun k hk => hn k (Nat.lt_succ_of_lt hk)
      have hnf := hn n (Nat.lt_succ_self n)
      refine ⟨(ht.snoc_iff (playPrefix p n) _ ⟨_, (play_succ p n).symm⟩).2
        ⟨hm, hnf, fun i => p i (playPrefix p n), ?_, rfl⟩, congrArg Nat.succ hl⟩
      intro i
      simpa [p, localProfile, i.property, teamMove] using agree _ hm hnf i
  have hit : ∃ n, play p n ∈ F := by
    by_contra! hn
    obtain ⟨hm, hl⟩ := through (D + 1) fun k _ => hn k
    exact Nat.not_succ_le_self D (hD ⟨_, hm, hl⟩)
  obtain ⟨hm, hl⟩ := through (Nat.find hit) fun _ => Nat.find_min hit
  exact ⟨Nat.find hit, hD ⟨_, hm, hl⟩, Nat.find_spec hit, fun _ => Nat.find_min hit⟩

/-- Suppose the set of successor states is finite for every state and team move.
A winning tuple then has a uniform first-visit bound, counting the initial state as time zero.
The same tuple and bound work for all opposing observation maps, even over other alphabets. -/
theorem uniform_first_visit (hfin : ∀ s (a : B → A), (G.successors s a).Finite)
    (hw : Wins (G := G) o σ v F) :
    ∃ D : ℕ, ∀ {Q : (Bᶜ : Set I) → Type*} (w : (i : (Bᶜ : Set I)) → S → Q i)
      (τ : LocalTuple Bᶜ A Q), FirstVisitBy F (play (localProfile (G := G) o σ w τ)) D := by
  obtain ⟨T, ht⟩ := winningTree_of_wins o σ v F hfin hw
  exact bound_of_agreement o σ F ht fun _ _ _ _ => rfl

/-- A finite winning tree supplies a winning tuple, with no branching assumption needed
in this direction. Choose each component separately at each observation word. -/
theorem IsWinningTree.exists_winning (ht : IsWinningTree o F b T) :
    ∃ σ, Wins (G := G) o σ v F := by
  classical
  have action (i : B) (u : List (O i)) :
      ∃ a : A, ∀ h ∈ T, h.1 ∉ F → h.2.states.map (o i) = u → a = b h i := by
    by_cases seen : ∃ h ∈ T, h.1 ∉ F ∧ h.2.states.map (o i) = u
    · obtain ⟨h, hh, hn, hu⟩ := seen
      exact ⟨b h i, fun k hk kn ku => ht.uniform h hh hn k hk kn i (hu.trans ku.symm)⟩
    · exact ⟨G.nonemptyActions.some, fun h hh hn hu => (seen ⟨h, hh, hn, hu⟩).elim⟩
  choose σ hσ using action
  obtain ⟨D, hd⟩ := bound_of_agreement o σ F ht fun h hh hn i => hσ i _ h hh hn rfl
  refine ⟨σ, fun τ => ?_⟩
  obtain ⟨n, _, hn, _⟩ := hd v τ
  exact ⟨n, hn⟩

/-- Suppose the set of successor states is finite for every state and team move.
A team can then force a visit against all local opponents exactly when it has a finite
winning tree with observation-consistent labels. -/
theorem exists_winning_iff_finite_winning_tree
    (hfin : ∀ s (a : B → A), (G.successors s a).Finite) :
    (∃ σ, Wins (G := G) o σ v F) ↔ ∃ T : Set G.History, ∃ b, IsWinningTree o F b T := by
  constructor
  · rintro ⟨σ, hw⟩
    obtain ⟨T, ht⟩ := winningTree_of_wins o σ v F hfin hw
    exact ⟨T, _, ht⟩
  · rintro ⟨T, b, ht⟩
    exact ht.exists_winning o v F

/-- If the initial state is a target, the root by itself is a winning tree. -/
theorem root_winning_tree (h : G.initial ∈ F) :
    ∃ b, IsWinningTree o F b ({⟨G.initial, .singleton⟩} : Set G.History) := by
  refine ⟨fun _ _ => G.nonemptyActions.some, Set.finite_singleton _, rfl, ?_, ?_⟩
  · intro k t e
    constructor
    · intro he
      have := congrArg (fun x : G.History => x.2.steps) (Set.mem_singleton_iff.mp he)
      exact False.elim (Nat.noConfusion this)
    · rintro ⟨hk, hn, _⟩
      rw [Set.mem_singleton_iff.mp hk] at hn
      exact (hn h).elim
  · intro k hk hn
    rw [Set.mem_singleton_iff.mp hk] at hn
    exact (hn h).elim

/-- At an initial target every pair of tuples has first visit at time zero. -/
theorem first_visit_zero (h : G.initial ∈ F) (τ : LocalTuple Bᶜ A P) :
    FirstVisitBy F (play (localProfile (G := G) o σ v τ)) 0 :=
  ⟨0, le_rfl, h, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩

end Cslib.Logic.StrategyLogic.ConcurrentGame
