/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.TuringMachine.ReversibleTuringMachineGroup
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Data.Finset.NAry
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section

/-!
# Moving-head machines with an optional head

The optional-head space adds all headless tapes to the ordinary configurations. A rule acts
as the identity on these extra points. The read and write windows in `LocalRule.step` are
both based at the old head, even when the rule moves it.
-/

open Set Cslib.ReversibleTuringMachine SymbolicDynamics.FullShift

namespace OptionalHead

/-- The discrete topology on the head track alphabet, including the absent marker. -/
@[instance_reducible, scoped instance]
def instOptionFinTopology (k : ℕ) : TopologicalSpace (Option (Fin k)) := ⊥

/-- Each of the $k$ states and the absent marker is isolated. -/
@[scoped instance]
theorem instOptionFinDiscrete (k : ℕ) : DiscreteTopology (Option (Fin k)) := ⟨rfl⟩

/-- The lattice $\mathbb Z^d$ of absolute tape positions and relative offsets. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- A tape on $\mathbb Z^d$ with symbols in $\{0,\ldots,n-1\}$. -/
abbrev Tape (d n : ℕ) := Site d → Fin n

/-- A tape, a state from a set of size $k$, and the absolute position of a single head. -/
abbrev State (d n k : ℕ) := Configuration (Fin n) (Fin k) (Site d)

/-- **Optional-head space.** At each site of $\mathbb Z^d$ a tape symbol is paired with a
marker. At most one marker is present. The marker `some q` represents state $q+1$, while
`none` represents absence. The space has the subspace topology of the product of discrete
cell alphabets. -/
abbrev Space (d n k : ℕ) :=
  {c : Site d → Fin n × Option (Fin k) // ∀ i j, (c i).2 ≠ none → (c j).2 ≠ none → i = j}

variable {d n k : ℕ}

/-- The headless configuration with tape $x$. -/
def empty (x : Tape d n) : Space d n k := ⟨fun i => (x i, none), by simp⟩

/-- Encode a configuration by placing its state at the head and no marker elsewhere. -/
def mark (s : State d n k) : Space d n k :=
  ⟨fun i => (s.tape i, if i = s.head then some s.state else none), by
    intro i j hi hj
    simp at hi hj
    exact hi.trans hj.symm⟩

/-- Translate both tracks by reading at $i+g$ for the new value at $i$. -/
def translate (g : Site d) (c : Space d n k) : Space d n k :=
  ⟨shift g c.val, fun i j hi hj => add_left_cancel (c.property (g + i) (g + j) hi hj)⟩

private theorem head_state {s t : State d n k}
    (h : ((mark s).val s.head).2 = ((mark t).val s.head).2) :
    s.head = t.head ∧ s.state = t.state := by
  by_cases he : s.head = t.head
  · exact ⟨he, by simpa [mark, he] using h⟩
  · simp [mark, he] at h

private theorem mark_injective : Function.Injective (mark (d := d) (n := n) (k := k)) := by
  intro s t h
  obtain ⟨hh, hq⟩ := head_state (s := s) (t := t) (by rw [h])
  exact Configuration.ext (funext fun i => congrArg (fun c => (c.val i).1) h) hq hh

private def moveFrame (g : Site d) (s : State d n k) : State d n k :=
  ⟨shift g s.tape, s.state, s.head - g⟩

private theorem translate_mark (g : Site d) (s : State d n k) :
    translate g (mark s) = mark (moveFrame g s) := by
  apply Subtype.ext
  funext i
  simp [translate, moveFrame, mark, eq_sub_iff_add_eq']

private theorem step_moveFrame {R W : Finset (Site d)} (f : LocalRule (Fin n) (Fin k) R W)
    (g : Site d) (s : State d n k) : f.step (moveFrame g s) = moveFrame g (f.step s) := by
  have hr : (moveFrame g s).read R = s.read R := by
    funext j
    simp [moveFrame, Configuration.read, ← add_assoc]
  simp only [LocalRule.step, hr]
  apply Configuration.ext
  · funext i
    simp only [moveFrame, shift_apply, sub_sub_eq_add_sub, add_comm i g]
  · rfl
  · simp only [moveFrame, add_sub_right_comm]

private theorem local_of_window (F : Space d n k → Space d n k) (T : State d n k → State d n k)
    (he : ∀ x, F (empty x) = empty x) (hm : ∀ s, F (mark s) = mark (T s))
    (hc : ∀ g, Function.Commute F (translate g)) (S : Finset (Site d))
    (hS : ∀ i c c', (∀ j ∈ S, c.val (i + j) = c'.val (i + j)) →
      (F c).val i = (F c').val i) : IsLocal T := by
  let W := S.image Neg.neg
  -- Outside the reflected window, a head at zero is indistinguishable from no head.
  have outside (s : State d n k) (hs : s.head = 0) (i : Site d) (hi : i ∉ W) :
      (mark (T s)).val i = (s.tape i, none) := by
    rw [← hm]
    change (F (mark s)).val i = (empty (k := k) s.tape).val i
    rw [← he]
    apply hS
    intro j hj
    have hne : i + j ≠ 0 := fun h => hi (Finset.mem_image.mpr
      ⟨j, hj, neg_eq_of_add_eq_zero_left h⟩)
    simp [mark, empty, hs, hne]
  -- Every input pattern extends to a tape, using its own value at zero as the filler.
  let R := insert 0 (Finset.image₂ (· + ·) W S)
  let fill (p : R → Fin n) : Tape d n := fun i =>
    if hi : i ∈ R then p ⟨i, hi⟩ else p ⟨0, Finset.mem_insert_self ..⟩
  let run (p : (R → Fin n) × Fin k) := T ⟨fill p.1, p.2, 0⟩
  let f : LocalRule (Fin n) (Fin k) R W := fun p =>
    (fun i => (run p).tape i, (run p).state, (run p).head)
  have centered (s : State d n k) (hs : s.head = 0) : T s = f.step s := by
    let t : State d n k := ⟨fill (s.read R), s.state, 0⟩
    have agree (i : Site d) (hi : i ∈ W) : (mark (T s)).val i = (mark (T t)).val i := by
      rw [← hm, ← hm]
      apply hS
      intro j hj
      have hij : i + j ∈ R := Finset.mem_insert_of_mem (Finset.mem_image₂_of_mem hi hj)
      simp [mark, t, fill, hij, Configuration.read, hs]
    have hw : (T s).head ∈ W := by
      by_contra ho
      have := congrArg Prod.snd (outside s hs _ ho)
      simp [mark] at this
    obtain ⟨hh, hq⟩ := head_state (congrArg Prod.snd (agree _ hw))
    apply Configuration.ext
    · funext i
      change (T s).tape i = if hi : i - s.head ∈ W then (T t).tape (i - s.head) else s.tape i
      rw [hs, sub_zero]
      split
      next hi => exact congrArg Prod.fst (agree i hi)
      next hi => exact congrArg Prod.fst (outside s hs i hi)
    · exact hq
    · change (T s).head = s.head + (T t).head
      rw [hs, zero_add, hh]
  refine ⟨R, W, f, funext fun s => ?_⟩
  have h := hc s.head (mark s)
  rw [translate_mark, hm, hm, translate_mark, centered _ (sub_self s.head), step_moveFrame] at h
  have heq := mark_injective h
  have hinv (u : State d n k) : moveFrame (-s.head) (moveFrame s.head u) = u := by
    apply Configuration.ext
    · funext i
      simp [moveFrame, ← add_assoc]
    · rfl
    · simp [moveFrame]
  have hcancel := congrArg (moveFrame (-s.head)) heq.symm
  rwa [hinv, hinv] at hcancel

private theorem empty_or_mark (c : Space d n k) :
    (∃ x, c = empty x) ∨ ∃ s, c = mark s := by
  let x := fun i => (c.val i).1
  by_cases h : ∀ i, (c.val i).2 = none
  · exact Or.inl ⟨x, Subtype.ext (funext fun i => Prod.ext rfl (h i))⟩
  obtain ⟨i, hi⟩ := not_forall.mp h
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hi
  refine Or.inr ⟨⟨x, q, i⟩, Subtype.ext (funext fun j => Prod.ext rfl ?_)⟩
  change (c.val j).2 = if j = i then some q else none
  split
  next he => exact he.symm ▸ hq
  next hne => exact not_not.mp fun hj => hne (c.property j i hj hi)

private theorem compact_space : CompactSpace (Space d n k) := by
  let A := Fin n × Option (Fin k)
  suffices h : IsClosed {c : Site d → A | ∀ i j, (c i).2 ≠ none → (c j).2 ≠ none → i = j} from
    isCompact_iff_compactSpace.mp h.isCompact
  rw [ofPred_forall]
  refine isClosed_iInter fun i => ?_
  rw [ofPred_forall]
  refine isClosed_iInter fun j => ?_
  have hp : Continuous (fun c : Site d → A => (c i, c j)) :=
    (continuous_apply i).prodMk (continuous_apply j)
  exact (isClosed_discrete {p : A × A | p.1.2 ≠ none → p.2.2 ≠ none → i = j}).preimage hp

private theorem exists_window (F : Space d n k → Space d n k) (hF : Continuous F)
    (hc : ∀ g, Function.Commute F (translate g)) :
    ∃ S : Finset (Site d), ∀ i c c', (∀ j ∈ S, c.val (i + j) = c'.val (i + j)) →
      (F c).val i = (F c').val i := by
  have : CompactSpace (Space d n k) := compact_space
  let cell (i : Site d) (c : Space d n k) := c.val i
  have hcell (i : Site d) : Continuous (cell i) := (continuous_apply i).comp continuous_subtype_val
  let out := cell 0 ∘ F
  have hout : Continuous out := (hcell 0).comp hF
  -- A pair either gives the same output at zero or differs at some input site.
  let U (S : Finset (Site d)) : Set (Space d n k × Space d n k) :=
    {p | out p.1 = out p.2} ∪ ⋃ j ∈ S, {p | cell j p.1 ≠ cell j p.2}
  have ho (S : Finset (Site d)) : IsOpen (U S) := by
    have heq : IsOpen {p : Space d n k × Space d n k | out p.1 = out p.2} :=
      (isOpen_discrete {p : (Fin n × Option (Fin k)) × (Fin n × Option (Fin k)) |
        p.1 = p.2}).preimage ((hout.comp continuous_fst).prodMk (hout.comp continuous_snd))
    exact heq.union (isOpen_biUnion fun j _ =>
      isOpen_ne_fun ((hcell j).comp continuous_fst) ((hcell j).comp continuous_snd))
  have hcover : univ ⊆ ⋃ S, U S := by
    rintro ⟨c, c'⟩ _
    apply mem_iUnion.mpr
    by_cases h : ∀ i, c.val i = c'.val i
    · exact ⟨∅, Or.inl (congrArg out (Subtype.ext (funext h)))⟩
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact ⟨{i}, Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self _, hi⟩)⟩
  have hm : Monotone U := by
    intro S T hST p hp
    rcases hp with h | h
    · exact Or.inl h
    obtain ⟨j, hj, hne⟩ := mem_iUnion₂.mp h
    exact Or.inr (mem_iUnion₂.mpr ⟨j, hST hj, hne⟩)
  obtain ⟨S, hS⟩ := isCompact_univ.elim_directed_cover U ho hcover hm.directed_le
  refine ⟨S, fun i c c' h => ?_⟩
  rcases hS (mem_univ (translate i c, translate i c')) with he | hn
  · change (F (translate i c)).val 0 = (F (translate i c')).val 0 at he
    rw [hc i c, hc i c'] at he
    simpa only [translate, shift_apply, add_zero] using he
  obtain ⟨j, hj, hne⟩ := mem_iUnion₂.mp hn
  exact (hne (h j hj)).elim

private theorem continuous_of_rule {R W : Finset (Site d)} (f : LocalRule (Fin n) (Fin k) R W)
    (F : Space d n k → Space d n k) (he : ∀ x, F (empty x) = empty x)
    (hm : ∀ s, F (mark s) = mark (f.step s)) : Continuous F := by
  apply continuous_induced_rng.mpr
  refine continuous_pi fun i => continuous_iff_continuousAt.mpr fun c => ?_
  apply ContinuousAt.congr_of_eventuallyEq (continuousAt_const (y := (F c).val i))
  suffices h : ∃ S : Finset (Site d), ∀ c' : Space d n k,
      (∀ j ∈ S, c'.val j = c.val j) → (F c').val i = (F c).val i by
    obtain ⟨S, hS⟩ := h
    have hv : Continuous (fun c : Space d n k => c.val) := continuous_subtype_val
    have ho := (isOpen_cylinder S c.val).preimage hv
    exact Filter.mem_of_superset (ho.mem_nhds (show c.val ∈ cylinder S c.val from
      mem_cylinder.mpr fun _ _ => rfl)) fun x hx => hS x (mem_cylinder.mp hx)
  rcases empty_or_mark c with ⟨x, rfl⟩ | ⟨s, rfl⟩
  · -- Exclude every head which could write at i or move to i.
    let D := Finset.univ.image fun p => (f p).2.2
    let S := insert i ((W ∪ D).image (i - ·))
    refine ⟨S, fun c' h => ?_⟩
    have hi := h i (Finset.mem_insert_self ..)
    rw [he]
    rcases empty_or_mark c' with ⟨y, rfl⟩ | ⟨s, rfl⟩
    · rwa [he]
    have hfar : i - s.head ∉ W ∪ D := by
      intro hn
      have hmem : s.head ∈ S := Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨i - s.head, hn, sub_sub_cancel _ _⟩)
      have := congrArg Prod.snd (h _ hmem)
      simp [mark, empty] at this
    have hw : i - s.head ∉ W := fun hw => hfar (Finset.mem_union_left _ hw)
    have hd : i ≠ s.head + (f (s.read R, s.state)).2.2 := by
      intro heq
      apply hfar
      rw [heq, add_sub_cancel_left]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [hm]
    have hix : s.tape i = x i := congrArg Prod.fst hi
    simp [mark, LocalRule.step, hw, hd, empty, hix]
  · -- Fix the marker, the symbols the rule reads, and the original symbol at i.
    let S := insert i (insert s.head (R.image (s.head + ·)))
    refine ⟨S, fun c' h => ?_⟩
    have hhead := congrArg Prod.snd (h s.head (Finset.mem_insert_of_mem
      (Finset.mem_insert_self ..)))
    rcases empty_or_mark c' with ⟨x, rfl⟩ | ⟨t, rfl⟩
    · simp [mark, empty] at hhead
    obtain ⟨hh, hq⟩ := head_state (s := s) (t := t) hhead.symm
    have hr : t.read R = s.read R := by
      funext j
      rw [Configuration.read, Configuration.read, ← hh]
      exact congrArg Prod.fst (h (s.head + j) (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ j.property))))
    have hi : t.tape i = s.tape i := congrArg Prod.fst (h i (Finset.mem_insert_self ..))
    rw [hm, hm]
    let output (a : Fin n) (h : Site d) (p : (R → Fin n) × Fin k) :=
      (if hw : i - h ∈ W then (f p).1 ⟨i - h, hw⟩ else a,
        if i = h + (f p).2.2 then some (f p).2.1 else none)
    change output (t.tape i) t.head (t.read R, t.state) =
      output (s.tape i) s.head (s.read R, s.state)
    rw [hi, hr, hh, hq]

/-- **Moving-head rules and continuous equivariant maps.** For any natural
numbers $d,n,k$, a map of the optional-head space over $\mathbb Z^d$ with $n$ symbols and $k$
states fixes headless tapes and acts on marked tapes by a finite moving-head rule if and only
if it is continuous, commutes with all translations, fixes headless tapes and maps marked tapes
to marked tapes. The topology is the subspace topology from the discrete cell alphabets. -/
theorem localRule_iff_continuous_equivariant_general (F : Space d n k → Space d n k) :
    ((∀ x, F (empty x) = empty x) ∧
      ∃ T : State d n k → State d n k, IsLocal T ∧ ∀ s, F (mark s) = mark (T s)) ↔
    Continuous F ∧ (∀ g, Function.Commute F (translate g)) ∧
      (∀ x, F (empty x) = empty x) ∧ (∀ s, ∃ t, F (mark s) = mark t) := by
  constructor
  · rintro ⟨he, T, ⟨R, W, f, rfl⟩, hm⟩
    refine ⟨continuous_of_rule f F he hm, ?_, he, fun s => ⟨_, hm s⟩⟩
    intro g c
    rcases empty_or_mark c with ⟨x, rfl⟩ | ⟨s, rfl⟩
    · rw [he]
      exact he (shift g x)
    · rw [translate_mark, hm, hm, translate_mark, step_moveFrame]
  · rintro ⟨hF, hc, he, hmark⟩
    choose T hm using hmark
    obtain ⟨S, hS⟩ := exists_window F hF hc
    exact ⟨he, T, local_of_window F T he hm hc S hS, hm⟩

/-- **Moving-head local maps on the optional-head space.** For positive $d,n,k$, use the
subspace of the discrete-cell product on $\mathbb Z^d$ with $n$ symbols and at most one head
in one of $k$ states. A map is a moving-head rule extended by the identity on headless tapes
if and only if it is continuous, commutes with translations, fixes headless tapes and sends
one-head inputs to one-head outputs. The rule uses finite read and write windows at the old
head, either possibly empty. Positivity is retained for this formulation, although the
characterization also holds in dimension zero and with empty symbol or state sets. -/
theorem localRule_iff_continuous_equivariant (_hd : 0 < d) (_hn : 0 < n) (_hk : 0 < k)
    (F : Space d n k → Space d n k) :
    ((∀ x, F (empty x) = empty x) ∧
      ∃ T : State d n k → State d n k, IsLocal T ∧ ∀ s, F (mark s) = mark (T s)) ↔
    Continuous F ∧ (∀ g, Function.Commute F (translate g)) ∧
      (∀ x, F (empty x) = empty x) ∧ (∀ s, ∃ t, F (mark s) = mark t) :=
  localRule_iff_continuous_equivariant_general F

/-- **Local inverses in arbitrary dimension.** For all natural numbers $d,n,k$, a finite
moving-head rule on $\mathbb Z^d$ with $n$ symbols and $k$ states induces a bijection on
configurations exactly when it has a two-sided inverse given by a finite moving-head rule.
The two rules may use different windows. -/
theorem bijective_iff_local_inverse_general (T : State d n k → State d n k) (hT : IsLocal T) :
    Function.Bijective T ↔ ∃ U : State d n k → State d n k,
      IsLocal U ∧ U ∘ T = id ∧ T ∘ U = id := by
  constructor
  · intro hb
    have : CompactSpace (Space d n k) := compact_space
    let e : Equiv.Perm (State d n k) := Equiv.ofBijective T hb
    let m : State d n k ↪ Space d n k := ⟨mark, mark_injective⟩
    let F := e.viaEmbedding m
    have he (x : Tape d n) : F (empty x) = empty x := by
      apply Equiv.Perm.viaEmbedding_apply_of_notMem
      rintro ⟨s, hs⟩
      have h := congrArg (fun c => (c.val s.head).2) hs
      change ((mark s).val s.head).2 = none at h
      simp [mark] at h
    have hm (s : State d n k) : F (mark s) = mark (T s) := e.viaEmbedding_apply m s
    obtain ⟨hF, hc, -⟩ := (localRule_iff_continuous_equivariant_general F).mp ⟨he, T, hT, hm⟩
    have hcont : Continuous F.symm :=
      (F.toHomeomorphOfContinuousClosed hF hF.isClosedMap).symm.continuous
    have hcomm (g : Site d) : Function.Commute F.symm (translate g) := by
      intro c
      apply F.injective
      rw [F.apply_symm_apply, hc, F.apply_symm_apply]
    have hmark (s : State d n k) : F.symm (mark s) = mark (e.symm s) := by
      apply F.symm_apply_eq.mpr
      rw [hm]
      exact congrArg mark (e.apply_symm_apply s).symm
    obtain ⟨_, U, hU, h⟩ := (localRule_iff_continuous_equivariant_general F.symm).mpr
      ⟨hcont, hcomm, fun x => F.symm_apply_eq.mpr (he x).symm, fun s => ⟨_, hmark s⟩⟩
    have hu : U = e.symm := funext fun s => mark_injective ((h s).symm.trans (hmark s))
    subst U
    exact ⟨_, hU, funext e.symm_apply_apply, funext e.apply_symm_apply⟩
  · rintro ⟨U, -, h₁, h₂⟩
    exact Function.bijective_iff_has_inverse.mpr ⟨U, congrFun h₁, congrFun h₂⟩

/-- **Bijective moving-head machines have finite local inverses.** For positive $d,n,k$, let
$T$ be a local moving-head machine on $\mathbb Z^d$ with $n$ symbols and $k$ states. It is
bijective on whole tape, state and head configurations if and only if another finite local
machine inverts it in both orders. The inverse need not use the same windows. Positivity is
retained to specify the machine model; the equivalence also holds when a size is zero. -/
theorem bijective_iff_local_inverse (_hd : 0 < d) (_hn : 0 < n) (_hk : 0 < k)
    (T : State d n k → State d n k) (hT : IsLocal T) :
    Function.Bijective T ↔ ∃ U : State d n k → State d n k,
      IsLocal U ∧ U ∘ T = id ∧ T ∘ U = id :=
  bijective_iff_local_inverse_general T hT

end OptionalHead
