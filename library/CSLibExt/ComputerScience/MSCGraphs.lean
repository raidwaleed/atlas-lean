/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Poset.LinearExtension
public import CSLibExt.Algorithms.Lean.Graph.StronglyConnectedComponents
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Sum

/-!
# MSC graphs

Message sequence charts (`ChartData`) with their validity (`ChartData.Valid`), process-by-process
pasting (`ChartData.paste`), MSC graphs (`Graph`) with their accepting walks and path charts, and
the communication graph of a set of vertices. `mscGraphSemantics` gathers the language and
boundedness semantics of MSC graphs, together with the proof that pasting two valid charts gives a
valid chart.

## Implementation notes

`mscGraphSemantics` defines the languages and boundedness by the formulas of their specifications.
The proof that `M.paste N` is valid sorts the events of the pasted chart into those of `M` and those
of `N`. Labels, process orders and FIFO then hold chart by chart, since on a common process every
event of `M` comes before every event of `N`. A causal step never leads from an event of `N` to an
event of `M`, so a causal chain between two events of one chart is a causal chain of that chart, and
the causal relation of `M.paste N` is antisymmetric because those of `M` and `N` are.

## References

* [R. Alur, K. Etessami and M. Yannakakis, *Realizability and Verification of MSC Graphs*
  (§§2.1–2.2)][alur2002realizability]
-/

@[expose] public section

namespace Cslib.MessageSequenceCharts

inductive Label (P A : Type*) where
  | send : P → P → A → Label P A
  | receive : P → P → A → Label P A

/-- Finite events partitioned into sends and receives, with message matching and local orders. -/
structure ChartData (P A : Type*) where
  Send : Type
  Receive : Type
  sendFintype : Fintype Send
  receiveFintype : Fintype Receive
  matching : Send ≃ Receive
  process : Send ⊕ Receive → P
  label : Send ⊕ Receive → Label P A
  processLE : (Send ⊕ Receive) → (Send ⊕ Receive) → Prop

attribute [instance] ChartData.sendFintype ChartData.receiveFintype

abbrev ChartData.Event {P A : Type*} (M : ChartData P A) := M.Send ⊕ M.Receive

/-- Causality is exactly the transitive closure of process orders and matching edges. -/
def ChartData.Causal {P A : Type*} (M : ChartData P A) : M.Event → M.Event → Prop :=
  Relation.TransGen fun e e' => M.processLE e e' ∨
    ∃ s : M.Send, e = Sum.inl s ∧ e' = Sum.inr (M.matching s)

/-- The MSC consistency, total process order, partial causal order, and FIFO requirements. -/
structure ChartData.Valid {P A : Type*} (M : ChartData P A) : Prop where
  labels : ∀ s : M.Send, ∃ i j a,
    M.label (.inl s) = .send i j a ∧ M.process (.inl s) = i ∧
    M.label (.inr (M.matching s)) = .receive i j a ∧ M.process (.inr (M.matching s)) = j
  sameProcess : ∀ e e', M.processLE e e' → M.process e = M.process e'
  reflexive : ∀ e, M.processLE e e
  transitive : ∀ e e' e'', M.processLE e e' → M.processLE e' e'' → M.processLE e e''
  antisymmetric : ∀ e e', M.processLE e e' → M.processLE e' e → e = e'
  total : ∀ e e', M.process e = M.process e' → M.processLE e e' ∨ M.processLE e' e
  partialOrder : ∃ order : PartialOrder M.Event, ∀ e e', order.le e e' ↔ M.Causal e e'
  fifo : ∀ s t : M.Send,
    M.process (.inl s) = M.process (.inl t) →
    M.process (.inr (M.matching s)) = M.process (.inr (M.matching t)) →
    M.processLE (.inl s) (.inl t) →
    M.processLE (.inr (M.matching s)) (.inr (M.matching t))

/-- A chart is identified semantically with its set of label words of linear extensions. -/
noncomputable def ChartData.linearizations {P A : Type*} (M : ChartData P A) :
    Set (List (Label P A)) :=
  {w | ∃ order : PartialOrder M.Event,
    (∀ e e', order.le e e' ↔ M.Causal e e') ∧
    ∃ rank : M.Event ≃ Fin (Fintype.card M.Event),
      rank.toFun ∈ @FinPoset.linearExtensions M.Event inferInstance order ∧
      w = List.ofFn (fun k => M.label (rank.symm k))}

/-- Process-wise pasting preserves events, labels and matching, and orders the first chart
before the second on each process. -/
noncomputable def ChartData.paste {P A : Type*} (M N : ChartData P A) : ChartData P A := by
  let side : (M.Send ⊕ N.Send) ⊕ (M.Receive ⊕ N.Receive) → M.Event ⊕ N.Event :=
    Equiv.sumSumSumComm M.Send N.Send M.Receive N.Receive
  exact {
    Send := M.Send ⊕ N.Send
    Receive := M.Receive ⊕ N.Receive
    sendFintype := inferInstance
    receiveFintype := inferInstance
    matching := Equiv.sumCongr M.matching N.matching
    process := fun e => Sum.elim M.process N.process (side e)
    label := fun e => Sum.elim M.label N.label (side e)
    processLE := fun e e' => match side e, side e' with
      | .inl x, .inl y => M.processLE x y
      | .inr x, .inr y => N.processLE x y
      | .inl x, .inr y => M.process x = N.process y
      | .inr _, .inl _ => False }

/-- A finite directed graph with an initial vertex, terminal vertices and valid chart labels. -/
structure Graph (P A : Type*) where
  Vertex : Type
  graph : Algorithms.Lean.DirectedAdjacency Vertex
  initial : Vertex
  terminals : Set Vertex
  chart : Vertex → ChartData P A
  valid : ∀ v, (chart v).Valid

/-- Explicit vertices retain the order and multiplicity of a walk of the prerequisite API. -/
def Graph.IsWalk {P A : Type*} (G : Graph P A) (k : Nat)
    (path : Fin (k + 1) → G.Vertex) : Prop :=
  G.graph.Walk k (path 0) (path (Fin.last k)) ∧
    ∀ i : Fin k, G.graph.Edge (path i.castSucc) (path i.succ)

def Graph.Accepting {P A : Type*} (G : Graph P A) (k : Nat)
    (path : Fin (k + 1) → G.Vertex) : Prop :=
  G.IsWalk k path ∧ path 0 = G.initial ∧ path (Fin.last k) ∈ G.terminals

/-- A zero-edge path contributes its vertex's chart; every subsequent occurrence is pasted. -/
noncomputable def Graph.pathChart {P A : Type*} (G : Graph P A) (k : Nat)
    (path : Fin (k + 1) → G.Vertex) : ChartData P A :=
  (List.ofFn (fun i : Fin k => G.chart (path i.succ))).foldl ChartData.paste (G.chart (path 0))

/-- Communication arcs are sends in the charts at vertices in the given set. -/
def Graph.Communicates {P A : Type*} (G : Graph P A) (U : Set G.Vertex) (i j : P) : Prop :=
  ∃ v ∈ U, ∃ s : (G.chart v).Send,
    (G.chart v).process (.inl s) = i ∧
    (G.chart v).process (.inr ((G.chart v).matching s)) = j

/-- Active processes are those sending or receiving at some vertex in the given set. -/
def Graph.Active {P A : Type*} (G : Graph P A) (U : Set G.Vertex) (p : P) : Prop :=
  ∃ v ∈ U, ∃ e : (G.chart v).Event, (G.chart v).process e = p

noncomputable def relationGraph (V : Type*) [Fintype V] (edge : V → V → Prop) :
    Algorithms.Lean.DirectedAdjacency V := by
  classical
  exact {
    vertices := Finset.univ.toList
    vertices_nodup := Finset.nodup_toList _
    vertices_complete := fun v => by simp
    adjacency := fun v => Finset.univ.toList.filter (fun w => edge v w) }

noncomputable def Graph.communicationGraph {P A : Type*} [Fintype P]
    (G : Graph P A) (U : Set G.Vertex) : Algorithms.Lean.DirectedAdjacency P :=
  relationGraph P (G.Communicates U)

/-- The communication graph induced on active processes; paths stay within that subtype. -/
noncomputable def Graph.activeCommunicationGraph {P A : Type*} [Fintype P]
    (G : Graph P A) (U : Set G.Vertex) :
    Algorithms.Lean.DirectedAdjacency {p : P // G.Active U p} := by
  classical
  exact relationGraph {p : P // G.Active U p}
    (fun p q => (G.communicationGraph U).Edge p.val q.val)

/-- Certified process-wise pasting, MSC graph languages, and boundedness. -/
structure Semantics (P A : Type*) [Fintype P] where
  paste_valid : ∀ M N : ChartData P A, M.Valid → N.Valid → (M.paste N).Valid
  mscLanguage : Graph P A → Set (Set (List (Label P A)))
  language : Graph P A → Set (List (Label P A))
  bounded : Graph P A → Prop
  mscLanguage_iff : ∀ G L, L ∈ mscLanguage G ↔
    ∃ (k : Nat) (path : Fin (k + 1) → G.Vertex), G.Accepting k path ∧
      L = (G.pathChart k path).linearizations
  language_iff : ∀ G w, w ∈ language G ↔ ∃ L ∈ mscLanguage G, w ∈ L
  bounded_iff : ∀ G, bounded G ↔
    ∀ (k : Nat) (path : Fin (k + 1) → G.Vertex), 0 < k → G.IsWalk k path →
      path 0 = path (Fin.last k) →
      ∀ p q : {p : P // G.Active (Set.range path) p},
        Algorithms.Lean.StronglyConnectedComponents.StronglyConnected
          (G.activeCommunicationGraph (Set.range path)) p q

section Paste

variable {P A : Type*} (M N : ChartData P A)

/-- The events of the pasted chart `M.paste N`, sorted by the chart they come from. -/
private abbrev pasteSide : (M.paste N).Event ≃ M.Event ⊕ N.Event :=
  Equiv.sumSumSumComm M.Send N.Send M.Receive N.Receive

/-- The process order of `M.paste N`, read on the events of `M` and `N`: each chart keeps its own
order, and on a common process every event of `M` comes before every event of `N`. -/
private def pasteLE : M.Event ⊕ N.Event → M.Event ⊕ N.Event → Prop
  | .inl x, .inl y => M.processLE x y
  | .inr x, .inr y => N.processLE x y
  | .inl x, .inr y => M.process x = N.process y
  | .inr _, .inl _ => False

/-- The process order of `M.paste N` is `pasteLE` on the events of `M` and `N`. -/
private theorem paste_processLE_iff (e e' : (M.paste N).Event) :
    (M.paste N).processLE e e' ↔ pasteLE M N (pasteSide M N e) (pasteSide M N e') := by
  rcases e with (s | s) | (r | r) <;> rcases e' with (s' | s') | (r' | r') <;> exact Iff.rfl

/-- The process of an event of `M.paste N` is its process in `M` or in `N`. -/
private theorem paste_process (e : (M.paste N).Event) :
    (M.paste N).process e = Sum.elim M.process N.process (pasteSide M N e) := by
  rcases e with (s | s) | (r | r) <;> rfl

/-- Pasting two valid charts process by process gives a valid chart. -/
private theorem ChartData.paste_valid {M N : ChartData P A} (hM : M.Valid) (hN : N.Valid) :
    (M.paste N).Valid := by
  have hrefl : ∀ u, pasteLE M N u u := by
    rintro (x | x)
    · exact hM.reflexive x
    · exact hN.reflexive x
  refine
    { labels := ?_, sameProcess := ?_, reflexive := ?_, transitive := ?_,
      antisymmetric := ?_, total := ?_, partialOrder := ?_, fifo := ?_ }
  · rintro (s | s)
    · exact hM.labels s
    · exact hN.labels s
  · intro e e' h
    rw [paste_processLE_iff] at h
    rw [paste_process, paste_process]
    generalize pasteSide M N e = u at h
    generalize pasteSide M N e' = v at h
    rcases u with x | x <;> rcases v with y | y
    · exact hM.sameProcess x y h
    · exact h
    · exact h.elim
    · exact hN.sameProcess x y h
  · intro e
    rw [paste_processLE_iff]
    exact hrefl _
  · intro e e' e'' h h'
    rw [paste_processLE_iff] at h h' ⊢
    generalize pasteSide M N e = u at h ⊢
    generalize pasteSide M N e' = v at h h'
    generalize pasteSide M N e'' = w at h' ⊢
    rcases u with x | x <;> rcases v with y | y <;> rcases w with z | z
    · exact hM.transitive x y z h h'
    · exact (hM.sameProcess x y h).trans h'
    · exact h'.elim
    · exact h.trans (hN.sameProcess y z h')
    · exact h.elim
    · exact h.elim
    · exact h'.elim
    · exact hN.transitive x y z h h'
  · intro e e' h h'
    rw [paste_processLE_iff] at h h'
    apply (pasteSide M N).injective
    generalize pasteSide M N e = u at h h' ⊢
    generalize pasteSide M N e' = v at h h' ⊢
    rcases u with x | x <;> rcases v with y | y
    · exact congrArg Sum.inl (hM.antisymmetric x y h h')
    · exact h'.elim
    · exact h.elim
    · exact congrArg Sum.inr (hN.antisymmetric x y h h')
  · intro e e' h
    rw [paste_process, paste_process] at h
    rw [paste_processLE_iff, paste_processLE_iff]
    generalize pasteSide M N e = u at h ⊢
    generalize pasteSide M N e' = v at h ⊢
    rcases u with x | x <;> rcases v with y | y
    · exact hM.total x y h
    · exact Or.inl h
    · exact Or.inr h.symm
    · exact hN.total x y h
  · obtain ⟨oM, hoM⟩ := hM.partialOrder
    obtain ⟨oN, hoN⟩ := hN.partialOrder
    -- Every causal step respects the lexicographic sum of the two causal orders:
    -- matching stays within a chart, and a process step can cross only from M to N.
    have chain : (M.paste N).Causal ≤ Function.onFun (Sum.Lex oM.le oN.le) (pasteSide M N) := by
      unfold ChartData.Causal
      apply Relation.transGen_minimal
      rintro e e' (h | ⟨s, rfl, rfl⟩)
      · rw [paste_processLE_iff] at h
        unfold Function.onFun
        generalize pasteSide M N e = u at h ⊢
        generalize pasteSide M N e' = v at h ⊢
        rcases u with x | x <;> rcases v with y | y
        · exact .inl ((hoM x y).2 (.single (.inl h)))
        · exact .sep x y
        · exact h.elim
        · exact .inr ((hoN x y).2 (.single (.inl h)))
      · rcases s with s | s
        · exact Sum.Lex.inl ((hoM _ _).2 (.single (.inr ⟨s, rfl, rfl⟩)))
        · exact Sum.Lex.inr ((hoN _ _).2 (.single (.inr ⟨s, rfl, rfl⟩)))
    refine ⟨{ le := (M.paste N).Causal
              le_refl := fun e => .single (.inl ((paste_processLE_iff M N e e).2 (hrefl _)))
              le_trans := fun _ _ _ h h' => h.trans h'
              le_antisymm := fun e e' h h' => (pasteSide M N).injective
                (antisymm_of (Sum.Lex oM.le oN.le) (chain e e' h) (chain e' e h')) },
      fun _ _ => Iff.rfl⟩
  · rintro (s | s) (t | t) h h' hst
    · exact hM.fifo s t h h' hst
    · exact h'
    · exact hst.elim
    · exact hN.fifo s t h h' hst

end Paste

end Cslib.MessageSequenceCharts

end

-- The body of `mscGraphSemantics` uses the private lemma `ChartData.paste_valid`, so it is not
-- exposed; the fields `mscLanguage_iff`, `language_iff` and `bounded_iff` state what it defines.
public section

namespace Cslib.MessageSequenceCharts

/-- **MSC graphs.** For a finite set of processes and a message alphabet, provide the language
and boundedness semantics of finite MSC graphs, together with the union of their linearizations.
Charts have finite matched send/receive events,
consistent labels, total process orders, a partial order equal to the causal transitive closure,
and FIFO channels. Their semantic values are sets of linearizations. Accepting walks may repeat
vertices and may have zero edges; their charts are pasted process by process in visitation order.
A graph is bounded precisely when every positive-length closed walk, including repeated vertices
and walks outside accepting paths, has strongly connected communication on its active processes.

Source: Rajeev Alur, Kousha Etessami and Mihalis Yannakakis, "Realizability and verification of MSC
graphs", Theoretical Computer Science 331(1):97–114 (2005), §§2.1–2.2,
doi:10.1016/j.tcs.2004.09.034, https://www.cis.upenn.edu/~alur/Icalp01.pdf. -/
noncomputable def mscGraphSemantics (P A : Type*) [Fintype P] : Semantics P A where
  paste_valid _ _ hM hN := ChartData.paste_valid hM hN
  mscLanguage G := {L | ∃ (k : Nat) (path : Fin (k + 1) → G.Vertex), G.Accepting k path ∧
      L = (G.pathChart k path).linearizations}
  language G := {w | ∃ L ∈ {L : Set (List (Label P A)) | ∃ (k : Nat)
      (path : Fin (k + 1) → G.Vertex), G.Accepting k path ∧
      L = (G.pathChart k path).linearizations}, w ∈ L}
  bounded G := ∀ (k : Nat) (path : Fin (k + 1) → G.Vertex), 0 < k → G.IsWalk k path →
      path 0 = path (Fin.last k) →
      ∀ p q : {p : P // G.Active (Set.range path) p},
        Algorithms.Lean.StronglyConnectedComponents.StronglyConnected
          (G.activeCommunicationGraph (Set.range path)) p q
  mscLanguage_iff _ _ := Iff.rfl
  language_iff _ _ := Iff.rfl
  bounded_iff _ := Iff.rfl

end Cslib.MessageSequenceCharts

end
