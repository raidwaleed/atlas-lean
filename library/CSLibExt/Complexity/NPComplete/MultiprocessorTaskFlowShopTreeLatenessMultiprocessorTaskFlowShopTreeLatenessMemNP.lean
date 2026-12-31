/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLatenessDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Order.Fin.Basic

/-!
# `FMPT|tree; p_ij = 1|L_max` belongs to NP

`multiprocessorTaskFlowShopTreeLateness_mem_NP` uses a certificate containing start times
and the reachability relation on jobs. The verifier checks that reachability contains the arcs,
is transitive, and justifies every reachable pair by a final arc. Start times strictly increase
along arcs, so those justifications terminate. The tree test then checks the immediate
predecessors or successors in this relation. The lateness bound `C_j - d_j ≤ K` is checked as
`σ_js + d⁻_j + K⁻ < d⁺_j + K⁺` for every operation, with due dates and bound split into their
positive and negative parts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)

open BitstringEncoding Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop

section Helpers

private abbrev InstanceData := MultiprocessorTaskFlowShopTreeLatenessInstance

/-- The start-time matrix and the job reachability matrix. -/
private abbrev Certificate := List (List ℕ) × List (List Bool)

private def start (c : Certificate) (j s : ℕ) : ℕ :=
  (c.1.getD j []).getD s 0

private abbrev related (c : Certificate) (j k : ℕ) : Prop :=
  (c.2.getD j []).getD k false = true

private def processors (i : InstanceData) (s : ℕ) : List ℕ :=
  i.2.1.getD s []

private def duePos (i : InstanceData) (j : ℕ) : ℕ :=
  (i.2.2.1.getD j ([], 0, 0)).2.1

private def dueNeg (i : InstanceData) (j : ℕ) : ℕ :=
  (i.2.2.1.getD j ([], 0, 0)).2.2

private abbrev cover (i : InstanceData) (c : Certificate) (j k : ℕ) : Prop :=
  related c j k ∧ ¬ ∃ a < i.2.2.1.length, related c j a ∧ related c a k

private abbrev inputChecks (i : InstanceData) : Prop :=
  0 < i.2.1.length ∧
  (∀ m ∈ i.2.1, 0 < m.length ∧ ∀ p ∈ m, p < i.1) ∧
  (∀ s < i.2.1.length, ∀ t < i.2.1.length, s ≠ t →
    ¬ (processors i s ⊆ processors i t ∧ processors i t ⊆ processors i s)) ∧
  0 < i.2.2.1.length ∧
  ∀ j ∈ i.2.2.1, j.1.length = i.2.1.length ∧ ∀ p ∈ j.1, p = 1

private abbrev precedenceChecks (i : InstanceData) (c : Certificate) : Prop :=
  (∀ a ∈ i.2.2.2.1, (a.1 < i.2.2.1.length ∧ a.2 < i.2.2.1.length) ∧ related c a.1 a.2) ∧
  (∀ j < i.2.2.1.length, ∀ k < i.2.2.1.length, ∀ a < i.2.2.1.length,
    (related c j k ∧ related c k a) → related c j a) ∧
  (∀ j < i.2.2.1.length, ∀ k < i.2.2.1.length, related c j k →
    (j, k) ∈ i.2.2.2.1 ∨ ∃ a < i.2.2.1.length, related c j a ∧ (a, k) ∈ i.2.2.2.1) ∧
  ((∀ j < i.2.2.1.length, ∀ a < i.2.2.1.length, ∀ b < i.2.2.1.length,
    (cover i c j a ∧ cover i c j b) → a = b) ∨
   (∀ j < i.2.2.1.length, ∀ a < i.2.2.1.length, ∀ b < i.2.2.1.length,
    (cover i c a j ∧ cover i c b j) → a = b))

private abbrev scheduleChecks (i : InstanceData) (c : Certificate) : Prop :=
  (∀ j < i.2.2.1.length, ∀ s < i.2.1.length,
    start c j s + dueNeg i j + i.2.2.2.2.2 < duePos i j + i.2.2.2.2.1) ∧
  (∀ j < i.2.2.1.length, ∀ s < i.2.1.length, ∀ t < i.2.1.length,
    s < t → start c j s < start c j t) ∧
  ∀ j < i.2.2.1.length, ∀ s < i.2.1.length, ∀ k < i.2.2.1.length,
    ∀ t < i.2.1.length, (related c j k → start c j s < start c k t) ∧
      (¬ (j = k ∧ s = t) ∧ (∃ p ∈ processors i s, p ∈ processors i t) →
        start c j s ≠ start c k t)

private abbrev Checks (i : InstanceData) (c : Certificate) : Prop :=
  inputChecks i ∧ precedenceChecks i c ∧ scheduleChecks i c

open Classical in
private theorem poly_check :
    PolyRaw (fun z : InstanceData × Certificate => decide (Checks z.1 z.2)) := by
  have allLt (n : ℕ) (p : ℕ → Prop) [DecidablePred p] [Decidable (∀ j < n, p j)] :
      decide (∀ j < n, p j) = (List.range n).all fun j => decide (p j) := by
    rw [Bool.eq_iff_iff]
    simp
  have anyLt (n : ℕ) (p : ℕ → Prop) [DecidablePred p] [Decidable (∃ j < n, p j)] :
      decide (∃ j < n, p j) = (List.range n).any fun j => decide (p j) := by
    rw [Bool.eq_iff_iff]
    simp
  have subset (l m : List ℕ) [Decidable (l ⊆ m)] :
      decide (l ⊆ m) = l.all fun j => decide (j ∈ m) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, decide_eq_true_eq, List.subset_def]
  have imp (p q : Prop) [Decidable p] [Decidable q] [Decidable (p → q)] :
      decide (p → q) = (!decide p || decide q) := by simp [imp_iff_not_or]
  simp only [Checks, Bool.decide_and]
  simp only [related, processors, start, dueNeg, duePos, ↓Bool.decide_and, ↓Bool.decide_or,
    ↓imp, ↓allLt, ↓anyLt, ↓subset, ↓List.decide_forall_mem, ↓List.decide_exists_mem]
  fun_prop

private theorem reach_exact {i : InstanceData} {c : Certificate} (h : Checks i c)
    (j k : Fin i.2.2.1.length) :
    related c j k ↔ Relation.TransGen (Prec i.2.2.2.1) j k := by
  obtain ⟨⟨hpos, -⟩, ⟨arcsValid, transitive, justified, -⟩, -, -, operations⟩ := h
  have harc {a b : Fin i.2.2.1.length} (hab : Prec i.2.2.2.1 a b) : related c a b :=
    (arcsValid _ hab).2
  constructor
  · have back (n : ℕ) : ∀ k : Fin i.2.2.1.length, start c k 0 = n →
        related c j k → Relation.TransGen (Prec i.2.2.2.1) j k := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro k hk hjk
        rcases justified j j.isLt k k.isLt hjk with ha | ⟨a, ha, hja, hak⟩
        · exact Relation.TransGen.single ha
        · have hlt := (operations a ha 0 hpos k k.isLt 0 hpos).1
            (harc (a := ⟨a, ha⟩) (b := k) hak)
          exact (ih (start c a 0) (hk ▸ hlt) ⟨a, ha⟩ rfl hja).tail hak
    exact back _ k rfl
  · intro hjk
    induction hjk with
    | single ha => exact harc ha
    | @tail a b _ hab ih =>
      exact transitive j j.isLt a a.isLt b b.isLt ⟨ih, harc hab⟩

private theorem cover_exact {i : InstanceData} {c : Certificate} (h : Checks i c)
    (j k : Fin i.2.2.1.length) :
    cover i c j k ↔ ImmediatePredecessor i.2.2.2.1 j k := by
  unfold cover ImmediatePredecessor
  rw [reach_exact h j k]
  apply and_congr_right
  intro _
  constructor
  · intro hc a ha
    exact hc ⟨a, a.isLt, (reach_exact h j a).mpr ha.1, (reach_exact h a k).mpr ha.2⟩
  · rintro hc ⟨a, ha, hja, hak⟩
    exact hc ⟨a, ha⟩ ⟨(reach_exact h j ⟨a, ha⟩).mp hja, (reach_exact h ⟨a, ha⟩ k).mp hak⟩

private theorem tree_sound {i : InstanceData} {c : Certificate} (h : Checks i c) :
    IsTreePrecedence i.2.2.1.length i.2.2.2.1 := by
  obtain ⟨-, -, -, tree⟩ := h.2.1
  rcases tree with ht | ht
  · exact Or.inl fun j a b ha hb => Fin.ext (ht j j.isLt a a.isLt b b.isLt
      ⟨(cover_exact h j a).mpr ha, (cover_exact h j b).mpr hb⟩)
  · exact Or.inr fun j a b ha hb => Fin.ext (ht j j.isLt a a.isLt b b.isLt
      ⟨(cover_exact h a j).mpr ha, (cover_exact h b j).mpr hb⟩)

private theorem processors_eq_get {i : InstanceData} (j : Fin i.2.1.length) :
    processors i j = i.2.1.get j :=
  List.getD_eq_getElem _ _ j.isLt

private theorem dueDate_eq {i : InstanceData} (j : Fin i.2.2.1.length) :
    dueDate i j = (duePos i j : ℤ) - (dueNeg i j : ℤ) := by
  unfold dueDate duePos dueNeg
  rw [List.getD_eq_getElem _ _ j.isLt]
  rfl

private theorem disjoint_unit (a b : ℕ) :
    Disjoint (Finset.Ico a (a + 1)) (Finset.Ico b (b + 1)) ↔ a ≠ b := by
  have eq_singleton (x : ℕ) : Finset.Ico x (x + 1) = {x} := by
    ext y
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  simp [eq_singleton]

private theorem completion_le_iff {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (b : ℕ) :
    completionTime (fun _ _ => 1) σ j ≤ b ↔ ∀ s, σ j s < b := by
  simp only [completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  exact forall_congr' fun _ => by omega

private abbrev Starts (i : InstanceData) := Fin i.2.2.1.length → Fin i.2.1.length → ℕ

private theorem lateness_iff {i : InstanceData} (σ : Starts i) (hpos : 0 < i.2.1.length)
    (j : Fin i.2.2.1.length) :
    (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate i j ≤ bound i ↔
      ∀ s, σ j s + dueNeg i j + i.2.2.2.2.2 < duePos i j + i.2.2.2.2.1 := by
  rw [dueDate_eq j]
  unfold bound
  constructor
  · intro h s
    have hC := (completion_le_iff σ j (completionTime (fun _ _ => 1) σ j)).mp le_rfl s
    omega
  · intro h
    have hle : completionTime (fun _ _ => 1) σ j ≤
        duePos i j + i.2.2.2.2.1 - dueNeg i j - i.2.2.2.2.2 :=
      (completion_le_iff σ j _).mpr fun s => by
        have := h s
        omega
    have := h ⟨0, hpos⟩
    omega

private theorem subset_finset_iff (a b : List ℕ) :
    (a ⊆ b ∧ b ⊆ a) ↔ a.toFinset = b.toFinset := by
  constructor
  · rintro ⟨hab, hba⟩
    ext p
    simpa only [List.mem_toFinset] using
      show p ∈ a ↔ p ∈ b from ⟨fun hp => hab hp, fun hp => hba hp⟩
  · intro h
    have hm (p : ℕ) : p ∈ a ↔ p ∈ b := by
      simpa only [List.mem_toFinset] using
        show p ∈ a.toFinset ↔ p ∈ b.toFinset by rw [h]
    exact ⟨fun _ hp => (hm _).mp hp, fun _ hp => (hm _).mpr hp⟩

private theorem wf_sound {i : InstanceData} {c : Certificate} (h : Checks i c) : WellFormed i := by
  obtain ⟨hpos, machines, distinct, jobsNonempty, unit⟩ := h.1
  obtain ⟨⟨arcsValid, -⟩, -, -, operations⟩ := h.2
  refine ⟨List.ne_nil_of_length_pos jobsNonempty,
    ⟨List.ne_nil_of_length_pos hpos, fun m hm => (machines m hm).2, ?_⟩,
    fun m hm => List.ne_nil_of_length_pos (machines m hm).1, ?_, ⟨?_, ?_⟩, tree_sound h⟩
  · apply List.nodup_iff_injective_get.mpr
    intro s t he
    have hs : s.val < i.2.1.length := by simpa using s.isLt
    have ht : t.val < i.2.1.length := by simpa using t.isLt
    apply Fin.ext
    by_contra hn
    apply distinct s hs t ht hn
    apply (subset_finset_iff _ _).mpr
    rw [processors_eq_get ⟨s, hs⟩, processors_eq_get ⟨t, ht⟩]
    simpa using he
  · intro j hj
    obtain ⟨job, hjob, rfl⟩ := List.mem_map.mp hj
    exact unit job hjob
  · exact fun a ha => (arcsValid a ha).1
  · intro j hj
    exact (Nat.lt_irrefl _)
      ((operations j j.isLt 0 hpos j j.isLt 0 hpos).1
        ((reach_exact h j j).mpr hj))

private theorem schedule_sound {i : InstanceData} {c : Certificate} (h : Checks i c) :
    MultiprocessorTaskFlowShopTreeLatenessFeasible i := by
  obtain ⟨⟨hpos, -⟩, ⟨arcsValid, -⟩, times, stageOrder, operations⟩ := h
  let σ : Fin i.2.2.1.length → Fin i.2.1.length → ℕ := fun j s => start c j s
  refine ⟨σ, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s hs
    exact stageOrder j j.isLt s s.isLt (s.val + 1) hs (Nat.lt_succ_self _)
  · intro j s k t hne hshare
    apply (disjoint_unit _ _).mpr
    apply (operations j j.isLt s s.isLt k k.isLt t t.isLt).2
    exact ⟨fun ⟨hj, hs⟩ => hne (Prod.ext (Fin.ext hj) (Fin.ext hs)),
      by simpa only [processors_eq_get s, processors_eq_get t] using hshare⟩
  · intro j k he t
    apply (completion_le_iff σ j _).mpr
    intro s
    exact (operations j j.isLt s s.isLt k k.isLt t t.isLt).1
      (arcsValid (j, k) he).2
  · intro j
    exact (lateness_iff σ hpos j).mpr fun s => times j j.isLt s s.isLt

open Classical in
private noncomputable def certificate (i : InstanceData) (σ : Starts i) : Certificate :=
  (List.ofFn fun j => List.ofFn (σ j),
    List.ofFn fun (j : Fin i.2.2.1.length) =>
      List.ofFn fun (k : Fin i.2.2.1.length) => decide (Relation.TransGen (Prec i.2.2.2.1) j k))

private theorem start_certificate {i : InstanceData} (σ : Starts i)
    (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) :
    start (certificate i σ) j s = σ j s := by
  simp [start, certificate, j.isLt, s.isLt]

private theorem related_certificate {i : InstanceData} (σ : Starts i)
    (j k : Fin i.2.2.1.length) :
    related (certificate i σ) j k ↔ Relation.TransGen (Prec i.2.2.2.1) j k := by
  classical
  simp [related, certificate, j.isLt, k.isLt]

private theorem cover_certificate {i : InstanceData} (σ : Starts i)
    (j k : Fin i.2.2.1.length) :
    cover i (certificate i σ) j k ↔ ImmediatePredecessor i.2.2.2.1 j k := by
  unfold cover ImmediatePredecessor
  rw [related_certificate σ j k]
  apply and_congr_right
  intro _
  constructor
  · intro hc a ha
    exact hc ⟨a, a.isLt, (related_certificate σ j a).mpr ha.1,
      (related_certificate σ a k).mpr ha.2⟩
  · rintro hc ⟨a, ha, hja, hak⟩
    exact hc ⟨a, ha⟩ ⟨(related_certificate σ j ⟨a, ha⟩).mp hja,
      (related_certificate σ ⟨a, ha⟩ k).mp hak⟩

private theorem strictMono_fin {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ (s : Fin n) (hs : s.val + 1 < n), f s < f ⟨s.val + 1, hs⟩) :
    StrictMono f := by
  cases n with
  | zero => exact fun {s} => Fin.elim0 s
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun s => h s.castSucc s.succ.isLt

private theorem checks_complete {i : InstanceData} (hw : WellFormed i) (σ : Starts i)
    (hσ : IsMPTPrecedenceSchedule i.2.1 i.2.2.2.1 σ)
    (hb : ∀ (j : Fin i.2.2.1.length) (s : Fin i.2.1.length),
      σ j s + dueNeg i j + i.2.2.2.2.2 < duePos i j + i.2.2.2.2.1) :
    Checks i (certificate i σ) := by
  obtain ⟨hjne, ⟨hstage, hm, hnd⟩, hne, hunit, hprec, htree⟩ := hw
  have hpos : 0 < i.2.1.length := List.length_pos_iff_ne_nil.mpr hstage
  have ordered {j k : Fin i.2.2.1.length} (h : Relation.TransGen (Prec i.2.2.2.1) j k)
      (s t : Fin i.2.1.length) : σ j s < σ k t := by
    induction h generalizing t with
    | single he => exact (completion_le_iff σ _ _).mp (hσ.2 _ _ he t) s
    | tail _ he ih =>
      exact (ih ⟨0, hpos⟩).trans
        ((completion_le_iff σ _ _).mp (hσ.2 _ _ he t) ⟨0, hpos⟩)
  refine ⟨⟨hpos, fun m hm' => ⟨List.length_pos_iff_ne_nil.mpr (hne m hm'), hm m hm'⟩,
    ?_, List.length_pos_iff_ne_nil.mpr hjne, fun j hj => hunit j.1 (List.mem_map_of_mem hj)⟩,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s hs t ht hst hsub
    have he := (subset_finset_iff _ _).mp hsub
    rw [processors_eq_get ⟨s, hs⟩, processors_eq_get ⟨t, ht⟩] at he
    have hf := List.nodup_iff_injective_get.mp hnd
      (a₁ := ⟨s, by simpa using hs⟩) (a₂ := ⟨t, by simpa using ht⟩) (by simpa using he)
    exact hst (congrArg Fin.val hf)
  · intro a ha
    obtain ⟨hj, hk⟩ := hprec.1 a ha
    exact ⟨⟨hj, hk⟩, (related_certificate σ ⟨a.1, hj⟩ ⟨a.2, hk⟩).mpr (.single ha)⟩
  · intro j hj k hk a ha h
    exact (related_certificate σ ⟨j, hj⟩ ⟨a, ha⟩).mpr
      (((related_certificate σ ⟨j, hj⟩ ⟨k, hk⟩).mp h.1).trans
        ((related_certificate σ ⟨k, hk⟩ ⟨a, ha⟩).mp h.2))
  · intro j hj k hk h
    have split_path {a b : Fin i.2.2.1.length}
        (hp : Relation.TransGen (Prec i.2.2.2.1) a b) :
        Prec i.2.2.2.1 a b ∨ ∃ z, Relation.TransGen (Prec i.2.2.2.1) a z ∧
          Prec i.2.2.2.1 z b := by
      cases hp with
      | single he => exact Or.inl he
      | tail hpath he => exact Or.inr ⟨_, hpath, he⟩
    rcases split_path ((related_certificate σ ⟨j, hj⟩ ⟨k, hk⟩).mp h) with
      hArc | ⟨a, hPath, hArc⟩
    · exact Or.inl hArc
    · exact Or.inr ⟨a, a.isLt, (related_certificate σ ⟨j, hj⟩ a).mpr hPath, hArc⟩
  · rcases htree with ht | ht
    · left
      intro j hj a ha b hb' h
      exact congrArg Fin.val (ht ⟨j, hj⟩ ⟨a, ha⟩ ⟨b, hb'⟩
        ((cover_certificate σ ⟨j, hj⟩ ⟨a, ha⟩).mp h.1)
        ((cover_certificate σ ⟨j, hj⟩ ⟨b, hb'⟩).mp h.2))
    · right
      intro j hj a ha b hb' h
      exact congrArg Fin.val (ht ⟨j, hj⟩ ⟨a, ha⟩ ⟨b, hb'⟩
        ((cover_certificate σ ⟨a, ha⟩ ⟨j, hj⟩).mp h.1)
        ((cover_certificate σ ⟨b, hb'⟩ ⟨j, hj⟩).mp h.2))
  · intro j hj s hs
    rw [start_certificate σ ⟨j, hj⟩ ⟨s, hs⟩]
    exact hb ⟨j, hj⟩ ⟨s, hs⟩
  · intro j hj s hs t ht hst
    rw [start_certificate σ ⟨j, hj⟩ ⟨s, hs⟩, start_certificate σ ⟨j, hj⟩ ⟨t, ht⟩]
    have hmono : StrictMono (σ ⟨j, hj⟩) :=
      strictMono_fin fun s hs => hσ.1.1 _ s hs
    exact hmono hst
  · intro j hj s hs k hk t ht
    rw [start_certificate σ ⟨j, hj⟩ ⟨s, hs⟩, start_certificate σ ⟨k, hk⟩ ⟨t, ht⟩]
    refine ⟨fun h => ordered ((related_certificate σ ⟨j, hj⟩ ⟨k, hk⟩).mp h) _ _, ?_⟩
    rintro ⟨hne', hshare⟩
    apply (disjoint_unit _ _).mp
    apply hσ.1.2
    · intro he
      exact hne' ⟨congrArg (fun p => p.1.val) he, congrArg (fun p => p.2.val) he⟩
    · simpa only [processors_eq_get ⟨s, hs⟩, processors_eq_get ⟨t, ht⟩] using hshare

private noncomputable def witnessBound : Polynomial ℕ :=
  let n := Polynomial.X
  let row := n * (2 * n + 1)
  3 * (n * (2 * row + 1)) + 1

open PolyRaw in
private theorem certificate_length {i : InstanceData} (σ : Starts i)
    (hb : ∀ (j : Fin i.2.2.1.length) (s : Fin i.2.1.length),
      σ j s + dueNeg i j + i.2.2.2.2.2 < duePos i j + i.2.2.2.2.1) :
    (bitEncode (certificate i σ)).length ≤ witnessBound.eval (bitEncode i).length := by
  let n := (bitEncode i).length
  have hrest := length_encode_snd_le i
  have hbody := (length_encode_snd_le i.2).trans hrest
  have hs : i.2.1.length ≤ n :=
    (length_le_encode_list _).trans ((length_encode_fst_le i.2).trans hrest)
  have hj : i.2.2.1.length ≤ n :=
    (length_le_encode_list _).trans ((length_encode_fst_le i.2.2).trans hbody)
  rw [length_encode_prod] at hbody
  have hstart (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) :
      (bitEncode (σ j s)).length ≤ n := by
    have hd : (bitEncode (duePos i j)).length ≤ (bitEncode i.2.2.1).length := by
      unfold duePos
      rw [List.getD_eq_getElem _ _ j.isLt]
      exact (length_encode_fst_le _).trans ((length_encode_snd_le _).trans
        (length_encode_mem_le (List.getElem_mem j.isLt)))
    have hk := (length_encode_fst_le i.2.2.2.2).trans (length_encode_snd_le i.2.2.2)
    have h := hb j s
    have hle : σ j s ≤ duePos i j + i.2.2.2.2.1 := by omega
    refine (length_encode_nat_mono hle).trans ((length_encode_add_le _ _).trans ?_)
    omega
  have ofFnBound {α : Type} [BitstringEncoding α] {m : ℕ} (hm : m ≤ n) (f : Fin m → α)
      (b : ℕ) (hf : ∀ j, (bitEncode (f j)).length ≤ b) :
      (bitEncode (List.ofFn f)).length ≤ n * (2 * b + 1) := by
    refine (length_encode_list_le _ b (fun x hx => ?_)).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact hf j
    · simpa using Nat.mul_le_mul_right (2 * b + 1) hm
  let row := n * (2 * n + 1)
  have ht := ofFnBound hj (fun j => List.ofFn (σ j)) row fun j => ofFnBound hs _ n (hstart j)
  classical
  have hr := ofFnBound hj (fun j => List.ofFn fun k : Fin i.2.2.1.length =>
    decide (Relation.TransGen (Prec i.2.2.2.1) j k)) row fun _ => ofFnBound hj _ n fun _ => by
      change 1 ≤ n
      omega
  rw [length_encode_prod]
  simp only [certificate, witnessBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  change _ ≤ 3 * (n * (2 * row + 1)) + 1
  omega

end Helpers

/-- **`FMPT|tree; p_ij = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskFlowShopTreeLateness_mem_NP :
    multiprocessorTaskFlowShopTreeLatenessDec ∈ Cslib.Complexity.NP
    := by
  classical
  have cn := polyCanonical_nat
  have cl := polyCanonical_list cn
  have cp := polyCanonical_prod cn cn
  have dn := polyDecodable_nat
  have dl := polyDecodable_list dn
  have dp := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw
    (P := fun i : InstanceData => WellFormed i ∧ MultiprocessorTaskFlowShopTreeLatenessFeasible i)
    (polyCanonical_prod cn (polyCanonical_prod (polyCanonical_list cl)
      (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cl cp))
        (polyCanonical_prod (polyCanonical_list cp) cp))))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list dl)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dl dp))
        (polyDecodable_prod (polyDecodable_list dp) dp))))
    (polyCanonical_prod (polyCanonical_list cl)
      (polyCanonical_list (polyCanonical_list polyCanonical_bool)))
    (polyDecodable_prod (polyDecodable_list dl)
      (polyDecodable_list (polyDecodable_list polyDecodable_bool)))
    ?_ poly_check ?_ witnessBound ?_
  · intro x
    cases hx : bitDecode (α := InstanceData) x <;>
      simp [multiprocessorTaskFlowShopTreeLatenessDec, hx]
  · intro i c hc
    have h := of_decide_eq_true hc
    exact ⟨wf_sound h, schedule_sound h⟩
  · rintro i ⟨hw, σ, hσ, hl⟩
    have hb := fun j => (lateness_iff σ
      (List.length_pos_iff_ne_nil.mpr hw.2.1.1) j).mp (hl j)
    exact ⟨certificate i σ, decide_eq_true (checks_complete hw σ hσ hb), certificate_length σ hb⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness
