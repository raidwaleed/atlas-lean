/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistoriesDefs
import CSLibExt.Algorithms.Lean.Graph.Kosaraju
import MathlibExt.GameTheory.Matching.Contracts.Incentives
import Mathlib.Data.List.Sort
import Mathlib.Data.List.OfFn
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import Mathlib.Algebra.Order.Field.Rat
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import MathlibExt.Computability.TuringMachine.Iteration
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to serializability of database histories

The theorem `satDec_polyManyOneRed_serializabilityOfDatabaseHistories` reduces SAT to
serializability through graph coloring and finite ordering constraints. Each constraint supplies
a shared variable, two readers and a competing writer. A cleanup transaction writes every
variable and reads a private variable from each preceding transaction, keeping each transaction
live. The reduction produces the canonical encoding using polynomial-time scans and bounded
iteration.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories

open Cslib.Algorithms.Lean.StronglyConnectedComponents.KosarajuInternal (idxOf_reverse_add)
open MathlibExt.GameTheory.Matching.Contracts (find?_eq_some_iff_idxOf)

private def readPos (h : List (ℕ × Bool)) (t : ℕ) : ℕ := h.idxOf (t, false)

private def writePos (h : List (ℕ × Bool)) (t : ℕ) : ℕ := h.idxOf (t, true)

private theorem prefix_position {α : Type} [DecidableEq α] {l : List α} {k : ℕ}
    {a : α} (hn : l.Nodup) (ha : a ∈ l.take k) : (l.take k).idxOf a = l.idxOf a := by
  have h := List.idxOf_lt_length_of_mem ha
  have hl : (l.take k).idxOf a < l.length := by
    simp only [List.length_take] at h
    omega
  have he := List.getElem_idxOf h
  rw [List.getElem_take] at he
  calc
    (l.take k).idxOf a = l.idxOf l[(l.take k).idxOf a] := (hn.idxOf_getElem _ hl).symm
    _ = l.idxOf a := congrArg l.idxOf he

private theorem readsFrom_iff_positions {i : SerializabilityOfDatabaseHistoriesInstance}
    {h : List (ℕ × Bool)} {j t x : ℕ} (hn : (augment i h).Nodup) (ht : (t, true) ∈ augment i h) :
    ReadsFrom i h j t x ↔
      x ∈ readSet i j ∧ x ∈ writeSet i t ∧ writePos (augment i h) t < readPos (augment i h) j ∧
      ∀ u, (u, true) ∈ augment i h → x ∈ writeSet i u →
        writePos (augment i h) u < readPos (augment i h) j →
        writePos (augment i h) u ≤ writePos (augment i h) t := by
  let l := augment i h
  let r := readPos l j
  let p := l.take r
  have hp : p.Nodup := hn.sublist (List.take_sublist _ _)
  have hm {u : ℕ} (hu : (u, true) ∈ l) :
      (u, true) ∈ p.reverse ↔ writePos l u < r := by
    rw [List.mem_reverse, List.mem_take_iff_idxOf_lt hu]
    rfl
  have hk {u : ℕ} (hu : (u, true) ∈ p.reverse) :
      p.reverse.idxOf (u, true) + writePos l u + 1 = p.length := by
    change p.reverse.idxOf (u, true) + (augment i h).idxOf (u, true) + 1 = p.length
    rw [← prefix_position hn (List.mem_reverse.mp hu)]
    exact idxOf_reverse_add hp (List.mem_reverse.mp hu)
  unfold ReadsFrom
  change (_ ∧ p.reverse.find? _ = some (t, true)) ↔ _
  rw [find?_eq_some_iff_idxOf]
  constructor
  · rintro ⟨hr, hmem, hw, hmax⟩
    refine ⟨hr, by simpa using hw, (hm ht).mp hmem, ?_⟩
    intro u hu huw hur
    have hu' := (hm hu).mpr hur
    have hu'' := hmax (u, true) hu' (by simp [huw])
    change writePos l u ≤ writePos l t
    have := hk hu'
    have := hk hmem
    omega
  · rintro ⟨hr, hw, htr, hmax⟩
    have ht' := (hm ht).mpr htr
    refine ⟨hr, ht', by simp [hw], ?_⟩
    rintro ⟨u, b⟩ hu hb
    cases b
    · simp at hb
    · have hu' : (u, true) ∈ l := List.mem_of_mem_take (List.mem_reverse.mp hu)
      have hle := hmax u hu' (by simpa using hb) ((hm hu').mp hu)
      change writePos l u ≤ writePos l t at hle
      have := hk hu
      have := hk ht'
      omega

private def parallelOp (q m k : ℕ) : ℕ × Bool :=
  if k < q then (k, false)
  else if k < 2 * q then (k - q, true)
  else if k < 2 * q + m then (k - q, false)
  else if k < 2 * q + 2 * m then (k - (q + m), true)
  else (q + m, decide (2 * q + 2 * m < k))

private def parallelPos (q m : ℕ) (o : ℕ × Bool) : ℕ :=
  if o.1 < q then o.1 + if o.2 then q else 0
  else if o.1 < q + m then o.1 + q + if o.2 then m else 0
  else 2 * (q + m) + if o.2 then 1 else 0

private theorem parallelOp_lt (q m k : ℕ) :
    (parallelOp q m k).1 < q + m + 1 := by
  unfold parallelOp
  split_ifs <;> simp only <;> omega

private theorem parallelPos_op {q m k : ℕ} (hk : k < 2 * (q + m + 1)) :
    parallelPos q m (parallelOp q m k) = k := by
  unfold parallelOp
  split <;> rename_i h₁
  · simp [parallelPos, h₁]
  · split <;> rename_i h₂
    · simp [parallelPos, show k - q < q by omega]
      omega
    · split <;> rename_i h₃
      · simp [parallelPos, show ¬ k - q < q by omega, show k - q < q + m by omega]
        omega
      · split <;> rename_i h₄
        · simp [parallelPos, show ¬ k - (q + m) < q by omega,
            show k - (q + m) < q + m by omega]
          omega
        · by_cases he : 2 * q + 2 * m < k
          · simp [parallelPos, show ¬ q + m < q by omega, he]
            omega
          · simp [parallelPos, show ¬ q + m < q by omega, he]
            omega

private theorem parallelOp_pos {q m t : ℕ} (ht : t < q + m + 1) (b : Bool) :
    parallelOp q m (parallelPos q m (t, b)) = (t, b) := by
  cases b <;> unfold parallelPos <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, Nat.add_zero] <;>
    split_ifs <;> unfold parallelOp <;> split_ifs <;>
    simp_all only [Prod.mk.injEq, decide_eq_true_eq, decide_eq_false_iff_not, and_true,
      Bool.true_eq_false, Bool.false_eq_true, and_false] <;> omega

private theorem parallelPos_lt {q m t : ℕ} (ht : t < q + m + 1) (b : Bool) :
    parallelPos q m (t, b) < 2 * (q + m + 1) := by
  cases b <;> unfold parallelPos <;> dsimp only <;> split_ifs <;> omega

private def parallelHistory (q m : ℕ) : List (ℕ × Bool) :=
  List.ofFn fun k : Fin (2 * (q + m + 1)) => parallelOp q m k

private theorem parallelHistory_nodup (q m : ℕ) : (parallelHistory q m).Nodup := by
  apply List.nodup_ofFn.mpr
  intro a b he
  apply Fin.ext
  simpa only [parallelPos_op a.isLt, parallelPos_op b.isLt] using
    congrArg (parallelPos q m) he

private theorem parallelHistory_idx {q m t : ℕ} (ht : t < q + m + 1) (b : Bool) :
    (parallelHistory q m).idxOf (t, b) = parallelPos q m (t, b) := by
  have hb : parallelPos q m (t, b) < (parallelHistory q m).length := by
    simpa only [parallelHistory, List.length_ofFn] using parallelPos_lt ht b
  have he : (parallelHistory q m)[parallelPos q m (t, b)] = (t, b) := by
    simpa only [parallelHistory, List.getElem_ofFn] using parallelOp_pos ht b
  exact (congrArg (parallelHistory q m).idxOf he).symm.trans
    ((parallelHistory_nodup _ _).idxOf_getElem _ hb)

private theorem parallelHistory_mem {q m t : ℕ} (ht : t < q + m + 1) (b : Bool) :
    (t, b) ∈ parallelHistory q m := by
  refine List.mem_iff_getElem.mpr ⟨parallelPos q m (t, b), ?_, ?_⟩
  · simpa only [parallelHistory, List.length_ofFn] using parallelPos_lt ht b
  · simpa only [parallelHistory, List.getElem_ofFn] using parallelOp_pos ht b

private theorem parallelHistory_isHistory (q m : ℕ) :
    IsHistory (q + m + 1) (parallelHistory q m) := by
  refine ⟨parallelHistory_nodup q m, by simp only [parallelHistory, List.length_ofFn], ?_, ?_⟩
  · intro o ho
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ho
    simp only [parallelHistory, List.getElem_ofFn]
    exact parallelOp_lt q m k
  · intro t ht
    rw [parallelHistory_idx ht, parallelHistory_idx ht]
    simp only [parallelPos, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero]
    split_ifs <;> omega

private theorem history_mem {n : ℕ} {h : List (ℕ × Bool)} (hh : IsHistory n h)
    {t : ℕ} (ht : t < n) (b : Bool) : (t, b) ∈ h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsub : h ⊆ parallelHistory 0 k := fun o ho =>
    parallelHistory_mem (by simpa using hh.2.2.1 o ho) o.2
  have hp := (List.subperm_of_subset hh.1 hsub).perm_of_length_le
    (by simp [parallelHistory, hh.2.1]; omega)
  exact hp.mem_iff.mpr (parallelHistory_mem (by simpa using ht) b)

private theorem augment_nodup {i : SerializabilityOfDatabaseHistoriesInstance}
    {h : List (ℕ × Bool)} (hh : IsHistory (numTxns i) h) : (augment i h).Nodup := by
  have hnot {t : ℕ} (ht : numTxns i ≤ t) (b : Bool) : (t, b) ∉ h :=
    fun hm => (Nat.not_lt_of_ge ht) (hh.2.2.1 _ hm)
  simp only [augment, List.nodup_cons, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false, and_true, Prod.mk.injEq]
  refine ⟨?_, ?_, List.nodup_append.mpr ⟨hh.1, by simp, ?_⟩⟩
  · simp [hnot le_rfl]
  · simp [hnot le_rfl]
  · intro o ho o' ho' heq
    subst o'
    obtain rfl | rfl : o = (numTxns i + 1, false) ∨ o = (numTxns i + 1, true) := by
      simpa using ho'
    · exact hnot (by omega) false ho
    · exact hnot (by omega) true ho

private theorem augment_idx {i : SerializabilityOfDatabaseHistoriesInstance}
    {h : List (ℕ × Bool)} (hh : IsHistory (numTxns i) h) {t : ℕ} (ht : t < numTxns i) (b : Bool) :
    (augment i h).idxOf (t, b) = h.idxOf (t, b) + 2 := by
  have hm := history_mem hh ht b
  have he : t ≠ numTxns i := by omega
  rw [augment, List.idxOf_cons_ne _ (by simp [he.symm]),
    List.idxOf_cons_ne _ (by simp [he.symm]), List.idxOf_append_of_mem hm]

private theorem augment_init {i : SerializabilityOfDatabaseHistoriesInstance}
    {h : List (ℕ × Bool)} :
    writePos (augment i h) (numTxns i) = 1 := by
  simp [writePos, augment, List.idxOf_cons_ne]

private theorem augment_final {i : SerializabilityOfDatabaseHistoriesInstance}
    {h : List (ℕ × Bool)} (hh : IsHistory (numTxns i) h) (b : Bool) :
    (augment i h).idxOf (numTxns i + 1, b) = h.length + 2 + if b then 1 else 0 := by
  have hm : (numTxns i + 1, b) ∉ h := fun hmem => by
    have := hh.2.2.1 _ hmem
    omega
  cases b <;> simp [augment, List.idxOf_cons_ne, Prod.mk.injEq, List.idxOf_append_of_notMem hm]

private theorem augment_mem {i : SerializabilityOfDatabaseHistoriesInstance}
    {h : List (ℕ × Bool)} (hh : IsHistory (numTxns i) h) {t : ℕ} (ht : t ≤ numTxns i + 1)
    (b : Bool) :
    (t, b) ∈ augment i h := by
  by_cases hlt : t < numTxns i
  · simp [augment, history_mem hh hlt b]
  · obtain rfl | rfl : t = numTxns i ∨ t = numTxns i + 1 := by omega
    all_goals cases b <;> simp [augment]

private theorem has_unique_source {i : SerializabilityOfDatabaseHistoriesInstance}
    {h : List (ℕ × Bool)}
    {j s t x : ℕ} (hs : ReadsFrom i h j s x) (ht : ReadsFrom i h j t x) : s = t :=
  congrArg Prod.fst (Option.some.inj (hs.2.symm.trans ht.2))

private theorem equivalent_of_total_sources {i : SerializabilityOfDatabaseHistoriesInstance}
    {h h' : List (ℕ × Bool)} (source : ℕ → ℕ → ℕ)
    (hh : ∀ j x, x ∈ readSet i j → ReadsFrom i h j (source j x) x)
    (hh' : ∀ j x, x ∈ readSet i j → ReadsFrom i h' j (source j x) x) :
    (∀ t, Live i h t ↔ Live i h' t) ∧
      ∀ j t x, ReadsFrom i h j t x ↔ ReadsFrom i h' j t x := by
  have he (j t x : ℕ) : ReadsFrom i h j t x ↔ ReadsFrom i h' j t x := by
    constructor
    · intro hr
      rw [has_unique_source hr (hh j x hr.1)]
      exact hh' j x hr.1
    · intro hr
      rw [has_unique_source hr (hh' j x hr.1)]
      exact hh j x hr.1
  have hg : (fun j t => ∃ x, ReadsFrom i h j t x) =
      (fun j t => ∃ x, ReadsFrom i h' j t x) := by
    funext j t
    exact propext (exists_congr fun x => he j t x)
  exact ⟨fun t => by rw [Live, Live, hg], he⟩

-- A triple (a, b, c) requires b to precede both endpoints or follow both endpoints.
private structure OutsideConstraints where
  points : ℕ
  count : ℕ
  endpoints : ℕ → ℕ × ℕ × ℕ

private def OutsideConstraints.Valid (C : OutsideConstraints) : Prop :=
  ∀ x < C.count, (C.endpoints x).1 < C.points ∧ (C.endpoints x).2.1 < C.points ∧
    (C.endpoints x).2.2 < C.points ∧ (C.endpoints x).1 ≠ (C.endpoints x).2.1 ∧
    (C.endpoints x).2.2 ≠ (C.endpoints x).2.1

private def OutsideConstraints.Holds (C : OutsideConstraints) (f : ℕ → ℕ) : Prop :=
  ∀ x < C.count, let (a, b, c) := C.endpoints x
    (f b < f a ∧ f b < f c) ∨ (f a < f b ∧ f c < f b)

private def OutsideConstraints.HasOrder (C : OutsideConstraints) : Prop :=
  ∃ f : ℕ → ℕ, Set.InjOn f (Set.Iio C.points) ∧ C.Holds f

private def cleanup (C : OutsideConstraints) : ℕ := C.count + C.points

private def numVars (C : OutsideConstraints) : ℕ := C.count + cleanup C

private def transaction (C : OutsideConstraints) (t : ℕ) : List ℕ × List ℕ :=
  if t = cleanup C then
    ((List.range (cleanup C)).map (C.count + ·), List.range (numVars C))
  else if t < C.count then
    ([], [t, C.count + t])
  else
    ((List.range C.count).filter fun x =>
      t == C.count + (C.endpoints x).1 || t == C.count + (C.endpoints x).2.2,
     (C.count + t) :: (List.range C.count).filter fun x => t == C.count + (C.endpoints x).2.1)

private def database (C : OutsideConstraints) : SerializabilityOfDatabaseHistoriesInstance :=
  (numVars C, List.ofFn (fun t : Fin (cleanup C + 1) => transaction C t),
    parallelHistory C.count C.points)

@[simp] private theorem numTxns_database (C : OutsideConstraints) :
    numTxns (database C) = cleanup C + 1 := by simp [numTxns, database]

private theorem database_entry {C : OutsideConstraints} {t : ℕ} (ht : t < cleanup C + 1) :
    (database C).2.1.getD t ([], []) = transaction C t := by
  have hlen : t < (database C).2.1.length := by simpa [database] using ht
  rw [List.getD_eq_getElem _ _ hlen]
  simp only [database, List.getElem_ofFn]

private theorem database_read {C : OutsideConstraints} {j x : ℕ} :
    x ∈ readSet (database C) j ↔
      (j = cleanup C + 2 ∧ x < numVars C) ∨
      (j = cleanup C ∧ C.count ≤ x ∧ x < numVars C) ∨
      (C.count ≤ j ∧ j < cleanup C ∧ x < C.count ∧
        (j = C.count + (C.endpoints x).1 ∨ j = C.count + (C.endpoints x).2.2)) := by
  simp only [readSet, numTxns_database]
  split <;> rename_i h
  · rw [database_entry h]
    unfold transaction
    split <;> rename_i hj
    · subst j
      simp only [true_and, lt_self_iff_false, false_and, and_false,
        or_false, List.mem_map, List.mem_range]
      simp only [show cleanup C ≠ cleanup C + 2 by omega, false_and, false_or, numVars]
      exact ⟨fun ⟨a, ha, e⟩ => by omega, fun ⟨ha, he⟩ => ⟨x - C.count, by omega, by omega⟩⟩
    · split <;> rename_i hq
      · simp only [List.not_mem_nil, false_iff]
        omega
      · simp only [List.mem_filter, List.mem_range, Bool.or_eq_true, beq_iff_eq]
        omega
  · split <;> simp_all [List.mem_range, database] <;> omega

private theorem database_write {C : OutsideConstraints} {t x : ℕ} :
    x ∈ writeSet (database C) t ↔
      ((t = cleanup C ∨ t = cleanup C + 1) ∧ x < numVars C) ∨
      (t < cleanup C ∧ (x = C.count + t ∨
        x < C.count ∧ (t = x ∨ t = C.count + (C.endpoints x).2.1))) := by
  simp only [writeSet, numTxns_database]
  split <;> rename_i h
  · rw [database_entry h]
    unfold transaction
    split <;> rename_i ht
    · subst t
      simp
    · split <;> rename_i hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      · simp only [List.mem_cons, List.mem_filter, List.mem_range, beq_iff_eq]
        omega
  · split <;> simp_all [List.mem_range, database]
    omega

private theorem database_wellFormed (C : OutsideConstraints) : WellFormed (database C) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro s hs
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
    have hb : j < cleanup C + 1 := by simpa [database] using hj
    have hr : readSet (database C) j = (database C).2.1[j].1 := by
      simp only [readSet, numTxns_database, ite_eq_left hb, List.getD_eq_getElem _ _ hj]
    have hw : writeSet (database C) j = (database C).2.1[j].2 := by
      simp only [writeSet, numTxns_database, ite_eq_left hb, List.getD_eq_getElem _ _ hj]
    change (∀ x ∈ _, x < numVars C) ∧ ∀ x ∈ _, x < numVars C
    rw [← hr, ← hw]
    constructor
    · intro x hx
      have := database_read.mp hx
      unfold numVars at *
      omega
    · intro x hx
      have := database_write.mp hx
      unfold numVars at *
      omega
  · rw [numTxns_database]
    change IsHistory (cleanup C + 1) (parallelHistory C.count C.points)
    exact parallelHistory_isHistory C.count C.points

private theorem database_rf_iff {C : OutsideConstraints} {h : List (ℕ × Bool)}
    (hh : IsHistory (cleanup C + 1) h) {j t x : ℕ} (ht : t ≤ cleanup C + 2) :
    ReadsFrom (database C) h j t x ↔
      x ∈ readSet (database C) j ∧ x ∈ writeSet (database C) t ∧
      writePos (augment (database C) h) t < readPos (augment (database C) h) j ∧
      ∀ u, (u, true) ∈ augment (database C) h → x ∈ writeSet (database C) u →
        writePos (augment (database C) h) u < readPos (augment (database C) h) j →
        writePos (augment (database C) h) u ≤ writePos (augment (database C) h) t := by
  have hh' : IsHistory (numTxns (database C)) h := by simpa using hh
  exact readsFrom_iff_positions (augment_nodup hh') (augment_mem hh' (by simpa using ht) true)

private def ReadsInOrder (C : OutsideConstraints) (h : List (ℕ × Bool)) : Prop :=
  (∀ t < cleanup C, writePos h t < readPos h (cleanup C)) ∧
  ∀ x < C.count, ∀ v, (v = (C.endpoints x).1 ∨ v = (C.endpoints x).2.2) →
    writePos h x < readPos h (C.count + v) ∧
      (writePos h (C.count + (C.endpoints x).2.1) < writePos h x ∨
        readPos h (C.count + v) ≤ writePos h (C.count + (C.endpoints x).2.1))

private def intendedSource (C : OutsideConstraints) (j x : ℕ) : ℕ :=
  if j = cleanup C + 2 then cleanup C else if j = cleanup C then x - C.count else x

private theorem realizes {C : OutsideConstraints} (hC : C.Valid) {h : List (ℕ × Bool)}
    (hh : IsHistory (cleanup C + 1) h) (ho : ReadsInOrder C h) :
    ∀ j x, x ∈ readSet (database C) j →
      ReadsFrom (database C) h j (intendedSource C j x) x := by
  let l := augment (database C) h
  have hh' : IsHistory (numTxns (database C)) h := by simpa using hh
  have rpos {j : ℕ} (hj : j < cleanup C + 1) : readPos l j = readPos h j + 2 :=
    augment_idx hh' (by simpa using hj) false
  have wpos {t : ℕ} (ht : t < cleanup C + 1) : writePos l t = writePos h t + 2 :=
    augment_idx hh' (by simpa using ht) true
  have hinit : writePos l (cleanup C + 1) = 1 := by
    simpa only [numTxns_database] using (augment_init (i := database C) (h := h))
  have hfinal : readPos l (cleanup C + 2) = h.length + 2 := by
    simpa [l, readPos, Nat.add_assoc] using augment_final hh' false
  have lastWrite : writePos h (cleanup C) < h.length :=
    List.idxOf_lt_length_of_mem (history_mem hh (by omega) true)
  have beforeCleanup {t : ℕ} (ht : t < cleanup C) :
      writePos l t < writePos l (cleanup C) := by
    rw [wpos (by omega : t < cleanup C + 1), wpos (by omega : cleanup C < cleanup C + 1)]
    have hclean := hh.2.2.2 (cleanup C) (by omega)
    exact Nat.add_lt_add_right ((ho.1 t ht).trans hclean) 2
  intro j x hr
  rcases database_read.mp hr with ⟨rfl, hx⟩ | ⟨rfl, hqx, hx⟩ |
    ⟨hqj, hj, hx, he⟩
  · have hpos := wpos (by omega : cleanup C < cleanup C + 1)
    simp only [intendedSource, ite_true]
    refine (database_rf_iff hh (by omega)).mpr
      ⟨hr, database_write.mpr (Or.inl ⟨Or.inl rfl, hx⟩), by
        rw [hfinal, hpos]
        omega, ?_⟩
    intro u _ hu _
    rcases database_write.mp hu with ⟨rfl | rfl, _⟩ | ⟨hu, _⟩
    · rfl
    · rw [hinit, hpos]
      omega
    · exact (beforeCleanup hu).le
  · have ht : x - C.count < cleanup C := by unfold numVars at hx; omega
    have hne : cleanup C ≠ cleanup C + 2 := by omega
    have hpos := wpos (by omega : x - C.count < cleanup C + 1)
    have hread := rpos (by omega : cleanup C < cleanup C + 1)
    have hw : x = C.count + (x - C.count) := by omega
    simp only [intendedSource, ite_eq_right hne, ite_true]
    refine (database_rf_iff hh (by omega)).mpr
      ⟨hr, database_write.mpr (Or.inr ⟨ht, Or.inl hw⟩), by
        rw [hpos, hread]
        exact Nat.add_lt_add_right (ho.1 _ ht) _, ?_⟩
    intro u _ hu huj
    rcases database_write.mp hu with ⟨rfl | rfl, _⟩ | ⟨_, hu | ⟨hu, _⟩⟩
    · rw [wpos (by omega : cleanup C < cleanup C + 1), hread] at huj
      exact (Nat.not_lt_of_ge (hh.2.2.2 _ (by omega)).le
        (Nat.lt_of_add_lt_add_right huj)).elim
    · rw [hinit, hpos]
      omega
    · have : u = x - C.count := by omega
      subst u
      exact le_rfl
    · omega
  · let b := C.count + (C.endpoints x).2.1
    have hb : b < cleanup C := by
      have := (hC x hx).2.1
      unfold b cleanup
      omega
    have hxt : x < cleanup C := by unfold cleanup; omega
    have hread := rpos (by omega : j < cleanup C + 1)
    have hsource := wpos (by omega : x < cleanup C + 1)
    have hcompetitor := wpos (by omega : b < cleanup C + 1)
    have horder : writePos h x < readPos h j ∧
        (writePos h b < writePos h x ∨ readPos h j ≤ writePos h b) := by
      rcases he with hj' | hj' <;> rw [hj']
      · exact ho.2 x hx _ (Or.inl rfl)
      · exact ho.2 x hx _ (Or.inr rfl)
    simp only [intendedSource, ite_eq_right (by omega : j ≠ cleanup C + 2),
      ite_eq_right (by omega : j ≠ cleanup C)]
    refine (database_rf_iff hh (by omega)).mpr
      ⟨hr, database_write.mpr (Or.inr ⟨hxt, Or.inr ⟨hx, Or.inl rfl⟩⟩), by
        rw [hsource, hread]
        exact Nat.add_lt_add_right horder.1 _, ?_⟩
    intro u _ hu huj
    rcases database_write.mp hu with ⟨rfl | rfl, _⟩ |
      ⟨_, hu | ⟨_, rfl | hu⟩⟩
    · have hbefore := beforeCleanup hj
      have hvalid := hh.2.2.2 j (by omega)
      rw [wpos (by omega : j < cleanup C + 1)] at hbefore
      change readPos h j < writePos h j at hvalid
      change writePos l (cleanup C) < readPos l j at huj
      rw [hread] at huj
      omega
    · rw [hinit, hsource]
      omega
    · omega
    · exact le_rfl
    · change u = b at hu
      subst u
      rw [hcompetitor, hsource]
      rw [hcompetitor, hread] at huj
      omega

private theorem parallel_keeps {C : OutsideConstraints} (hC : C.Valid) :
    ReadsInOrder C (database C).2.2 := by
  constructor
  · intro t ht
    unfold readPos writePos
    change (parallelHistory C.count C.points).idxOf (t, true) <
      (parallelHistory C.count C.points).idxOf (cleanup C, false)
    rw [parallelHistory_idx (by unfold cleanup at ht; omega),
      parallelHistory_idx (by unfold cleanup; omega)]
    unfold cleanup at ht ⊢
    simp only [parallelPos, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero]
    split_ifs <;> omega
  · intro x hx v hv
    have ⟨ha, hb, hc, _, _⟩ := hC x hx
    have hbound : v < C.points := by rcases hv with rfl | rfl <;> assumption
    have h₁ : C.count + v < C.count + C.points := by omega
    have h₂ : C.count + (C.endpoints x).2.1 < C.count + C.points := by omega
    unfold readPos writePos
    dsimp only [database]
    rw [parallelHistory_idx (t := x) (by omega) true,
      parallelHistory_idx (t := C.count + v) (by omega) false,
      parallelHistory_idx (t := C.count + (C.endpoints x).2.1) (by omega) true]
    simp only [parallelPos, Bool.false_eq_true, ite_false, ite_true,
      Nat.add_zero]
    split_ifs <;> omega

private theorem serial_rank {n : ℕ} {h : List (ℕ × Bool)} (hh : IsHistory n h) (hs : IsSerial n h)
    {a b : ℕ} (ha : a < n) (hab : readPos h a < readPos h b) :
    writePos h a < readPos h b := by
  have hne : writePos h a ≠ readPos h b := by
    intro he
    have := (List.idxOf_inj (history_mem hh ha true)).mp he
    simp at this
  have := hs a ha
  change writePos h a = readPos h a + 1 at this
  omega

private theorem order_of_feasible {C : OutsideConstraints} (hC : C.Valid)
    (hf : SerializabilityOfDatabaseHistoriesFeasible (database C)) : C.HasOrder := by
  obtain ⟨h, hh, hs, _, he⟩ := hf
  have hi : IsHistory (cleanup C + 1) (database C).2.2 := (by
    simpa using (database_wellFormed C).2.2)
  have hh' : IsHistory (cleanup C + 1) h := by simpa using hh
  have hs' : IsSerial (cleanup C + 1) h := by simpa using hs
  have hget := realizes hC hi (parallel_keeps hC)
  have normal_live {t : ℕ} (ht : t < cleanup C) :
      Live (database C) (database C).2.2 t := by
    have hx : C.count + t < numVars C := by unfold numVars; omega
    have cleanup_live : Live (database C) (database C).2.2 (cleanup C) := by
      have hj : numTxns (database C) + 1 = cleanup C + 2 := by simp [Nat.add_assoc]
      have hr := hget (cleanup C + 2) (C.count + t) (database_read.mpr (Or.inl ⟨rfl, hx⟩))
      rw [Live, hj]
      exact Relation.ReflTransGen.single ⟨_, by simpa [intendedSource] using hr⟩
    have hr := hget (cleanup C) (C.count + t)
      (database_read.mpr (Or.inr (Or.inl ⟨rfl, by omega, hx⟩)))
    have hne : cleanup C ≠ cleanup C + 2 := by omega
    exact cleanup_live.tail ⟨_, by simpa [intendedSource, hne] using hr⟩
  let f : ℕ → ℕ := fun t => readPos h (C.count + t)
  refine ⟨f, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : C.count + a < cleanup C + 1 := by
      have : a < C.points := ha
      unfold cleanup
      omega
    have := (List.idxOf_inj (history_mem hh' ha' false)).mp hab
    exact Nat.add_left_cancel (congrArg Prod.fst this)
  · intro x hx
    obtain ⟨ha, hb, hc, hab, hcb⟩ := hC x hx
    let a := (C.endpoints x).1
    let b := (C.endpoints x).2.1
    let c := (C.endpoints x).2.2
    change (f b < f a ∧ f b < f c) ∨ (f a < f b ∧ f c < f b)
    have hb' : C.count + b < cleanup C + 1 := by unfold b cleanup; omega
    have hx' : x < cleanup C + 1 := by unfold cleanup; omega
    have hbefore (v : ℕ) (hv : v < C.points)
        (hside : v = (C.endpoints x).1 ∨ v = (C.endpoints x).2.2) :
        writePos h x < f v ∧ (f b < f v → writePos h (C.count + b) ≤ writePos h x) := by
      have hv' : C.count + v < cleanup C := by unfold cleanup; omega
      have hj : C.count + v ≠ cleanup C := by omega
      have hj' : C.count + v ≠ cleanup C + 2 := by omega
      have hr := hget (C.count + v) x
        (database_read.mpr (Or.inr (Or.inr ⟨by omega, hv', hx, by aesop⟩)))
      simp only [intendedSource, ite_eq_right hj, ite_eq_right hj'] at hr
      have hr' := (he _ _ _ (normal_live hv')).mp hr
      have hp := (database_rf_iff hh' (by omega)).mp hr'
      have xpos : writePos (augment (database C) h) x = writePos h x + 2 :=
        augment_idx hh (by simpa using hx') true
      have vpos : readPos (augment (database C) h) (C.count + v) = f v + 2 :=
        augment_idx hh (by simp; omega) false
      have bpos : writePos (augment (database C) h) (C.count + b) =
          writePos h (C.count + b) + 2 := augment_idx hh (by simpa using hb') true
      refine ⟨by rw [xpos, vpos] at hp; omega, fun hvb => ?_⟩
      have hwi : x ∈ writeSet (database C) (C.count + b) :=
        database_write.mpr (Or.inr ⟨by unfold cleanup b; omega, Or.inr ⟨hx, Or.inr rfl⟩⟩)
      have hm := augment_mem hh (by simp; omega : C.count + b ≤ numTxns (database C) + 1) true
      have hw := serial_rank hh' hs' hb' hvb
      have hle := hp.2.2.2 _ hm hwi (by rw [bpos, vpos]; exact Nat.add_lt_add_right hw 2)
      rw [bpos, xpos] at hle
      omega
    have hav := hbefore a ha (Or.inl rfl)
    have hcv := hbefore c hc (Or.inr rfl)
    have hne (v : ℕ) (hv : v < C.points) (hne : v ≠ b) : f v ≠ f b := by
      intro heq
      have hmem := history_mem hh' (by unfold cleanup; omega : C.count + v < cleanup C + 1) false
      exact hne (Nat.add_left_cancel (congrArg Prod.fst ((List.idxOf_inj hmem).mp heq)))
    have ha' := hne a ha hab
    have hc' := hne c hc hcb
    have hbwrite : f b < writePos h (C.count + b) := hh'.2.2.2 _ hb'
    omega

private theorem idx_lt_of_score_lt {α : Type} [LinearOrder α] {l : List ℕ} {f : ℕ → α}
    (hs : l.Pairwise fun a b => f a ≤ f b) {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l)
    (hab : f a < f b) : l.idxOf a < l.idxOf b := by
  rcases lt_trichotomy (l.idxOf a) (l.idxOf b) with h | h | h
  · exact h
  · exact False.elim ((ne_of_lt hab) (congrArg f ((List.idxOf_inj ha).mp h)))
  · have ha' := List.idxOf_lt_length_of_mem ha
    have hb' := List.idxOf_lt_length_of_mem hb
    have := List.pairwise_iff_getElem.mp hs _ _ hb' ha' h
    rw [List.getElem_idxOf hb', List.getElem_idxOf ha'] at this
    exact False.elim ((not_le_of_gt hab) this)

private def serialOps (l : List ℕ) : List (ℕ × Bool) :=
  List.ofFn fun k : Fin (2 * l.length) =>
    (l[k.val / 2]'(by have := k.isLt; omega), decide (k.val % 2 = 1))

private theorem serialOps_nodup {l : List ℕ} (hn : l.Nodup) : (serialOps l).Nodup := by
  apply List.nodup_ofFn.mpr
  intro a b he
  apply Fin.ext
  have hq := (hn.getElem_inj_iff).mp (congrArg Prod.fst he)
  have hr := congrArg Prod.snd he
  have hm : a.val % 2 = b.val % 2 := by
    by_cases h : a.val % 2 = 1
    · simp [h] at hr
      omega
    · simp [h] at hr
      omega
  omega

private theorem serialOps_pos {l : List ℕ} (hn : l.Nodup) {t : ℕ} (ht : t ∈ l) (b : Bool) :
    (serialOps l).idxOf (t, b) = 2 * l.idxOf t + if b then 1 else 0 := by
  let j := 2 * l.idxOf t + if b then 1 else 0
  have hj : j < (serialOps l).length := by
    have h := List.idxOf_lt_length_of_mem ht
    cases b <;> simp [j, serialOps] <;> omega
  have he : (serialOps l)[j] = (t, b) := by
    simp only [serialOps, List.getElem_ofFn]
    have hdiv : j / 2 = l.idxOf t := by cases b <;> simp [j]; omega
    apply Prod.ext
    · simp only [hdiv, List.getElem_idxOf]
    · cases b <;> simp [j]
  rw [← he, (serialOps_nodup hn).idxOf_getElem]

private theorem serialOps_history {l : List ℕ} {n : ℕ} (hp : l.Perm (List.range n)) :
    IsHistory n (serialOps l) ∧ IsSerial n (serialOps l) := by
  have hn : l.Nodup := hp.nodup_iff.mpr (List.nodup_range)
  have hm {t : ℕ} : t ∈ l ↔ t < n := hp.mem_iff.trans List.mem_range
  have hpos (t : ℕ) (ht : t < n) :
      writePos (serialOps l) t = readPos (serialOps l) t + 1 := by
    unfold writePos readPos
    simp [serialOps_pos hn (hm.mpr ht)]
  refine ⟨⟨serialOps_nodup hn, by simp [serialOps, hp.length_eq], ?_, ?_⟩, hpos⟩
  · intro o ho
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
    simp only [serialOps, List.getElem_ofFn]
    exact hm.mp (List.getElem_mem _)
  · intro t ht
    change readPos _ t < writePos _ t
    rw [hpos t ht]
    omega

-- Place each source immediately before the earlier of its two readers, breaking ties between
-- sources by their transaction numbers.
private def scheduleKey (C : OutsideConstraints) (f : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t < C.count then
    (C.count + 1) * min (f (C.endpoints t).1) (f (C.endpoints t).2.2) + t
  else (C.count + 1) * f (t - C.count) + C.count

private theorem bucket_lt {w a b r s : ℕ} (hr : r < w) (h : a < b) :
    w * a + r < w * b + s := by
  calc
    w * a + r < w * (a + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ w * b := Nat.mul_le_mul_left _ h
    _ ≤ w * b + s := Nat.le_add_right _ _

private theorem feasible_of_order {C : OutsideConstraints} (hC : C.Valid)
    (ho : C.HasOrder) : SerializabilityOfDatabaseHistoriesFeasible (database C) := by
  obtain ⟨f, _, hf⟩ := ho
  let key := scheduleKey C f
  let l := (List.range (cleanup C)).insertionSort fun a b => key a ≤ key b
  let order := l ++ [cleanup C]
  have hl : l.Perm (List.range (cleanup C)) := List.perm_insertionSort _ _
  have hs : l.Pairwise fun a b => key a ≤ key b := by
    let instTotal : Std.Total (fun a b => key a ≤ key b) := ⟨fun _ _ => le_total _ _⟩
    let instTrans : IsTrans ℕ (fun a b => key a ≤ key b) := ⟨fun _ _ _ => le_trans⟩
    exact List.pairwise_insertionSort _ _
  have hp : order.Perm (List.range (cleanup C + 1)) := by
    rw [List.range_succ]
    exact hl.append_right _
  have hn := hp.nodup_iff.mpr List.nodup_range
  have hm {t : ℕ} : t ∈ l ↔ t < cleanup C := hl.mem_iff.trans List.mem_range
  have hmo {t : ℕ} (ht : t < cleanup C) : t ∈ order :=
    List.mem_append_left _ (hm.mpr ht)
  let h := serialOps order
  have ⟨hh, hser⟩ := serialOps_history hp
  have idx_lt {a b : ℕ} (ha : a < cleanup C) (hb : b < cleanup C) (hk : key a < key b) :
      order.idxOf a < order.idxOf b := by
    change (l ++ _).idxOf a < (l ++ _).idxOf b
    rw [List.idxOf_append_of_mem (hm.mpr ha), List.idxOf_append_of_mem (hm.mpr hb)]
    exact idx_lt_of_score_lt hs (hm.mpr ha) (hm.mpr hb) hk
  have writes_before {a b : ℕ} (ha : a ∈ order) (hb : b ∈ order)
      (hab : order.idxOf a < order.idxOf b) : writePos h a < readPos h b := by
    unfold writePos readPos
    simp only [h, serialOps_pos hn ha, serialOps_pos hn hb, Bool.false_eq_true, ite_false, ite_true]
    omega
  have hkeep : ReadsInOrder C h := by
    constructor
    · intro t ht
      have hc : cleanup C ∈ order := by simp [order]
      have hnot : cleanup C ∉ l := by simp [hm]
      have hlt := List.idxOf_lt_length_of_mem (hm.mpr ht)
      apply writes_before (hmo ht) hc
      change (l ++ _).idxOf t < (l ++ _).idxOf (cleanup C)
      simpa [List.idxOf_append_of_mem (hm.mpr ht), List.idxOf_append_of_notMem hnot] using hlt
    · intro x hx v hv
      obtain ⟨ha, hb, hc, _, _⟩ := hC x hx
      let a := (C.endpoints x).1
      let b := (C.endpoints x).2.1
      let c := (C.endpoints x).2.2
      have hv' : v < C.points := by rcases hv with rfl | rfl <;> assumption
      have hvb : C.count + v < cleanup C := by unfold cleanup; omega
      have hbb : C.count + b < cleanup C := by unfold cleanup b; omega
      have hxb : x < cleanup C := by unfold cleanup; omega
      have ksource : key x = (C.count + 1) * min (f a) (f c) + x := by
        simp [key, scheduleKey, a, c, hx]
      have kpoint (u : ℕ) : key (C.count + u) = (C.count + 1) * f u + C.count := by
        simp [key, scheduleKey]
      have hmin : min (f a) (f c) ≤ f v := by
        rcases hv with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hxk : key x < key (C.count + v) := by
        rw [ksource, kpoint]
        have := Nat.mul_le_mul_left (C.count + 1) hmin
        omega
      refine ⟨writes_before (hmo hxb) (hmo hvb) (idx_lt hxb hvb hxk), ?_⟩
      rcases hf x hx with ⟨hba, hbc⟩ | ⟨hab, hcb⟩
      · have hbk : key (C.count + b) < key x := by
          rw [ksource, kpoint]
          exact bucket_lt (by omega) (lt_min hba hbc)
        apply Or.inl
        have hwr := writes_before (hmo hbb) (hmo hxb) (idx_lt hbb hxb hbk)
        have hrd := hh.2.2.2 x (by omega)
        exact hwr.trans hrd
      · have hvk : key (C.count + v) < key (C.count + b) := by
          rw [kpoint, kpoint]
          apply bucket_lt (by omega)
          rcases hv with rfl | rfl <;> assumption
        apply Or.inr
        have hwr := writes_before (hmo hvb) (hmo hbb) (idx_lt hvb hbb hvk)
        have hrd := hh.2.2.2 (C.count + v) (by omega)
        exact ((hrd.trans hwr).trans (hh.2.2.2 (C.count + b) (by omega))).le
  have hbase : IsHistory (cleanup C + 1) (database C).2.2 :=
    by simpa using (database_wellFormed C).2.2
  have he := equivalent_of_total_sources (intendedSource C)
    (realizes hC hbase (parallel_keeps hC)) (realizes hC hh hkeep)
  exact ⟨h, by simpa using hh, by simpa using hser, he.1, fun j t x _ => he.2 j t x⟩

/-! ### From graph coloring to constraints on a linear order -/

open Cslib.Complexity.Karp

private def IsBetween {α : Type*} [LT α] (f : ℕ → α) (a b c : ℕ) : Prop :=
  (f a < f b ∧ f b < f c) ∨ (f c < f b ∧ f b < f a)

private def IsOutside {α : Type*} [LT α] (f : ℕ → α) (a b c : ℕ) : Prop :=
  (f b < f a ∧ f b < f c) ∨ (f a < f b ∧ f c < f b)

private def outside (t : ℕ × ℕ × ℕ) (second : Bool) : ℕ × ℕ × ℕ :=
  if second then (t.1, t.2.2, t.2.1) else (t.2.1, t.1, t.2.2)

private theorem outside_iff_between {α : Type*} [LinearOrder α] (f : ℕ → α) (t : ℕ × ℕ × ℕ) :
    (∀ b, IsOutside f (outside t b).1 (outside t b).2.1 (outside t b).2.2) ↔
      IsBetween f t.1 t.2.1 t.2.2 := by
  rcases t with ⟨x, y, z⟩
  constructor
  · intro h
    have h₁ := h false
    have h₂ := h true
    simp only [outside, Bool.false_eq_true, ite_false, ite_true, IsOutside] at h₁ h₂
    unfold IsBetween
    rcases h₁ with ⟨h₁, h₂'⟩ | ⟨h₁, h₂'⟩ <;>
      rcases h₂ with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact (lt_asymm h₂' h₃).elim
    · exact Or.inl ⟨h₁, h₄⟩
    · exact Or.inr ⟨h₄, h₁⟩
    · exact (lt_asymm h₂' h₃).elim
  · intro h b
    cases b <;> simp only [outside, Bool.false_eq_true, ite_false, ite_true, IsOutside]
    all_goals rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    all_goals first
      | exact Or.inl ⟨by assumption, lt_trans h₁ h₂⟩
      | exact Or.inl ⟨lt_trans h₁ h₂, by assumption⟩
      | exact Or.inr ⟨by assumption, lt_trans h₁ h₂⟩
      | exact Or.inr ⟨lt_trans h₁ h₂, by assumption⟩

private def posLit (v c : ℕ) : ℕ := 2 + 8 * v + 2 * c

private def negLit (v c : ℕ) : ℕ := posLit v c + 1

private def auxVertex (v k : ℕ) : ℕ := 2 + 8 * v + 6 + k

private def auxEdge (n e c : ℕ) : ℕ := 2 + 8 * n + 3 * e + c

-- Relative to point 0, a literal and its negation must lie on opposite sides. The two auxiliary
-- points select a side occupied by at least one of the three positive literals.
private def vertexTriple (v k : ℕ) : ℕ × ℕ × ℕ :=
  if k < 3 then (posLit v k, 0, negLit v k)
  else if k = 3 then (posLit v 0, auxVertex v 0, posLit v 1)
  else if k = 4 then (auxVertex v 0, auxVertex v 1, posLit v 2)
  else (auxVertex v 1, 0, 1)

private def edgeTriple (n e : ℕ) (uv : ℕ × ℕ) (k : ℕ) : ℕ × ℕ × ℕ :=
  if uv.1 = uv.2 then vertexTriple uv.1 0
  else if k % 2 = 0 then
    (negLit uv.1 (k / 2), auxEdge n e (k / 2), negLit uv.2 (k / 2))
  else (auxEdge n e (k / 2), 0, 1)

private def graphTriple (n : ℕ) (es : List (ℕ × ℕ)) (i : ℕ) : ℕ × ℕ × ℕ :=
  if i / 6 < n then vertexTriple (i / 6) (i % 6)
  else let e := i / 6 - n; edgeTriple n e (es.getD e (0, 0)) (i % 6)

private def graphConstraints (n : ℕ) (es : List (ℕ × ℕ)) : OutsideConstraints where
  points := 2 + 8 * n + 3 * es.length
  count := 12 * (n + es.length)
  endpoints x := outside (graphTriple n es (x / 2)) (decide (x % 2 = 1))

private def RespectsGraph {α : Type*} [LT α] (n : ℕ) (es : List (ℕ × ℕ))
    (f : ℕ → α) : Prop :=
  ∀ i < 6 * (n + es.length), let t := graphTriple n es i; IsBetween f t.1 t.2.1 t.2.2

private theorem graphTriple_vertex {v n : ℕ} (hv : v < n) {k : ℕ} (hk : k < 6)
    (es : List (ℕ × ℕ)) : graphTriple n es (6 * v + k) = vertexTriple v k := by
  have hd : (6 * v + k) / 6 = v := by omega
  have hm : (6 * v + k) % 6 = k := by omega
  simp [graphTriple, hd, hm, hv]

private theorem graphTriple_edge {e : ℕ} (n : ℕ) {es : List (ℕ × ℕ)} {k : ℕ} (hk : k < 6) :
    graphTriple n es (6 * (n + e) + k) = edgeTriple n e (es.getD e (0, 0)) k := by
  have hd : (6 * (n + e) + k) / 6 = n + e := by omega
  have hm : (6 * (n + e) + k) % 6 = k := by omega
  simp [graphTriple, hd, hm]

private theorem graph_iff {α : Type*} [LinearOrder α] {n : ℕ} {es : List (ℕ × ℕ)} {f : ℕ → α} :
    RespectsGraph n es f ↔
      (∀ v < n, ∀ k < 6, let t := vertexTriple v k; IsBetween f t.1 t.2.1 t.2.2) ∧
      (∀ e < es.length, ∀ k < 6, let t := edgeTriple n e (es.getD e (0, 0)) k;
        IsBetween f t.1 t.2.1 t.2.2) := by
  constructor
  · intro h
    constructor
    · intro v hv k hk
      have h' := h (6 * v + k) (by omega)
      rwa [graphTriple_vertex hv hk] at h'
    · intro e he k hk
      have h' := h (6 * (n + e) + k) (by omega)
      rwa [graphTriple_edge n hk] at h'
  · rintro ⟨hv, he⟩ i hi
    unfold graphTriple
    split
    · rename_i h
      exact hv _ h _ (by omega)
    · exact he _ (by omega) _ (by omega)

private theorem graph_holds_iff {n : ℕ} {es : List (ℕ × ℕ)} {f : ℕ → ℕ} :
    (graphConstraints n es).Holds f ↔ RespectsGraph n es f := by
  constructor
  · intro h i hi
    apply (outside_iff_between f (graphTriple n es i)).mp
    intro b
    cases b
    · have h' := h (2 * i) (by change 2 * i < 12 * (n + es.length); omega)
      simpa [graphConstraints, IsOutside] using h'
    · have h' := h (2 * i + 1) (by change 2 * i + 1 < 12 * (n + es.length); omega)
      simpa [graphConstraints, IsOutside, show (2 * i + 1) / 2 = i by omega] using h'
  · intro h x hx
    change x < 12 * (n + es.length) at hx
    exact (outside_iff_between f (graphTriple n es (x / 2))).mpr (h _ (by omega)) _

private theorem graph_valid {n : ℕ} {es : List (ℕ × ℕ)}
    (h : ∀ e ∈ es, e.1 < n ∧ e.2 < n) : (graphConstraints n es).Valid := by
  have vertex_valid (v k : ℕ) (hv : v < n) (hk : k < 6) :
      let t := vertexTriple v k
      let (a, b, c) := (t.1, t.2.1, t.2.2)
      a < 2 + 8 * n + 3 * es.length ∧ b < 2 + 8 * n + 3 * es.length ∧
        c < 2 + 8 * n + 3 * es.length ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    unfold vertexTriple
    split_ifs <;> simp only [posLit, negLit, auxVertex] <;> omega
  intro x hx
  change x < 12 * (n + es.length) at hx
  have ht : let t := graphTriple n es (x / 2)
      let (a, b, c) := (t.1, t.2.1, t.2.2)
      a < 2 + 8 * n + 3 * es.length ∧ b < 2 + 8 * n + 3 * es.length ∧
        c < 2 + 8 * n + 3 * es.length ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
    unfold graphTriple
    split <;> rename_i hi
    · exact vertex_valid _ ((x / 2) % 6) hi (by omega)
    · have he : x / 2 / 6 - n < es.length := by omega
      have hu := h _ (List.getElem_mem he)
      rw [← List.getD_eq_getElem _ (0, 0) he] at hu
      rcases hu with ⟨hu, hv⟩
      simp only
      unfold edgeTriple
      split_ifs with hn hk
      · exact vertex_valid _ 0 hu (by decide)
      · simp only [negLit, posLit, auxEdge]
        omega
      · simp only [auxEdge]
        omega
  rcases hg : graphTriple n es (x / 2) with ⟨a, b, c⟩
  rw [hg] at ht
  simp only [graphConstraints, hg, outside]
  split_ifs <;> exact ⟨by tauto, by tauto, by tauto, by aesop, by aesop⟩

private theorem colorable_of_graph_order {n : ℕ} {es : List (ℕ × ℕ)}
    (ho : (graphConstraints n es).HasOrder) : (edgeGraph n es).Colorable 3 := by
  classical
  obtain ⟨f, hinj, hf⟩ := ho
  obtain ⟨hv, he⟩ := graph_iff.mp (graph_holds_iff.mp hf)
  have hne : f 0 ≠ f 1 := by
    intro h
    have := hinj (x₁ := 0) (x₂ := 1) (by change 0 < 2 + 8 * n + 3 * es.length; omega)
      (by change 1 < 2 + 8 * n + 3 * es.length; omega) h
    omega
  let good (x : ℕ) : Prop := if f 0 < f 1 then f x < f 0 else f 0 < f x
  have gv (v : Fin n) : ∃ c : Fin 3, good (posLit v c) := by
    have h₁ := hv v v.isLt 3 (by omega)
    have h₂ := hv v v.isLt 4 (by omega)
    have h₃ := hv v v.isLt 5 (by omega)
    dsimp [vertexTriple, IsBetween] at h₁ h₂ h₃
    by_cases hp : f 0 < f 1
    · simp only [good, ite_eq_left hp]
      by_contra h
      have h₀ := not_lt.mp (fun h' => h ⟨0, h'⟩)
      have h₁' := not_lt.mp (fun h' => h ⟨1, h'⟩)
      have h₂' := not_lt.mp (fun h' => h ⟨2, h'⟩)
      change f 0 ≤ f (posLit v 0) at h₀
      change f 0 ≤ f (posLit v 1) at h₁'
      change f 0 ≤ f (posLit v 2) at h₂'
      omega
    · simp only [good, ite_eq_right hp]
      by_contra h
      have h₀ := not_lt.mp (fun h' => h ⟨0, h'⟩)
      have h₁' := not_lt.mp (fun h' => h ⟨1, h'⟩)
      have h₂' := not_lt.mp (fun h' => h ⟨2, h'⟩)
      change f (posLit v 0) ≤ f 0 at h₀
      change f (posLit v 1) ≤ f 0 at h₁'
      change f (posLit v 2) ≤ f 0 at h₂'
      omega
  let paint (v : Fin n) : Fin 3 := (gv v).choose
  have painted (v : Fin n) : good (posLit v (paint v)) := (gv v).choose_spec
  have distinct {u v : Fin n} (huv : u ≠ v) (hm : (u.val, v.val) ∈ es) : paint u ≠ paint v := by
    obtain ⟨e, he', hei⟩ := List.mem_iff_getElem.mp hm
    intro h
    let c := paint u
    have hu' := painted u
    have hv' := painted v
    rw [← h] at hv'
    have hup := hv u u.isLt c (by have := c.isLt; omega)
    have hvp := hv v v.isLt c (by have := c.isLt; omega)
    have hpos : c.val < 3 := c.isLt
    simp only [vertexTriple, ite_eq_left hpos, IsBetween] at hup hvp
    have h₁ := he e he' (2 * c) (by omega)
    have h₂ := he e he' (2 * c + 1) (by omega)
    have hd : es.getD e (0, 0) = (u.val, v.val) := by rwa [List.getD_eq_getElem _ _ he']
    have hne' : u.val ≠ v.val := fun heq => huv (Fin.ext heq)
    have hm₁ : 2 * c.val % 2 = 0 := by omega
    have hm₂ : (2 * c.val + 1) % 2 ≠ 0 := by omega
    have hd₁ : 2 * c.val / 2 = c.val := by omega
    have hd₂ : (2 * c.val + 1) / 2 = c.val := by omega
    simp only [edgeTriple, hd, ite_eq_right hne', ite_eq_left hm₁, ite_eq_right hm₂, hd₁, hd₂,
      IsBetween] at h₁ h₂
    change good (posLit u c) at hu'
    change good (posLit v c) at hv'
    unfold good at hu' hv'
    split at hu' <;> split at hv' <;> omega
  refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
  intro u v huv
  change u ≠ v ∧ ((u.val, v.val) ∈ es ∨ (v.val, u.val) ∈ es) at huv
  exact huv.2.elim (distinct huv.1) (fun h => Ne.symm (distinct huv.1.symm h))

private theorem pick_between (x y avoid : ℚ) (hxy : x ≠ y) :
    ∃ s : ℚ, s ≠ avoid ∧
      (x < s ∧ s < y ∨ y < s ∧ s < x) ∧ ((0 < x ∨ 0 < y) → 0 < s) := by
  have pick (lo hi : ℚ) (h : lo < hi) : ∃ s : ℚ, s ≠ avoid ∧ lo < s ∧ s < hi := by
    obtain ⟨v, hv, hv'⟩ := exists_between h
    by_cases he : v = avoid
    · obtain ⟨s, h₁, h₂⟩ := exists_between hv'
      exact ⟨s, ne_of_gt (he ▸ h₁), hv.trans h₁, h₂⟩
    · exact ⟨v, he, hv, hv'⟩
  have ordered {lo hi : ℚ} (h : lo < hi) :
      ∃ s : ℚ, s ≠ avoid ∧ lo < s ∧ s < hi ∧ (0 < hi → 0 < s) := by
    by_cases hp : 0 < hi
    · obtain ⟨s, h₁, h₂, h₃⟩ := pick (max lo 0) hi (max_lt h hp)
      exact ⟨s, h₁, (le_max_left _ _).trans_lt h₂, h₃,
        fun _ => (le_max_right _ _).trans_lt h₂⟩
    · obtain ⟨s, h₁, h₂, h₃⟩ := pick lo hi h
      exact ⟨s, h₁, h₂, h₃, fun h' => (hp h').elim⟩
  rcases lt_or_gt_of_ne hxy with h | h
  · obtain ⟨s, h₁, h₂, h₃, hp⟩ := ordered h
    exact ⟨s, h₁, Or.inl ⟨h₂, h₃⟩, fun hs => hp (hs.elim (fun hh => hh.trans h) id)⟩
  · obtain ⟨s, h₁, h₂, h₃, hp⟩ := ordered h
    exact ⟨s, h₁, Or.inr ⟨h₂, h₃⟩, fun hs => hp (hs.elim id (fun hh => hh.trans h))⟩

private def literalScore (paint : ℕ → ℕ) (v k : ℕ) : ℚ :=
  let a : ℚ := ((2 + 8 * v + k : ℕ) : ℚ)
  if k % 2 = 0 then (if paint v = k / 2 then a else -a)
  else (if paint v = k / 2 then -a else a)

private theorem abs_literalScore (paint : ℕ → ℕ) (v k : ℕ) :
    |literalScore paint v k| = ((2 + 8 * v + k : ℕ) : ℚ) := by
  have h : (0 : ℚ) ≤ ((2 + 8 * v + k : ℕ) : ℚ) := Nat.cast_nonneg _
  unfold literalScore
  split_ifs <;> simp only [abs_neg, abs_of_nonneg h]

private theorem pos_literalScore (paint : ℕ → ℕ) (v c : ℕ) :
    0 < literalScore paint v (2 * c) ↔ paint v = c := by
  have h : (0 : ℚ) < ((2 + 8 * v + 2 * c : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < 2 + 8 * v + 2 * c)
  have hm : 2 * c % 2 = 0 := by omega
  have hd : 2 * c / 2 = c := by omega
  simp only [literalScore, hm, hd, ite_true]
  split <;> simp_all only [neg_pos, not_lt_of_ge h.le]

private theorem opposite_scores (paint : ℕ → ℕ) (v c : ℕ) :
    (literalScore paint v (2 * c) < 0 ∧ 0 < literalScore paint v (2 * c + 1)) ∨
      (literalScore paint v (2 * c + 1) < 0 ∧ 0 < literalScore paint v (2 * c)) := by
  have hd : (2 * c + 1) / 2 = c := by omega
  have hm : (2 * c + 1) % 2 ≠ 0 := by omega
  have h₁ : (0 : ℚ) < ((2 + 8 * v + 2 * c : ℕ) : ℚ) := by exact_mod_cast (by omega :
    0 < 2 + 8 * v + 2 * c)
  have h₂ : (0 : ℚ) < ((2 + 8 * v + (2 * c + 1) : ℕ) : ℚ) := by exact_mod_cast (by omega :
    0 < 2 + 8 * v + (2 * c + 1))
  by_cases he : paint v = c
  · exact Or.inr ⟨by simpa [literalScore, hd, hm, he] using neg_lt_zero.mpr h₂,
      (pos_literalScore _ _ _).mpr he⟩
  · exact Or.inl ⟨by simpa [literalScore, he] using neg_lt_zero.mpr h₁,
      by simpa [literalScore, hd, hm, he] using h₂⟩

private theorem scores_for_vertex (paint : ℕ → ℕ) (v : ℕ) (hv : paint v < 3) :
    ∃ a b : ℚ,
      (literalScore paint v 0 < a ∧ a < literalScore paint v 2 ∨
        literalScore paint v 2 < a ∧ a < literalScore paint v 0) ∧
      (a < b ∧ b < literalScore paint v 4 ∨ literalScore paint v 4 < b ∧ b < a) ∧ 0 < b := by
  let x := literalScore paint v 0
  let y := literalScore paint v 2
  let z := literalScore paint v 4
  have hxy : x ≠ y := by
    intro h
    have he := congrArg abs h
    simp only [x, y, abs_literalScore, Nat.cast_inj] at he
    omega
  obtain ⟨a, ha, hbetween, hpos⟩ := pick_between x y z hxy
  obtain ⟨b, _, hb, hb'⟩ := pick_between a z 0 ha
  have hc : 0 < x ∨ 0 < y ∨ 0 < z := by
    have ht : paint v = 0 ∨ paint v = 1 ∨ paint v = 2 := by omega
    exact ht.imp ((pos_literalScore paint v 0).mpr) (Or.imp ((pos_literalScore paint v 1).mpr)
      ((pos_literalScore paint v 2).mpr))
  exact ⟨a, b, hbetween, hb, hb' (hc.elim (fun h => Or.inl (hpos (Or.inl h)))
    (fun h => h.elim (fun hy => Or.inl (hpos (Or.inr hy))) Or.inr))⟩

private theorem scores_for_edge (paint : ℕ → ℕ) {u v c : ℕ}
    (huv : u ≠ v) (hpaint : paint u ≠ paint v) :
    ∃ a : ℚ, 0 < a ∧
      (literalScore paint u (2 * c + 1) < a ∧ a < literalScore paint v (2 * c + 1) ∨
        literalScore paint v (2 * c + 1) < a ∧ a < literalScore paint u (2 * c + 1)) := by
  let x := literalScore paint u (2 * c + 1)
  let y := literalScore paint v (2 * c + 1)
  have hxy : x ≠ y := by
    intro h
    have he := congrArg abs h
    simp only [x, y, abs_literalScore, Nat.cast_inj] at he
    exact huv (by omega)
  obtain ⟨a, _, hab, hap⟩ := pick_between x y 0 hxy
  have pos {w : ℕ} (hw : paint w ≠ c) : 0 < literalScore paint w (2 * c + 1) := by
    rcases opposite_scores paint w c with he | he
    · exact he.2
    · exact (hw ((pos_literalScore _ _ _).mp he.2)).elim
  by_cases he : paint u = c
  · exact ⟨a, hap (Or.inr (pos (by omega))), hab⟩
  · exact ⟨a, hap (Or.inl (pos he)), hab⟩

private theorem graph_order_of_colorable {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ edge ∈ es, edge.1 < n ∧ edge.2 < n) (hc : (edgeGraph n es).Colorable 3) :
    (graphConstraints n es).HasOrder := by
  classical
  obtain ⟨col⟩ := hc
  let paint (v : ℕ) : ℕ := if h : v < n then (col ⟨v, h⟩).val else 0
  have hpaint (v : ℕ) : paint v < 3 := by
    unfold paint
    split <;> simp [(col _).isLt]
  have vscore (v : ℕ) := scores_for_vertex paint v (hpaint v)
  let va (v : ℕ) : ℚ := (vscore v).choose
  let vb (v : ℕ) : ℚ := (vscore v).choose_spec.choose
  let edge (e : ℕ) := es.getD e (0, 0)
  have escore (e c : ℕ) (he : e < es.length) (hn : (edge e).1 ≠ (edge e).2) :
      ∃ a : ℚ, 0 < a ∧
        (literalScore paint (edge e).1 (2 * c + 1) < a ∧
          a < literalScore paint (edge e).2 (2 * c + 1) ∨
          literalScore paint (edge e).2 (2 * c + 1) < a ∧
          a < literalScore paint (edge e).1 (2 * c + 1)) := by
    apply scores_for_edge paint hn
    have hmem : edge e ∈ es := by
      change es.getD e (0, 0) ∈ es
      rw [List.getD_eq_getElem _ _ he]
      exact List.getElem_mem _
    obtain ⟨hu, hv⟩ := hb _ hmem
    have hadj : (edgeGraph n es).Adj ⟨(edge e).1, hu⟩ ⟨(edge e).2, hv⟩ := by
      exact ⟨fun eq => hn (congrArg Fin.val eq), Or.inl hmem⟩
    have hcol := col.valid hadj
    exact fun eq => hcol (Fin.ext (by simpa [paint, hu, hv] using eq))
  let ea (e c : ℕ) : ℚ :=
    if h : e < es.length ∧ (edge e).1 ≠ (edge e).2 then (escore e c h.1 h.2).choose else 0
  let f (t : ℕ) : ℚ :=
    if t < 2 then (if t = 0 then 0 else -1)
    else if t < 2 + 8 * n then
      let v := (t - 2) / 8
      let k := (t - 2) % 8
      if k < 6 then literalScore paint v k else if k = 6 then va v else vb v
    else let j := t - (2 + 8 * n); ea (j / 3) (j % 3)
  have fzero : f 0 = 0 := by simp [f]
  have fone : f 1 = -1 := by simp [f]
  have fvertex {v k : ℕ} (hv : v < n) (hk : k < 8) :
      f (2 + 8 * v + k) =
        if k < 6 then literalScore paint v k else if k = 6 then va v else vb v := by
    have hd : (2 + 8 * v + k - 2) / 8 = v := by omega
    have hm : (2 + 8 * v + k - 2) % 8 = k := by omega
    simp only [f, ite_eq_right (show ¬ 2 + 8 * v + k < 2 by omega),
      ite_eq_left (show 2 + 8 * v + k < 2 + 8 * n by omega), hd, hm]
  have fpos {v c : ℕ} (hv : v < n) (hc : c < 3) :
      f (posLit v c) = literalScore paint v (2 * c) := by
    simpa [posLit, show 2 * c < 6 by omega] using fvertex hv (by omega : 2 * c < 8)
  have fneg {v c : ℕ} (hv : v < n) (hc : c < 3) :
      f (negLit v c) = literalScore paint v (2 * c + 1) := by
    simpa [negLit, posLit, Nat.add_assoc, show 2 * c + 1 < 6 by omega] using
      fvertex hv (by omega : 2 * c + 1 < 8)
  have fva {v : ℕ} (hv : v < n) : f (auxVertex v 0) = va v := by
    simpa [auxVertex] using fvertex hv (by omega : 6 < 8)
  have fvb {v : ℕ} (hv : v < n) : f (auxVertex v 1) = vb v := by
    simpa [auxVertex] using fvertex hv (by omega : 7 < 8)
  have fea {e c : ℕ} (hc : c < 3) : f (auxEdge n e c) = ea e c := by
    have hd : (auxEdge n e c - (2 + 8 * n)) / 3 = e := by unfold auxEdge; omega
    have hm : (auxEdge n e c - (2 + 8 * n)) % 3 = c := by unfold auxEdge; omega
    have h₁ : ¬ auxEdge n e c < 2 := by unfold auxEdge; omega
    have h₂ : ¬ auxEdge n e c < 2 + 8 * n := by unfold auxEdge; omega
    simp only [f, ite_eq_right h₁, ite_eq_right h₂, hd, hm]
  have hfv (v k : ℕ) (hv : v < n) :
      let t := vertexTriple v k; IsBetween f t.1 t.2.1 t.2.2 := by
    have hvs := (vscore v).choose_spec.choose_spec
    unfold vertexTriple
    split_ifs with hk h₃ h₄
    · simpa only [IsBetween, fpos hv hk, fneg hv hk, fzero] using opposite_scores paint v k
    · subst k
      simpa [IsBetween, fva hv, fpos hv (by omega : 0 < 3), fpos hv (by omega : 1 < 3), va]
        using hvs.1
    · subst k
      simpa [IsBetween, fva hv, fvb hv, fpos hv (by omega : 2 < 3), va, vb] using hvs.2.1
    · exact Or.inr ⟨by simp [fone, fzero], by simpa [fzero, fvb hv, vb] using hvs.2.2⟩
  have hf : RespectsGraph n es f := by
    rw [graph_iff]
    refine ⟨fun v hv k _ => hfv v k hv, ?_⟩
    intro e he k hk
    change let t := edgeTriple n e (edge e) k; IsBetween f t.1 t.2.1 t.2.2
    have hmem : edge e ∈ es := by
      change es.getD e (0, 0) ∈ es
      rw [List.getD_eq_getElem _ _ he]
      exact List.getElem_mem _
    obtain ⟨hu, hv⟩ := hb _ hmem
    have hk' : k / 2 < 3 := by omega
    unfold edgeTriple
    split_ifs with hn hq
    · exact hfv _ 0 hu
    · have hs := (escore e (k / 2) he hn).choose_spec.2
      simpa [IsBetween, fneg hu hk', fneg hv hk', fea hk', ea, he, hn] using hs
    · have hs := (escore e (k / 2) he hn).choose_spec.1
      exact Or.inr ⟨by simp [fone, fzero],
        by simpa [fzero, fea hk', ea, he, hn] using hs⟩
  let C := graphConstraints n es
  let l := (List.range C.points).insertionSort fun a b => f a ≤ f b
  have hl : l.Perm (List.range C.points) := List.perm_insertionSort _ _
  have hs : l.Pairwise fun a b => f a ≤ f b := by
    let instTotal : Std.Total (fun a b => f a ≤ f b) := ⟨fun _ _ => le_total _ _⟩
    let instTrans : IsTrans ℕ (fun a b => f a ≤ f b) := ⟨fun _ _ _ => le_trans⟩
    exact List.pairwise_insertionSort _ _
  have hm {a : ℕ} (ha : a < C.points) : a ∈ l := hl.mem_iff.mpr (List.mem_range.mpr ha)
  refine ⟨l.idxOf, fun a ha _ _ h => (List.idxOf_inj (hm ha)).mp h, ?_⟩
  intro x hx
  have hvalid := graph_valid hb x hx
  obtain ⟨ha, hb', hc', _, _⟩ := hvalid
  have hout := (outside_iff_between f (graphTriple n es (x / 2))).mpr
    (hf _ (by change x < 12 * (n + es.length) at hx; omega)) (decide (x % 2 = 1))
  change IsOutside f (C.endpoints x).1 (C.endpoints x).2.1 (C.endpoints x).2.2 at hout
  rcases hout with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨idx_lt_of_score_lt hs (hm hb') (hm ha) h₁,
      idx_lt_of_score_lt hs (hm hb') (hm hc') h₂⟩
  · exact Or.inr ⟨idx_lt_of_score_lt hs (hm ha) (hm hb') h₁,
      idx_lt_of_score_lt hs (hm hc') (hm hb') h₂⟩

/-! ### Polynomial-time output of the encoded history -/

open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameMap (frameMarks marksStep frameMarks_frames)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)

private theorem polyId : IsPolyTime (id : Bits → Bits) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def lengthGuard (f : Bits → Bits) (s : Bits) : Bits :=
  if (f s).length ≤ s.length then f s else s

private theorem polyGuard {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime (lengthGuard f) := by
  unfold lengthGuard
  simpa only [Function.comp_apply, id_eq, decide_eq_true_eq] using
    polyIte ((polyPair polyId hf).comp polyLengthLe) hf polyId

private theorem iterateGuard {f : Bits → Bits} (hf : IsPolyTime f) :
    IsPolyTime fun s => (lengthGuard f)^[(bitEncode s).length + 1] s := by
  simpa using (polyGuard hf).iterate 0 (fun s => by
    simp only [lengthGuard, length_bitEncode_bits]
    split_ifs <;> omega)

-- A step consumes one bit from the counter and passes the remaining counter and payload to
-- the update. Once the counter is empty the entire state is fixed.
private def countdown (update : Bits → Bits → Bits) (s : Bits) : Bits :=
  match firstFrame s with
  | [] => s
  | _ :: remaining => delimit remaining ++ update remaining (afterFrame s)

private theorem polyCountdown {update : Bits → Bits → Bits}
    (hu : IsPolyTime fun s => update (firstFrame s).tail (afterFrame s)) :
    IsPolyTime (countdown update) := by
  have step := polyIte (polyFirstFrame.comp polyIsEmpty) polyId
    (polyPack (polyFirstFrame.comp polyTail) hu)
  convert step using 2 with s
  cases h : firstFrame s <;> simp [countdown, h]

private theorem peel_run (u v : Bits) {steps : ℕ} (h : u.length ≤ steps) :
    (lengthGuard (countdown fun _ tail => tail.tail))^[steps] (delimit u ++ v) =
      delimit [] ++ v.drop u.length := by
  induction u generalizing v steps with
  | nil =>
    rw [Function.iterate_fixed]
    · rfl
    · simp [lengthGuard, countdown]
  | cons b u ih =>
    cases steps with
    | zero => simp at h
    | succ steps =>
      have hstep : lengthGuard (countdown fun _ tail => tail.tail) (delimit (b :: u) ++ v) =
          delimit u ++ v.tail := by
        have hle : (delimit u ++ v.tail).length ≤ (delimit (b :: u) ++ v).length := by
          simp only [List.length_append, length_delimit, List.length_cons]
          rw [List.length_tail]
          omega
        simp only [lengthGuard, countdown, firstFrame_delimit, afterFrame_delimit, ite_eq_left hle]
      rw [Function.iterate_succ_apply, hstep, ih _ (by simpa using h)]
      cases v <;> simp

private theorem polyDrop {u v : Bits → Bits} (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime fun s => (v s).drop (u s).length := by
  have trim := polyCountdown (update := fun _ tail => tail.tail) (polyAfterFrame.comp polyTail)
  have h := ((polyPack hu hv).comp (iterateGuard trim)).comp polyAfterFrame
  convert h using 2 with s
  rw [Function.comp_apply, Function.comp_apply, peel_run _ _ (by
    simp only [length_bitEncode_bits, List.length_append, length_delimit]
    omega), afterFrame_delimit]

-- The padding pays for emitted chunks so that each iteration fits in the initial tape length.
private def emitterState (counter context pad output : Bits) : Bits :=
  delimit counter ++ (delimit context ++ (delimit pad ++ output))

private def emitChunk (f : Bits → ℕ → Bits) (remaining payload : Bits) : Bits :=
  let input := firstFrame payload
  let buffers := afterFrame payload
  let chunk := f input remaining.length
  delimit input ++ (delimit ((firstFrame buffers).drop chunk.length) ++
    (chunk ++ afterFrame buffers))

private theorem polyEmitterState {a b c d : Bits → Bits}
    (ha : IsPolyTime a) (hb : IsPolyTime b) (hc : IsPolyTime c) (hd : IsPolyTime d) :
    IsPolyTime fun s => emitterState (a s) (b s) (c s) (d s) :=
  polyPack ha (polyPack hb (polyPack hc hd))

private theorem polyEmitterAdvance {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime (countdown (emitChunk f)) := by
  have hcounter := polyFirstFrame.comp polyTail
  have hc := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hout : IsPolyTime fun s => f (firstFrame (afterFrame s)) (firstFrame s).tail.length := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hcounter hc).comp hf
  exact polyCountdown (polyPack hc
    (polyPack (polyDrop hout (hr.comp polyFirstFrame)) (polyAppend hout (hr.comp polyAfterFrame))))

private theorem emitter_run {f : Bits → ℕ → Bits} (x counter pad output : Bits) (cap : ℕ)
    (hbound : ∀ j < counter.length, (f x j).length ≤ cap)
    (hpad : cap * counter.length ≤ pad.length) {steps : ℕ} (hsteps : counter.length ≤ steps) :
    (lengthGuard (countdown (emitChunk f)))^[steps] (emitterState counter x pad output) =
      emitterState [] x (pad.drop ((List.range counter.length).flatMap (f x)).length)
        ((List.range counter.length).flatMap (f x) ++ output) := by
  induction counter generalizing pad output steps with
  | nil =>
    have hfixed : lengthGuard (countdown (emitChunk f)) (emitterState [] x pad output) =
        emitterState [] x pad output := by simp [lengthGuard, countdown, emitterState]
    rw [Function.iterate_fixed hfixed]
    simp
  | cons b counter ih =>
    cases steps with
    | zero => simp at hsteps
    | succ steps =>
      let out := f x counter.length
      have hout : out.length ≤ cap := hbound _ (by simp)
      have hpad' : cap * counter.length ≤ (pad.drop out.length).length := by
        simp only [List.length_cons, Nat.mul_succ] at hpad
        simp only [List.length_drop]
        omega
      have hle : (emitterState counter x (pad.drop out.length) (out ++ output)).length ≤
          (emitterState (b :: counter) x pad output).length := by
        simp only [emitterState, List.length_append, length_delimit, List.length_cons,
          List.length_drop]
        simp only [List.length_cons, Nat.mul_succ] at hpad
        omega
      have hstep : lengthGuard (countdown (emitChunk f))
          (emitterState (b :: counter) x pad output) =
          emitterState counter x (pad.drop out.length) (out ++ output) := by
        simp only [lengthGuard, countdown, emitChunk, emitterState, firstFrame_delimit,
          afterFrame_delimit]
        exact ite_eq_left hle
      rw [Function.iterate_succ_apply, hstep, ih _ _ (fun j hj => hbound j (by simp; omega))
        hpad' (by simpa using hsteps)]
      simp [List.range_succ, List.flatMap_append, ← List.drop_drop, out, Nat.add_comm,
        List.append_assoc]

private theorem polyTabulate {f : Bits → ℕ → Bits} {w : Bits → Bits} (hw : IsPolyTime w)
    (hf : IsPolyTime fun s => f (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => (List.range (w s).length).flatMap (f s) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let psize := Polynomial.X * p
  let measures (s : Bits) := delimit (w s) ++ s
  let reserve (s : Bits) := List.replicate (psize.eval (measures s).length) false
  have hreserve : IsPolyTime reserve := (polyPack hw polyId).comp (polySize psize)
  have hstart := polyEmitterState hw polyId hreserve (polyConst [])
  have htail := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have h := (hstart.comp (iterateGuard (polyEmitterAdvance hf))).comp htail
  convert h using 2 with s
  change _ = afterFrame (afterFrame (afterFrame
    ((lengthGuard (countdown (emitChunk f)))^[
      (bitEncode (emitterState (w s) s (reserve s) [])).length + 1]
      (emitterState (w s) s (reserve s) []))))
  rw [emitter_run s (w s) (reserve s) [] (p.eval (measures s).length)]
  · simp [emitterState]
  · intro j hj
    let u := List.replicate j true
    have h := hp (delimit u ++ s)
    rw [afterFrame_delimit, firstFrame_delimit, List.length_replicate] at h
    refine h.trans (TM2Composition.eval_mono p ?_)
    simp only [measures, u, List.length_append, length_delimit, List.length_replicate]
    omega
  · simp only [reserve, List.length_replicate, psize, Polynomial.eval_mul, Polynomial.eval_X]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (by simp [measures]; omega)
  · simp only [length_bitEncode_bits, emitterState, List.length_append, length_delimit]
    omega

private def Unary (f : Bits → ℕ) : Prop := IsPolyTime fun s => List.replicate (f s) true

private theorem unary_length {f : Bits → Bits} (hf : IsPolyTime f) :
    Unary (fun s => (f s).length) := by
  let step (_ : Unit) (_ : Bool) : Unit × Bits := ((), [true])
  have eqn (xs : Bits) : scan step (fun _ => []) () xs = List.replicate xs.length true := by
    induction xs with
    | nil => rfl
    | cons b xs ih => simp [scan, step, List.replicate_succ, ih]
  simpa only [Unary, Function.comp_def, eqn] using hf.comp (polyScan step (fun _ => []) ())

private theorem unary_add {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary (fun s => a s + b s) := by
  simpa only [Unary, List.replicate_add] using polyAppend ha hb

private theorem unary_mul_const {a : Bits → ℕ} (ha : Unary a) (k : ℕ) :
    Unary (fun s => k * a s) := by
  induction k with
  | zero => simpa only [Unary, Nat.zero_mul] using polyConst (List.replicate 0 true)
  | succ k ih => simpa [Nat.succ_mul] using unary_add ih ha

private theorem unary_sub {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    Unary (fun s => a s - b s) := by
  simpa [Unary, List.drop_replicate] using polyDrop hb ha

private theorem unary_lt {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun s => decide (a s < b s) := by
  simpa only [Function.comp_apply, List.length_replicate, ← decide_not, Nat.not_le] using
    polyNotB ((polyPair ha hb).comp polyLengthLe)

private theorem unary_eq {a b : Bits → ℕ} (ha : Unary a) (hb : Unary b) :
    IsPolyTime fun s => decide (a s = b s) := by
  have both := IsPolyTime.combine Bool.and
    ((polyPair ha hb).comp polyLengthLe) ((polyPair hb ha).comp polyLengthLe)
  convert both using 2 with s
  simp only [Function.comp_apply, List.length_replicate]
  rcases lt_trichotomy (a s) (b s) with h | h | h <;> simp [*, ne_of_lt, ne_of_gt]

private theorem unary_ite {a b : Bits → ℕ} {test : Bits → Bool} (ht : IsPolyTime test)
    (ha : Unary a) (hb : Unary b) : Unary (fun s => if test s then a s else b s) := by
  unfold Unary
  convert polyIte ht ha hb using 2 with s
  by_cases h : test s <;> simp [h]

private def portionStep (d : ℕ) (quotient : Bool) (q : Fin (d + 1)) (_ : Bool) :
    Fin (d + 1) × Bits :=
  if h : q.val < d then (⟨q.val + 1, by omega⟩, [])
  else (0, if quotient then [true] else [])

private def portionEnd (d : ℕ) (quotient : Bool) (q : Fin (d + 1)) : Bits :=
  if quotient then [] else List.replicate q.val true

private theorem portion_result (d : ℕ) (hd : d = 1 ∨ d = 5) (mode : Bool) (q : Fin (d + 1))
    (x : Bits) :
    scan (portionStep d mode) (portionEnd d mode) q x =
      List.replicate (if mode then (q.val + x.length) / (d + 1)
        else (q.val + x.length) % (d + 1)) true := by
  induction x generalizing q with
  | nil =>
    have hq := q.isLt
    cases mode <;> simp [scan, portionEnd, Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
  | cons b x ih =>
    have hq := q.isLt
    by_cases h : q.val < d
    · rw [scan]
      simp only [portionStep, dite_eq_left h, List.nil_append, ih, List.length_cons]
      rw [Nat.add_right_comm q.val 1 x.length, Nat.add_assoc]
    · have he : q.val = d := by omega
      rw [scan]
      simp only [portionStep, dite_eq_right h, ih, List.length_cons, Fin.val_zero, Nat.zero_add]
      cases mode <;> simp only [ite_false, ite_true, Bool.false_eq_true, List.nil_append,
        List.singleton_append, ← List.replicate_succ]
      all_goals apply congrArg (List.replicate · true); rcases hd with rfl | rfl <;> omega

private theorem unary_portion {a : Bits → ℕ} (ha : Unary a) (d : ℕ)
    (hd : d = 1 ∨ d = 5) (b : Bool) :
    Unary (fun s => if b then a s / (d + 1) else a s % (d + 1)) := by
  have hp := ha.comp (polyScan (portionStep d b) (portionEnd d b) 0)
  simpa [Unary, Function.comp_def, portion_result d hd] using hp

private theorem unary_div2 {a : Bits → ℕ} (ha : Unary a) : Unary (fun s => a s / 2) := by
  simpa using unary_portion ha 1 (Or.inl rfl) true

private theorem unary_mod2 {a : Bits → ℕ} (ha : Unary a) : Unary (fun s => a s % 2) := by
  simpa using unary_portion ha 1 (Or.inl rfl) false

private theorem unary_div6 {a : Bits → ℕ} (ha : Unary a) : Unary (fun s => a s / 6) := by
  simpa using unary_portion ha 5 (Or.inr rfl) true

private theorem unary_mod6 {a : Bits → ℕ} (ha : Unary a) : Unary (fun s => a s % 6) := by
  simpa using unary_portion ha 5 (Or.inr rfl) false

open Computability (encodeNat decodeNat)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Transducer (convF isPolyTime_convF)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring.Hardness (convF_encodeE)

private theorem poly_nat {a : Bits → ℕ} (ha : Unary a) : IsPolyTime fun s => encodeNat (a s) := by
  have h := ((polyAppend ha (polyConst [false])).comp isPolyTime_convF).comp polyFirstFrame
  convert h using 2 with s
  change encodeNat (a s) = firstFrame (convF (encodeE (a s) []))
  rw [convF_encodeE]
  change _ = firstFrame (delimit (encodeNat (a s)) ++ _)
  rw [firstFrame_delimit]

private def unaryFrames : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true, true] else [false])) (fun _ => []) ()

private theorem polyUnaryFrames : IsPolyTime unaryFrames := polyScan _ _ _

private def graphWords (es : List (ℕ × ℕ)) : List Bits :=
  es.flatMap fun e => [List.replicate e.1 true, List.replicate e.2 true]

private theorem unaryFrames_graph (n : ℕ) (es : List (ℕ × ℕ)) :
    unaryFrames (encodeE n es) =
      delimit (List.replicate n true) ++ ((graphWords es).map delimit).flatten := by
  have one (m : ℕ) (rest : Bits) :
      unaryFrames (List.replicate m true ++ false :: rest) =
        delimit (List.replicate m true) ++ unaryFrames rest := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simpa [List.replicate_succ, unaryFrames, scan, delimit] using ih
  rw [encodeE, one]
  congr 1
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append, one, ih,
      graphWords, List.map_cons, List.flatten_cons]

private def parsedVertices (s : Bits) : ℕ := (firstFrame (unaryFrames s)).length

private def parsedEdges (s : Bits) : Bits := afterFrame (unaryFrames s)

private def parsedCount (s : Bits) : ℕ := (frameMarks (parsedEdges s)).length / 2

private def parsedEnd (s : Bits) (j : ℕ) : ℕ :=
  (frameAt (encodeNat j) (parsedEdges s)).length

private def parsedEdge (s : Bits) (e : ℕ) : ℕ × ℕ :=
  (parsedEnd s (2 * e), parsedEnd s (2 * e + 1))

private theorem parsedVertices_correct (n : ℕ) (es : List (ℕ × ℕ)) :
    parsedVertices (encodeE n es) = n := by simp [parsedVertices, unaryFrames_graph]

private theorem graphWords_length (es : List (ℕ × ℕ)) :
    (graphWords es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [graphWords] at ih ⊢; omega

private theorem parsedCount_correct (n : ℕ) (es : List (ℕ × ℕ)) :
    parsedCount (encodeE n es) = es.length := by
  simp [parsedCount, parsedEdges, unaryFrames_graph, frameMarks_frames, graphWords_length]

private theorem parsedEdge_correct (n : ℕ) (es : List (ℕ × ℕ)) (e : ℕ) :
    parsedEdge (encodeE n es) e = es.getD e (0, 0) := by
  have get (es : List (ℕ × ℕ)) (e : ℕ) :
      ((graphWords es).getD (2 * e) []).length = (es.getD e (0, 0)).1 ∧
      ((graphWords es).getD (2 * e + 1) []).length = (es.getD e (0, 0)).2 := by
    induction es generalizing e with
    | nil => simp [graphWords]
    | cons uv es ih =>
      cases e with
      | zero => simp [graphWords]
      | succ e =>
        have he : 2 * (e + 1) = 2 * e + 1 + 1 := by omega
        rw [he]
        simpa [graphWords, List.getD_cons_succ] using ih e
  have get' := get es e
  unfold parsedEdge parsedEnd parsedEdges
  rw [unaryFrames_graph, afterFrame_delimit]
  simp only [frameAt, undelimitBlocks_flatten_delimit, Computability.decode_encodeNat]
  exact Prod.ext get'.1 get'.2

private def graphTripleFrom (n : ℕ) (edge : ℕ → ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ :=
  if i / 6 < n then vertexTriple (i / 6) (i % 6)
  else let e := i / 6 - n; edgeTriple n e (edge e) (i % 6)

private def parsedGraph (s : Bits) : OutsideConstraints where
  points := 2 + 8 * parsedVertices s + 3 * parsedCount s
  count := 12 * (parsedVertices s + parsedCount s)
  endpoints x :=
    outside (graphTripleFrom (parsedVertices s) (parsedEdge s) (x / 2)) (decide (x % 2 = 1))

private theorem parsedGraph_correct (n : ℕ) (es : List (ℕ × ℕ)) :
    parsedGraph (encodeE n es) = graphConstraints n es := by
  have he : parsedEdge (encodeE n es) = fun e => es.getD e (0, 0) :=
    funext (parsedEdge_correct n es)
  simp only [parsedGraph, parsedVertices_correct, parsedCount_correct, he]
  rfl

private theorem unary_parsedVertices : Unary parsedVertices :=
  unary_length (polyUnaryFrames.comp polyFirstFrame)

private theorem poly_parsedEdges : IsPolyTime parsedEdges := polyUnaryFrames.comp polyAfterFrame

private theorem unary_parsedCount : Unary parsedCount :=
  unary_div2 (unary_length (poly_parsedEdges.comp (polyScan marksStep (fun _ => []) false)))

private theorem unary_parsedEnd {s : Bits → Bits} {j : Bits → ℕ}
    (hs : IsPolyTime s) (hj : Unary j) :
    Unary fun w => parsedEnd (s w) (j w) :=
  unary_length (polyFrameAt (poly_nat hj) (hs.comp poly_parsedEdges))

private theorem unary_if {p : Bits → Prop} [∀ s, Decidable (p s)]
    {a b : Bits → ℕ} (hp : IsPolyTime fun s => decide (p s)) (ha : Unary a) (hb : Unary b) :
    Unary fun s => if p s then a s else b s := by
  simpa only [decide_eq_true_eq] using unary_ite hp ha hb

private theorem unary_comp {a : Bits → ℕ} {b : Bits → Bits} (ha : Unary a) (hb : IsPolyTime b) :
    Unary fun s => a (b s) := hb.comp ha

private theorem unary_posLit {v c : Bits → ℕ} (hv : Unary v) (hc : Unary c) :
    Unary fun s => posLit (v s) (c s) :=
  unary_add (unary_add (polyConst (List.replicate 2 true)) (unary_mul_const hv 8))
    (unary_mul_const hc 2)

private theorem unary_negLit {v c : Bits → ℕ} (hv : Unary v) (hc : Unary c) :
    Unary fun s => negLit (v s) (c s) :=
  unary_add (unary_posLit hv hc) (polyConst (List.replicate 1 true))

private theorem unary_auxVertex {v k : Bits → ℕ} (hv : Unary v) (hk : Unary k) :
    Unary fun s => auxVertex (v s) (k s) :=
  unary_add
    (unary_add (unary_add (polyConst (List.replicate 2 true)) (unary_mul_const hv 8))
      (polyConst (List.replicate 6 true))) hk

private theorem unary_auxEdge {n e c : Bits → ℕ} (hn : Unary n) (he : Unary e) (hc : Unary c) :
    Unary fun s => auxEdge (n s) (e s) (c s) :=
  unary_add
    (unary_add (unary_add (polyConst (List.replicate 2 true)) (unary_mul_const hn 8))
      (unary_mul_const he 3)) hc

private def UnaryTriple (a : Bits → ℕ × ℕ × ℕ) : Prop :=
  Unary (fun s => (a s).1) ∧ Unary (fun s => (a s).2.1) ∧ Unary (fun s => (a s).2.2)

private theorem unary_tripleIf {p : Bits → Prop} [∀ s, Decidable (p s)] {a b : Bits → ℕ × ℕ × ℕ}
    (hp : IsPolyTime fun s => decide (p s)) (ha : UnaryTriple a) (hb : UnaryTriple b) :
    UnaryTriple fun s => if p s then a s else b s := by
  have one {t : (ℕ × ℕ × ℕ) → ℕ} (ha : Unary fun s => t (a s)) (hb : Unary fun s => t (b s)) :
      Unary fun s => t (if p s then a s else b s) := by
    convert unary_if hp ha hb using 2 with s
    split <;> simp_all
  exact ⟨one (t := Prod.fst) ha.1 hb.1, one (t := fun t => t.2.1) ha.2.1 hb.2.1,
    one (t := fun t => t.2.2) ha.2.2 hb.2.2⟩

private theorem unary_vertexTriple {v k : Bits → ℕ} (hv : Unary v) (hk : Unary k) :
    UnaryTriple fun s => vertexTriple (v s) (k s) := by
  have zero : Unary (fun _ => 0) := polyConst []
  have one : Unary (fun _ => 1) := polyConst [true]
  exact unary_tripleIf (unary_lt hk (polyConst (List.replicate 3 true)))
    ⟨unary_posLit hv hk, zero, unary_negLit hv hk⟩
    (unary_tripleIf (unary_eq hk (polyConst (List.replicate 3 true)))
      ⟨unary_posLit hv zero, unary_auxVertex hv zero,
        unary_posLit hv one⟩
      (unary_tripleIf (unary_eq hk (polyConst (List.replicate 4 true)))
        ⟨unary_auxVertex hv zero, unary_auxVertex hv one,
          unary_posLit hv (polyConst (List.replicate 2 true))⟩
        ⟨unary_auxVertex hv one, zero, one⟩))

private theorem unary_edgeTriple {n e u v k : Bits → ℕ} (hn : Unary n) (he : Unary e)
    (hu : Unary u) (hv : Unary v) (hk : Unary k) :
    UnaryTriple fun s => edgeTriple (n s) (e s) (u s, v s) (k s) :=
  unary_tripleIf (unary_eq hu hv) (unary_vertexTriple hu (polyConst (List.replicate 0 true)))
    (unary_tripleIf (unary_eq (unary_mod2 hk) (polyConst (List.replicate 0 true)))
      ⟨unary_negLit hu (unary_div2 hk), unary_auxEdge hn he (unary_div2 hk),
        unary_negLit hv (unary_div2 hk)⟩
      ⟨unary_auxEdge hn he (unary_div2 hk), polyConst (List.replicate 0 true),
        polyConst (List.replicate 1 true)⟩)

private theorem unary_endpoint {s : Bits → Bits} {x : Bits → ℕ} (hs : IsPolyTime s)
    (hx : Unary x) : UnaryTriple fun w => (parsedGraph (s w)).endpoints (x w) := by
  have hn := unary_comp unary_parsedVertices hs
  have hd := unary_div6 (unary_div2 hx)
  have hm := unary_mod6 (unary_div2 hx)
  have he := unary_sub hd hn
  have hu := unary_parsedEnd hs (unary_mul_const he 2)
  have hv := unary_parsedEnd hs
    (unary_add (unary_mul_const he 2) (polyConst (List.replicate 1 true)))
  have ht : UnaryTriple fun w =>
      graphTripleFrom (parsedVertices (s w)) (parsedEdge (s w)) (x w / 2) :=
    unary_tripleIf (unary_lt hd hn) (unary_vertexTriple hd hm)
      (unary_edgeTriple hn he hu hv hm)
  have test := unary_eq (unary_mod2 hx) (polyConst (List.replicate 1 true))
  simp only [parsedGraph, outside, decide_eq_true_eq]
  apply unary_tripleIf test
  · exact ⟨ht.1, ht.2.2, ht.2.1⟩
  · exact ⟨ht.2.1, ht.1, ht.2.2⟩

private theorem unary_count : Unary fun s => (parsedGraph s).count :=
  unary_mul_const (unary_add unary_parsedVertices unary_parsedCount) 12

private theorem unary_points : Unary fun s => (parsedGraph s).points :=
  unary_add (unary_add (polyConst (List.replicate 2 true)) (unary_mul_const unary_parsedVertices 8))
    (unary_mul_const unary_parsedCount 3)

private theorem unary_cleanup : Unary fun s => cleanup (parsedGraph s) :=
  unary_add unary_count unary_points

private theorem unary_numVars : Unary fun s => numVars (parsedGraph s) :=
  unary_add unary_count unary_cleanup

private theorem poly_if {p : Bits → Prop} [∀ s, Decidable (p s)] {a b : Bits → Bits}
    (hp : IsPolyTime fun s => decide (p s)) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => if p s then a s else b s := by
  simpa only [decide_eq_true_eq] using polyIte hp ha hb

private theorem poly_boolIf {p : Bits → Prop} [∀ s, Decidable (p s)] {a b : Bits → Bool}
    (hp : IsPolyTime fun s => decide (p s)) (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => if p s then a s else b s := by
  simpa only [decide_eq_true_eq] using polyIteB hp ha hb

private theorem poly_bool_const (b : Bool) : IsPolyTime (fun _ : Bits => b) := by
  simpa using polyHead (polyConst [b])

private def natFrame (n : ℕ) : Bits := delimit (encodeNat n)

private theorem poly_natFrame {a : Bits → ℕ} (ha : Unary a) :
    IsPolyTime fun s => natFrame (a s) := (poly_nat ha).comp polyDelimit

private theorem poly_encoded_range {n : Bits → ℕ} (hn : Unary n) {g : Bits → ℕ → ℕ}
    (hg : Unary fun s => g (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => bitEncode ((List.range (n s)).map (g s)) := by
  have h := polyTabulate (f := fun s j => natFrame (g s j)) hn (poly_natFrame hg)
  simpa [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, natFrame,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, List.flatMap_map, Function.comp_def] using h

private theorem poly_encoded_filter {n : Bits → ℕ} (hn : Unary n) {test : Bits → ℕ → Bool}
    (ht : IsPolyTime fun s => test (afterFrame s) (firstFrame s).length) :
    IsPolyTime fun s => bitEncode ((List.range (n s)).filter (test s)) := by
  have h := polyTabulate (f := fun s j => if test s j then natFrame j else []) hn
    (polyIte ht (poly_natFrame (unary_length polyFirstFrame)) (polyConst []))
  convert h using 2 with s
  simp only [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, natFrame,
    MetaMathlibExt.BinaryNatEncoding.bitEncode_nat, List.length_replicate]
  induction List.range (n s) with
  | nil => rfl
  | cons a l ih => cases he : test s a <;> simp [he, ih]

private theorem poly_read_transaction :
    IsPolyTime fun s =>
      bitEncode (transaction (parsedGraph (afterFrame s)) (firstFrame s).length).1 :=
  by
    let t (s : Bits) := (firstFrame s).length
    let C (s : Bits) := parsedGraph (afterFrame s)
    have ht : Unary t := unary_length polyFirstFrame
    have hc : Unary (fun s => (C s).count) := unary_comp unary_count polyAfterFrame
    have hh : Unary (fun s => cleanup (C s)) := unary_comp unary_cleanup polyAfterFrame
    have hmarkers := poly_encoded_range hh (g := fun s j => (C s).count + j)
      (unary_add (unary_comp hc polyAfterFrame) (unary_length polyFirstFrame))
    have hs := polyAfterFrame.comp polyAfterFrame
    have hx := unary_length polyFirstFrame
    have he := unary_endpoint hs hx
    have hq := unary_comp unary_count hs
    have hf := unary_comp ht polyAfterFrame
    let accept (s : Bits) (x : ℕ) :=
      t s == (C s).count + ((C s).endpoints x).1 ||
        t s == (C s).count + ((C s).endpoints x).2.2
    have ha : IsPolyTime fun s => accept (afterFrame s) (firstFrame s).length := by
      simpa only [accept, C, Function.comp_apply, beq_eq_decide] using
        IsPolyTime.combine Bool.or (unary_eq hf (unary_add hq he.1))
          (unary_eq hf (unary_add hq he.2.2))
    have hpoints := poly_encoded_filter hc ha
    have h := poly_if (unary_eq ht hh) hmarkers
      (poly_if (unary_lt ht hc) (polyConst (bitEncode ([] : List ℕ))) hpoints)
    simpa only [t, C, accept, transaction, apply_ite Prod.fst, apply_ite
      (bitEncode : List ℕ → Bits)] using h

private theorem poly_write_transaction :
    IsPolyTime fun s =>
      bitEncode (transaction (parsedGraph (afterFrame s)) (firstFrame s).length).2 :=
  by
    let t (s : Bits) := (firstFrame s).length
    let C (s : Bits) := parsedGraph (afterFrame s)
    have ht : Unary t := unary_length polyFirstFrame
    have hc : Unary (fun s => (C s).count) := unary_comp unary_count polyAfterFrame
    have hh : Unary (fun s => cleanup (C s)) := unary_comp unary_cleanup polyAfterFrame
    have hk : Unary (fun s => numVars (C s)) := unary_comp unary_numVars polyAfterFrame
    have hall := poly_encoded_range hk (g := fun _ j => j) (unary_length polyFirstFrame)
    have hmarker := poly_natFrame (unary_add hc ht)
    have hsource := polyAppend (poly_natFrame ht) hmarker
    have hs := polyAfterFrame.comp polyAfterFrame
    have hx := unary_length polyFirstFrame
    have he := unary_endpoint hs hx
    have hq := unary_comp unary_count hs
    have hf := unary_comp ht polyAfterFrame
    let accept (s : Bits) (x : ℕ) := t s == (C s).count + ((C s).endpoints x).2.1
    have ha : IsPolyTime fun s => accept (afterFrame s) (firstFrame s).length := by
      simpa only [accept, C, Function.comp_apply, beq_eq_decide] using
        unary_eq hf (unary_add hq he.2.1)
    have hmain := polyAppend hmarker (poly_encoded_filter hc ha)
    have h := poly_if (unary_eq ht hh) hall (poly_if (unary_lt ht hc) hsource hmain)
    simpa [t, C, accept, transaction, apply_ite Prod.snd, apply_ite (bitEncode : List ℕ → Bits),
      Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, natFrame,
      MetaMathlibExt.BinaryNatEncoding.bitEncode_nat] using h

private theorem poly_transaction :
    IsPolyTime fun s =>
      delimit (bitEncode (transaction (parsedGraph (afterFrame s)) (firstFrame s).length)) :=
  (polyPack poly_read_transaction poly_write_transaction).comp polyDelimit

private theorem unary_parallelOp {q m k : Bits → ℕ} (hq : Unary q) (hm : Unary m) (hk : Unary k) :
    Unary fun s => (parallelOp (q s) (m s) (k s)).1 := by
  have hsum := unary_add hq hm
  have hq2 := unary_mul_const hq 2
  have ht :=
    unary_if (unary_lt hk hq) hk
      (unary_if (unary_lt hk hq2) (unary_sub hk hq)
        (unary_if (unary_lt hk (unary_add hq2 hm)) (unary_sub hk hq)
          (unary_if (unary_lt hk (unary_add hq2 (unary_mul_const hm 2))) (unary_sub hk hsum)
            hsum)))
  simpa only [parallelOp, apply_ite Prod.fst] using ht

private theorem poly_parallelBit {q m k : Bits → ℕ} (hq : Unary q) (hm : Unary m) (hk : Unary k) :
    IsPolyTime fun s => (parallelOp (q s) (m s) (k s)).2 := by
  have hq2 := unary_mul_const hq 2
  have hfalse := poly_bool_const false
  have htrue := poly_bool_const true
  have hlim := unary_add hq2 (unary_mul_const hm 2)
  have ht :=
    poly_boolIf (unary_lt hk hq) hfalse
      (poly_boolIf (unary_lt hk hq2) htrue
        (poly_boolIf (unary_lt hk (unary_add hq2 hm)) hfalse
          (poly_boolIf (unary_lt hk hlim) htrue (unary_lt hlim hk))))
  simpa only [parallelOp, apply_ite Prod.snd] using ht

private theorem poly_operation :
    IsPolyTime fun s => delimit (bitEncode
      (parallelOp (parsedGraph (afterFrame s)).count (parsedGraph (afterFrame s)).points
        (firstFrame s).length)) := by
  have hq := unary_comp unary_count polyAfterFrame
  have hm := unary_comp unary_points polyAfterFrame
  have hk := unary_length polyFirstFrame
  have hb := (poly_parallelBit hq hm hk).comp isPolyTime_singleton
  exact (polyPack (poly_nat (unary_parallelOp hq hm hk)) hb).comp polyDelimit

private theorem enumerate_positions {α : Type} (n : ℕ) (f : ℕ → α) :
    (List.ofFn fun i : Fin n => f i) = (List.range n).map f := by
  apply List.ext_getElem
  · simp
  · intro k hk _
    simp [List.getElem_range]

private def encodeHistory (s : Bits) : Bits := bitEncode (database (parsedGraph s))

private theorem poly_encodeHistory : IsPolyTime encodeHistory := by
  have hn := unary_add unary_cleanup (polyConst (List.replicate 1 true))
  have htx := polyTabulate (f := fun s j => delimit (bitEncode (transaction (parsedGraph s) j)))
    hn poly_transaction
  have hop := polyTabulate (f := fun s j => delimit (bitEncode
    (parallelOp (parsedGraph s).count (parsedGraph s).points j))) (unary_mul_const hn 2)
    poly_operation
  have h := polyPack (poly_nat unary_numVars) (polyPack htx hop)
  convert h using 2 with s
  let C := parsedGraph s
  change delimit (encodeNat (numVars C)) ++
    (delimit (bitEncode (database C).2.1) ++ bitEncode (database C).2.2) = _
  simp only [database, parallelHistory, enumerate_positions, C, cleanup, List.length_replicate,
    Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap, List.flatMap_map]

private theorem decision_graph (n : ℕ) (es : List (ℕ × ℕ))
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    col3Dec (encodeE n es) =
      serializabilityOfDatabaseHistoriesDec (encodeHistory (encodeE n es)) := by
  have hw := database_wellFormed (graphConstraints n es)
  have hv := graph_valid hb
  rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [encodeHistory, parsedGraph_correct, serializabilityOfDatabaseHistoriesDec,
    bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  exact ⟨fun h => feasible_of_order hv (graph_order_of_colorable hb h.2),
    fun h => ⟨hb, colorable_of_graph_order (order_of_feasible hv h)⟩⟩

/-- **SAT reduces to SERIALIZABILITY OF DATABASE HISTORIES.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR33]; Papadimitriou (1979),
Theorem 1. -/
public theorem satDec_polyManyOneRed_serializabilityOfDatabaseHistories :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec serializabilityOfDatabaseHistoriesDec
    := by
  refine ⟨encodeHistory ∘ reduceCol, isPolyTime_reduceCol.comp poly_encodeHistory, ?_⟩
  intro s
  obtain ⟨n, es, hs, hedges⟩ := GraphColoring.Hardness.reduceCol_range s
  have hb (e) (he : e ∈ es) : e.1 < n ∧ e.2 < n := ⟨(hedges e he).1, (hedges e he).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, hs, decision_graph n es hb]

end MetaMathlibExt.Complexity.NPComplete.SerializabilityOfDatabaseHistories
