/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShopDefs
public import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-!
# Three-processor job-shop scheduling with equal task lengths belongs to NP

The witness gives a table of binary start and finish times, indexed by job and position.
It also supplies a list of indices. Checking that this list is closed under predecessors and
contains every row length and the number of jobs lets us loop over all positions, even when
several tasks have identical data. We never loop up to the deadline.

The shared verifier decodes the instance, index list and table. A missing table entry gives
start and finish times of zero. For every ordered pair of task positions we check the timing,
processor and precedence constraints, including distinct start times for distinct tasks on
one processor even when their duration is zero.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.JobShopScheduling
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open MetaMathlibExt.ComplexityTheory.PolyTime (decodeNat_of_decode)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### Enumerating all tasks with a certified index list -/

/-- **Checking a list of indices against a table.** Let $r$ be a bit string that encodes a list
$N$ of natural numbers and $x$ a bit string that encodes a list of rows, each a list of pairs of
natural numbers. The check accepts $r$ and $x$ exactly when every positive entry $n$ of $N$ has
its predecessor $n - 1$ in $N$, the number of rows lies in $N$, and every row is nonempty with its
length in $N$. -/
public def covers (r jobs : Bits) : Bool :=
  allF (fun R n => decide (decodeNat n = 0) ||
    anyF (fun u v => decide (decodeNat v + 1 = decodeNat u)) n R) r r &&
  anyF (fun xs n => frameCountEq n xs) jobs r &&
  allF (fun R row => frameLt [] row && anyF (fun xs n => frameCountEq n xs) row R) r jobs

/-- **A list of indices covering a job list.** A list $N$ of natural numbers covers the jobs of a
job-shop instance when every positive entry $n$ of $N$ has its predecessor $n - 1$ in $N$, the
number of jobs lies in $N$, and every job has at least one task and its number of tasks in $N$.
Then $N$ contains every index of a job and every position of a task within its job. -/
public def Covers (ns : List ℕ) (i : JobShopSchedulingInstance) : Prop :=
  (∀ n ∈ ns, n = 0 ∨ ∃ k ∈ ns, k + 1 = n) ∧ i.2.1.length ∈ ns ∧
    ∀ row ∈ i.2.1, 0 < row.length ∧ row.length ∈ ns

private theorem count_mem {α : Type} [BitstringEncoding α] {r xs : Bits} {ns : List ℕ}
    {l : List α} (hr : bitDecode r = some ns) (hl : bitDecode xs = some l) :
    anyF (fun ys n => frameCountEq n ys) xs r = decide (l.length ∈ ns) := by
  rw [anyF_decode (Q := fun n => decide (l.length = n)) hr (fun b n hb => by
    rw [frameCountEq_decode hl, decodeNat_of_decode hb])]
  rw [Bool.eq_iff_iff]
  simp

public theorem covers_iff {r jobs : Bits} {ns : List ℕ} {i : JobShopSchedulingInstance}
    (hr : bitDecode r = some ns) (hj : bitDecode jobs = some i.2.1) :
    covers r jobs = true ↔ Covers ns i := by
  unfold covers
  rw [allF_decode (Q := fun n => decide (n = 0) || ns.any fun k => decide (k + 1 = n)) hr
    (fun b n hb => by
      rw [anyF_decode (Q := fun k => decide (k + 1 = n)) hr (fun v k hv => by
        rw [decodeNat_of_decode hv, decodeNat_of_decode hb]), decodeNat_of_decode hb]),
    count_mem hr hj, allF_decode (Q := fun row => decide (0 < row.length) &&
      decide (row.length ∈ ns)) hj (fun b row hb => by
        rw [frameLt_decode hb, count_mem hr hb]; rfl)]
  simp only [Covers, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, and_assoc]

public theorem mem_below {ns : List ℕ} {i : JobShopSchedulingInstance} (hc : Covers ns i)
    {n : ℕ} (hn : n ∈ ns) (j : Fin n) : j.val ∈ ns := by
  suffices ∀ m ∈ ns, j.val ≤ m → j.val ∈ ns from this n hn j.isLt.le
  intro m
  induction m with
  | zero => intro h hm; rwa [Nat.eq_zero_of_le_zero hm]
  | succ m ih =>
    intro h hm
    rcases eq_or_lt_of_le hm with he | hl
    · rwa [he]
    obtain ⟨k, hk, he⟩ := (hc.1 _ h).resolve_left (Nat.succ_ne_zero _)
    exact ih (Nat.succ.inj he ▸ hk) (Nat.le_of_lt_succ hl)

/-- **A check on every index of a list.** Let $P$ be a check on pairs of bit strings and $c$ a bit
string. Let $r$ be a bit string that encodes a list $N$ of natural numbers and $x$ a bit string that
encodes a list $(a_0, \dots, a_{\ell - 1})$ whose indices $0, \dots, \ell - 1$ all lie in $N$. The
check accepts exactly when $P$ accepts $c$ together with the binary encoding of $j$ for every index
$j < \ell$; the entries of $N$ that are not indices of the list are skipped. -/
public def allIx (P : Bits → Bits → Bool) (c r xs : Bits) : Bool :=
  allF (fun z j => !frameLt j (firstFrame z) ||
    P (afterFrame z) (encodeNat (decodeNat j))) (delimit xs ++ c) r

public theorem allIx_iff {α : Type} [BitstringEncoding α] {r xs : Bits} {ns : List ℕ}
    {l : List α} (hr : bitDecode r = some ns) (hl : bitDecode xs = some l)
    (hm : ∀ j : Fin l.length, j.val ∈ ns) (P : Bits → Bits → Bool) (c : Bits) :
    allIx P c r xs = true ↔ ∀ j : Fin l.length, P c (encodeNat j) = true := by
  unfold allIx
  rw [allF_decode (Q := fun j => !decide (j < l.length) || P c (encodeNat j)) hr
    (fun b j hb => by
      rw [firstFrame_delimit, afterFrame_delimit, frameLt_decode hl, decodeNat_of_decode hb])]
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    ← imp_iff_not_or]
  exact ⟨fun h j => h j (hm j) j.isLt, fun h j _ hj => h ⟨j, hj⟩⟩

/-- **A check on every task of a table.** Let $P$ be a check on pairs of bit strings and $c$ a bit
string. Let $r$ be a bit string that encodes a list $N$ of natural numbers and $x$ a bit string
that encodes a list of rows, each a list of pairs of natural numbers, such that every positive
entry of $N$ has its predecessor in $N$, the number of rows lies in $N$, and every row is nonempty
with its length in $N$. The check accepts exactly when $P$ accepts $c$ together with the key of
every task, the key of the entry at position $k$ of row $j$ being the self-delimiting binary
encoding of $j$ followed by the binary encoding of $k$. -/
public def allTasks (P : Bits → Bits → Bool) (c r jobs : Bits) : Bool :=
  allIx (fun z j => allIx (fun y k => P (afterFrame y) (delimit (firstFrame y) ++ k))
    (delimit j ++ afterFrame (afterFrame z)) (firstFrame z)
    (frameAt j (firstFrame (afterFrame z)))) (delimit r ++ (delimit jobs ++ c)) r jobs

/-- **The key of a task.** In a job-shop instance, the key of the task at position $k$ of job $j$ is
the bit string made of the self-delimiting binary encoding of $j$ followed by the binary encoding
of $k$. -/
public def key {i : JobShopSchedulingInstance} (t : Task i) : Bits :=
  delimit (encodeNat t.1) ++ encodeNat t.2

public theorem readAt {α : Type} [BitstringEncoding α] {xs : Bits} {l : List α}
    (hl : bitDecode xs = some l) (j : Fin l.length) :
    bitDecode (α := α) (frameAt (encodeNat j) xs) = some (l.get j) := by
  simpa using frameAt_decode hl (j := encodeNat j) (by simp)

public theorem allTasks_iff {r jobs : Bits} {ns : List ℕ} {i : JobShopSchedulingInstance}
    (hr : bitDecode r = some ns) (hj : bitDecode jobs = some i.2.1) (hc : Covers ns i)
    (P : Bits → Bits → Bool) (c : Bits) :
    allTasks P c r jobs = true ↔ ∀ t : Task i, P c (key (i := i) t) = true := by
  rw [allTasks, allIx_iff hr hj (mem_below hc hc.2.1), Sigma.forall]
  refine forall_congr' fun j => ?_
  simp only [firstFrame_delimit, afterFrame_delimit]
  rw [allIx_iff hr (readAt hj j) (mem_below hc (hc.2.2 _ (List.get_mem _ _)).2)]
  simp only [firstFrame_delimit, afterFrame_delimit, key]

public theorem polyAllIx {P : Bits → Bits → Bool}
    (hp : ∀ {c j : Bits → Bits}, IsPolyTime c → IsPolyTime j → IsPolyTime fun s => P (c s) (j s))
    {c r xs : Bits → Bits} (hc : IsPolyTime c) (hr : IsPolyTime r) (hx : IsPolyTime xs) :
    IsPolyTime fun s => allIx P (c s) (r s) (xs s) := by
  have hn : IsPolyTime fun b => encodeNat (decodeNat b) := by
    simp_rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  unfold allIx
  apply polyAllF _ (polyPack hx hc) hr
  exact combine Bool.or (polyNotB (polyFrameLt polyAfterFrame (polyFirstFrame.comp polyFirstFrame)))
    (hp (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp hn))

public theorem polyAllTasks {P : Bits → Bits → Bool}
    (hp : ∀ {c t : Bits → Bits}, IsPolyTime c → IsPolyTime t → IsPolyTime fun s => P (c s) (t s))
    {c r jobs : Bits → Bits} (hc : IsPolyTime c) (hr : IsPolyTime r) (hj : IsPolyTime jobs) :
    IsPolyTime fun s => allTasks P (c s) (r s) (jobs s) := by
  unfold allTasks
  apply polyAllIx _ (polyPack hr (polyPack hj hc)) hr hj
  intro z j hz hi
  apply polyAllIx _ (polyPack hi ((hz.comp polyAfterFrame).comp polyAfterFrame))
    (hz.comp polyFirstFrame) (polyFrameAt hi ((hz.comp polyAfterFrame).comp polyFirstFrame))
  intro y k hy hk
  exact hp (hy.comp polyAfterFrame) (polyPack (hy.comp polyFirstFrame) hk)

public theorem polyCovers {r jobs : Bits → Bits} (hr : IsPolyTime r) (hj : IsPolyTime jobs) :
    IsPolyTime fun s => covers (r s) (jobs s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hcnt : IsPolyTime fun s => frameCountEq (afterFrame s) (firstFrame s) :=
    polyFrameCountEq hA hF
  have hpred : IsPolyTime fun s => decide (decodeNat (afterFrame s) + 1 =
      decodeNat (firstFrame s)) := by
    have hn := hA.comp Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
    simpa only [Function.comp_apply, Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      succBits_encodeNat, decode_encodeNat] using polyNatEq (hn.comp polySuccBits) hF
  unfold covers
  refine combine Bool.and (combine Bool.and (polyAllF ?_ hr hr) (polyAnyF hcnt hj hr))
    (polyAllF ?_ hr hj)
  · exact combine Bool.or (polyNatEq hA PolyRaw.nil.isPolyTime) (polyAnyF hpred hA hF)
  · exact combine Bool.and (polyFrameLt PolyRaw.nil.isPolyTime hA) (polyAnyF hcnt hA hF)

/-! ### The local constraints on decoded tables -/

private abbrev Table := List (List (ℕ × ℕ))

private def values (rows : Table) (j k : ℕ) : ℕ × ℕ :=
  (rows.getD j []).getD k (0, 0)

private def times (i : JobShopSchedulingInstance) (w : Table) (t : Task i) : ℕ × ℕ :=
  values w t.1 t.2

private def pairCheck (i : JobShopSchedulingInstance) (w : Table) (j k j' k' : ℕ) : Bool :=
  let a := values i.2.1 j k
  let b := values i.2.1 j' k'
  let s := values w j k
  let t := values w j' k'
  decide (0 < a.2) && !decide (3 < a.2) && decide (a.1 = b.1) &&
    decide (s.1 + a.1 = s.2) && !decide (i.2.2 < s.2) &&
    (!decide (j = j') || !decide (k + 1 = k') || (!decide (a.2 = b.2) && !decide (t.1 < s.2))) &&
    (!decide (a.2 = b.2) ||
      ((!decide (s.1 = t.1) || (decide (j = j') && decide (k = k'))) &&
        (!decide (s.1 < t.1) || !decide (t.1 < s.2))))

private def PairOK (i : JobShopSchedulingInstance) (v : Task i → ℕ × ℕ) (t u : Task i) : Prop :=
  0 < taskProcessor i t ∧ taskProcessor i t ≤ 3 ∧ taskLength i t = taskLength i u ∧
    (v t).1 + taskLength i t = (v t).2 ∧ (v t).2 ≤ i.2.2 ∧
    (t.1.val = u.1.val → t.2.val + 1 = u.2.val →
      taskProcessor i t ≠ taskProcessor i u ∧ (v t).2 ≤ (v u).1) ∧
    (taskProcessor i t = taskProcessor i u →
      ((v t).1 = (v u).1 → t = u) ∧ ((v t).1 < (v u).1 → (v t).2 ≤ (v u).1))

private theorem same_task {i : JobShopSchedulingInstance} (t u : Task i) :
    t.1.val = u.1.val ∧ t.2.val = u.2.val ↔ t = u := by
  constructor
  · obtain ⟨j, k⟩ := t
    obtain ⟨j', k'⟩ := u
    rintro ⟨hj, hk⟩
    obtain rfl : j = j' := Fin.ext hj
    obtain rfl : k = k' := Fin.ext hk
    rfl
  · rintro rfl
    exact ⟨rfl, rfl⟩

private theorem pairCheck_iff (i : JobShopSchedulingInstance) (w : Table) (t u : Task i) :
    pairCheck i w t.1 t.2 u.1 u.2 = true ↔ PairOK i (times i w) t u := by
  simp only [pairCheck, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, or_assoc]
  simp only [← imp_iff_not_or]
  simp only [PairOK, times, values, List.getD_eq_get, not_lt, ne_eq, and_assoc, taskProcessor,
    taskLength, same_task (i := i) t u]

private def eachTask (i : JobShopSchedulingInstance) (ns : List ℕ) (P : ℕ → ℕ → Bool) : Bool :=
  ns.all fun j => !decide (j < i.2.1.length) ||
    ns.all fun k => !decide (k < (i.2.1.getD j []).length) || P j k

private theorem eachTask_iff {i : JobShopSchedulingInstance} {ns : List ℕ} (hc : Covers ns i)
    (P : ℕ → ℕ → Bool) : eachTask i ns P = true ↔ ∀ t : Task i, P t.1 t.2 = true := by
  simp only [eachTask, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, ← imp_iff_not_or, Sigma.forall]
  constructor
  · intro h j k
    have hj := h j (mem_below hc hc.2.1 j) j.isLt
    rw [List.getD_eq_get] at hj
    exact hj k (mem_below hc (hc.2.2 _ (List.get_mem _ j)).2 k) k.isLt
  · intro h j _ hj k _ hk
    rw [List.getD_eq_getElem _ _ hj] at hk
    exact h ⟨j, hj⟩ ⟨k, hk⟩

private def verify (z : JobShopSchedulingInstance × List ℕ × Table) : Bool :=
  let i := z.1
  let ns := z.2.1
  decide (i.1 = 3) && decide (0 < i.2.2) && covers (bitEncode ns) (bitEncode i.2.1) &&
    eachTask i ns fun j k => eachTask i ns (pairCheck i z.2.2 j k)

private theorem verify_iff (i : JobShopSchedulingInstance) (ns : List ℕ) (w : Table) :
    verify (i, ns, w) = true ↔
      i.1 = 3 ∧ 0 < i.2.2 ∧ Covers ns i ∧ ∀ t u, PairOK i (times i w) t u := by
  simp only [verify, Bool.and_eq_true, decide_eq_true_eq, and_assoc,
    covers_iff (i := i) (bitDecode_bitEncode ns) (bitDecode_bitEncode i.2.1)]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun hc => ?_
  simp only [eachTask_iff hc, pairCheck_iff]

private theorem polyVerify : PolyRaw verify := by
  have hc : PolyRaw (fun p : List ℕ × Table => covers (bitEncode p.1) (bitEncode p.2)) := by
    refine ⟨_, polyBit (polyCovers polyFirstFrame polyAfterFrame), fun p => ?_⟩
    simp only [PolyRaw.encode_prod, firstFrame_delimit, afterFrame_delimit, PolyRaw.encode_bool]
  unfold verify
  refine PolyRaw.and_comp (PolyRaw.and_comp (by fun_prop)
    (PolyRaw.comp (f := fun z : JobShopSchedulingInstance × List ℕ × Table =>
      (z.2.1, z.1.2.1)) (by fun_prop) hc)) ?_
  simp only [eachTask, pairCheck, values]
  fun_prop

/-! ### Relating local checks to schedules -/

private theorem sound {i : JobShopSchedulingInstance} (hm : i.1 = 3) (hd : 0 < i.2.2)
    {ns : List ℕ} (hc : Covers ns i) {v : Task i → ℕ × ℕ} (hv : ∀ t u, PairOK i v t u) :
    RestrictedWellFormed i ∧ JobShopSchedulingFeasible i := by
  have hfinish (t : Task i) : (v t).1 + taskLength i t = (v t).2 := (hv t t).2.2.2.1
  have hseq (t u : Task i) := (hv t u).2.2.2.2.2.1
  have hmach (t u : Task i) := (hv t u).2.2.2.2.2.2
  have hw : WellFormed i := by
    refine ⟨by omega, fun row h => List.length_pos_iff_ne_nil.mp (hc.2.2 row h).1, ?_, ?_, hd⟩
    · simp only [List.forall_mem_iff_get]
      intro j k
      have h := hv ⟨j, k⟩ ⟨j, k⟩
      rw [hm]
      exact ⟨h.1, h.2.1⟩
    · rw [List.forall_mem_iff_get]
      intro j
      rw [List.isChain_iff_getElem]
      intro k hk
      exact (hseq ⟨j, ⟨k, by omega⟩⟩ ⟨j, ⟨k + 1, hk⟩⟩ rfl rfl).1
  refine ⟨⟨hw, hm, ?_⟩, fun t => (v t).1, fun t u h => (hmach t u h).1, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_iff_get]
    by_cases h : Nonempty (Task i)
    · obtain ⟨t⟩ := h
      exact ⟨taskLength i t, fun j k => (hv ⟨j, k⟩ t).2.2.1⟩
    · exact ⟨0, fun j k => (h ⟨⟨j, k⟩⟩).elim⟩
  · intro t u he hl
    rw [hfinish]
    exact (hmach u t he.symm).2 hl
  · intro j k k' he
    rw [hfinish]
    exact (hseq ⟨j, k⟩ ⟨j, k'⟩ rfl he.symm).2
  · intro j k _
    rw [hfinish]
    exact (hv ⟨j, k⟩ ⟨j, k⟩).2.2.2.2.1

/-- Propagate the deadline backwards from the last task of each job. -/
private theorem finishesBy {i : JobShopSchedulingInstance} {σ : Task i → ℕ}
    (hseq : ∀ j (k k' : Fin (i.2.1.get j).length), k'.val = k.val + 1 →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ σ ⟨j, k'⟩)
    (hd : ∀ j (k : Fin (i.2.1.get j).length), k.val + 1 = (i.2.1.get j).length →
      σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2)
    (j : Fin i.2.1.length) (k : Fin (i.2.1.get j).length) :
    σ ⟨j, k⟩ + taskLength i ⟨j, k⟩ ≤ i.2.2 := by
  by_cases h : k.val + 1 = (i.2.1.get j).length
  · exact hd j k h
  let k' : Fin (i.2.1.get j).length := ⟨k.val + 1, by omega⟩
  exact (hseq j k k' rfl).trans ((Nat.le_add_right _ _).trans (finishesBy hseq hd j k'))
termination_by (i.2.1.get j).length - k.val

private theorem complete {i : JobShopSchedulingInstance} (hw : RestrictedWellFormed i)
    (hf : JobShopSchedulingFeasible i) : ∃ v, ∀ t u, PairOK i v t u := by
  obtain ⟨⟨-, -, hp, hchain, -⟩, hm, l, hl⟩ := hw
  obtain ⟨σ, hinj, hsep, hseq, hd⟩ := hf
  simp only [List.forall_mem_iff_get] at hp hchain hl
  refine ⟨fun t => (σ t, σ t + taskLength i t), fun t u => ?_⟩
  refine ⟨(hp t.1 t.2).1, (hp t.1 t.2).2.trans_eq hm, (hl t.1 t.2).trans (hl u.1 u.2).symm,
    rfl, finishesBy hseq hd t.1 t.2, ?_, fun he => ⟨hinj t u he, hsep u t he.symm⟩⟩
  obtain ⟨j, k⟩ := t
  obtain ⟨j', k'⟩ := u
  intro hj hk
  obtain rfl : j = j' := Fin.ext hj
  refine ⟨?_, hseq j k k' hk.symm⟩
  have he : k.val + 1 = k'.val := hk
  have hb : k.val + 1 < (i.2.1.get j).length := he.symm ▸ k'.isLt
  have h := List.isChain_iff_getElem.mp (hchain j) k.val hb
  simpa only [taskProcessor, List.get_eq_getElem, he] using h

/-! ### A short witness -/

private def table (i : JobShopSchedulingInstance) (v : Task i → ℕ × ℕ) : Table :=
  List.ofFn fun j => List.ofFn fun k => v ⟨j, k⟩

private theorem times_table (i : JobShopSchedulingInstance) (v : Task i → ℕ × ℕ) :
    times i (table i v) = v := by
  funext ⟨j, k⟩
  simp [times, values, table, List.getD_eq_getElem?_getD]

private theorem shortWitness {i : JobShopSchedulingInstance} (hw : WellFormed i)
    {v : Task i → ℕ × ℕ} (hv : ∀ t u, PairOK i v t u) :
    ∃ ns, Covers ns i ∧
      (bitEncode (ns, table i v)).length ≤ 26 * ((bitEncode i).length + 1) ^ 3 := by
  let n := (bitEncode i).length + 1
  have htail := PolyRaw.length_encode_snd_le i
  have hjobs := (PolyRaw.length_encode_fst_le i.2).trans htail
  have hj := (PolyRaw.length_le_encode_list _).trans hjobs
  have hrows (row) (h : row ∈ i.2.1) :=
    (PolyRaw.length_le_encode_list row).trans ((PolyRaw.length_encode_mem_le h).trans hjobs)
  refine ⟨List.range n, ?_, ?_⟩
  · simp only [Covers, List.mem_range]
    refine ⟨?_, Nat.lt_succ_of_le hj, fun row h => ⟨List.length_pos_iff_ne_nil.mpr (hw.2.1 _ h),
      Nat.lt_succ_of_le (hrows row h)⟩⟩
    rintro (_ | k) hk
    · exact Or.inl rfl
    · exact Or.inr ⟨k, by omega, rfl⟩
  have hd := (PolyRaw.length_encode_snd_le i.2).trans htail
  rw [BinaryNatEncoding.length_bitEncode] at hd
  have hbits (t : Task i) : (bitEncode (v t)).length ≤ 3 * n + 1 := by
    obtain ⟨-, -, -, he, hle, -⟩ := hv t t
    have hs := (Nat.size_le_size (show (v t).1 ≤ i.2.2 by omega)).trans hd
    have hf := (Nat.size_le_size hle).trans hd
    rw [BinaryNatEncoding.bitEncode_pair_nat_length]
    omega
  have ht : (bitEncode (table i v)).length ≤ n * (2 * (n * (2 * (3 * n + 1) + 1)) + 1) := by
    refine (PolyRaw.length_encode_list_le _ (n * (2 * (3 * n + 1) + 1)) ?_).trans
      (Nat.mul_le_mul_right _ (by simp only [table, List.length_ofFn]; omega))
    rw [table, List.forall_mem_ofFn_iff]
    intro j
    have h := hrows _ (List.get_mem i.2.1 j)
    refine (PolyRaw.length_encode_list_le _ (3 * n + 1) ?_).trans
      (Nat.mul_le_mul_right _ (by rw [List.length_ofFn]; omega))
    rw [List.forall_mem_ofFn_iff]
    exact fun k => hbits ⟨j, k⟩
  have hr := bounded_nat_list_encode_length_le (List.range n) n (by simp)
    (fun _ h => List.mem_range.mp h)
  rw [PolyRaw.length_encode_prod]
  have hn : 1 ≤ n := Nat.succ_pos _
  have hn₂ := Nat.le_mul_of_pos_right n hn
  have hn₃ := Nat.le_mul_of_pos_right (n * n) hn
  change 2 * (bitEncode (List.range n)).length + 1 + _ ≤ 26 * n ^ 3
  nlinarith

/-- **JOB-SHOP SCHEDULING belongs to NP with `m = 3` processors when all tasks have the same
length.** A yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem threeProcessorEqualLengthJobShop_mem_NP :
    threeProcessorEqualLengthJobShopDec ∈ Cslib.Complexity.NP := by
  have hc := polyCanonical_nat
  have hd := polyDecodable_nat
  have hct := polyCanonical_list (polyCanonical_list (polyCanonical_prod hc hc))
  have hdt := polyDecodable_list (polyDecodable_list (polyDecodable_prod hd hd))
  refine mem_NP_of_polyRaw (P := fun i => RestrictedWellFormed i ∧ JobShopSchedulingFeasible i)
    (polyCanonical_prod hc (polyCanonical_prod hct hc))
    (polyDecodable_prod hd (polyDecodable_prod hdt hd))
    (polyCanonical_prod (polyCanonical_list hc) hct)
    (polyDecodable_prod (polyDecodable_list hd) hdt) ?_ polyVerify ?_
    (Polynomial.C 26 * (Polynomial.X + 1) ^ 3) ?_
  · intro x
    cases hx : bitDecode (α := JobShopSchedulingInstance) x <;>
      simp [threeProcessorEqualLengthJobShopDec, hx]
  · rintro i ⟨ns, w⟩ h
    obtain ⟨hm, hdeadline, hcover, hv⟩ := (verify_iff i ns w).mp h
    exact sound hm hdeadline hcover hv
  · rintro i ⟨hw, hf⟩
    obtain ⟨v, hv⟩ := complete hw hf
    obtain ⟨ns, hcover, hlen⟩ := shortWitness hw.1 hv
    refine ⟨(ns, table i v), ?_, by simpa using hlen⟩
    rw [verify_iff, times_table]
    exact ⟨hw.2.1, hw.1.2.2.2.2, hcover, hv⟩

-- The key of a task, unfolded, for use outside this module.
@[nolint docBlame]
public theorem key_eq {i : JobShopSchedulingInstance} (t : Task i) :
    key t = delimit (encodeNat t.1) ++ encodeNat t.2 := by
  unfold key
  rfl

-- The covering condition, unfolded, for use outside this module.
@[nolint docBlame]
public theorem Covers_iff (ns : List ℕ) (i : JobShopSchedulingInstance) :
    Covers ns i ↔ (∀ n ∈ ns, n = 0 ∨ ∃ k ∈ ns, k + 1 = n) ∧ i.2.1.length ∈ ns ∧
      ∀ row ∈ i.2.1, 0 < row.length ∧ row.length ∈ ns := Iff.rfl

end MetaMathlibExt.Complexity.NPComplete.ThreeProcessorEqualLengthJobShop
