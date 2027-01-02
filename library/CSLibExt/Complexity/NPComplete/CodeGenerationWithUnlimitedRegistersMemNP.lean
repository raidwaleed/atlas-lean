/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegistersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Code generation with unlimited registers belongs to NP

The certificate lists non-leaves in order of first computation, with a marker `n` after
an operation if its left operand is needed again. The marker pays for copying that operand
before the operation. The certificate never lists isolated vertices or register addresses.

To bound its cost even for a program with recomputations, count the registers holding each
previously seen value still needed by a first computation, minus one per such value. This
balance can be negative: a missing value has to be recomputed. A first computation spends
one unit of balance if it consumes a value still needed, and any other step adds at most one.

* `wellFormed` recovers acyclicity from the order of the rows. `realise` constructs a program
  from a schedule, keeping one register available for each live input of its remaining rows.
* `extract` reads a run backwards, carrying the set of vertices seen before the current step.
  In the base case every vertex has been seen, since the roots have and this set is closed
  under taking operands. Each first computation contributes at most two rows.
* `polyRaw_check` proves that testing `Check` on a decoded instance and schedule is raw
  polynomial-time. The test at each row reads the rest of the schedule (`rows_iff`), so it can
  look ahead for later uses. `mem_NP_of_polyRaw` then derives membership in NP from `sound`,
  `complete` and the bound `length_encode_le` on the schedule that `complete` builds.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegisters

private abbrev Inst := CodeGenerationWithUnlimitedRegistersInstance
private abbrev Arc := ℕ × ℕ × Bool

variable {i : Inst} {L : List ℕ}

private def Bounded (i : Inst) : Prop := ∀ a ∈ i.2.1, a.1 < i.1 ∧ a.2.1 < i.1

private def Labels (i : Inst) : Prop :=
  ∀ a ∈ i.2.1, ∀ b ∈ i.2.1, a.1 = b.1 → a.2.1 ≠ b.2.1 → a.2.2 ≠ b.2.2

private def Need (i : Inst) (L : List ℕ) (x : ℕ) : Prop :=
  ∃ a ∈ i.2.1, a.1 ∈ L ∧ a.2.1 = x

private def Row (i : Inst) (v : ℕ) (t : List ℕ) : Prop :=
  v = i.1 ∨ v < i.1 ∧ v ∉ t ∧
    (∃ a ∈ i.2.1, a.1 = v ∧ a.2.2 = true) ∧
    (∃ a ∈ i.2.1, a.1 = v ∧ a.2.2 = false) ∧
    ∀ a ∈ i.2.1, a.1 = v → a.2.1 ≠ v ∧ a.2.1 ∉ t ∧
      (a.2.2 = true → Need i t a.2.1 → t.head? = some i.1)

private def Rows {α : Type} (P : α → List α → Prop) : List α → Prop
  | [] => True
  | a :: t => P a t ∧ Rows P t

private def Check (i : Inst) (L : List ℕ) : Prop :=
  0 < i.2.2 ∧ Bounded i ∧ Labels i ∧
    (i.2.1.map fun a => (a.1, a.2.1)).Nodup ∧
    (∀ a ∈ i.2.1, a.1 ∈ L) ∧ Rows (Row i) L ∧ L.length ≤ i.2.2

private theorem sameChild (h : Labels i) {a b : Arc} (ha : a ∈ i.2.1) (hb : b ∈ i.2.1)
    (hv : a.1 = b.1) (hs : a.2.2 = b.2.2) : a.2.1 = b.2.1 :=
  by_contra fun hn => h a ha b hb hv hn hs

private theorem children {u w v : Fin i.1} (h : Labels i)
    (hu : (v.val, u.val, true) ∈ i.2.1) (hw : (v.val, w.val, false) ∈ i.2.1)
    {x : Fin i.1} (hx : (Graph i).Adj v x) : x = u ∨ x = w := by
  obtain ⟨b, hb⟩ := hx
  cases b with
  | true => exact Or.inl (Fin.ext (sameChild h hb hu rfl rfl))
  | false => exact Or.inr (Fin.ext (sameChild h hb hw rfl rfl))

private theorem operands (hb : Bounded i) {v : Fin i.1} {t : List ℕ}
    (h : Row i v.val t) :
    ∃ u w : Fin i.1, (v.val, u.val, true) ∈ i.2.1 ∧ (v.val, w.val, false) ∈ i.2.1 := by
  obtain ⟨_, _, ⟨a, ha, va, sa⟩, ⟨b, hb', vb, sb⟩, _⟩ := h.resolve_left v.isLt.ne
  refine ⟨⟨a.2.1, (hb _ ha).2⟩, ⟨b.2.1, (hb _ hb').2⟩, ?_, ?_⟩
  · rw [← va, ← sa]
    exact ha
  · rw [← vb, ← sb]
    exact hb'

private theorem rowOfMem {v : ℕ} (h : Rows (Row i) L) (hv : v ∈ L) :
    ∃ t, Row i v t := by
  induction L with
  | nil => simp at hv
  | cons y t ih =>
    rw [Rows] at h
    rcases List.mem_cons.mp hv with rfl | hm
    · exact ⟨_, h.1⟩
    · exact ih h.2 hm

private theorem ordered {a : Arc} (ha : a ∈ i.2.1) (hb : Bounded i)
    (h : Rows (Row i) L) (hv : a.1 ∈ L) (hu : a.2.1 ∈ L) :
    L.idxOf a.2.1 < L.idxOf a.1 := by
  induction L with
  | nil => simp at hv
  | cons y t ih =>
    rw [Rows] at h
    have hy : y ≠ a.1 := by
      rintro rfl
      have hc := (h.1.resolve_left (hb a ha).1.ne).2.2.2.2 a ha rfl
      exact (List.not_mem_cons_of_ne_of_not_mem hc.1 hc.2.1) hu
    rw [List.idxOf_cons_ne _ hy]
    by_cases he : y = a.2.1
    · simp [he]
    rw [List.idxOf_cons_ne _ he]
    exact Nat.succ_lt_succ (ih h.2 ((List.mem_cons.mp hv).resolve_left hy.symm)
      ((List.mem_cons.mp hu).resolve_left (Ne.symm he)))

private theorem wellFormed (h : Check i L) : WellFormed i := by
  obtain ⟨hp, hb, hl, hd, hc, hr, _⟩ := h
  refine ⟨hd, hb, ?_, ?_, hl, hp⟩
  · let rank (v : Fin i.1) := if v.val ∈ L then L.idxOf v.val + 1 else 0
    have dec {v u : Fin i.1} (ha : (Graph i).Adj v u) : rank u < rank v := by
      obtain ⟨b, hmem⟩ := ha
      have hv : v.val ∈ L := hc _ hmem
      simp only [rank, ite_eq_left hv]
      split
      · exact Nat.succ_lt_succ (ordered hmem hb hr hv ‹_›)
      · exact Nat.zero_lt_succ _
    have path {v u : Fin i.1} (ha : Relation.TransGen (Graph i).Adj v u) : rank u < rank v := by
      induction ha with
      | single h₁ => exact dec h₁
      | tail _ h₁ ih => exact (dec h₁).trans ih
    exact fun v hh => (lt_irrefl _ (path hh))
  · intro v
    by_cases hv : v.val ∈ L
    · obtain ⟨_, hrow⟩ := rowOfMem hr hv
      obtain ⟨u, w, hu, hw⟩ := operands hb hrow
      have sub : {x | (Graph i).Adj v x} ⊆ ({u, w} : Set (Fin i.1)) :=
        fun _ hx => children hl hu hw hx
      exact (Set.ncard_le_ncard sub).trans (by simpa using Set.ncard_insert_le u {w})
    · have he : {x | (Graph i).Adj v x} = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨b, ha⟩
        exact hv (hc _ ha)
      simp [he]

/-! ### Realising an accepted schedule -/

private def Held {n : ℕ} (s : Registers n) (v : Fin n) : Prop := ∃ r, s r = some v

private def FiniteRegs {n : ℕ} (s : Registers n) : Prop :=
  ∀ v, {r | s r = some v}.Finite

private theorem finiteUpdate {n : ℕ} {s : Registers n} (h : FiniteRegs s) (a : ℕ)
    (z : Option (Fin n)) : FiniteRegs (Function.update s a z) := by
  intro v
  refine ((h v).insert a).subset fun r hr => ?_
  by_cases he : r = a
  · exact Or.inl he
  · exact Or.inr (by simpa [Function.update_of_ne he] using hr)

private def Realises (i : Inst) (s : Registers i.1) (k : ℕ) (L : List ℕ) : Prop :=
  ∃ p : List Instruction, p.length ≤ k ∧ ∃ f : Fin (p.length + 1) → Registers i.1,
    f 0 = s ∧ (∀ j : Fin p.length, Step i (f j.castSucc) p[j] (f j.succ)) ∧
    ∀ v : Fin i.1, v.val ∈ L → ∃ j r, f j r = some v

private theorem prepend {s t : Registers i.1} {k : ℕ} {ins : Instruction} {M : List ℕ}
    (hs : Step i s ins t) (h : Realises i t k L)
    (hm : ∀ v : Fin i.1, v.val ∈ M → v.val ∈ L ∨ ∃ r, t r = some v) :
    Realises i s (k + 1) M := by
  obtain ⟨p, hp, f, rfl, hf, hc⟩ := h
  let g : Fin (p.length + 1 + 1) → Registers i.1 := Fin.cons s f
  refine ⟨ins :: p, Nat.succ_le_succ hp, g, ?_, ?_, ?_⟩
  · simp [g]
  · intro j
    cases j using Fin.cases with
    | zero => simpa [g] using hs
    | succ j => simpa [g, Fin.castSucc_succ] using hf j
  · intro v hv
    rcases hm v hv with hv' | ⟨r, hr⟩
    · obtain ⟨j, r, hj⟩ := hc v hv'
      exact ⟨j.succ, r, by simpa [g] using hj⟩
    · exact ⟨(0 : Fin (p.length + 1)).succ, r, by simpa [g] using hr⟩

private theorem need_cons {x v : ℕ} (h : Need i L x) : Need i (v :: L) x := by
  obtain ⟨a, ha, hv, he⟩ := h
  exact ⟨a, ha, List.mem_cons_of_mem _ hv, he⟩

-- A leading marker pays for the preceding operation's copy, not for the suffix itself.
private def budget (i : Inst) (L : List ℕ) : ℕ :=
  if L.head? = some i.1 then L.length - 1 else L.length

private theorem realise (hb : Bounded i) (hr : Rows (Row i) L)
    {s : Registers i.1} (hs : FiniteRegs s)
    (h : ∀ x : Fin i.1, x.val ∉ L → Need i L x.val → Held s x) :
    Realises i s (budget i L) L := by
  induction L generalizing s with
  | nil => exact ⟨[], Nat.zero_le _, fun _ => s, rfl, fun j => Fin.elim0 j, by simp⟩
  | cons y t ih =>
    rw [Rows] at hr
    by_cases hy : y = i.1
    · subst y
      have hh (x : Fin i.1) (hx : x.val ∉ t) (hn : Need i t x.val) : Held s x :=
        h x (List.not_mem_cons_of_ne_of_not_mem x.isLt.ne hx) (need_cons hn)
      obtain ⟨p, hp, f, hf, hst, hc⟩ := ih hr.2 hs hh
      refine ⟨p, ?_, f, hf, hst, fun v hv => hc v ((List.mem_cons.mp hv).resolve_left v.isLt.ne)⟩
      simp only [budget, List.head?_cons, List.length_cons, ↓reduceIte, Nat.add_sub_cancel]
      exact hp.trans (by unfold budget; split <;> omega)
    let v : Fin i.1 := ⟨y, (hr.1.resolve_left hy).1⟩
    obtain ⟨u, w, hu, hw⟩ := operands (v := v) hb hr.1
    have row := (hr.1.resolve_left hy).2.2.2.2
    have avail (x : Fin i.1) (b : Bool) (ha : (y, x.val, b) ∈ i.2.1) : Held s x := by
      have he := row _ ha rfl
      exact h x (List.not_mem_cons_of_ne_of_not_mem he.1 he.2.1)
        ⟨_, ha, List.mem_cons_self, rfl⟩
    obtain ⟨a, ha⟩ := avail u true hu
    obtain ⟨b, hb'⟩ := avail w false hw
    have finish {z : Registers i.1} (hz : FiniteRegs z) (c : ℕ)
        (hcu : z c = some u) (hbw : z b = some w)
        (hkeep : ∀ x : Fin i.1, x.val ∉ t → x ≠ v → Need i t x.val →
          ∃ r, r ≠ c ∧ z r = some x) : Realises i z (budget i t + 1) (y :: t) := by
      let z' := Function.update z c (some v)
      have hcv : z' c = some v := Function.update_self ..
      have hh (x : Fin i.1) (hx : x.val ∉ t) (hn : Need i t x.val) : Held z' x := by
        by_cases he : x = v
        · exact ⟨c, he.symm ▸ hcv⟩
        obtain ⟨r, hrc, hrz⟩ := hkeep x hx he hn
        exact ⟨r, by simpa [z', Function.update_of_ne hrc] using hrz⟩
      have step : Step i z (.op c b) z' := ⟨v, u, w, hcu, hbw, hu, hw, rfl⟩
      apply prepend step (ih hr.2 (finiteUpdate hz c (some v)) hh)
      intro x hx
      rcases List.mem_cons.mp hx with he | hm
      · exact Or.inr ⟨c, (show v = x from Fin.ext he.symm) ▸ hcv⟩
      · exact Or.inl hm
    have prev (x : Fin i.1) (hx : x.val ∉ t) (he : x ≠ v) (hn : Need i t x.val) :
        Held s x := h x (List.not_mem_cons_of_ne_of_not_mem (fun e => he (Fin.ext e)) hx)
          (need_cons hn)
    have lift {k} (hk : k ≤ t.length + 1) (hk' : Realises i s k (y :: t)) :
        Realises i s (budget i (y :: t)) (y :: t) := by
      obtain ⟨p, hp, hh⟩ := hk'
      exact ⟨p, by simpa [budget, hy] using hp.trans hk, hh⟩
    by_cases hn : Need i t u.val
    · obtain ⟨c, hc⟩ := (Set.finite_iUnion hs).exists_notMem
      have fresh {r : ℕ} {x : Fin i.1} (he : s r = some x) : r ≠ c := by
        rintro rfl
        exact hc (Set.mem_iUnion.mpr ⟨x, he⟩)
      let z := Function.update s c (s a)
      have copy : Step i s (.copy c a) z := rfl
      have hc' : z c = some u := by simp [z, ha]
      have hb'' : z b = some w := by simpa [z, Function.update_of_ne (fresh hb')] using hb'
      have marker : t.head? = some i.1 := (row _ hu rfl).2.2 rfl hn
      have ht : 0 < t.length := List.length_pos_iff.mpr (by rintro rfl; simp at marker)
      refine lift (k := budget i t + 1 + 1) (by rw [budget, ite_eq_left marker]; omega)
        (prepend copy (finish (finiteUpdate hs c (s a)) c hc' hb'' ?_) (fun _ hm => .inl hm))
      intro x hx he hneed
      obtain ⟨r, hr⟩ := prev x hx he hneed
      exact ⟨r, fresh hr, by simpa [z, Function.update_of_ne (fresh hr)] using hr⟩
    · refine lift (k := budget i t + 1) (by unfold budget; split <;> omega)
        (finish hs a ha hb' ?_)
      intro x hx he hneed
      obtain ⟨r, hr⟩ := prev x hx he hneed
      refine ⟨r, ?_, hr⟩
      rintro rfl
      exact hn ((Option.some.inj (hr.symm.trans ha)) ▸ hneed)

private theorem sound (h : Check i L) :
    WellFormed i ∧ CodeGenerationWithUnlimitedRegistersFeasible i := by
  classical
  refine ⟨wellFormed h, ?_⟩
  obtain ⟨_, hb, _, _, hc, hr, hk⟩ := h
  let s : Registers i.1 := fun r => if h : r < i.1 then
    if IsLeaf i ⟨r, h⟩ then some ⟨r, h⟩ else none else none
  have hs (r : ℕ) (x : Fin i.1) : s r = some x ↔ r = x.val ∧ IsLeaf i x := by
    constructor
    · unfold s
      split_ifs with h₁ h₂
      · intro he
        cases Option.some.inj he
        exact ⟨rfl, h₂⟩
      all_goals simp
    · rintro ⟨rfl, hl⟩
      simp [s, x.isLt, hl]
  have hf : FiniteRegs s := fun v => (Set.finite_singleton v.val).subset fun r he =>
    ((hs r v).mp he).1
  have leaf (x : Fin i.1) (hx : x.val ∉ L) : IsLeaf i x := by
    rintro w ⟨b, ha⟩
    exact hx (hc _ ha)
  obtain ⟨p, hp, f, he, hst, hall⟩ := realise hb hr hf
    (fun x hx _ => ⟨x.val, (hs _ _).mpr ⟨rfl, leaf x hx⟩⟩)
  refine ⟨p, hp.trans (le_trans ?_ hk), f, ?_, ?_, hst, ?_⟩
  · unfold budget
    split <;> omega
  · rw [he]
    exact fun r x hr => ((hs r x).mp hr).2
  · rw [he]
    exact fun x hx => ⟨x.val, (hs _ _).mpr ⟨rfl, hx⟩, fun r hr => ((hs r x).mp hr).1⟩
  · intro x _
    by_cases hx : x.val ∈ L
    · exact hall x hx
    · exact ⟨0, x.val, by rw [he]; exact (hs _ _).mpr ⟨rfl, leaf x hx⟩⟩

/-! ### Accounting for copies and recomputations -/

open Classical in
private noncomputable def credit (i : Inst) (s : Registers i.1) (L : List ℕ) (x : Fin i.1) : ℤ :=
  if x.val ∉ L ∧ Need i L x.val then ({r | s r = some x}.ncard : ℤ) - 1 else 0

private noncomputable def balance (i : Inst) (s : Registers i.1) (L : List ℕ) : ℤ :=
  ∑ x, credit i s L x

private theorem balance_update {s : Registers i.1} (hs : FiniteRegs s) (a : ℕ)
    (z : Option (Fin i.1)) : balance i (Function.update s a z) L ≤ balance i s L + 1 := by
  classical
  have bound (x : Fin i.1) : credit i (Function.update s a z) L x ≤
      credit i s L x + if z = some x then 1 else 0 := by
    unfold credit
    split
    · by_cases hx : z = some x
      · have sub : {r | Function.update s a z r = some x} ⊆ insert a {r | s r = some x} := by
          intro r hr
          by_cases he : r = a
          · exact Or.inl he
          · exact Or.inr (by simpa [Function.update_of_ne he] using hr)
        have hc := (Set.ncard_le_ncard sub ((hs x).insert a)).trans (Set.ncard_insert_le _ _)
        rw [ite_eq_left hx]
        omega
      · have sub : {r | Function.update s a z r = some x} ⊆ {r | s r = some x} := by
          intro r hr
          by_cases he : r = a
          · simp [he, hx] at hr
          · simpa [Function.update_of_ne he] using hr
        have hc := Set.ncard_le_ncard sub (hs x)
        rw [ite_eq_right hx]
        omega
    · split <;> omega
  apply (Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)).trans
  rw [Finset.sum_add_distrib]
  cases z <;> simp [balance]

open Classical in
private noncomputable def marked (i : Inst) (u : Fin i.1) (t : List ℕ) : List ℕ :=
  if Need i t u.val then i.1 :: t else t

private theorem mem_marked {u x : Fin i.1} : x.val ∈ marked i u L ↔ x.val ∈ L := by
  unfold marked
  split <;> simp [x.isLt.ne]

private theorem need_marked (hb : Bounded i) {u : Fin i.1} {x : ℕ} :
    Need i (marked i u L) x ↔ Need i L x := by
  unfold Need
  refine exists_congr fun a => and_congr_right fun ha => ?_
  exact and_congr (mem_marked (x := ⟨a.1, (hb a ha).1⟩)) Iff.rfl

private theorem balance_op {s : Registers i.1} (hs : FiniteRegs s) (hb : Bounded i)
    {a : ℕ} {u v : Fin i.1} (hu : s a = some u) (hv : ¬ Held s v)
    (hchild : ∀ x, (Graph i).Adj v x → Held s x)
    (hut : u.val ∉ L) :
    balance i (Function.update s a (some v)) L + ((marked i u L).length : ℤ) ≤
      balance i s (v.val :: marked i u L) + L.length := by
  classical
  let d : ℤ := if Need i L u.val then 1 else 0
  let M := v.val :: marked i u L
  let z := Function.update s a (some v)
  have ne : u ≠ v := fun e => hv ⟨a, e ▸ hu⟩
  have bound (x : Fin i.1) :
      credit i z L x + (if x = u then d else 0) ≤ credit i s M x := by
    by_cases he : x = v
    · subst x
      have sub : {r | z r = some v} ⊆ ({a} : Set ℕ) := by
        intro r hr
        by_contra hne
        exact hv ⟨r, by simpa [z, Function.update_of_ne (show r ≠ a from hne)] using hr⟩
      have hc := Set.ncard_le_ncard sub
      rw [Set.ncard_singleton] at hc
      simp only [credit, M, List.mem_cons, true_or, not_true_eq_false, false_and,
        ↓reduceIte, ite_eq_right ne.symm, add_zero]
      split <;> omega
    have hm : x.val ∉ M ↔ x.val ∉ L := by
      simp [M, mem_marked, show x.val ≠ v.val from fun e => he (Fin.ext e)]
    have hn : Need i M x.val ↔ (Graph i).Adj v x ∨ Need i L x.val := by
      rw [← need_marked (L := L) (u := u) hb]
      constructor
      · rintro ⟨⟨p, q, b⟩, ha, hmem, hq⟩
        change q = x.val at hq
        subst q
        rcases List.mem_cons.mp hmem with hp | hp
        · change p = v.val at hp
          subst p
          exact Or.inl ⟨b, ha⟩
        · exact Or.inr ⟨_, ha, hp, rfl⟩
      · rintro (⟨b, ha⟩ | h)
        · exact ⟨_, ha, List.mem_cons_self, rfl⟩
        · exact need_cons h
    have sub : {r | z r = some x} ⊆ {r | s r = some x} := by
      intro r hr
      by_cases h : r = a
      · simp [z, h, Ne.symm he] at hr
      · simpa [z, Function.update_of_ne h] using hr
    have hc := Set.ncard_le_ncard sub (hs x)
    have hpos (h : (Graph i).Adj v x) : 0 < {r | s r = some x}.ncard :=
      (Set.ncard_pos (hs x)).mpr (hchild x h)
    have loss (h : x = u) : {r | z r = some x}.ncard + 1 ≤ {r | s r = some x}.ncard := by
      subst x
      have hn' : a ∉ {r | z r = some u} := by simp [z, ne.symm]
      rw [← Set.ncard_insert_of_notMem hn' (finiteUpdate hs a (some v) u)]
      exact Set.ncard_le_ncard (Set.insert_subset (show a ∈ {r | s r = some u} from hu) sub) (hs u)
    simp only [credit, hm, hn, d]
    by_cases hxu : x = u
    · subst x
      have := loss rfl
      split_ifs <;> grind
    · rw [ite_eq_right hxu, add_zero]
      split_ifs <;> grind
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => bound x)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hsum
  have hlen : ((marked i u L).length : ℤ) = L.length + d := by
    unfold marked d
    split <;> simp
  rw [hlen]
  change balance i z L + d ≤ balance i s M at hsum
  change balance i z L + _ ≤ balance i s M + _
  omega

/-! ### Reading the first computations out of an arbitrary run -/

private def ClosedUnderOperands (i : Inst) (S : Set (Fin i.1)) : Prop :=
  ∀ v ∈ S, ∀ x, (Graph i).Adj v x → x ∈ S

private def Schedule (i : Inst) (S : Set (Fin i.1)) (s : Registers i.1) (k : ℕ) : Prop :=
  ∃ L : List ℕ, Rows (Row i) L ∧ (∀ v : Fin i.1, v.val ∈ L ↔ v ∉ S) ∧
    L.length ≤ 2 * Sᶜ.ncard ∧ (L.length : ℤ) ≤ k + balance i s L

private theorem skip {S : Set (Fin i.1)} {s : Registers i.1} {a : ℕ} {z : Option (Fin i.1)}
    {k : ℕ} (hs : FiniteRegs s) (h : Schedule i S (Function.update s a z) k) :
    Schedule i S s (k + 1) := by
  obtain ⟨t, hr, hm, hl, hk⟩ := h
  refine ⟨t, hr, hm, hl, ?_⟩
  have := balance_update (i := i) (L := t) hs a z
  omega

private theorem firstOp {S : Set (Fin i.1)} {s : Registers i.1} {a : ℕ} {u v w : Fin i.1}
    {k : ℕ} (hs : FiniteRegs s) (hb : Bounded i) (hl : Labels i)
    (hseen : ∀ x, Held s x → x ∈ S) (hv : v ∉ S) (ha : s a = some u)
    (hu : (v.val, u.val, true) ∈ i.2.1) (hw : (v.val, w.val, false) ∈ i.2.1)
    (hchild : ∀ x, (Graph i).Adj v x → Held s x)
    (h : Schedule i (insert v S) (Function.update s a (some v)) k) :
    Schedule i S s (k + 1) := by
  classical
  obtain ⟨t, hr, hm, hl', hk⟩ := h
  have notmem (x : Fin i.1) (hx : x ∈ S) : x.val ∉ t :=
    fun ht => (hm x).mp ht (Set.mem_insert_of_mem _ hx)
  have hu' := notmem u (hseen _ ⟨a, ha⟩)
  refine ⟨v.val :: marked i u t, ?_, ?_, ?_, ?_⟩
  · rw [Rows]
    refine ⟨Or.inr ⟨v.isLt, ?_, ⟨_, hu, rfl, rfl⟩, ⟨_, hw, rfl, rfl⟩, ?_⟩, ?_⟩
    · rw [mem_marked, hm]
      simp
    · rintro ⟨p, q, b⟩ hmem he
      change p = v.val at he
      subst p
      let x : Fin i.1 := ⟨q, (hb _ hmem).2⟩
      have hx := hseen x (hchild x ⟨b, hmem⟩)
      refine ⟨fun e => hv ((show x = v from Fin.ext e) ▸ hx),
        fun ht => notmem x hx (mem_marked.mp ht), ?_⟩
      intro he' hn
      have heq : q = u.val := sameChild hl hmem hu rfl he'
      have hn' : Need i t u.val := heq ▸ (need_marked hb).mp hn
      simp [marked, hn']
    · unfold marked
      split
      · exact ⟨Or.inl rfl, hr⟩
      · exact hr
  · intro x
    rw [List.mem_cons, mem_marked, hm, Set.mem_insert_iff, Fin.val_inj]
    grind
  · have eq : Sᶜ = insert v (insert v S)ᶜ := by ext x; simp; grind
    have hcard : Sᶜ.ncard = (insert v S)ᶜ.ncard + 1 := by
      rw [eq, Set.ncard_insert_of_notMem (by simp)]
    unfold marked
    split <;> simp only [List.length_cons] <;> omega
  · have hbal := balance_op (L := t) hs hb ha (fun he => hv (hseen v he)) hchild hu'
    rw [List.length_cons]
    omega

private theorem extract (hw : WellFormed i) (p : List Instruction)
    (s : Fin (p.length + 1) → Registers i.1) (S : Set (Fin i.1))
    (hs : FiniteRegs (s 0)) (hseen : ∀ x, Held (s 0) x → x ∈ S)
    (hc : ClosedUnderOperands i S)
    (hst : ∀ j : Fin p.length, Step i (s j.castSucc) p[j] (s j.succ))
    (hall : ∀ v, (∀ w, ¬ (Graph i).Adj w v) → v ∈ S ∨ ∃ j, Held (s j) v) :
    Schedule i S (s 0) p.length := by
  classical
  induction p generalizing S with
  | nil =>
    have hi : Std.Irrefl (Relation.TransGen (Graph i).Adj) := ⟨hw.2.2.1⟩
    have wf := Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen (Graph i).Adj)
    have all (v : Fin i.1) : v ∈ S := by
      induction v using wf.induction with
      | h v ih =>
        by_cases h : ∀ w, ¬ (Graph i).Adj w v
        · rcases hall v h with hm | ⟨j, hj⟩
          · exact hm
          · have hj0 : j = 0 := by
              apply Fin.ext
              have hlt : j.val < 1 := j.isLt
              exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hlt)
            exact hseen v (hj0 ▸ hj)
        push Not at h
        obtain ⟨w, h⟩ := h
        exact hc w (ih w (.single h)) v h
    refine ⟨[], trivial, by simp [all], Nat.zero_le _, ?_⟩
    simp [balance, credit, Need]
  | cons ins p ih =>
    let t : Fin (p.length + 1) → Registers i.1 := fun j => s j.succ
    have step : Step i (s 0) ins (t 0) := hst 0
    have next (S' : Set (Fin i.1)) (hsub : S ⊆ S') (hc' : ClosedUnderOperands i S')
        (a : ℕ) (z : Option (Fin i.1)) (he : t 0 = Function.update (s 0) a z)
        (hz : ∀ x, z = some x → x ∈ S') : Schedule i S' (Function.update (s 0) a z) p.length := by
      rw [← he]
      refine ih t S' (he.symm ▸ finiteUpdate hs a z) ?_ hc' ?_ ?_
      · rintro x ⟨r, hr⟩
        rw [he] at hr
        by_cases h : r = a
        · exact hz x (by simpa [h] using hr)
        · exact hsub (hseen x ⟨r, by simpa [Function.update_of_ne h] using hr⟩)
      · intro j
        exact hst j.succ
      · intro v hv
        rcases hall v hv with hm | ⟨j, hj⟩
        · exact Or.inl (hsub hm)
        cases j using Fin.cases with
        | zero => exact Or.inl (hsub (hseen _ hj))
        | succ j => exact Or.inr ⟨j, hj⟩
    cases ins with
    | copy a b =>
      exact skip hs (next S (Set.Subset.refl _) hc a (s 0 b) step
        (fun x hx => hseen x ⟨b, hx⟩))
    | op a b =>
      obtain ⟨v, u, w, ha, hb, hu, hw', he⟩ := step
      by_cases hv : v ∈ S
      · exact skip hs (next S (Set.Subset.refl _) hc a (some v) he
          (fun x hx => Option.some.inj hx ▸ hv))
      have child (x : Fin i.1) (hx : (Graph i).Adj v x) : Held (s 0) x := by
        rcases children hw.2.2.2.2.1 hu hw' hx with rfl | rfl
        · exact ⟨a, ha⟩
        · exact ⟨b, hb⟩
      refine firstOp hs hw.2.1 hw.2.2.2.2.1 hseen hv ha hu hw' child
        (next (insert v S) (Set.subset_insert _ _) ?_ a (some v) he ?_)
      · rintro y (rfl | hy) x hx
        · exact Or.inr (hseen _ (child x hx))
        · exact Or.inr (hc y hy x hx)
      · exact fun x hx => Or.inl (Option.some.inj hx).symm

private theorem complete (hw : WellFormed i) (hf : CodeGenerationWithUnlimitedRegistersFeasible i) :
    ∃ L, Check i L ∧ L.length ≤ 2 * i.2.1.length := by
  classical
  obtain ⟨p, hp, s, hinit, huniq, hst, hall⟩ := hf
  let S := {x | IsLeaf i x}
  have one {x : Fin i.1} (hx : x ∈ S) : ∃ r, {a | s 0 a = some x} = {r} := by
    obtain ⟨r, hr, hu⟩ := huniq x hx
    exact ⟨r, Set.ext fun a => ⟨fun h => hu a h, fun h => (show a = r from h).symm ▸ hr⟩⟩
  have hfin : FiniteRegs (s 0) := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨r, hr⟩ := one hx
      rw [hr]
      exact Set.finite_singleton _
    · have he : {a | s 0 a = some x} = ∅ := Set.eq_empty_of_forall_notMem fun a h =>
        hx (hinit a x h)
      rw [he]
      exact Set.finite_empty
  obtain ⟨L, hr, hm, hl, hk⟩ := extract hw p s S hfin
    (fun x ⟨a, ha⟩ => hinit a x ha) (fun _ hv x hx => (hv x hx).elim) hst
    (fun v hv => Or.inr (hall v hv))
  have bal : balance i (s 0) L = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    unfold credit
    split
    · rename_i h
      obtain ⟨r, he⟩ := one (not_not.mp (mt (hm x).mpr h.1))
      simp [he]
    · rfl
  have sub : Fin.val '' Sᶜ ⊆ (↑(i.2.1.map Prod.fst).toFinset : Set ℕ) := by
    rintro _ ⟨v, hv, rfl⟩
    change ¬ IsLeaf i v at hv
    unfold IsLeaf at hv
    push Not at hv
    obtain ⟨u, b, ha⟩ := hv
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, ha, rfl⟩)
  have bound := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  rw [Set.ncard_image_of_injective _ Fin.val_injective, Set.ncard_coe_finset] at bound
  have hlen := bound.trans (List.toFinset_card_le _)
  rw [List.length_map] at hlen
  obtain ⟨hd, hb, _, _, hlabel, hpos⟩ := hw
  refine ⟨L, ⟨hpos, hb, hlabel, hd, ?_, hr, by omega⟩, by omega⟩
  intro a ha
  apply (hm ⟨a.1, (hb a ha).1⟩).mpr
  exact fun hx => hx ⟨a.2.1, (hb a ha).2⟩ ⟨a.2.2, ha⟩

/-! ### The polynomial-time check -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_bool polyDecodable_prod polyDecodable_list)

/-- `Rows P l` holds exactly when `P a t` holds at every position of `l`, where `a` is the entry
there and `t` is the list of the entries after it. -/
private theorem rows_iff {α : Type} {P : α → List α → Prop} (l : List α) :
    Rows P l ↔ ∀ r ∈ l.zipIdx, P r.1 (l.drop (r.2 + 1)) := by
  induction l with
  | nil => simp [Rows]
  | cons a t ih =>
    rw [Rows, ih, List.zipIdx_cons', List.forall_mem_cons, List.forall_mem_map]
    rfl

attribute [local fun_prop] PolyRaw.le in
open Classical in
/-- The test of `Check` on a pair of an instance and a schedule is raw polynomial-time. -/
private theorem polyRaw_check : PolyRaw fun z : Inst × List ℕ => decide (Check z.1 z.2) := by
  have imp (p q : Prop) [Decidable p] [Decidable q] :
      decide (p → q) = (!decide p || decide q) := by by_cases p <;> simp [*]
  have head (t : List ℕ) (n : ℕ) : t.head? = some n ↔ n ∈ t.take 1 := by
    cases t <;> simp [eq_comm]
  simp only [Check, Bounded, Labels, rows_iff, Row, Need, head, ne_eq, ← List.dedup_eq_self,
    List.decide_forall_mem, List.decide_exists_mem, imp, Bool.decide_and, Bool.decide_or,
    decide_not]
  fun_prop

/-- If a schedule `L` satisfies `Check i L` and has at most twice as many rows as the instance `i`
has arcs, then its encoding has length at most `2 * N * (2 * N + 1)`, where `N` is the length of
the encoding of `i`. -/
private theorem length_encode_le (h : Check i L) (hl : L.length ≤ 2 * i.2.1.length) :
    (bitEncode L).length ≤ 2 * (bitEncode i).length * (2 * (bitEncode i).length + 1) := by
  have he := (PolyRaw.length_le_encode_list i.2.1).trans
    ((PolyRaw.length_encode_fst_le i.2).trans (PolyRaw.length_encode_snd_le i))
  refine (PolyRaw.length_encode_list_le L (bitEncode i).length fun v hv => ?_).trans
    (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨t, ht⟩ := rowOfMem h.2.2.2.2.2.1 hv
  exact (PolyRaw.length_encode_nat_mono (ht.elim (·.le) (·.1.le))).trans
    (PolyRaw.length_encode_fst_le i)

/-! ### Membership in NP -/

/-- **CODE GENERATION WITH UNLIMITED REGISTERS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem codeGenerationWithUnlimitedRegisters_mem_NP :
    codeGenerationWithUnlimitedRegistersDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw
    (polyCanonical_prod hn (polyCanonical_prod (polyCanonical_list (polyCanonical_prod hn
      (polyCanonical_prod hn polyCanonical_bool))) hn))
    (polyDecodable_prod dn (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn
      (polyDecodable_prod dn polyDecodable_bool))) dn))
    (polyCanonical_list hn) (polyDecodable_list dn)
    (P := fun i => WellFormed i ∧ CodeGenerationWithUnlimitedRegistersFeasible i) (fun x => ?_)
    polyRaw_check (fun _ _ h => sound (of_decide_eq_true h))
    (2 * Polynomial.X * (2 * Polynomial.X + 1)) fun i h => ?_
  · cases h : bitDecode (α := Inst) x <;> simp [codeGenerationWithUnlimitedRegistersDec, h]
  · obtain ⟨L, hc, hl⟩ := complete h.1 h.2
    exact ⟨L, decide_eq_true hc, by simpa using length_encode_le hc hl⟩

end MetaMathlibExt.Complexity.NPComplete.CodeGenerationWithUnlimitedRegisters
