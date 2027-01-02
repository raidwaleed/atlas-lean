/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Primrec.List
public import MathlibExt.GroupTheory.PrenexSentenceShared
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.Commutator.Basic
import MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18
import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.FreeGroupLemmas

/-!
# Triangular systems for quantifier-free formulas over free groups

Each literal is represented by equations with an output word. The output can always be
trivial, and it can be nontrivial precisely when the literal holds. Multiplication of
independent outputs represents disjunction. For conjunction take the commutator of one
output with a freely chosen conjugate of the other. Finally, each suffix of a word
gets its own variable, so each multiplication needs an equation of length at most three.

This folklore reduction is formalized here. For the decision problem see G. S. Makanin,
*Equations in a free group*, Math. USSR-Izv. 21 (1983), 483–546. The specific coding below
is not attributed to that paper. This formalization makes no claim of independence or priority.
-/

namespace MathlibExt.GroupTheory

open PrenexSentenceShared
open FreeGroupEquationsDecidableKourovka1Problem18Wanted.Equation (primrec_invRev)

namespace Triangular

variable {G : Type} [Group G]

-- Extract the coordinates with first index `d`.
private def grab {α : Type} (d : ℕ) (x : ℕ → α) (i : ℕ) := x (Nat.pair d i)

-- Merge two assignments, reading the first on row zero and the second on every other row.
private def mix {α : Type} (x x' : ℕ → α) (i : ℕ) :=
  if i.unpair.1 = 0 then x i.unpair.2 else x' i.unpair.2

private theorem grab_zero {α : Type} (x x' : ℕ → α) : grab 0 (mix x x') = x := by
  funext i
  simp [grab, mix]

private theorem grab_one {α : Type} (x x' : ℕ → α) : grab 1 (mix x x') = x' := by
  funext i
  simp [grab, mix]

-- Keep the input coordinates and separate the auxiliary coordinates of the two subformulas.
private def pack (d i : ℕ) : ℕ :=
  if i.unpair.1 = 0 then i else Nat.pair i.unpair.1 (Nat.pair d i.unpair.2)

private theorem primrec_pack (d : ℕ) : Primrec (pack d) :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 0))
    Primrec.id (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec₂.natPair.comp (Primrec.const d) (Primrec.snd.comp Primrec.unpair)))

open scoped commutatorElement

private abbrev Test := List Word × Word

private def Emits (t : Test) (v : ℕ → G) (g : G) : Prop :=
  ∃ a : ℕ → G, (∀ w ∈ t.1, evalWord (mix v a) w = 1) ∧ evalWord (mix v a) t.2 = g

-- A false test can return only one. A true test can return both one and another value.
private def Detects (t : Test) (v : ℕ → G) (P : Prop) : Prop :=
  Emits t v 1 ∧ ((∃ g, Emits t v g ∧ g ≠ 1) ↔ P)

private def relabel (f : ℕ → ℕ) (w : Word) : Word := w.map fun i => (f i.1, i.2)

private def aux (i : ℕ) : Word := [(Nat.pair 1 i, true)]

private def comm (u w : Word) : Word := u ++ w ++ FreeGroup.invRev u ++ FreeGroup.invRev w

private def testLit (l : Bool × Word) : Test :=
  let w := relabel (Nat.pair 0) l.2
  bif l.1 then ([comm (aux 0) w, comm (aux 1) w], comm (aux 0) (aux 1))
  else ([], comm w (aux 0))

-- A product detects disjunction; a commutator with a conjugate detects conjunction.
private def combine (b : Bool) (s t : Test) : Test :=
  let l := relabel (pack 0) s.2
  let r := relabel (pack 1) t.2
  let a := aux (Nat.pair 2 0)
  (s.1.map (relabel (pack 0)) ++ t.1.map (relabel (pack 1)),
    bif b then comm l (a ++ r ++ FreeGroup.invRev a) else l ++ r)

private def gate (b : Bool) (x y a : G) : G :=
  bif b then ⁅x, MulAut.conj a y⁆ else x * y

private def testClause (c : List (Bool × Word)) : Test :=
  c.foldr (fun l t => combine false (testLit l) t) ([], [])

private def testCNF (q : CNF) : Test :=
  q.foldr (fun c t => combine true (testClause c) t) (testLit (true, []))

private theorem primrec_relabel {f : ℕ → ℕ} (hf : Primrec f) : Primrec (relabel f) :=
  Primrec.list_map Primrec.id (Primrec.pair (hf.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).to₂

private theorem primrec_comm : Primrec₂ comm :=
  (Primrec.list_append.comp (Primrec.list_append.comp Primrec.list_append
    (primrec_invRev.comp Primrec.fst)) (primrec_invRev.comp Primrec.snd)).to₂

private theorem primrec_testLit : Primrec testLit := by
  have hw : Primrec fun l : Bool × Word => relabel (Nat.pair 0) l.2 :=
    (primrec_relabel (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)).comp Primrec.snd
  exact Primrec.cond Primrec.fst
    (Primrec.pair (Primrec.list_cons.comp (primrec_comm.comp (Primrec.const (aux 0)) hw)
      (Primrec.list_cons.comp (primrec_comm.comp (Primrec.const (aux 1)) hw)
        (Primrec.const []))) (Primrec.const (comm (aux 0) (aux 1))))
    (Primrec.pair (Primrec.const []) (primrec_comm.comp hw (Primrec.const (aux 0))))

private theorem primrec_combine (b : Bool) : Primrec₂ (combine b) := by
  have hl := primrec_relabel (primrec_pack 0)
  have hr := primrec_relabel (primrec_pack 1)
  have hl' : Primrec fun t : Test × Test => relabel (pack 0) t.1.2 :=
    hl.comp (Primrec.snd.comp Primrec.fst)
  have hr' : Primrec fun t : Test × Test => relabel (pack 1) t.2.2 :=
    hr.comp (Primrec.snd.comp Primrec.snd)
  let a := aux (Nat.pair 2 0)
  exact (Primrec.pair (Primrec.list_append.comp
    (Primrec.list_map (Primrec.fst.comp Primrec.fst) (hl.comp Primrec.snd).to₂)
    (Primrec.list_map (Primrec.fst.comp Primrec.snd) (hr.comp Primrec.snd).to₂))
    (Primrec.cond (Primrec.const b) (primrec_comm.comp hl' (Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const a) hr') (Primrec.const (FreeGroup.invRev a))))
      (Primrec.list_append.comp hl' hr'))).to₂

private theorem primrec_testCNF : Primrec testCNF := by
  have hc : Primrec testClause :=
    Primrec.list_foldr Primrec.id (Primrec.const ([], []))
      ((primrec_combine false).comp (primrec_testLit.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  exact Primrec.list_foldr Primrec.id (Primrec.const (testLit (true, [])))
    ((primrec_combine true).comp (hc.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂

private theorem eval_relabel (v : ℕ → G) (f : ℕ → ℕ) (w : Word) :
    evalWord v (relabel f w) = evalWord (v ∘ f) w := by
  simp only [relabel, evalWord, FreeGroup.lift_mk, List.map_map, Function.comp_def]

private theorem eval_append (v : ℕ → G) (u w : Word) :
    evalWord v (u ++ w) = evalWord v u * evalWord v w := by
  rw [evalWord, ← FreeGroup.mul_mk, map_mul]
  rfl

private theorem eval_inv (v : ℕ → G) (w : Word) :
    evalWord v (FreeGroup.invRev w) = (evalWord v w)⁻¹ := by
  rw [evalWord, ← FreeGroup.inv_mk, map_inv]
  rfl

private theorem eval_comm (v : ℕ → G) (u w : Word) :
    evalWord v (comm u w) = ⁅evalWord v u, evalWord v w⁆ := by
  simp only [comm, eval_append, eval_inv, commutatorElement_def]

private theorem eval_aux (v a : ℕ → G) (i : ℕ) : evalWord (mix v a) (aux i) = a i := by
  simp [evalWord, aux, mix]

private theorem eval_pack (v a : ℕ → G) (d : ℕ) (w : Word) :
    evalWord (mix v a) (relabel (pack d) w) = evalWord (mix v (grab d a)) w := by
  rw [eval_relabel]
  congr 1
  funext i
  by_cases h : i.unpair.1 = 0 <;> simp [pack, mix, grab, h]

private theorem eval_combine (b : Bool) (s t : Test) (v a : ℕ → G) :
    evalWord (mix v a) (combine b s t).2 =
      gate b (evalWord (mix v (grab 0 a)) s.2) (evalWord (mix v (grab 1 a)) t.2)
        (a (Nat.pair 2 0)) := by
  cases b <;> simp only [combine, Bool.cond_true, Bool.cond_false, gate, eval_comm, eval_append,
    eval_inv, eval_aux, eval_pack, MulAut.conj_apply]

private theorem emits_combine (b : Bool) (s t : Test) (v : ℕ → G) (g : G) :
    Emits (combine b s t) v g ↔
      ∃ x y a, Emits s v x ∧ Emits t v y ∧ gate b x y a = g := by
  have h (a : ℕ → G) : (∀ w ∈ (combine b s t).1, evalWord (mix v a) w = 1) ↔
      (∀ w ∈ s.1, evalWord (mix v (grab 0 a)) w = 1) ∧
      (∀ w ∈ t.1, evalWord (mix v (grab 1 a)) w = 1) := by
    simp only [combine, List.forall_mem_append, List.forall_mem_map, eval_pack]
  simp only [Emits, h, eval_combine]
  constructor
  · rintro ⟨a, ⟨hs, ht⟩, ha⟩
    exact ⟨_, _, _, ⟨_, hs, rfl⟩, ⟨_, ht, rfl⟩, ha⟩
  · rintro ⟨_, _, g', ⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hxy⟩
    let a := fun i : ℕ => if i.unpair.1 = 2 then g' else mix x y i
    have h₀ : grab 0 a = x := by funext i; simp [grab, a, mix]
    have h₁ : grab 1 a = y := by funext i; simp [grab, a, mix]
    have ha : a (Nat.pair 2 0) = g' := by simp [a]
    exact ⟨a, by simpa only [h₀, h₁, ha] using And.intro (And.intro hx hy) hxy⟩

variable {α : Type} [Nontrivial α]

private theorem not_central {u : FreeGroup α} (hu : u ≠ 1) : ∃ a, ¬ Commute u a := by
  by_contra! h
  have hz : u ∈ Subgroup.center (FreeGroup α) := Subgroup.mem_center_iff.mpr fun a => (h a).symm.eq
  rw [FreeGroup.center_eq_bot_of_nontrivial, Subgroup.mem_bot] at hz
  exact hu hz

private theorem nontrivial_gate {u v : FreeGroup α} (hu : u ≠ 1) (hv : v ≠ 1) :
    ∃ a, gate true u v a ≠ 1 := by
  by_contra! h
  have hc (a : FreeGroup α) : Commute u (MulAut.conj a v) :=
    commutatorElement_eq_one_iff_commute.mp (h a)
  have huv : Commute u v := by simpa using hc 1
  obtain ⟨a, ha⟩ := not_central hv
  have he := IsFreeGroup.commute_trans (hc a).symm huv hu
  exact ha (FreeGroupImplicitFunction.Internal.commute_of_commute_conj hv he).symm

private theorem detects_lit (l : Bool × Word) (v : ℕ → FreeGroup α) :
    Detects (testLit l) v (evalWord v l.2 = 1 ↔ l.1 = true) := by
  have h (a : ℕ → FreeGroup α) : mix v a ∘ Nat.pair 0 = v := grab_zero v a
  obtain ⟨b, w⟩ := l
  cases b
  · simp only [Detects, Emits, testLit, Bool.cond_false, List.not_mem_nil, false_implies,
      implies_true, true_and, eval_comm, eval_aux, eval_relabel, h, Bool.false_eq_true, iff_false]
    refine ⟨⟨1, by simp⟩, ?_, ?_⟩
    · rintro ⟨_, ⟨a, rfl⟩, hn⟩ he
      exact hn (by simp [he])
    · intro hn
      obtain ⟨u, hu⟩ := not_central hn
      exact ⟨_, ⟨fun _ => u, rfl⟩, mt commutatorElement_eq_one_iff_commute.mp hu⟩
  · simp only [Detects, Emits, testLit, Bool.cond_true, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true, eval_comm, eval_aux,
      eval_relabel, h, commutatorElement_eq_one_iff_commute, iff_true]
    refine ⟨⟨1, by simp⟩, ?_, ?_⟩
    · rintro ⟨_, ⟨a, ⟨h₀, h₁⟩, rfl⟩, hn⟩
      by_contra hne
      exact hn (commutatorElement_eq_one_iff_commute.mpr
        (IsFreeGroup.commute_trans h₀ h₁.symm hne))
    · intro he
      obtain ⟨i⟩ := (inferInstance : Nonempty α)
      obtain ⟨b, hb⟩ := not_central (FreeGroup.of_ne_one i)
      let a : ℕ → FreeGroup α := fun j => if j = 0 then FreeGroup.of i else b
      exact ⟨_, ⟨a, by simp [he], rfl⟩, mt commutatorElement_eq_one_iff_commute.mp
        (by simpa [a] using hb)⟩

private theorem detects_combine {s t : Test} {v : ℕ → FreeGroup α} {P Q : Prop}
    (hs : Detects s v P) (ht : Detects t v Q) (b : Bool) :
    Detects (combine b s t) v (bif b then P ∧ Q else P ∨ Q) := by
  simp only [Detects, emits_combine]
  refine ⟨⟨1, 1, 1, hs.1, ht.1, by cases b <;> simp [gate]⟩, ?_⟩
  cases b
  · constructor
    · rintro ⟨_, ⟨x, y, a, hx, hy, rfl⟩, hn⟩
      by_cases h : x = 1
      · exact Or.inr (ht.2.mp ⟨y, hy, by simpa [gate, h] using hn⟩)
      · exact Or.inl (hs.2.mp ⟨x, hx, h⟩)
    · rintro (h | h)
      · obtain ⟨x, hx, hn⟩ := hs.2.mpr h
        exact ⟨x, ⟨x, 1, 1, hx, ht.1, by simp [gate]⟩, hn⟩
      · obtain ⟨y, hy, hn⟩ := ht.2.mpr h
        exact ⟨y, ⟨1, y, 1, hs.1, hy, by simp [gate]⟩, hn⟩
  · constructor
    · rintro ⟨_, ⟨x, y, a, hx, hy, rfl⟩, hn⟩
      exact ⟨hs.2.mp ⟨x, hx, fun he => hn (by simp [gate, he])⟩,
        ht.2.mp ⟨y, hy, fun he => hn (by simp [gate, he])⟩⟩
    · rintro ⟨hp, hq⟩
      obtain ⟨x, hx, hnx⟩ := hs.2.mpr hp
      obtain ⟨y, hy, hny⟩ := ht.2.mpr hq
      obtain ⟨a, ha⟩ := nontrivial_gate hnx hny
      exact ⟨_, ⟨x, y, a, hx, hy, rfl⟩, ha⟩

private theorem detects_cnf (q : CNF) (v : ℕ → FreeGroup α) :
    Detects (testCNF q) v (q.HoldsAt v) := by
  have clause (c : List (Bool × Word)) :
      Detects (testClause c) v (∃ l ∈ c, evalWord v l.2 = 1 ↔ l.1 = true) := by
    induction c with
    | nil => simp [testClause, Detects, Emits, evalWord]
    | cons l c ih =>
      simpa only [testClause, List.foldr_cons, Bool.cond_false, List.mem_cons, or_and_right,
        exists_or, exists_eq_left] using detects_combine (detects_lit l v) ih false
  induction q with
  | nil => simpa [testCNF, CNF.HoldsAt, evalWord] using detects_lit (true, []) v
  | cons c q ih =>
    simpa only [testCNF, List.foldr_cons, Bool.cond_true, CNF.HoldsAt, List.forall_mem_cons] using
      detects_combine (clause c) ih true

-- The value of a suffix is stored at a fresh address determined by its code.
private def cell (w : Word) : Word := aux (Nat.pair 1 (Encodable.encode w))

private def row (l : ℕ × Bool) (w : Word) : Word :=
  relabel (pack 0) [l] ++ cell w ++ FreeGroup.invRev (cell (l :: w))

private def rows (w : Word) : List Word :=
  List.recOn (motive := fun _ => List Word) w [cell []] fun l u s => row l u :: s

-- Store each suffix in a separate variable and equate the original tests to one.
private def triangles (t : Test) : Test :=
  (t.1.map cell ++ (t.2 :: t.1).flatMap rows, cell t.2)

private theorem primrec_triangles : Primrec triangles := by
  have hc : Primrec cell := Primrec.list_cons.comp
    (Primrec.pair (Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec₂.natPair.comp (Primrec.const 1) Primrec.encode)) (Primrec.const true))
    (Primrec.const [])
  have hr : Primrec₂ row := (Primrec.list_append.comp
    (Primrec.list_append.comp ((primrec_relabel (primrec_pack 0)).comp
      (Primrec.list_cons.comp Primrec.fst (Primrec.const []))) (hc.comp Primrec.snd))
    (primrec_invRev.comp (hc.comp Primrec.list_cons))).to₂
  have hs : Primrec rows := Primrec.list_rec (h := fun (_ : Word) p => row p.1 p.2.1 :: p.2.2)
    Primrec.id (Primrec.const [cell []]) (Primrec.list_cons.comp
      (hr.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).to₂
  exact Primrec.pair (Primrec.list_append.comp
    (Primrec.list_map Primrec.fst (hc.comp Primrec.snd).to₂)
    (Primrec.list_flatMap (Primrec.list_cons.comp Primrec.snd Primrec.fst)
      (hs.comp Primrec.snd).to₂)) (hc.comp Primrec.snd)

private theorem row_spec (v a : ℕ → G) (l : ℕ × Bool) (w : Word)
    (h : evalWord (mix v a) (cell w) = evalWord (mix v (grab 0 a)) w) :
    evalWord (mix v a) (row l w) = 1 ↔
      evalWord (mix v a) (cell (l :: w)) = evalWord (mix v (grab 0 a)) (l :: w) := by
  rw [row, eval_append, eval_append, eval_inv, eval_pack, h, mul_inv_eq_one, ← eval_append]
  exact eq_comm

private theorem read_cell (v a : ℕ → G) (w : Word)
    (h : ∀ u ∈ rows w, evalWord (mix v a) u = 1) :
    evalWord (mix v a) (cell w) = evalWord (mix v (grab 0 a)) w := by
  induction w with
  | nil => simpa [evalWord] using h (cell []) List.mem_cons_self
  | cons l w ih =>
    change ∀ u ∈ row l w :: rows w, _ at h
    exact (row_spec v a l w (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))).1
      (h _ List.mem_cons_self)

private theorem fill_cells (v a : ℕ → G) :
    ∃ b, grab 0 b = a ∧ ∀ w, ∀ u ∈ rows w, evalWord (mix v b) u = 1 := by
  let b := mix a (fun i => evalWord (mix v a) ((Encodable.decode (α := Word) i).getD []))
  have h₀ : grab 0 b = a := grab_zero _ _
  have h (w : Word) : evalWord (mix v b) (cell w) = evalWord (mix v (grab 0 b)) w := by
    rw [cell, eval_aux, h₀]
    simp [b, mix]
  refine ⟨b, h₀, fun w => ?_⟩
  induction w with
  | nil =>
    change ∀ u ∈ [cell []], _
    rw [List.forall_mem_singleton, h]
    simp [evalWord]
  | cons l w ih =>
    change ∀ u ∈ row l w :: rows w, _
    rw [List.forall_mem_cons]
    exact ⟨(row_spec v b l w (h w)).2 (h (l :: w)), ih⟩

private theorem emits_triangles (v : ℕ → G) (t : Test) (g : G) :
    Emits (triangles t) v g ↔ Emits t v g := by
  have key (a : ℕ → G) (h : ∀ u ∈ (t.2 :: t.1).flatMap rows, evalWord (mix v a) u = 1)
      (w : Word) (hw : w ∈ t.2 :: t.1) :
      evalWord (mix v a) (cell w) = evalWord (mix v (grab 0 a)) w :=
    read_cell v a w fun u hu => h u (List.mem_flatMap.2 ⟨w, hw, hu⟩)
  simp only [Emits, triangles, List.forall_mem_append, List.forall_mem_map]
  constructor
  · rintro ⟨b, ⟨hh, hb⟩, hg⟩
    refine ⟨grab 0 b, fun w hw => ?_, ?_⟩
    · rw [← key b hb w (List.mem_cons_of_mem _ hw), hh w hw]
    · rwa [← key b hb t.2 List.mem_cons_self]
  · rintro ⟨a, ha, hg⟩
    obtain ⟨b, rfl, hb⟩ := fill_cells v a
    have h : ∀ u ∈ (t.2 :: t.1).flatMap rows, evalWord (mix v b) u = 1 := by
      intro u hu
      obtain ⟨w, _, hw⟩ := List.mem_flatMap.1 hu
      exact hb w u hw
    refine ⟨b, ⟨fun w hw => ?_, h⟩, ?_⟩
    · rw [key b h w (List.mem_cons_of_mem _ hw), ha w hw]
    · rwa [key b h t.2 List.mem_cons_self]

private theorem short_triangles (t : Test) : ∀ w ∈ (triangles t).1, w.length ≤ 3 := by
  have hh (w : Word) : ∀ u ∈ rows w, u.length ≤ 3 := by
    induction w with
    | nil => simp [rows, cell, aux]
    | cons l w ih =>
      change ∀ u ∈ row l w :: rows w, _
      rw [List.forall_mem_cons]
      exact ⟨by simp [row, relabel, cell, aux], ih⟩
  intro u hu
  rcases List.mem_append.1 hu with h | h
  · obtain ⟨w, _, rfl⟩ := List.mem_map.1 h
    simp [cell, aux]
  · obtain ⟨w, _, h⟩ := List.mem_flatMap.1 h
    exact hh w u h

end Triangular

open Triangular

/-- **Triangular system for a quantifier-free formula over free groups.** A single primitive
recursive map takes a formula in conjunctive normal form to a finite list of equations and
an index of a marked auxiliary variable. A literal is an equality or an inequation between
a word in the input variables and the identity. Each output equation sets a word of length
at most three equal to the identity.

Over the free group on any set with at least two elements, fix any assignment of the input
variables. There is an assignment of the auxiliary variables satisfying all the equations
with the marked variable equal to the identity. There is such an assignment with the marked
variable different from the identity if and only if the input formula holds.

In the output words, index `Nat.pair 0 i` denotes input variable `i`, and `Nat.pair d i`
with `d ≠ 0` denotes auxiliary variable `i`. The marked index refers to this latter family.
An empty conjunction is true and an empty clause is false.

The reduction formalized here is folklore. No claim of independence or priority is made. -/
public theorem PrenexSentenceShared.CNF.exists_triangular_system :
    ∃ τ : CNF → List Word × ℕ, Primrec τ ∧ ∀ q,
      (∀ w ∈ (τ q).1, w.length ≤ 3) ∧ ∀ (α : Type) [Nontrivial α] (v : ℕ → FreeGroup α),
        let solves := fun a : ℕ → FreeGroup α => ∀ w ∈ (τ q).1,
          evalWord (fun i => if i.unpair.1 = 0 then v i.unpair.2 else a i.unpair.2) w = 1
        (∃ a, solves a ∧ a (τ q).2 = 1) ∧
          (q.HoldsAt v ↔ ∃ a, solves a ∧ a (τ q).2 ≠ 1) := by
  refine ⟨fun q => ((triangles (testCNF q)).1, Nat.pair 1 (Encodable.encode (testCNF q).2)),
    Primrec.pair (Primrec.fst.comp (primrec_triangles.comp primrec_testCNF))
      (Primrec₂.natPair.comp (Primrec.const 1)
        (Primrec.encode.comp (Primrec.snd.comp primrec_testCNF))),
    fun q => ⟨short_triangles _, ?_⟩⟩
  intro α _ v
  constructor
  · obtain ⟨a, ha, he⟩ := (emits_triangles v (testCNF q) 1).mpr (detects_cnf q v).1
    refine ⟨a, ha, ?_⟩
    exact (eval_aux v a (Nat.pair 1 (Encodable.encode (testCNF q).2))).symm.trans he
  let t := testCNF q
  refine (detects_cnf q v).2.symm.trans ?_
  refine (exists_congr fun g => and_congr_left' (emits_triangles v t g).symm).trans ?_
  change (∃ g, Emits (triangles t) v g ∧ g ≠ 1) ↔
    ∃ a, (∀ w ∈ (triangles t).1, evalWord (mix v a) w = 1) ∧
      a (Nat.pair 1 (Encodable.encode t.2)) ≠ 1
  have h (a : ℕ → FreeGroup α) : evalWord (mix v a) (triangles t).2 =
      a (Nat.pair 1 (Encodable.encode t.2)) := eval_aux _ _ _
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hn⟩
    exact ⟨a, ha, by rwa [h] at hn⟩
  · rintro ⟨a, ha, hn⟩
    exact ⟨_, ⟨a, ha, h a⟩, hn⟩

end MathlibExt.GroupTheory
