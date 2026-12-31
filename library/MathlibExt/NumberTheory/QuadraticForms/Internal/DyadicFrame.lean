/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.DyadicChecks
public import MathlibExt.NumberTheory.QuadraticForms.Internal.MixedMoves
public import MathlibExt.NumberTheory.QuadraticForms.Internal.RuleNetwork

/-!
# The dyadic slot of a neighbour diagram

The three entries of a dyadic chart are the three line labels themselves. They
are not coefficients of a binary quadratic. Verify the scaled isometries, the
incidence counts and, for each move, that the moved vector meets the designated
reverse line, without a projective parametrisation. The move along that line
need not be the inverse matrix.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal.Neighbour

open _root_.NumberTheory.QuadraticForms.Internal.Dyadic

local notation "Vec" => Fin 3 → ℤ
local notation "Gram" => Matrix (Fin 3) (Fin 3) ℤ

def Block.twoLine (b : Block) (j : ℕ) : Vec :=
  if j = 0 then b.chart.a else if j = 1 then b.chart.b else b.chart.c

namespace Diagram

def block (D : Diagram) (i p : ℕ) : Block :=
  if p = 2 then (if i = 0 then zeroBlock else D.twos[i-1]?.getD zeroBlock)
  else D.atPrime (i-1) p

def root (D : Diagram) (i : ℕ) (z : Vec) (p t : ℕ) : Prop :=
  t ≤ p ∧ if p = 2 then Incident (D.form i) z ((D.block i p).twoLine t)
    else (p : ℤ) ∣ (D.block i p).covector t ⬝ᵥ z

theorem bounds {D : Diagram} {i : ℕ} (hi : D.form i ≠ D.entry.stage.T) :
    0 < i ∧ i ≤ D.entry.others.length := by
  cases i with
  | zero => exact (hi rfl).elim
  | succ i =>
    refine ⟨Nat.succ_pos _, Nat.succ_le_of_lt ?_⟩
    by_contra h
    apply hi
    simp [form, Receiver.Entry.family, List.getElem?_eq_none (not_lt.mp h)]

def aligned (D : Diagram) : Bool := D.entry.others.all fun B =>
  decide (Receiver.det B = Receiver.det D.entry.stage.T) &&
    Receiver.every fun i => Receiver.every fun j => decide (B i j = B j i)

theorem aligned_det {D : Diagram} (h : D.aligned = true) (i : ℕ) :
    (D.form i).det = D.entry.stage.T.det := by
  by_cases he : D.form i = D.entry.stage.T
  · rw [he]
  obtain ⟨hi, hle⟩ := bounds he
  cases i with
  | zero => omega
  | succ i =>
    have hi' : i < D.entry.others.length := by omega
    have hh := List.all_eq_true.mp h _ (List.getElem_mem hi')
    simp only [Bool.and_eq_true, decide_eq_true_eq, Receiver.det_eq] at hh
    simpa only [form, Receiver.Entry.family, List.getElem?_cons_succ,
      List.getElem?_eq_getElem hi', Option.getD_some] using hh.1

private theorem aligned_symm {D : Diagram} (h : D.aligned = true) {i : ℕ}
    (hi : D.form i ≠ D.entry.stage.T) : (D.form i).IsSymm := by
  obtain ⟨hi', hle⟩ := bounds hi
  cases i with
  | zero => omega
  | succ i =>
    have hi'' : i < D.entry.others.length := by omega
    have hh := List.all_eq_true.mp h _ (List.getElem_mem hi'')
    simp only [Bool.and_eq_true, Receiver.every_iff, decide_eq_true_eq] at hh
    simp only [form, Receiver.Entry.family, List.getElem?_cons_succ,
      List.getElem?_eq_getElem hi'', Option.getD_some]
    ext j k
    exact hh.2 k j

def checkTwoMove (D : Diagram) (i t : ℕ) : Bool :=
  let b := D.block i 2
  let e := b.arrow t
  let back := (D.block e.dst 2).twoLine (b.back t)
  decide (b.back t ≤ 2) &&
    (Receiver.every fun j => Receiver.every fun k =>
      decide (Receiver.pull (D.form e.dst) e.mat j k = 4 * D.form i j k)) &&
    checkEdge e (D.form i) (D.form e.dst) (b.twoLine t) back

def checkedTwo (D : Diagram) : Bool :=
  (List.range D.entry.others.length).all fun j =>
    let b := D.block (j+1) 2
    decide (b.p = 2) && checkCounts (D.form (j+1)) (fun t => b.twoLine t.val) &&
      (List.range 3).all (D.checkTwoMove (j+1))

variable {D : Diagram} {i : ℕ} {z : Vec}

private theorem checkedTwo_at (h : D.checkedTwo = true) (hi : D.form i ≠ D.entry.stage.T) :
    (D.block i 2).p = 2 ∧ checkCounts (D.form i) (fun t => (D.block i 2).twoLine t.val) = true ∧
      ∀ t ≤ 2, D.checkTwoMove i t = true := by
  obtain ⟨h0,h1⟩ := bounds hi
  have hh := List.all_eq_true.mp h (i-1) (List.mem_range.mpr (by omega))
  simp only [Nat.sub_add_cancel h0, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact ⟨hh.1.1, hh.1.2, fun t ht => List.all_eq_true.mp hh.2 t (List.mem_range.mpr (by omega))⟩

theorem two_roots {q g : ℤ} (hal : D.aligned = true) (hc : D.checkedTwo = true)
    (hd : D.entry.stage.T.det = 2 * q) (hi : D.form i ≠ D.entry.stage.T)
    (hp : Parity (D.form i) z) (hn : z ⬝ᵥ D.form i *ᵥ z = -D.entry.stage.T.det * g) :
    ((4 : ℤ) ∣ g → ∃ t, D.root i z 2 t) ∧
      ((8 : ℤ) ∣ g - 1 → ∃ t u, D.root i z 2 t ∧ D.root i z 2 u ∧ t ≠ u) := by
  have hb := (checkedTwo_at hc hi).2.1
  have he := aligned_det hal i
  rw [← he] at hn
  have hh := incident_two_lines (aligned_symm hal hi) (he.trans hd) hp hn (checkCounts_sound hb)
  have rootOf (t : Fin 3) (ht : Incident (D.form i) z ((D.block i 2).twoLine t.val)) :
      D.root i z 2 t.val := ⟨Nat.le_of_lt_succ t.isLt, by simpa using ht⟩
  constructor
  · intro hg
    obtain ⟨t,ht⟩ := hh.1 hg
    exact ⟨_, rootOf t ht⟩
  · intro hg
    obtain ⟨t,u,hne,ht,hu⟩ := hh.2.1 hg
    exact ⟨_, _, rootOf t ht, rootOf u hu, fun heq => hne (Fin.ext heq)⟩

theorem move_two {A : Extension} {m : ℕ} {w q : ℤ} {t : ℕ} (ha : A.T = D.entry.stage.T)
    (ht : Form A.T q) (hal : D.aligned = true) (hc : D.checkedTwo = true)
    (hi : D.form i ≠ D.entry.stage.T) (hz : Transit A m w (D.form i) z) (hr : D.root i z 2 t) :
    let b := D.block i 2
    let e := b.arrow t
    ∃ u, e.mat *ᵥ z = (2 : ℤ) • u ∧ Transit A m w (D.form e.dst) u ∧
      D.root e.dst u 2 (b.back t) := by
  let b := D.block i 2
  let e := b.arrow t
  obtain ⟨hp, _, hm⟩ := checkedTwo_at hc hi
  have he : e.p = 2 := by change (b.p : ℤ) = 2; exact_mod_cast hp
  have h := hm t hr.1
  simp only [checkTwoMove, Bool.and_eq_true, Receiver.every_iff, decide_eq_true_eq,
    Receiver.pull_eq] at h
  have hv : e.valid D.form (D.form i) q := by
    refine ⟨by rw [he]; decide, by rw [he]; exact ht.2.2.2, ?_⟩
    rw [he]
    ext j k
    change (e.matᵀ * D.form e.dst * e.mat) j k = (2 : ℤ) ^ 2 * D.form i j k
    rw [show (2 : ℤ) ^ 2 = 4 by decide]
    exact h.1.2 j k
  have hd := (aligned_det hal e.dst).trans (congrArg Matrix.det ha.symm)
  have hinc : Incident (D.form i) z (b.twoLine t) := by simpa using hr.2
  obtain ⟨u,hu,hm',hb⟩ := hz.step_two ht hd hv he (checkEdge_sound h.2) hinc
  rw [he] at hu
  exact ⟨u, hu, hm', h.1.1, by simpa using hb⟩

end Diagram

end NumberTheory.QuadraticForms.Internal.Neighbour
