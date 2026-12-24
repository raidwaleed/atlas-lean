/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Blocks
import Mathlib.Tactic

/-!
# The grid graph of a formula has a tour exactly when the formula is satisfiable

The points of the grid graph are given by `inSet`, for `K` clauses, `V` variables and a table of the
signs of the variables in the clauses.

* `exists_assignment`: the used edges on the left and top borders of a block determine those on
  its right and bottom borders, so in a tour every rail has one state in all rows. If no literal of
  a clause is true in these states, then no used edge leaves the set of the points above the middle
  of the row of that clause. That contradicts that a tour joins all points.
* `exists_tour_of_assignment`: for a satisfying assignment, choose a true literal in every clause
  and join the two middle lines there. The used edges then join all lines, by induction on the rows
  of blocks, and they join every other point to a line.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Blocks

/- The kind of block row `I` for `K` clauses: top, then `K` clause rows, then bottom. -/
def band (K I : ℕ) : Band :=
  if I = 0 then .top else if I ≤ K then .mid else if I = K + 1 then .bot else .out

/- The kind of block column `J` for `V` variables: left, then `V` rails, then right. -/
def strip (V J : ℕ) : Strip :=
  if J = 0 then .left else if J ≤ V then .rail else if J = V + 1 then .right else .out

/- Whether `(r, c)` is a point for the formula with signs `F`, `K` clauses and `V` variables. -/
def inSet (K V : ℕ) (F : ℕ → ℕ → Option Bool) (r c : ℕ) : Bool :=
  isPt (band K (r / 8)) (strip V (c / 8)) (F (r / 8 - 1) (c / 8 - 1)) (r % 8) (c % 8)

section

variable {K V : ℕ} {F : ℕ → ℕ → Option Bool}

/- The first block row of the grid graph of a formula is the one at the top. -/
theorem band_zero : band K 0 = .top := rfl

private theorem band_mid {k : ℕ} (h : k < K) : band K (k + 1) = .mid := by
  rw [band, ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem band_last : band K (K + 1) = .bot := by
  rw [band, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/- The block rows after row `K + 1` are outside the picture. -/
theorem band_out {I : ℕ} (h : K + 1 < I) : band K I = .out := by
  rw [band, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/- The first block column of the grid graph of a formula is the one on the left. -/
theorem strip_zero : strip V 0 = .left := rfl

private theorem strip_rail {j : ℕ} (h : j < V) : strip V (j + 1) = .rail := by
  rw [strip, ite_eq_right (by omega), ite_eq_left (by omega)]

private theorem strip_right : strip V (V + 1) = .right := by
  rw [strip, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

/- The block columns after column `V + 1` are outside the picture. -/
theorem strip_out {J : ℕ} (h : V + 1 < J) : strip V J = .out := by
  rw [strip, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/- Two consecutive block rows have one of six pairs of kinds. -/
theorem band_succ (I : ℕ) : (band K I, band K (I + 1)) ∈ [(Band.top, Band.mid), (.top, .bot),
    (.mid, .mid), (.mid, .bot), (.bot, .out), (.out, .out)] := by
  unfold band
  split_ifs <;> first | contradiction | omega | simp

private theorem strip_succ (J : ℕ) : (strip V J, strip V (J + 1)) ∈ [(Strip.left, Strip.rail),
    (.left, .right), (.rail, .rail), (.rail, .right), (.right, .out), (.out, .out)] := by
  unfold strip
  split_ifs <;> first | contradiction | omega | simp

/- The block of a row or column, and the place in the block. -/
private theorem div_mod (I : ℕ) {i : ℕ} (hi : i < 8) :
    (8 * I + i) / 8 = I ∧ (8 * I + i) % 8 = i := by
  omega

private theorem tops_succ (I : ℕ) (s : Strip) (a : Bool) (j : ℕ) :
    tops (band K (I + 1)) s a j = bots (band K I) s a j := by
  have h := band_succ (K := K) I
  generalize band K I = b, band K (I + 1) = b' at h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/- A block's left border has the same used edges as the right border of the block to its left. -/
theorem lefts_succ (b : Band) (J i : ℕ) :
    lefts b (strip V (J + 1)) i = rights b (strip V J) i := by
  have h := strip_succ (V := V) J
  generalize strip V J = s, strip V (J + 1) = s' at h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/- In the block in row `I` and column `J`, the points of the formula are those of `isPt`. -/
theorem inSet_block (I J : ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
    inSet K V F (8 * I + i) (8 * J + j) =
      isPt (band K I) (strip V J) (F (I - 1) (J - 1)) i j := by
  simp only [inSet, div_mod I hi, div_mod J hj]

private theorem below : ∀ s o, ∀ j < 8, isPt .mid s o 0 j = isPt .mid s none 0 j ∧
    isPt .bot s o 0 j = isPt .mid s none 0 j ∧ isPt .out s o 0 j = false := by
  intro s
  cases s <;> decide +kernel

/- In the block in row `I` and column `J` and the row below it, the points are those of `isPt'`. -/
theorem inSet_block' (I J : ℕ) {i j : ℕ} (hi : i ≤ 8) (hj : j < 8) :
    inSet K V F (8 * I + i) (8 * J + j) =
      isPt' (band K I) (strip V J) (F (I - 1) (J - 1)) i j := by
  rcases Nat.lt_or_eq_of_le hi with h | rfl
  · rw [inSet_block I J h hj]
    simp only [isPt', Nat.ne_of_lt h, ite_false]
  · rw [show 8 * I + 8 = 8 * (I + 1) + 0 by omega, inSet_block (I + 1) J (by omega) hj]
    simp only [isPt', ite_true]
    obtain ⟨h₁, h₂, h₃⟩ := below (strip V J) (F (I + 1 - 1) (J - 1)) j hj
    have h := band_succ (K := K) I
    generalize band K I = b, band K (I + 1) = b' at h
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [h₁, h₂, h₁, h₂, h₃, h₃]

private theorem first_row : ∀ s o, ∀ j < 8, isPt .top s o 0 j = false := by
  intro s
  cases s <;> decide +kernel

private theorem first_column : ∀ b o, ∀ i < 8, isPt b .left o i 0 = false := by
  intro b
  cases b <;> decide +kernel

/- The grid graph of a formula has no point in row `0`. -/
theorem inSet_zero (c : ℕ) : inSet K V F 0 c = false := by
  have h := inSet_block (K := K) (V := V) (F := F) 0 (c / 8) (i := 0) (by omega)
    (Nat.mod_lt c (by omega))
  rw [Nat.div_add_mod] at h
  rw [show (0 : ℕ) = 8 * 0 + 0 from rfl, h, band_zero]
  exact first_row _ _ _ (Nat.mod_lt c (by omega))

/- The grid graph of a formula has no point in column `0`. -/
theorem inSet_zero' (r : ℕ) : inSet K V F r 0 = false := by
  have h := inSet_block (K := K) (V := V) (F := F) (r / 8) 0 (j := 0) (Nat.mod_lt r (by omega))
    (by omega)
  rw [Nat.div_add_mod] at h
  rw [show (0 : ℕ) = 8 * 0 + 0 from rfl, h, strip_zero]
  exact first_column _ _ _ (Nat.mod_lt r (by omega))

variable {R D : ℕ → ℕ → Bool}

/- The used edges of a block. -/
private def window (R D : ℕ → ℕ → Bool) (I J : ℕ) : Used :=
  (List.range 8).map fun i => ((List.range 8).map fun j => R (8 * I + i) (8 * J + j),
    (List.range 8).map fun j => D (8 * I + i) (8 * J + j))

private theorem rt_window {I J i j : ℕ} (hi : i < 8) (hj : j < 8) :
    rt (window R D I J) i j = R (8 * I + i) (8 * J + j) := by
  simp [rt, window, List.getD_eq_getElem?_getD, hi, hj]

private theorem dn_window {I J i j : ℕ} (hi : i < 8) (hj : j < 8) :
    dn (window R D I J) i j = D (8 * I + i) (8 * J + j) := by
  simp [dn, window, List.getD_eq_getElem?_getD, hi, hj]

/- The used edges of a tour in a block are among the listed ones. -/
private theorem window_mem (h : Tour (inSet K V F) R D) {I J : ℕ} {a : Bool}
    (hl : ∀ i < 8, R (8 * I + i) (8 * J - 1) = lefts (band K I) (strip V J) i)
    (hu : ∀ j < 8, D (8 * I - 1) (8 * J + j) = tops (band K I) (strip V J) a j) :
    window R D I J ∈ tours (band K I) (strip V J) (F (I - 1) (J - 1)) a := by
  refine mem_fill 8 8 _ (fun i j => R (8 * I + i) (8 * J + j))
    (fun i j => D (8 * I + i) (8 * J + j)) _ _ fun i hi j hj => ?_
  have hc := h.cell (8 * I + i) (8 * J + j)
  rw [inSet_block' I J hi.le hj, Nat.add_assoc, inSet_block' I J hi hj] at hc
  have e₁ : (Nat.casesOn j (lefts (band K I) (strip V J) i) fun j => R (8 * I + i) (8 * J + j) :
      Bool) = R (8 * I + i) (8 * J + j - 1) := by
    cases j with
    | zero => exact (hl i hi).symm
    | succ j => rfl
  have e₂ : (Nat.casesOn i (tops (band K I) (strip V J) a j) fun i => D (8 * I + i) (8 * J + j) :
      Bool) = D (8 * I + i - 1) (8 * J + j) := by
    cases i with
    | zero => exact (hu j hj).symm
    | succ i => rfl
  rw [e₁, e₂]
  exact hc

private theorem corners : ∀ o, isPt .top .left o 2 3 = true ∧ isPt .bot .left o 0 5 = true := by
  decide +kernel

/- The corner `(2, 3)` of the outer wire is a point for every formula. -/
theorem inSet_corner : inSet K V F 2 3 = true := by
  rw [show (2 : ℕ) = 8 * 0 + 2 from rfl, show (3 : ℕ) = 8 * 0 + 3 from rfl,
    inSet_block 0 0 (by omega) (by omega), band_zero, strip_zero]
  exact (corners _).1

private theorem split (r : ℕ) : ∃ I i, i < 8 ∧ r = 8 * I + i :=
  ⟨r / 8, r % 8, Nat.mod_lt _ (by omega), (Nat.div_add_mod r 8).symm⟩

/- A tour gives an assignment `a` that makes a literal true in each of the `K` clauses. -/
theorem exists_assignment (h : Tour (inSet K V F) R D) :
    ∃ a : ℕ → Bool, ∀ k < K, ∃ j < V, F k j = some (a j) := by
  let a (J : ℕ) : Bool := D 7 (8 * J)
  have row0 (c : ℕ) : D 0 c = false := by
    have := h.cell 0 c
    rw [inSet_zero] at this
    simp only [okCell, Bool.cond_false, Bool.not_eq_true', Bool.or_eq_false_iff] at this
    exact this.2
  have col0 (r : ℕ) : R r 0 = false := by
    have := h.cell r 0
    rw [inSet_zero'] at this
    simp only [okCell, Bool.cond_false, Bool.not_eq_true', Bool.or_eq_false_iff] at this
    exact this.1.2
  have left (I : ℕ) (hu : ∀ J, ∀ j < 8,
      D (8 * I - 1) (8 * J + j) = tops (band K I) (strip V J) (a J) j) (J : ℕ) :
      ∀ i < 8, R (8 * I + i) (8 * J - 1) = lefts (band K I) (strip V J) i := by
    induction J with
    | zero => intro i _; rw [strip_zero]; exact col0 _
    | succ J ih =>
      intro i hi
      have := (borders _ _ _ _ _ (window_mem h ih (hu J))).1 i hi
      rw [rt_window hi (by omega)] at this
      rw [lefts_succ, ← this]
      rfl
  have up (I : ℕ) : ∀ J, ∀ j < 8,
      D (8 * I - 1) (8 * J + j) = tops (band K I) (strip V J) (a J) j := by
    induction I with
    | zero => intro J j _; rw [band_zero]; exact row0 _
    | succ I ih =>
      intro J j hj
      have := (borders _ _ _ _ _ (window_mem h (left I ih J) (ih J))).2 j hj
      have e : (if band K I = .top then dn (window R D I J) 7 0 else a J) = a J := by
        split_ifs with hb
        · obtain rfl : I = 0 := by
            by_contra hI
            rw [band, ite_eq_right hI] at hb
            split_ifs at hb
          exact dn_window (by omega) (by omega)
        · rfl
      rw [dn_window (by omega) hj, e] at this
      rw [tops_succ, ← this]
      rfl
  refine ⟨fun j => a (j + 1), fun k hk => ?_⟩
  by_contra! hne
  have side (J : ℕ) (hs : strip V J = .rail) : F k (J - 1) ≠ some (a J) := by
    cases J with
    | zero => rw [strip_zero] at hs; cases hs
    | succ j =>
      refine hne j ?_
      by_contra hj
      rw [strip, ite_eq_right (by omega), ite_eq_right (by omega)] at hs
      split_ifs at hs
  have mem (J : ℕ) : window R D (k + 1) J ∈ tours .mid (strip V J) (F k (J - 1)) (a J) := by
    have := window_mem h (left _ (up _) J) (up (k + 1) J)
    rwa [band_mid hk] at this
  have cutJ (J : ℕ) := cut _ _ _ (side J) _ (mem J)
  -- the points above the middle of the row of clause `k`
  let A (r c : ℕ) : Prop := r / 8 < k + 1 ∨ (r / 8 = k + 1 ∧
    (upper (strip V (c / 8)) (a (c / 8)) (window R D (k + 1) (c / 8))).testBit
      (8 * (r % 8) + c % 8) = true)
  have hA (I J : ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) : A (8 * I + i) (8 * J + j) ↔
      I < k + 1 ∨ (I = k + 1 ∧ (upper (strip V J) (a J) (window R D (k + 1) J)).testBit
        (8 * i + j) = true) := by
    simp only [A, div_mod I hi, div_mod J hj]
  have key := h.joined A
    (fun r c hr => by
      obtain ⟨I, i, hi, rfl⟩ := split r
      obtain ⟨J, j, hj, rfl⟩ := split c
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj' | rfl
      · rw [Nat.add_assoc, hA I J hi hj, hA I J hi (by omega)]
        refine or_congr_right (and_congr_right ?_)
        rintro rfl
        rw [(cutJ J).right i hi j hj' (by rwa [rt_window hi hj])]
      · rw [show 8 * J + 7 + 1 = 8 * (J + 1) + 0 by omega, hA I J hi hj,
          hA I (J + 1) hi (by omega)]
        refine or_congr_right (and_congr_right ?_)
        rintro rfl
        have hb := (borders _ _ _ _ _ (mem J)).1 i hi
        rw [rt_window hi hj, hr] at hb
        rw [((cutJ J).line i hi).2 hb.symm,
          ((cutJ (J + 1)).line i hi).1 (by rw [lefts_succ, ← hb])])
    (fun r c hr => by
      obtain ⟨I, i, hi, rfl⟩ := split r
      obtain ⟨J, j, hj, rfl⟩ := split c
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
      · rw [Nat.add_assoc, hA I J hi hj, hA I J (by omega) hj]
        refine or_congr_right (and_congr_right ?_)
        rintro rfl
        rw [(cutJ J).down i hi' j hj (by rwa [dn_window hi hj])]
      · rw [show 8 * I + 7 + 1 = 8 * (I + 1) + 0 by omega, hA I J hi hj,
          hA (I + 1) J (by omega) hj]
        rcases Nat.lt_trichotomy I k with hI | rfl | hI
        · exact iff_of_true (.inl (by omega)) (.inl (by omega))
        · refine iff_of_true (.inl (by omega)) (.inr ⟨rfl, ?_⟩)
          refine ((cutJ J).side j hj).1 ?_
          have := up (I + 1) J j hj
          rw [band_mid hk] at this
          rw [← this]
          exact hr
        · refine iff_of_false ?_ (by omega)
          rintro (hI' | ⟨rfl, ht⟩)
          · omega
          · have hb := (borders _ _ _ _ _ (mem J)).2 j hj
            rw [dn_window hi hj, hr, ite_eq_right (by decide)] at hb
            rw [((cutJ J).side j hj).2 hb.symm] at ht
            cases ht)
    2 3 (8 * (K + 1) + 0) (8 * 0 + 5)
    inSet_corner
    (by rw [inSet_block (K + 1) 0 (by omega) (by omega), band_last, strip_zero]
        exact (corners _).2)
  rw [show (2 : ℕ) = 8 * 0 + 2 from rfl, show (3 : ℕ) = 8 * 0 + 3 from rfl,
    hA 0 0 (by omega) (by omega), hA (K + 1) 0 (by omega) (by omega)] at key
  have := key.mp (.inl (by omega))
  omega

/-! ### The tour of a satisfying assignment -/

private theorem band_le {I : ℕ} (h : I < K + 1) : band K I = .top ∨ band K I = .mid := by
  cases I with
  | zero => exact .inl band_zero
  | succ I => exact .inr (band_mid (by omega))

private theorem band_pos {I : ℕ} (h : I ≤ K) :
    band K (I + 1) = .mid ∨ band K (I + 1) = .bot := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · exact .inl (band_mid h)
  · exact .inr band_last

private theorem rights_line {J : ℕ} (h : J ≤ V) (b : Band) (i : ℕ) :
    rights b (strip V J) i = line b i := by
  cases J with
  | zero => rw [strip_zero]; rfl
  | succ J => rw [strip_rail (by omega)]; rfl

private theorem of_rights {I J i : ℕ} (h : rights (band K I) (strip V J) i = true) :
    I ≤ K + 1 ∧ J ≤ V ∧ line (band K I) i = true := by
  have h₁ : J ≤ V := by
    by_contra hJ
    rw [strip, ite_eq_right (by omega), ite_eq_right (by omega)] at h
    split_ifs at h <;> cases h
  rw [rights_line h₁] at h
  refine ⟨?_, h₁, h⟩
  by_contra hI
  rw [band_out (by omega)] at h
  cases h

private theorem of_bots {I J : ℕ} {a : Bool} (h : bots (band K I) (strip V J) a 0 = true) :
    I ≤ K ∧ ∃ J', J = J' + 1 ∧ J' < V := by
  have hI : I ≤ K := by
    by_contra hI
    rw [band, ite_eq_right (by omega), ite_eq_right (by omega)] at h
    split_ifs at h <;> cases h
  refine ⟨hI, ?_⟩
  cases J with
  | zero =>
    rw [strip_zero] at h
    rcases band_le (K := K) (Nat.lt_succ_of_le hI) with h' | h' <;> rw [h'] at h <;> cases h
  | succ J =>
    refine ⟨J, rfl, ?_⟩
    by_contra hJ
    rw [strip, ite_eq_right (by omega), ite_eq_right (by omega)] at h
    rcases band_le (K := K) (Nat.lt_succ_of_le hI) with h' | h' <;> rw [h'] at h <;>
      split_ifs at h <;> cases h

private theorem mem_first {b : Band} (h : b = .mid ∨ b = .bot) (a f : Bool) :
    ((0, if a then 3 else 0), (0, 7)) ∈ links b .rail a f := by
  rcases h with rfl | rfl <;> cases f <;> simp [links]

private theorem mem_rung {b : Band} (h : b = .top ∨ b = .mid) (f : Bool) :
    ((7, 0), (7, 3)) ∈ links b .rail true f := by
  rcases h with rfl | rfl <;> cases f <;> simp [links]

/- A property that is unchanged at every step of a range is the same everywhere in it. -/
private theorem run {v : ℕ → Prop} {m n : ℕ} (h : ∀ J, m ≤ J → J < n → (v J ↔ v (J + 1))) :
    ∀ J, m ≤ J → J ≤ n → (v J ↔ v m) := by
  intro J h₁
  induction J, h₁ using Nat.le_induction with
  | base => intro _; rfl
  | succ J h₁ ih => intro h₂; exact (h J h₁ (by omega)).symm.trans (ih (by omega))

/- An assignment `a` that makes a literal true in each of the `K` clauses gives a tour. -/
theorem exists_tour_of_assignment {a : ℕ → Bool} (h : ∀ k < K, ∃ j < V, F k j = some (a j)) :
    ∃ R D, Tour (inSet K V F) R D := by
  choose! g hg hga using h
  -- the clause blocks in which the tour joins the two middle lines
  let f (I J : ℕ) : Bool := decide (1 ≤ I ∧ I ≤ K ∧ J = g (I - 1) + 1)
  let x (I J : ℕ) : Used :=
    pick (band K I) (strip V J) (F (I - 1) (J - 1)) (a (J - 1)) (f I J)
  have fits (I J : ℕ) : Fits (band K I) (strip V J) (F (I - 1) (J - 1)) (a (J - 1)) (f I J) := by
    intro hf
    obtain ⟨h₁, h₂, rfl⟩ := of_decide_eq_true hf
    obtain ⟨k, rfl⟩ : ∃ k, I = k + 1 := ⟨I - 1, by omega⟩
    exact ⟨band_mid (by omega), strip_rail (hg k (by omega)), hga k (by omega)⟩
  let R (r c : ℕ) : Bool := rt (x (r / 8) (c / 8)) (r % 8) (c % 8)
  let D (r c : ℕ) : Bool := dn (x (r / 8) (c / 8)) (r % 8) (c % 8)
  have hR (I J : ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
      R (8 * I + i) (8 * J + j) = rt (x I J) i j := by
    simp only [R, div_mod I hi, div_mod J hj]
  have hD (I J : ℕ) {i j : ℕ} (hi : i < 8) (hj : j < 8) :
      D (8 * I + i) (8 * J + j) = dn (x I J) i j := by
    simp only [D, div_mod I hi, div_mod J hj]
  have good (I J : ℕ) := good_pick _ _ _ _ _ (fits I J)
  refine ⟨R, D, fun r c => ?_, fun A hA hA' => ?_⟩
  · obtain ⟨I, i, hi, rfl⟩ := split r
    obtain ⟨J, j, hj, rfl⟩ := split c
    have hc := (good I J).cell i hi j hj
    rw [inSet_block' I J hi.le hj, Nat.add_assoc, inSet_block' I J hi hj, hR I J hi hj,
      hD I J hi hj]
    have e₁ : (if j = 0 then lefts (band K I) (strip V J) i else rt (x I J) i (j - 1)) =
        R (8 * I + i) (8 * J + j - 1) := by
      cases j with
      | succ j => exact (hR I J hi (by omega)).symm
      | zero =>
        cases J with
        | zero =>
          have h₀ : isPt' (band K I) (strip V 0) (F (I - 1) (0 - 1)) i 0 = false := by
            rw [← inSet_block' I 0 hi.le (by omega)]; exact inSet_zero' _
          rw [h₀] at hc
          simp only [okCell, Bool.cond_false, Bool.not_eq_true', Bool.or_eq_false_iff] at hc
          rw [ite_eq_left rfl, strip_zero]
          exact ((hR I 0 hi (by omega)).trans hc.1.2).symm
        | succ J =>
          rw [ite_eq_left rfl, lefts_succ, ← (good I J).right i hi]
          exact (hR I J hi (by omega)).symm
    have e₂ : (if i = 0 then tops (band K I) (strip V J) (a (J - 1)) j else dn (x I J) (i - 1) j) =
        D (8 * I + i - 1) (8 * J + j) := by
      cases i with
      | succ i => exact (hD I J (by omega) hj).symm
      | zero =>
        cases I with
        | zero =>
          have h₀ : isPt' (band K 0) (strip V J) (F (0 - 1) (J - 1)) 0 j = false := by
            rw [← inSet_block' 0 J (by omega) hj]; exact inSet_zero _
          rw [h₀] at hc
          simp only [okCell, Bool.cond_false, Bool.not_eq_true', Bool.or_eq_false_iff] at hc
          rw [ite_eq_left rfl, band_zero]
          exact ((hD 0 J (by omega) hj).trans hc.2).symm
        | succ I =>
          rw [ite_eq_left rfl, tops_succ, ← (good I J).bottom j hj]
          exact (hD I J (by omega) hj).symm
    rw [← e₁, ← e₂]
    exact hc
  · have closed (I J : ℕ) : Closed (x I J) fun i j => A (8 * I + i) (8 * J + j) :=
      ⟨fun i hi j hj h => hA _ _ (by rw [hR I J hi (by omega)]; exact h),
        fun i hi j hj h => hA' _ _ (by rw [hD I J (by omega) hj]; exact h)⟩
    -- the used edges between blocks
    have joinR (I J : ℕ) {i : ℕ} (hi : i < 8) (h : rights (band K I) (strip V J) i = true) :
        A (8 * I + i) (8 * J + 7) ↔ A (8 * I + i) (8 * (J + 1) + 0) :=
      hA _ _ (by rw [hR I J hi (by omega), (good I J).right i hi, h])
    have joinD (I J : ℕ) {j : ℕ} (hj : j < 8)
        (h : bots (band K I) (strip V J) (a (J - 1)) j = true) :
        A (8 * I + 7) (8 * J + j) ↔ A (8 * (I + 1) + 0) (8 * J + j) :=
      hA' _ _ (by rw [hD I J (by omega) hj, (good I J).bottom j hj, h])
    have link (I J : ℕ) {i j i' j' : ℕ} (hi : i < 8) (hj : j < 8)
        (h : ((i, j), (i', j')) ∈ links (band K I) (strip V J) (a (J - 1)) (f I J)) :
        A (8 * I + i) (8 * J + j) ↔ A (8 * I + i') (8 * J + j') :=
      mem_path (closed I J) hi hj ((good I J).link _ h)
    -- a line that crosses a rail
    have pass (I J : ℕ) {i : ℕ} (hi : i < 8) (hJ : J < V) (hl : line (band K I) i = true)
        (h : ((i, 0), (i, 7)) ∈ links (band K I) .rail (a J) (f I (J + 1))) :
        A (8 * I + i) (8 * J + 7) ↔ A (8 * I + i) (8 * (J + 1) + 7) :=
      (joinR I J hi (by rw [rights_line hJ.le, hl])).trans
        (link I (J + 1) hi (by omega) (by rw [strip_rail hJ]; exact h))
    have first (I J : ℕ) (hI : I ≤ K) (hJ : J < V) :
        A (8 * (I + 1) + 0) (8 * J + 7) ↔ A (8 * (I + 1) + 0) (8 * (J + 1) + 7) := by
      have hl : line (band K (I + 1)) 0 = true := by
        rcases band_pos hI with h | h <;> rw [h] <;> rfl
      refine (joinR (I + 1) J (by omega) (by rw [rights_line hJ.le, hl])).trans ?_
      have h₁ := mem_first (band_pos hI) (a J) (f (I + 1) (J + 1))
      have h₂ := mem_rung (band_le (K := K) (Nat.lt_succ_of_le hI)) (f I (J + 1))
      cases ha : a J with
      | false =>
        rw [ha] at h₁
        exact link (I + 1) (J + 1) (by omega) (by omega)
          (by rw [strip_rail hJ, Nat.add_sub_cancel, ha]; exact h₁)
      | true =>
        rw [ha] at h₁
        have hb : ∀ j, j = 0 ∨ j = 3 →
            bots (band K I) (strip V (J + 1)) (a (J + 1 - 1)) j = true := by
          rintro j (rfl | rfl) <;> rw [strip_rail hJ, Nat.add_sub_cancel, ha] <;>
            rcases band_le (K := K) (Nat.lt_succ_of_le hI) with h | h <;> rw [h] <;> rfl
        refine (joinD I (J + 1) (by omega) (hb 0 (.inl rfl))).symm.trans
          ((link I (J + 1) (by omega) (by omega) ?_).trans
            ((joinD I (J + 1) (by omega) (hb 3 (.inr rfl))).trans
              (link (I + 1) (J + 1) (by omega) (by omega) ?_)))
        · rw [strip_rail hJ, Nat.add_sub_cancel, ha]; exact h₂
        · rw [strip_rail hJ, Nat.add_sub_cancel, ha]; exact h₁
    -- all lines are joined
    have lines (I : ℕ) (hI : I ≤ K + 1) : ∀ i < 8, line (band K I) i = true → ∀ J ≤ V,
        (A (8 * I + i) (8 * J + 7) ↔ A 2 7) := by
      induction I with
      | zero =>
        rw [band_zero]
        have h₂ : ∀ J ≤ V, (A (8 * 0 + 2) (8 * J + 7) ↔ A 2 7) := fun J hJ =>
          run (v := fun J => A (8 * 0 + 2) (8 * J + 7)) (m := 0) (n := V)
            (fun J _ hJ => pass 0 J (by omega) hJ (by rw [band_zero]; rfl)
              (by rw [band_zero]; simp [links])) J (Nat.zero_le _) hJ
        have h₆ : ∀ J ≤ V, (A (8 * 0 + 6) (8 * J + 7) ↔ A (8 * 0 + 6) (8 * 0 + 7)) := fun J hJ =>
          run (v := fun J => A (8 * 0 + 6) (8 * J + 7)) (m := 0) (n := V)
            (fun J _ hJ => pass 0 J (by omega) hJ (by rw [band_zero]; rfl)
              (by rw [band_zero]; simp [links])) J (Nat.zero_le _) hJ
        have e : A (8 * 0 + 2) (8 * V + 7) ↔ A (8 * 0 + 6) (8 * V + 7) :=
          (joinR 0 V (by omega) (by rw [rights_line le_rfl, band_zero]; rfl)).trans
            ((link 0 (V + 1) (by omega) (by omega)
              (by rw [strip_right, band_zero]; simp [links])).trans
              (joinR 0 V (by omega) (by rw [rights_line le_rfl, band_zero]; rfl)).symm)
        intro i hi hl J hJ
        simp only [line, Bool.or_eq_true, beq_iff_eq] at hl
        rcases hl with rfl | rfl
        · exact h₂ J hJ
        · exact (h₆ J hJ).trans ((h₆ V le_rfl).symm.trans (e.symm.trans (h₂ V le_rfl)))
      | succ I ih =>
        have ih := ih (by omega)
        have hIK : I ≤ K := by omega
        have hb := band_le (K := K) (Nat.lt_succ_of_le hIK)
        have hb' := band_pos (K := K) hIK
        -- the first line starts where the last line of the block row above ends
        have inner : A (8 * (I + 1) + 0) (8 * 0 + 7) ↔ A 2 7 :=
          (link (I + 1) 0 (i := 0) (j := 5) (by omega) (by omega)
            (by rw [strip_zero]; rcases hb' with h | h <;> rw [h] <;> simp [links])).symm.trans
          ((joinD I 0 (by omega)
            (by rw [strip_zero]; rcases hb with h | h <;> rw [h] <;> rfl)).symm.trans
          ((link I 0 (i' := 6) (j' := 7) (by omega) (by omega)
            (by rw [strip_zero]; rcases hb with h | h <;> rw [h] <;> simp [links])).trans
          (ih 6 (by omega) (by rcases hb with h | h <;> rw [h] <;> rfl) 0 (Nat.zero_le _))))
        -- the outer wire
        have outer : A (8 * (I + 1) + 0) (8 * 0 + 3) ↔ A 2 7 := by
          refine (joinD I 0 (by omega)
            (by rw [strip_zero]; rcases hb with h | h <;> rw [h] <;> rfl)).symm.trans ?_
          rcases hb with h | h
          · exact (link I 0 (i' := 2) (j' := 7) (by omega) (by omega)
              (by rw [strip_zero, h]; simp [links])).trans
              (ih 2 (by omega) (by rw [h]; rfl) 0 (Nat.zero_le _))
          · exact (link I 0 (i' := 4) (j' := 7) (by omega) (by omega)
              (by rw [strip_zero, h]; simp [links])).trans
              (ih 4 (by omega) (by rw [h]; rfl) 0 (Nat.zero_le _))
        have l₀ : ∀ J ≤ V, (A (8 * (I + 1) + 0) (8 * J + 7) ↔ A 2 7) := fun J hJ =>
          (run (v := fun J => A (8 * (I + 1) + 0) (8 * J + 7)) (m := 0) (n := V)
            (fun J _ hJ => first I J hIK hJ) J (Nat.zero_le _) hJ).trans inner
        rcases Nat.lt_or_eq_of_le hIK with hk | rfl
        · have hm := band_mid hk
          have hgV := hg I hk
          have hf (J : ℕ) (hJ : J ≠ g I) : f (I + 1) (J + 1) = false :=
            decide_eq_false fun h => hJ (Nat.succ_injective h.2.2)
          have hf' : f (I + 1) (g I + 1) = true := decide_eq_true ⟨by omega, by omega, rfl⟩
          have hl (i : ℕ) (hi : i % 2 = 0) {J : ℕ} (hJ : J ≤ V) :
              rights (band K (I + 1)) (strip V J) i = true := by
            rw [rights_line hJ, hm]; simp [line, hi]
          have mids (i : ℕ) (hi : i = 2 ∨ i = 4) (J : ℕ) (hJ : J < V) (hJ' : J ≠ g I) :
              A (8 * (I + 1) + i) (8 * J + 7) ↔ A (8 * (I + 1) + i) (8 * (J + 1) + 7) :=
            pass (I + 1) J (by omega) hJ (by rw [hm]; rcases hi with rfl | rfl <;> rfl)
              (by rw [hm, hf J hJ']; rcases hi with rfl | rfl <;> simp [links])
          -- to the left of the flip
          have l₂ : ∀ J ≤ g I, (A (8 * (I + 1) + 2) (8 * J + 7) ↔ A 2 7) := fun J hJ =>
            (run (v := fun J => A (8 * (I + 1) + 2) (8 * J + 7)) (m := 0) (n := g I)
              (fun J _ hJ => mids 2 (.inl rfl) J (by omega) (by omega)) J (Nat.zero_le _)
                hJ).trans
              ((link (I + 1) 0 (i := 0) (j := 3) (by omega) (by omega)
                (by rw [strip_zero, hm]; simp [links])).symm.trans outer)
          have e₂ : A (8 * (I + 1) + 2) (8 * g I + 7) ↔ A (8 * (I + 1) + 4) (8 * g I + 7) :=
            (joinR (I + 1) (g I) (by omega) (hl 2 rfl hgV.le)).trans
              ((link (I + 1) (g I + 1) (by omega) (by omega)
                (by rw [strip_rail hgV, hm, hf']; simp [links])).trans
                (joinR (I + 1) (g I) (by omega) (hl 4 rfl hgV.le)).symm)
          have l₄ : ∀ J ≤ g I, (A (8 * (I + 1) + 4) (8 * J + 7) ↔ A 2 7) := by
            have h := run (v := fun J => A (8 * (I + 1) + 4) (8 * J + 7)) (m := 0) (n := g I)
              fun J _ hJ => mids 4 (.inr rfl) J (by omega) (by omega)
            exact fun J hJ => (h J (Nat.zero_le _) hJ).trans
              ((h (g I) (Nat.zero_le _) le_rfl).symm.trans (e₂.symm.trans (l₂ _ le_rfl)))
          -- to the right of the flip
          have r₂ : ∀ J, g I + 1 ≤ J → J ≤ V → (A (8 * (I + 1) + 2) (8 * J + 7) ↔ A 2 7) := by
            have h := run (v := fun J => A (8 * (I + 1) + 2) (8 * J + 7)) (m := g I + 1) (n := V)
              fun J h hJ => mids 2 (.inl rfl) J (by omega) (by omega)
            have e : A (8 * (I + 1) + 0) (8 * V + 7) ↔ A (8 * (I + 1) + 2) (8 * V + 7) :=
              (joinR (I + 1) V (by omega) (hl 0 rfl le_rfl)).trans
                ((link (I + 1) (V + 1) (by omega) (by omega)
                  (by rw [strip_right, hm]; simp [links])).trans
                  (joinR (I + 1) V (by omega) (hl 2 rfl le_rfl)).symm)
            exact fun J h₁ hJ => (h J h₁ hJ).trans
              ((h V hgV le_rfl).symm.trans (e.symm.trans (l₀ V le_rfl)))
          have r₄ : ∀ J, g I + 1 ≤ J → J ≤ V → (A (8 * (I + 1) + 4) (8 * J + 7) ↔ A 2 7) := by
            have h := run (v := fun J => A (8 * (I + 1) + 4) (8 * J + 7)) (m := g I + 1) (n := V)
              fun J h hJ => mids 4 (.inr rfl) J (by omega) (by omega)
            exact fun J h₁ hJ => (h J h₁ hJ).trans
              ((link (I + 1) (g I + 1) (i := 2) (j := 7) (by omega) (by omega)
                (by rw [strip_rail hgV, hm, hf']; simp [links])).symm.trans (r₂ _ le_rfl hgV))
          have l₆ : ∀ J ≤ V, (A (8 * (I + 1) + 6) (8 * J + 7) ↔ A 2 7) := by
            have h := run (v := fun J => A (8 * (I + 1) + 6) (8 * J + 7)) (m := 0) (n := V)
              fun J _ hJ => pass (I + 1) J (by omega) hJ (by rw [hm]; rfl)
                (by rw [hm]; cases f (I + 1) (J + 1) <;> simp [links])
            have e : A (8 * (I + 1) + 4) (8 * V + 7) ↔ A (8 * (I + 1) + 6) (8 * V + 7) :=
              (joinR (I + 1) V (by omega) (hl 4 rfl le_rfl)).trans
                ((link (I + 1) (V + 1) (by omega) (by omega)
                  (by rw [strip_right, hm]; simp [links])).trans
                  (joinR (I + 1) V (by omega) (hl 6 rfl le_rfl)).symm)
            exact fun J hJ => (h J (Nat.zero_le _) hJ).trans
              ((h V (Nat.zero_le _) le_rfl).symm.trans (e.symm.trans (r₄ V hgV le_rfl)))
          intro i hi hli J hJ
          rw [hm] at hli
          simp only [line, beq_iff_eq] at hli
          obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by omega
          · exact l₀ J hJ
          · rcases Nat.lt_or_ge (g I) J with h | h
            exacts [r₂ J h hJ, l₂ J h]
          · rcases Nat.lt_or_ge (g I) J with h | h
            exacts [r₄ J h hJ, l₄ J h]
          · exact l₆ J hJ
        · have hm : band I (I + 1) = .bot := band_last
          have l₄ : ∀ J ≤ V, (A (8 * (I + 1) + 4) (8 * J + 7) ↔ A 2 7) := fun J hJ =>
            (run (v := fun J => A (8 * (I + 1) + 4) (8 * J + 7)) (m := 0) (n := V)
              (fun J _ hJ => pass (I + 1) J (by omega) hJ (by rw [hm]; rfl)
                (by rw [hm]; simp [links])) J (Nat.zero_le _) hJ).trans
              ((link (I + 1) 0 (i := 0) (j := 3) (by omega) (by omega)
                (by rw [strip_zero, hm]; simp [links])).symm.trans outer)
          intro i hi hli J hJ
          rw [hm] at hli
          simp only [line, Bool.or_eq_true, beq_iff_eq] at hli
          rcases hli with rfl | rfl
          exacts [l₀ J hJ, l₄ J hJ]
    have base (r c : ℕ) (hr : inSet K V F r c = true) : A r c ↔ A 2 7 := by
      obtain ⟨I, i, hi, rfl⟩ := split r
      obtain ⟨J, j, hj, rfl⟩ := split c
      rw [inSet_block I J hi hj] at hr
      obtain ⟨p, hp, hpath⟩ := List.any_eq_true.mp ((good I J).cover i hi j hj hr)
      have hpath := List.contains_iff_mem.mp hpath
      simp only [ends, List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        List.mem_ite_nil_right, List.mem_singleton] at hp
      rcases hp with ⟨k, ⟨hk, hl⟩, rfl⟩ | ⟨k, ⟨hk, hl⟩, rfl⟩ | ⟨hb, rfl⟩
      · rw [← mem_path (closed I J) hk (by omega) hpath]
        cases J with
        | zero => rw [strip_zero] at hl; cases hl
        | succ J =>
          rw [lefts_succ] at hl
          obtain ⟨h₁, h₂, h₃⟩ := of_rights hl
          exact (joinR I J hk hl).symm.trans (lines I h₁ k hk h₃ J h₂)
      · rw [← mem_path (closed I J) hk (by omega) hpath]
        obtain ⟨h₁, h₂, h₃⟩ := of_rights hl
        exact lines I h₁ k hk h₃ J h₂
      · rw [← mem_path (closed I J) (by omega) (by omega) hpath, joinD I J (by omega) hb]
        obtain ⟨hI, J', rfl, hJ⟩ := of_bots hb
        have hl : line (band K (I + 1)) 0 = true := by
          rcases band_pos hI with h | h <;> rw [h] <;> rfl
        exact (joinR (I + 1) J' (by omega) (by rw [rights_line hJ.le, hl])).symm.trans
          (lines (I + 1) (by omega) 0 (by omega) hl J' hJ.le)
    exact fun r c r' c' h h' => (base r c h).trans (base r' c' h').symm

end

end MetaMathlibExt.Complexity.NPComplete.GridGraphHamiltonianCircuit.Blocks
