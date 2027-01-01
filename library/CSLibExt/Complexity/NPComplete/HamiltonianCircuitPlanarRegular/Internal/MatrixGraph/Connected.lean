/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph.Tours
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.TwoFactor

/-!
# The columns that give a Hamiltonian cycle

The tour of a set `U` of columns is connected if and only if every row of the matrix has exactly one
true entry in a column of `U`. With `Tours` this gives `graph_isHamiltonian_iff`.

Connectedness is used in the form of closed sets, sets of vertices that no edge of the tour leaves
(`Closed`). If a row has no such entry, or two of them, then there is a closed set that contains
some but not all vertices (`closed_cutRow`, `closed_cutSeg`). If every row has exactly one, then a
closed set with a vertex in the first row contains all vertices (`Closed.all`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph

open Kind

variable {B : ℕ → ℕ → Bool} {m n : ℕ} {U : ℕ → Bool} {S : Vtx → Prop} {i j : ℕ} {t t' : Kind}
  {u v : Vtx}

/- No edge of the tour of `U` leaves the set `S`. -/
def Closed (B : ℕ → ℕ → Bool) (m n : ℕ) (U : ℕ → Bool) (S : Vtx → Prop) : Prop :=
  ∀ ⦃u v⦄, IsVtx m n u → v ∈ tourNbrs B m n U u → S u → S v

/-! ### No flip, or two flips next to each other -/

/- The rows up to `i`, without the paths below row `i` that belong to the next row. -/
private def cutRow (U : ℕ → Bool) (i : ℕ) (v : Vtx) : Prop :=
  v.1 < i ∨ v.1 = i ∧ (v.2.2 ∈ [y0, y1, y2, y3] → U v.2.1 = false)

private theorem closed_cutRow (hi : i < m) (h : ∀ j < n, ¬(B i j = true ∧ U j = true)) :
    Closed B m n U (cutRow U i) := by
  rintro ⟨a, j, t⟩ w ⟨h₁, h₂, h₃, h₄⟩ hw hS
  have := h j h₂
  dsimp only at h₁ h₂ h₃ h₄
  cases t <;> simp only [tourNbrs, nbrs] at hw <;> (try split_ifs at hw) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;> casesm* _ ∨ _ <;> subst hw <;>
    simp only [cutRow] at hS ⊢ <;> grind

/- The part between flips in the columns `a < b` below row `i`: the lower line of row `i` and the
upper line of row `i + 1`, with the paths that they use. -/
private def cutSeg (U : ℕ → Bool) (i a b : ℕ) : Vtx → Prop
  | (k, j, b0) | (k, j, b1) | (k, j, b2) | (k, j, b3) | (k, j, z0) | (k, j, z1) | (k, j, z2)
  | (k, j, z3) | (k, j, y0) | (k, j, y1) | (k, j, y2) | (k, j, y3) => k = i ∧ a < j ∧ j ≤ b
  | (k, j, b4) | (k, j, b5) => k = i ∧ a ≤ j ∧ j < b
  | (k, j, a0) | (k, j, a1) | (k, j, a2) | (k, j, a3) | (k, j, a4) => k = i + 1 ∧ a < j ∧ j ≤ b
  | (k, j, a5) | (k, j, a6) | (k, j, a7) => k = i + 1 ∧ a ≤ j ∧ j < b
  | (k, j, x0) | (k, j, x1) | (k, j, x2) | (k, j, x3) =>
    (k = i ∧ U j = true ∨ k = i + 1 ∧ U j = false) ∧ a < j ∧ j ≤ b
  | (_, _, l0) | (_, _, l1) | (_, _, l2) | (_, _, r) => False

private theorem closed_cutSeg {a b : ℕ} (hi : i < m) (hb : b < n) (ha : B i a = true ∧ U a = true)
    (hb' : B i b = true ∧ U b = true) (h : ∀ j, a < j → j < b → ¬(B i j = true ∧ U j = true)) :
    Closed B m n U (cutSeg U i a b) := by
  rintro ⟨k, j, t⟩ w ⟨h₁, h₂, h₃, h₄⟩ hw hS
  dsimp only at h₁ h₂ h₃ h₄ hS
  have := h j
  cases t <;> simp only [tourNbrs, nbrs] at hw <;> (try split_ifs at hw) <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw <;> casesm* _ ∨ _ <;> subst hw <;>
    simp only [cutSeg] at hS ⊢ <;> grind

/- If the tour has no proper closed set, then every row has exactly one entry in a column of `U`. -/
private theorem existsUnique_of_closed (hn : 0 < n)
    (hc : ∀ S, Closed B m n U S → (∃ u, IsVtx m n u ∧ S u) → ∀ v, IsVtx m n v → S v) (hi : i < m) :
    ∃! j, j < n ∧ B i j = true ∧ U j = true := by
  have two {a b : ℕ} (hab : a < b) (hb : b < n) (ha : B i a = true ∧ U a = true)
      (hb' : B i b = true ∧ U b = true) : False := by
    have hex : ∃ c, a < c ∧ B i c = true ∧ U c = true := ⟨b, hab, hb'⟩
    have hle := Nat.find_min' hex ⟨hab, hb'⟩
    have := hc _ (closed_cutSeg hi (hle.trans_lt hb) ha (Nat.find_spec hex).2
        fun j hj hj' h => Nat.find_min hex hj' ⟨hj, h⟩)
      ⟨(i, a, b4), isVtx_of_notMem hi.le (hab.trans hb) (by decide), rfl, le_rfl,
        (Nat.find_spec hex).1⟩
      (i, a, b3) (isVtx_of_notMem hi.le (hab.trans hb) (by decide))
    exact lt_irrefl a this.2.1
  by_cases h : ∃ j < n, B i j = true ∧ U j = true
  · obtain ⟨j, hj, hj'⟩ := h
    refine ⟨j, ⟨hj, hj'⟩, fun k ⟨hk, hk'⟩ => ?_⟩
    rcases lt_trichotomy j k with h | h | h
    exacts [(two h hk hj' hk').elim, h.symm, (two h hj hk' hj').elim]
  · have := hc _ (closed_cutRow hi fun j hj hh => h ⟨j, hj, hh⟩)
      ⟨(i, 0, a0), isVtx_of_notMem hi.le hn (by decide), by simp [cutRow]⟩
      (i + 1, 0, a0) (isVtx_of_notMem hi hn (by decide))
    simp [cutRow] at this

/-! ### One flip between neighbouring tracks -/

/- Pairs of kinds that are neighbours on every tour, in the same cell. -/
private def links : List (Kind × Kind) := [(a1, a2), (a2, a3), (a3, a4), (a5, a6), (a6, a7),
  (b1, b2), (b2, b3), (b4, b5), (x0, x1), (x1, x2), (x2, x3), (y0, y1), (y1, y2), (y2, y3),
  (z0, z1), (z1, z2), (z2, z3), (l0, l1), (l1, l2)]

private theorem mem_tourNbrs_of_links (h : (t, t') ∈ links) (hu : IsVtx m n (i, j, t)) :
    (i, j, t') ∈ tourNbrs B m n U (i, j, t) := by
  replace hu := hu.2.2.2
  simp only [links, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [tourNbrs, nbrs] <;> (try split_ifs) <;> simp_all

/- A line that is cut in column `w` only: the values `f j` and `g j` belong to the two halves of the
line in column `j`. -/
private theorem cut_line {f g : ℕ → Prop} {w : ℕ} (hw : w < n) (h₁ : ∀ j < n, j ≠ w → (f j ↔ g j))
    (h₂ : ∀ j, j + 1 < n → (g j ↔ f (j + 1))) :
    (f w ↔ f 0) ∧ (g w ↔ g (n - 1)) ∧ (f 0 → g (n - 1) → ∀ j < n, f j ∧ g j) := by
  have a : ∀ j ≤ w, f j ↔ f 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => intro hj; rw [← h₂ j (by omega), ← h₁ j (by omega) (by omega), ih (by omega)]
  have b : ∀ k j, j + k = n - 1 → w ≤ j → (g j ↔ g (n - 1)) := by
    intro k
    induction k with
    | zero => rintro j rfl _; rfl
    | succ k ih =>
      intro j hj hwj
      rw [h₂ j (by omega), h₁ (j + 1) (by omega) (by omega), ih (j + 1) (by omega) (by omega)]
  have b {j} (hj : j < n) (hwj : w ≤ j) := b (n - 1 - j) j (by omega) hwj
  refine ⟨a w le_rfl, b hw le_rfl, fun hf hg j hj => ?_⟩
  rcases lt_trichotomy j w with h | rfl | h
  · have := (a j h.le).mpr hf
    exact ⟨this, (h₁ j hj h.ne).mp this⟩
  · exact ⟨(a j le_rfl).mpr hf, (b hj le_rfl).mpr hg⟩
  · have := (b hj h.le).mpr hg
    exact ⟨(h₁ j hj h.ne').mpr this, this⟩

namespace Closed

variable (hS : Closed B m n U S) (hB : ∀ i j, B i j = true → i < m)

include hS hB

private theorem iff (hu : IsVtx m n u) (h : v ∈ tourNbrs B m n U u) : S u ↔ S v :=
  ⟨hS hu h, hS (nbrs_symm hB hu (mem_nbrs_of_mem_tourNbrs h)).1 (tourNbrs_symm hB hu h)⟩

private theorem link_vtx (hu : IsVtx m n (i, j, t)) (h : (t, t') ∈ links) :
    S (i, j, t) ↔ S (i, j, t') :=
  hS.iff hB hu (mem_tourNbrs_of_links h hu)

private theorem path_y (hi : i < m) (hj : j < n) : S (i, j, y0) ↔ S (i, j, y3) := by
  have ok (t) (ht : t ∉ [l0, l1, l2, r]) := isVtx_of_lt hi hj ht
  rw [hS.link_vtx hB (ok y0 (by decide)) (t' := y1) (by decide),
    hS.link_vtx hB (ok y1 (by decide)) (t' := y2) (by decide),
    hS.link_vtx hB (ok y2 (by decide)) (t' := y3) (by decide)]

variable (hi : i ≤ m) (hj : j < n)

include hi hj

private theorem link (t t' : Kind) (h : (t, t') ∈ links ∧ t ∉ [y0, y1, y2, y3, l0, l1, l2, r]) :
    S (i, j, t) ↔ S (i, j, t') := hS.link_vtx hB (isVtx_of_notMem hi hj h.2) h.1

private theorem path_x : S (i, j, x0) ↔ S (i, j, x3) := by
  rw [hS.link hB hi hj x0 x1 (by decide), hS.link hB hi hj x1 x2 (by decide),
    hS.link hB hi hj x2 x3 (by decide)]

private theorem path_z : S (i, j, z0) ↔ S (i, j, z3) := by
  rw [hS.link hB hi hj z0 z1 (by decide), hS.link hB hi hj z1 z2 (by decide),
    hS.link hB hi hj z2 z3 (by decide)]

/- The upper line on both sides of its gap. -/
private theorem upper : S (i, j, a0) ↔ S (i, j, a4) := by
  have ok (t) (ht : t ∉ [y0, y1, y2, y3, l0, l1, l2, r]) := isVtx_of_notMem hi hj ht
  rw [← hS.link hB hi hj a3 a4 (by decide), ← hS.link hB hi hj a2 a3 (by decide),
    ← hS.link hB hi hj a1 a2 (by decide)]
  cases hU : U j with
  | false =>
    rw [hS.iff hB (v := (i, j, x0)) (ok a0 (by decide)) (by simp [tourNbrs, nbrs, hU]),
      hS.iff hB (v := (i, j, x3)) (ok a1 (by decide)) (by simp [tourNbrs, nbrs, hU]),
      hS.path_x hB hi hj]
  | true =>
    rcases i with _ | i
    · exact hS.iff hB (ok _ (by decide)) (by simp [tourNbrs, nbrs, hU])
    · rw [hS.iff hB (v := (i, j, y0)) (ok a0 (by decide)) (by simp [tourNbrs, nbrs, hU]),
        hS.iff hB (v := (i, j, y3)) (ok a1 (by decide)) (by simp [tourNbrs, nbrs, hU]),
        hS.path_y hB (by omega) hj]

/- The lower line on both sides of its gap. -/
private theorem lower : S (i, j, b0) ↔ S (i, j, b3) := by
  have ok (t) (ht : t ∉ [y0, y1, y2, y3, l0, l1, l2, r]) := isVtx_of_notMem hi hj ht
  rw [← hS.link hB hi hj b2 b3 (by decide), ← hS.link hB hi hj b1 b2 (by decide)]
  cases hU : U j with
  | true =>
    rw [hS.iff hB (v := (i, j, x0)) (ok b0 (by decide)) (by simp [tourNbrs, nbrs, hU]),
      hS.path_x hB hi hj]
    cases hb : B i j with
    | false => exact (hS.iff hB (ok b1 (by decide)) (by simp [tourNbrs, nbrs, hU, hb])).symm
    | true =>
      rw [hS.iff hB (v := (i, j, z3)) (ok x3 (by decide)) (by simp [tourNbrs, nbrs, hU, hb]),
        hS.iff hB (v := (i, j, z0)) (ok b1 (by decide)) (by simp [tourNbrs, nbrs, hU, hb]),
        hS.path_z hB hi hj]
  | false =>
    rcases hi.eq_or_lt with rfl | hi'
    · exact hS.iff hB (ok _ (by decide)) (by simp [tourNbrs, nbrs, hU])
    · rw [hS.iff hB (v := (i, j, y0)) (ok b0 (by decide)) (by simp [tourNbrs, nbrs, hU, hi'.ne]),
        hS.iff hB (v := (i, j, y3)) (ok b1 (by decide)) (by simp [tourNbrs, nbrs, hU, hi'.ne]),
        hS.path_y hB hi' hj]

/- Without a flip, both halves of a line belong together. -/
private theorem upper_cut (h : i ≠ 0 → ¬(B (i - 1) j = true ∧ U j = true)) :
    S (i, j, a0) ↔ S (i, j, a5) := by
  rw [hS.upper hB hi hj]
  refine hS.iff hB (isVtx_of_notMem hi hj (by decide)) ?_
  simp only [tourNbrs, nbrs]
  grind

private theorem lower_cut (h : ¬(B i j = true ∧ U j = true)) : S (i, j, b0) ↔ S (i, j, b4) := by
  have ok (t) (ht : t ∉ [y0, y1, y2, y3, l0, l1, l2, r]) := isVtx_of_notMem hi hj ht
  rw [hS.lower hB hi hj, hS.iff hB (v := (i, j, z0)) (ok b3 (by decide))
      (by simp only [tourNbrs, nbrs]; grind),
    hS.iff hB (v := (i, j, z3)) (ok b4 (by decide)) (by simp only [tourNbrs, nbrs]; grind),
    hS.path_z hB hi hj]

/- A flip joins the lower line of a row to the upper line of the next one. -/
private theorem flip (h : B i j = true ∧ U j = true) :
    (S (i, j, b0) ↔ S (i + 1, j, a0)) ∧ (S (i, j, b4) ↔ S (i + 1, j, a5)) := by
  rw [hS.lower hB hi hj, hS.upper hB (hB i j h.1) hj]
  constructor <;>
    exact hS.iff hB (isVtx_of_notMem hi hj (by decide)) (by simp [tourNbrs, nbrs, h])

/- The lines go on in the next cell. -/
private theorem next (h : j + 1 < n) :
    (S (i, j, a5) ↔ S (i, j + 1, a0)) ∧ (S (i, j, b4) ↔ S (i, j + 1, b0)) := by
  rw [hS.link hB hi hj a5 a6 (by decide), hS.link hB hi hj a6 a7 (by decide),
    hS.link hB hi hj b4 b5 (by decide)]
  constructor <;>
    exact hS.iff hB (isVtx_of_notMem hi hj (by decide)) (by simp [tourNbrs, nbrs, h.ne])

omit hj in
/- The two lines of a row are joined at both ends. -/
private theorem ends (hn : 0 < n) :
    (S (i, 0, a0) ↔ S (i, 0, b0)) ∧ (S (i, n - 1, a5) ↔ S (i, n - 1, b4)) := by
  have hj : n - 1 < n := by omega
  have e : n - 1 + 1 = n := by omega
  have ok (t) (ht : t ∉ [y0, y1, y2, y3]) : IsVtx m n (i, 0, t) :=
    ⟨hi, hn, fun h => absurd h ht, fun _ => rfl⟩
  constructor
  · rw [← hS.iff hB (u := (i, 0, l0)) (ok _ (by decide)) (by simp [tourNbrs, nbrs]),
      hS.link_vtx hB (ok l0 (by decide)) (t' := l1) (by decide),
      hS.link_vtx hB (ok l1 (by decide)) (t' := l2) (by decide)]
    exact hS.iff hB (ok _ (by decide)) (by simp [tourNbrs, nbrs])
  · rw [hS.link hB hi hj a5 a6 (by decide), hS.link hB hi hj a6 a7 (by decide),
      hS.link hB hi hj b4 b5 (by decide),
      ← hS.iff hB (u := (i, 0, r)) (ok _ (by decide)) (by simp [tourNbrs, nbrs])]
    exact hS.iff hB (ok _ (by decide)) (by simp [tourNbrs, nbrs])

omit hi hj in
/- With one flip below every row but the last, a closed set with a vertex in the first row contains
all vertices. -/
private theorem all (hn : 0 < n) (hex : ∀ i < m, ∃ w < n, (B i w = true ∧ U w = true) ∧
    ∀ k < n, k ≠ w → ¬(B i k = true ∧ U k = true)) (h0 : S (0, 0, a0)) :
    ∀ v, IsVtx m n v → S v := by
  -- the upper and the lower line of a row, when there is no flip outside column `w`
  have up {i w : ℕ} (hi : i ≤ m) (hw : w < n)
      (h : i ≠ 0 → ∀ k < n, k ≠ w → ¬(B (i - 1) k = true ∧ U k = true)) :=
    cut_line (f := fun j => S (i, j, a0)) (g := fun j => S (i, j, a5)) hw
      (fun j hj hjw => hS.upper_cut hB hi hj fun h0 => h h0 j hj hjw)
      (fun j hj => (hS.next hB hi (by omega) hj).1)
  have low {i w : ℕ} (hi : i ≤ m) (hw : w < n)
      (h : ∀ k < n, k ≠ w → ¬(B i k = true ∧ U k = true)) :=
    cut_line (f := fun j => S (i, j, b0)) (g := fun j => S (i, j, b4)) hw
      (fun j hj hjw => hS.lower_cut hB hi hj (h j hj hjw))
      (fun j hj => (hS.next hB hi (by omega) hj).2)
  -- both ends of every row
  have row : ∀ i ≤ m, S (i, 0, a0) ∧ S (i, n - 1, a5) := by
    intro i
    induction i with
    | zero =>
      intro hm
      have h₁ := up hm (show n - 1 < n by omega) (by simp)
      have h₂ := hS.upper_cut hB hm (show n - 1 < n by omega) (by simp)
      exact ⟨h0, h₂.mp (h₁.1.mpr h0)⟩
    | succ i ih =>
      intro hi
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      rw [(hS.ends hB (by omega) hn).1] at h₁
      rw [(hS.ends hB (by omega) hn).2] at h₂
      obtain ⟨w, hw, hf, hu⟩ := hex i hi
      have hl := low (by omega) hw hu
      have hu := up hi hw (by simpa using hu)
      have hF := hS.flip hB (by omega) hw hf
      exact ⟨hu.1.mp (hF.1.mp (hl.1.mpr h₁)), hu.2.1.mp (hF.2.mp (hl.2.1.mpr h₂))⟩
  have line {i j : ℕ} (hi : i ≤ m) (hj : j < n) :
      (S (i, j, a0) ∧ S (i, j, a5)) ∧ S (i, j, b0) ∧ S (i, j, b4) := by
    obtain ⟨h₁, h₂⟩ := row i hi
    constructor
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · exact (up hi hn (by simp)).2.2 h₁ h₂ j hj
      · obtain ⟨w, hw, -, hu⟩ := hex (i - 1) (by omega)
        exact (up hi hw fun _ => hu).2.2 h₁ h₂ j hj
    · rw [(hS.ends hB hi hn).1] at h₁
      rw [(hS.ends hB hi hn).2] at h₂
      rcases hi.eq_or_lt with rfl | h
      · refine (low hi hn fun k _ _ h => ?_).2.2 h₁ h₂ j hj
        exact lt_irrefl _ (hB _ k h.1)
      · obtain ⟨w, hw, -, hu⟩ := hex i h
        exact (low hi hw hu).2.2 h₁ h₂ j hj
  -- every other vertex is joined to one of these
  rintro ⟨i, j, t⟩ ho
  obtain ⟨hi, hj, hy, hl⟩ := id ho
  dsimp only at hi hj hy hl
  obtain ⟨⟨h₀, h₅⟩, k₀, k₄⟩ := line hi hj
  have ok (t) (ht : t ∉ [y0, y1, y2, y3, l0, l1, l2, r]) := isVtx_of_notMem hi hj ht
  have link := hS.link hB hi hj
  have h₄ := (hS.upper hB hi hj).mp h₀
  have h₃ := (link a3 a4 (by decide)).mpr h₄
  have h₂ := (link a2 a3 (by decide)).mpr h₃
  have h₁ := (link a1 a2 (by decide)).mpr h₂
  have h₆ := (link a5 a6 (by decide)).mp h₅
  have h₇ := (link a6 a7 (by decide)).mp h₆
  have k₃ := (hS.lower hB hi hj).mp k₀
  have k₂ := (link b2 b3 (by decide)).mpr k₃
  have k₁ := (link b1 b2 (by decide)).mpr k₂
  have k₅ := (link b4 b5 (by decide)).mp k₄
  have sx₀ : S (i, j, x0) := by
    cases hU : U j with
    | true => exact hS (ok b0 (by decide)) (by simp [tourNbrs, nbrs, hU]) k₀
    | false => exact hS (ok a0 (by decide)) (by simp [tourNbrs, nbrs, hU]) h₀
  have sx₁ := (link x0 x1 (by decide)).mp sx₀
  have sx₂ := (link x1 x2 (by decide)).mp sx₁
  have sx₃ := (link x2 x3 (by decide)).mp sx₂
  have sz₀ : S (i, j, z0) := by
    by_cases h : B i j = true ∧ U j = true
    · exact hS (ok b1 (by decide)) (by simp [tourNbrs, nbrs, h]) k₁
    · exact hS (ok b3 (by decide)) (by simp only [tourNbrs, nbrs]; grind) k₃
  have sz₁ := (link z0 z1 (by decide)).mp sz₀
  have sz₂ := (link z1 z2 (by decide)).mp sz₁
  have sz₃ := (link z2 z3 (by decide)).mp sz₂
  have sy (him : i < m) : S (i, j, y0) ∧ S (i, j, y1) ∧ S (i, j, y2) ∧ S (i, j, y3) := by
    have ok' (t) (ht : t ∉ [l0, l1, l2, r]) := isVtx_of_lt him hj ht
    have sy₀ : S (i, j, y0) := by
      cases hU : U j with
      | true =>
        exact hS (isVtx_of_notMem (t := a0) him hj (by decide)) (by simp [tourNbrs, nbrs, hU])
          (line him hj).1.1
      | false => exact hS (ok b0 (by decide)) (by simp [tourNbrs, nbrs, hU, him.ne]) k₀
    have sy₁ := (hS.link_vtx hB (ok' y0 (by decide)) (t' := y1) (by decide)).mp sy₀
    have sy₂ := (hS.link_vtx hB (ok' y1 (by decide)) (t' := y2) (by decide)).mp sy₁
    exact ⟨sy₀, sy₁, sy₂, (hS.link_vtx hB (ok' y2 (by decide)) (t' := y3) (by decide)).mp sy₂⟩
  have sl (hj0 : j = 0) : S (i, j, l0) ∧ S (i, j, l1) ∧ S (i, j, l2) ∧ S (i, j, r) := by
    subst hj0
    have ok' (t) (ht : t ∉ [y0, y1, y2, y3]) : IsVtx m n (i, 0, t) :=
      ⟨hi, hn, fun h => absurd h ht, fun _ => rfl⟩
    have sl₀ := (hS.iff hB (ok' l0 (by decide)) (by simp [tourNbrs, nbrs])).mpr h₀
    have sl₁ := (hS.link_vtx hB (ok' l0 (by decide)) (t' := l1) (by decide)).mp sl₀
    refine ⟨sl₀, sl₁, (hS.link_vtx hB (ok' l1 (by decide)) (t' := l2) (by decide)).mp sl₁, ?_⟩
    have hn' : n - 1 < n := by omega
    refine (hS.iff hB (v := (i, n - 1, a7)) (ok' r (by decide)) (by simp [tourNbrs, nbrs])).mpr ?_
    rw [← hS.link hB hi hn' a6 a7 (by decide), ← hS.link hB hi hn' a5 a6 (by decide)]
    exact (line hi hn').1.2
  cases t <;> first
    | assumption
    | exact (sy (hy (by decide))).1
    | exact (sy (hy (by decide))).2.1
    | exact (sy (hy (by decide))).2.2.1
    | exact (sy (hy (by decide))).2.2.2
    | exact (sl (hl (by decide))).1
    | exact (sl (hl (by decide))).2.1
    | exact (sl (hl (by decide))).2.2.1
    | exact (sl (hl (by decide))).2.2.2

end Closed

/-! ### Hamiltonian cycles -/

/- The tour of `U` as a graph. -/
private def tour (B : ℕ → ℕ → Bool) (m n : ℕ) (hB : ∀ i j, B i j = true → i < m) (U : ℕ → Bool) :
    SimpleGraph {v : Vtx // IsVtx m n v} where
  Adj u v := v.1 ∈ tourNbrs B m n U u.1
  symm := ⟨fun u _ h => tourNbrs_symm hB u.2 h⟩
  loopless := ⟨fun _ h => by simpa using color_of_mem_nbrs (mem_nbrs_of_mem_tourNbrs h)⟩

variable {hB : ∀ i j, B i j = true → i < m}

private theorem tour_ncard (v : {v : Vtx // IsVtx m n v}) :
    ((tour B m n hB U).neighborSet v).ncard = 2 := by
  obtain ⟨a, b, e, hab⟩ := tourNbrs_eq B m n U v.1
  have ok {c : Vtx} (hc : c ∈ [a, b]) : IsVtx m n c :=
    (nbrs_symm hB v.2 (mem_nbrs_of_mem_tourNbrs (e ▸ hc))).1
  refine Set.ncard_eq_two.mpr ⟨⟨a, ok (by simp)⟩, ⟨b, ok (by simp)⟩, by simpa using hab, ?_⟩
  ext w
  change w.1 ∈ tourNbrs B m n U v.1 ↔ _
  rw [e]
  simp [Subtype.ext_iff]

theorem three_le_card_vtx [Fintype {v : Vtx // IsVtx m n v}] (hn : 0 < n) :
    3 ≤ Fintype.card {v : Vtx // IsVtx m n v} := by
  let f (t : Fin 3) : {v : Vtx // IsVtx m n v} :=
    ⟨(0, 0, [a0, a1, a2].get t), isVtx_of_notMem m.zero_le hn (by revert t; decide)⟩
  have hf : Function.Injective f := fun s t h =>
    (by decide : Function.Injective [a0, a1, a2].get) (congrArg (·.1.2.2) h)
  simpa using Fintype.card_le_of_injective f hf

/- **The graph of a matrix is Hamiltonian if and only if some set of columns contains exactly one
true entry of every row.** -/
theorem graph_isHamiltonian_iff [Fintype {v : Vtx // IsVtx m n v}] (hn : 0 < n) :
    (graph B m n hB).IsHamiltonian ↔
      ∃ U : ℕ → Bool, ∀ i < m, ∃! j, j < n ∧ B i j = true ∧ U j = true := by
  rw [isHamiltonian_iff_exists_two_factor (three_le_card_vtx hn)]
  constructor
  · rintro ⟨H, hH, hc, h2⟩
    have T := isTwoFactor_of_ncard hH h2
    refine ⟨IsTwoFactor.chosen fun u v => ∃ hu hv, H.Adj ⟨u, hu⟩ ⟨v, hv⟩, fun i hi =>
      existsUnique_of_closed hn (fun S hS => ?_) hi⟩
    rintro ⟨u, hu, hSu⟩ v hv
    obtain ⟨p⟩ := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    have step {a b : {v : Vtx // IsVtx m n v}} (p : H.Walk a b) : S a.1 → S b.1 := by
      induction p with
      | nil => exact id
      | cons h _ ih => exact fun ha => ih (hS (Subtype.prop _)
          (T.mem_tourNbrs hB (Subtype.prop _) ⟨_, _, h⟩) ha)
    exact step p hSu
  · rintro ⟨U, hU⟩
    let o : {v : Vtx // IsVtx m n v} := ⟨(0, 0, a0), isVtx_of_notMem m.zero_le hn (by decide)⟩
    refine ⟨tour B m n hB U, fun u v h => mem_nbrs_of_mem_tourNbrs h, ?_, tour_ncard⟩
    have hS : Closed B m n U fun v => ∃ hv, (tour B m n hB U).Reachable o ⟨v, hv⟩ := by
      rintro u w hu hw ⟨_, hr⟩
      exact ⟨(nbrs_symm hB hu (mem_nbrs_of_mem_tourNbrs hw)).1,
        hr.trans (SimpleGraph.Adj.reachable hw)⟩
    have all := hS.all hB hn (fun i hi => by
      obtain ⟨j, ⟨hj, hj'⟩, hu⟩ := hU i hi
      exact ⟨j, hj, hj', fun k hk hkj hk' => hkj (hu k ⟨hk, hk'⟩)⟩) ⟨o.2, .rfl⟩
    have reach (v) : (tour B m n hB U).Reachable o v := (all v.1 v.2).2
    have : Nonempty {v : Vtx // IsVtx m n v} := ⟨o⟩
    exact ⟨fun u v => (reach u).symm.trans (reach v)⟩

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph
