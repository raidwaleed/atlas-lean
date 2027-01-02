/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph
public import Mathlib.Data.Set.Card

/-!
# The two-factors of the graph of a matrix

A two-factor of `graph B m n` is a subgraph in which every vertex has exactly two neighbours. This
module shows that it is determined by the columns that it chooses: the neighbours of a vertex are
those of `tourNbrs` (`IsTwoFactor.mem_tourNbrs`).

At a vertex of degree three, the edge to the first neighbour is always used, because that neighbour
has degree two. The edges to the second and to the third neighbour form the rail of the column, and
exactly one of them is used. An edge of the rail is listed at the same position at both of its ends
(`nbrs_rail`), and so all vertices of the rail use the edge at the same position.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph

open Kind

variable {B : ℕ → ℕ → Bool} {m n : ℕ} {U : ℕ → Bool} {u v a b c : Vtx}

/- The first neighbour of a vertex of degree three has degree two; the other two are in the same
column, and they list the vertex at the position at which it lists them. -/
private theorem nbrs_rail (hu : IsVtx m n u) (h : nbrs B m n u = [a, b, c]) :
    (∃ p q, nbrs B m n a = [p, q]) ∧ (b.2.1 = u.2.1 ∧ ∃ p q, nbrs B m n b = [p, u, q]) ∧
      c.2.1 = u.2.1 ∧ ∃ p q, nbrs B m n c = [p, q, u] := by
  obtain ⟨i, j, t⟩ := u
  replace hu := hu.2.2.1
  dsimp only at hu
  cases t <;> simp only [nbrs] at h <;> (try split_ifs at h) <;>
    simp only [List.cons.injEq, reduceCtorEq, and_true, and_false] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> simp_all [nbrs] <;> omega

/-! ### The tour of a set of columns -/

/- The two neighbours of a vertex that are used when `U` is the set of chosen columns. -/
def tourNbrs (B : ℕ → ℕ → Bool) (m n : ℕ) (U : ℕ → Bool) (u : Vtx) : List Vtx :=
  match nbrs B m n u with
  | [a, b, c] => [a, if U u.2.1 then c else b]
  | l => l

private theorem tourNbrs_of_two (h : nbrs B m n u = [a, b]) : tourNbrs B m n U u = [a, b] := by
  simp [tourNbrs, h]

private theorem tourNbrs_of_three (h : nbrs B m n u = [a, b, c]) :
    tourNbrs B m n U u = [a, if U u.2.1 then c else b] := by
  simp [tourNbrs, h]

theorem tourNbrs_eq (B : ℕ → ℕ → Bool) (m n : ℕ) (U : ℕ → Bool) (u : Vtx) :
    ∃ a b, tourNbrs B m n U u = [a, b] ∧ a ≠ b := by
  have hd := nodup_nbrs B m n u
  rcases nbrs_eq B m n u with ⟨a, b, h⟩ | ⟨a, b, c, h⟩ <;> rw [h] at hd
  · exact ⟨a, b, tourNbrs_of_two h, by simpa using hd⟩
  · refine ⟨a, _, tourNbrs_of_three h, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hd
    split_ifs
    exacts [hd.1.2.1, hd.1.1]

theorem mem_nbrs_of_mem_tourNbrs (h : v ∈ tourNbrs B m n U u) : v ∈ nbrs B m n u := by
  rcases nbrs_eq B m n u with ⟨a, b, h'⟩ | ⟨a, b, c, h'⟩
  · rwa [tourNbrs_of_two h', ← h'] at h
  · rw [tourNbrs_of_three h'] at h
    grind

theorem tourNbrs_symm (hB : ∀ i j, B i j = true → i < m) (hu : IsVtx m n u)
    (h : v ∈ tourNbrs B m n U u) : u ∈ tourNbrs B m n U v := by
  obtain ⟨hv, h'⟩ := nbrs_symm hB hu (mem_nbrs_of_mem_tourNbrs h)
  rcases nbrs_eq B m n v with ⟨p, q, e⟩ | ⟨p, q, s, e⟩
  · rwa [tourNbrs_of_two e, ← e]
  rcases nbrs_eq B m n u with ⟨a, b, e'⟩ | ⟨a, b, c, e'⟩
  · -- `v` has degree three and `u` has degree two, so `u` is the first neighbour of `v`
    obtain ⟨-, ⟨-, q₁, q₂, hq⟩, -, s₁, s₂, hs⟩ := nbrs_rail hv e
    rw [tourNbrs_of_three e]
    grind
  · obtain ⟨⟨a₁, a₂, ha⟩, ⟨hb, b₁, b₂, hb'⟩, hc, c₁, c₂, hc'⟩ := nbrs_rail hu e'
    rw [tourNbrs_of_three e'] at h
    rw [tourNbrs_of_three e]
    grind

/-! ### Two-factors -/

/- The relation `h` gives every vertex exactly two of its neighbours. -/
structure IsTwoFactor (B : ℕ → ℕ → Bool) (m n : ℕ) (h : Vtx → Vtx → Prop) : Prop where
  symm : ∀ {u v}, h u v → h v u
  mem : ∀ {u v}, h u v → v ∈ nbrs B m n u
  two : ∀ {u a b}, IsVtx m n u → nbrs B m n u = [a, b] → h u a ∧ h u b
  three : ∀ {u a b c}, IsVtx m n u → nbrs B m n u = [a, b, c] → h u a → (h u b ↔ ¬h u c)

theorem isTwoFactor_of_ncard {hB : ∀ i j, B i j = true → i < m}
    {H : SimpleGraph {v : Vtx // IsVtx m n v}} (hH : H ≤ graph B m n hB)
    (h2 : ∀ v, (H.neighborSet v).ncard = 2) :
    IsTwoFactor B m n fun u v => ∃ hu hv, H.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  have mem {u v} (h : ∃ hu hv, H.Adj ⟨u, hu⟩ ⟨v, hv⟩) : v ∈ nbrs B m n u :=
    let ⟨_, _, h⟩ := h; hH h
  have key {u : Vtx} (hu : IsVtx m n u) : ∃ p q : Vtx, p ≠ q ∧
      ∀ v, (∃ hu hv, H.Adj ⟨u, hu⟩ ⟨v, hv⟩) ↔ v = p ∨ v = q := by
    obtain ⟨p, q, hpq, he⟩ := Set.ncard_eq_two.mp (h2 ⟨u, hu⟩)
    have hv (v) : H.Adj ⟨u, hu⟩ v ↔ v = p ∨ v = q := by
      rw [← SimpleGraph.mem_neighborSet, he]; rfl
    refine ⟨p.1, q.1, fun h => hpq (Subtype.ext h), fun v => ⟨fun ⟨_, hv', h⟩ => ?_, ?_⟩⟩
    · exact ((hv _).mp h).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      exacts [⟨hu, p.2, (hv p).mpr (.inl rfl)⟩, ⟨hu, q.2, (hv q).mpr (.inr rfl)⟩]
  refine ⟨fun ⟨hu, hv, h⟩ => ⟨hv, hu, h.symm⟩, mem, fun {u a b} hu h => ?_,
    fun {u a b c} hu h ha => ?_⟩ <;>
  · obtain ⟨p, q, hpq, hk⟩ := key hu
    have hp := mem ((hk p).mpr (.inl rfl))
    have hq := mem ((hk q).mpr (.inr rfl))
    have hd := nodup_nbrs B m n u
    rw [h] at hp hq hd
    simp only [hk] at *
    grind

namespace IsTwoFactor

variable {h : Vtx → Vtx → Prop}

/- Whether a two-factor chooses a column. -/
noncomputable def chosen (h : Vtx → Vtx → Prop) (j : ℕ) : Bool :=
  open Classical in decide (h (0, j, a0) (0, j, a1))

/- If `u` has degree three, then the edge to its third neighbour is used exactly when the column of
`u` is chosen. -/
private def Follows (B : ℕ → ℕ → Bool) (m n : ℕ) (h : Vtx → Vtx → Prop) (u : Vtx) : Prop :=
  ∀ ⦃a b c⦄, nbrs B m n u = [a, b, c] → (h u c ↔ chosen h u.2.1 = true)

variable (T : IsTwoFactor B m n h) (hB : ∀ i j, B i j = true → i < m)

include T hB

private theorem head (hu : IsVtx m n u) (e : nbrs B m n u = [a, b, c]) : h u a := by
  obtain ⟨ha, hua⟩ := nbrs_symm hB hu (v := a) (by simp [e])
  obtain ⟨⟨p, q, e'⟩, -⟩ := nbrs_rail hu e
  have := T.two ha e'
  rw [e', List.mem_pair] at hua
  rcases hua with rfl | rfl
  exacts [T.symm this.1, T.symm this.2]

/- The state of a column passes along the edges of its rail. -/
private theorem follows_step (hu : IsVtx m n u) (hf : Follows B m n h u)
    (e : (nbrs B m n u).length = 3 ∧ v ∈ (nbrs B m n u).tail) : Follows B m n h v := by
  obtain ⟨a, b, c, e'⟩ := List.length_eq_three.mp e.1
  obtain ⟨-, ⟨hb, p, q, eb⟩, hc, p', q', ec⟩ := nbrs_rail hu e'
  have hs {v w} : h v w ↔ h w v := ⟨T.symm, T.symm⟩
  have hv := e.2
  rw [e', List.tail_cons, List.mem_pair] at hv
  rcases hv with rfl | rfl <;> intro x y z ev
  · have hv := (nbrs_symm hB hu (v := v) (by simp [e'])).1
    have h₁ := T.three hu e' (T.head hB hu e')
    have h₂ := T.three hv eb (T.head hB hv eb)
    obtain ⟨rfl, rfl, rfl⟩ : p = x ∧ u = y ∧ q = z := by simpa [eb] using ev
    rw [hs, h₁, not_iff_not] at h₂
    rw [hb, ← hf e', h₂]
  · obtain ⟨rfl, rfl, rfl⟩ : p' = x ∧ q' = y ∧ u = z := by simpa [ec] using ev
    rw [hc, ← hf e', hs]

/- The part of a rail between two neighbouring rows. -/
private theorem follows_cell {i j : ℕ} (hi : i ≤ m) (hj : j < n) (h₀ : Follows B m n h (i, j, a0))
    (h₁ : Follows B m n h (i, j, a1)) :
    (∀ t, t ∉ [a4, a5] → (t ∈ [y0, y1, y2, y3] → i < m) → Follows B m n h (i, j, t)) ∧
      (i < m → ∀ t ∈ [a0, a1, a4, a5], Follows B m n h (i + 1, j, t)) := by
  have s {k k' : ℕ} {t t' : Kind} (hf : Follows B m n h (k, j, t)) (hk : k ≤ m)
      (ht : t ∉ [y0, y1, y2, y3, l0, l1, l2, r])
      (e : (nbrs B m n (k, j, t)).length = 3 ∧ (k', j, t') ∈ (nbrs B m n (k, j, t)).tail) :
      Follows B m n h (k', j, t') := T.follows_step hB (isVtx_of_notMem hk hj ht) hf e
  have hx₀ : Follows B m n h (i, j, x0) := s h₀ hi (by decide) (by simp [nbrs])
  have hb₀ : Follows B m n h (i, j, b0) := s hx₀ hi (by decide) (by simp [nbrs])
  have hx₃ : Follows B m n h (i, j, x3) := s h₁ hi (by decide) (by simp [nbrs])
  obtain ⟨hb₁, hz₀, hz₃, hb₃, hb₄, ha₄, ha₅⟩ : Follows B m n h (i, j, b1) ∧
      Follows B m n h (i, j, z0) ∧ Follows B m n h (i, j, z3) ∧ Follows B m n h (i, j, b3) ∧
      Follows B m n h (i, j, b4) ∧ Follows B m n h (i + 1, j, a4) ∧
      Follows B m n h (i + 1, j, a5) := by
    cases hb : B i j with
    | false =>
      refine ⟨s hx₃ hi (by decide) (by simp [nbrs, hb]), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        exact fun a b c e => by simp [nbrs, hb] at e
    | true =>
      have hz₃ : Follows B m n h (i, j, z3) := s hx₃ hi (by decide) (by simp [nbrs, hb])
      have hb₄ : Follows B m n h (i, j, b4) := s hz₃ hi (by decide) (by simp [nbrs, hb])
      have ha₅ : Follows B m n h (i + 1, j, a5) := s hb₄ hi (by decide) (by simp [nbrs, hb])
      have ha₄ : Follows B m n h (i + 1, j, a4) :=
        s ha₅ (hB i j hb) (by decide) (by simp [nbrs, hb])
      have hb₃ : Follows B m n h (i, j, b3) := s ha₄ (hB i j hb) (by decide) (by simp [nbrs, hb])
      have hz₀ : Follows B m n h (i, j, z0) := s hb₃ hi (by decide) (by simp [nbrs, hb])
      exact ⟨s hz₀ hi (by decide) (by simp [nbrs, hb]), hz₀, hz₃, hb₃, hb₄, ha₄, ha₅⟩
  have hy₀ (hi : i < m) : Follows B m n h (i, j, y0) :=
    s hb₀ hi.le (by decide) (by simp [nbrs, hi.ne])
  have hy₃ (hi : i < m) : Follows B m n h (i, j, y3) :=
    s hb₁ hi.le (by decide) (by simp [nbrs, hi.ne])
  constructor
  · intro t ht hi
    cases t <;> first
      | assumption
      | exact absurd ht (by decide)
      | exact hy₀ (hi (by decide))
      | exact hy₃ (hi (by decide))
      | exact fun a b c e => by simp [nbrs] at e
  · intro hi t ht
    have ha₀ := T.follows_step hB (isVtx_of_lt hi hj (by decide)) (hy₀ hi)
      (v := (i + 1, j, a0)) (by simp [nbrs])
    have ha₁ := T.follows_step hB (isVtx_of_lt hi hj (by decide)) (hy₃ hi)
      (v := (i + 1, j, a1)) (by simp [nbrs])
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption

private theorem follows (hu : IsVtx m n u) : Follows B m n h u := by
  obtain ⟨i, j, t⟩ := u
  obtain ⟨hi, hj, hy, -⟩ := hu
  dsimp only at hi hj hy
  have key : ∀ i ≤ m, ∀ t ∈ [a0, a1, a4, a5], Follows B m n h (i, j, t) := by
    intro i
    induction i with
    | zero =>
      intro hi t ht
      have h₀ : Follows B m n h (0, j, a0) := by
        intro a b c e
        simp only [nbrs, ite_true, List.cons.injEq, and_true] at e
        simp [chosen, ← e.2.2]
      have h₁ := T.follows_step hB (isVtx_of_notMem hi hj (by decide)) h₀
        (v := (0, j, a1)) (by simp [nbrs])
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl <;> first
        | assumption
        | exact fun a b c e => by simp [nbrs] at e
    | succ i ih =>
      intro hi
      have := ih (by omega)
      exact (T.follows_cell hB (by omega) hj (this a0 (by simp)) (this a1 (by simp))).2 hi
  by_cases ht : t ∈ [a4, a5]
  · exact key i hi t (List.mem_append_right [a0, a1] ht)
  · exact (T.follows_cell hB hi hj (key i hi a0 (by simp)) (key i hi a1 (by simp))).1 t ht hy

/- **Every two-factor is the tour of the columns that it chooses.** -/
theorem mem_tourNbrs (hu : IsVtx m n u) (huv : h u v) : v ∈ tourNbrs B m n (chosen h) u := by
  have hv := T.mem huv
  rcases nbrs_eq B m n u with ⟨a, b, e⟩ | ⟨a, b, c, e⟩
  · rwa [tourNbrs_of_two e, ← e]
  have h₁ := T.three hu e (T.head hB hu e)
  have h₂ := T.follows hB hu e
  rw [tourNbrs_of_three e]
  rw [e] at hv
  grind

end IsTwoFactor

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitPlanarRegular.Internal.MatrixGraph
