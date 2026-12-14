/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Geometry.SegmentIntersection
public import CSLibExt.Algorithms.Lean.Geometry.PlanarConvexHullShared
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jarvis's March (Gift Wrapping) Planar Convex Hull

This module proves correctness and $O(nh)$ orientation-test time complexity of Jarvis's march
(`jarvisMarch_correct`) for planar point sets of size $n \ge 3$ in general position.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Geometry

open Cslib.Algorithms.Lean TimeM

/-- **Start of Jarvis's march.** On an empty list, return `(0, 0)`. Otherwise scan for the
point of least y-coordinate, breaking ties by least x-coordinate; this is $p_1$, the lowest
point, which is a vertex of the convex hull. The scan uses comparisons only. -/
noncomputable def jarvisStart : List (ℝ × ℝ) → ℝ × ℝ
  | [] => (0, 0)
  | p :: ps => ps.foldl (fun b q =>
      if q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1) then q else b) p

/-- **One wrapping step of Jarvis's march.** Given the previous point `prev` (`none` when there
is no previous point) and the current point `curr`, discard `curr` and, when present, `prev`
from the input. If no candidates remain, return `curr`. Otherwise start with the first
candidate and replace the current best `b` by each challenger `r` for which
`direction curr r b < 0`, charging one orientation test per challenger. The cost model charges
one unit per orientation test. -/
noncomputable def jarvisNext (prev : Option (ℝ × ℝ)) (curr : ℝ × ℝ)
    (pts : List (ℝ × ℝ)) : TimeM ℕ (ℝ × ℝ) := do
  let cands := pts.filter fun q => match prev with
    | none => decide (q ≠ curr)
    | some p => decide (q ≠ curr ∧ p ≠ q)
  match cands with
  | [] => pure curr
  | best :: rest =>
    rest.foldlM (fun b r => do
      ✓
      pure (if direction curr r b < 0 then r else b)) best

/-- **The gift-wrapping loop.** Starting from $p_1$ with no previous point, each iteration
appends the next vertex selected by `jarvisNext`; the loop stops, returning the accumulated
vertices, as soon as the march returns to $p_1$. At most `fuel` wrapping steps run. -/
noncomputable def jarvisLoop (pts : List (ℝ × ℝ)) (p₁ : ℝ × ℝ) :
    Option (ℝ × ℝ) → ℝ × ℝ → List (ℝ × ℝ) → ℕ → TimeM ℕ (List (ℝ × ℝ))
  | _, _, acc, 0 => pure acc
  | prev, curr, acc, fuel + 1 => do
      let next ← jarvisNext prev curr pts
      if next = p₁ then pure acc
      else jarvisLoop pts p₁ curr next (acc ++ [next]) fuel

/-- **Jarvis's march (gift wrapping).** Set `p₁ := jarvisStart pts`. Run `jarvisLoop` with no
previous point, current point `p₁`, and accumulator `[p₁]`, stopping on return to `p₁` or when
fuel runs out. -/
noncomputable def jarvisMarch (pts : List (ℝ × ℝ)) (fuel : ℕ) :
    TimeM ℕ (List (ℝ × ℝ)) :=
  let p₁ := jarvisStart pts
  jarvisLoop pts p₁ none p₁ [p₁] fuel

/-- **Consecutive triples of a cyclic vertex list.** The triples of cyclically consecutive
entries of `l`, used to say that a closed polygonal chain turns strictly left everywhere. -/
def cyclicTriples (l : List (ℝ × ℝ)) : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)) :=
  ((l.zip (l.rotate 1)).zip (l.rotate 2)).map fun ((a, b), c) => (a, b, c)

section Helpers

private lemma planarTurn_eq_neg_direction (a b c : ℝ × ℝ) :
    planarTurn a b c = -direction a b c := by
  simp only [planarTurn, direction, cross, Matrix.det_fin_two_of, Prod.fst_sub, Prod.snd_sub]
  ring

private lemma direction_lt_zero_iff (a b c : ℝ × ℝ) :
    direction a b c < 0 ↔ 0 < planarTurn a b c := by
  rw [planarTurn_eq_neg_direction]; constructor <;> intro h <;> linarith

private lemma planarTurn_self_right (a b : ℝ × ℝ) : planarTurn a b b = 0 := by
  simp only [planarTurn, Matrix.det_fin_two_of]; ring

private lemma planarTurn_swap (a b c : ℝ × ℝ) : planarTurn a b c = -planarTurn a c b := by
  simp only [planarTurn, Matrix.det_fin_two_of]; ring

private lemma planarTurn_cyclic (a b c : ℝ × ℝ) : planarTurn a b c = planarTurn b c a := by
  simp only [planarTurn, Matrix.det_fin_two_of]; ring

private lemma planarTurn_affine (a b : ℝ × ℝ) {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (p : ι → ℝ × ℝ) (hw : ∑ i ∈ s, w i = 1) :
    planarTurn a b (∑ i ∈ s, w i • p i) = ∑ i ∈ s, w i * planarTurn a b (p i) := by
  have hfst : (∑ i ∈ s, w i • p i).1 = ∑ i ∈ s, w i * (p i).1 := by
    rw [Prod.fst_sum]; simp [smul_eq_mul]
  have hsnd : (∑ i ∈ s, w i • p i).2 = ∑ i ∈ s, w i * (p i).2 := by
    rw [Prod.snd_sum]; simp [smul_eq_mul]
  have ha1 : (∑ i ∈ s, w i) * a.1 = a.1 := by rw [hw, one_mul]
  have ha2 : (∑ i ∈ s, w i) * a.2 = a.2 := by rw [hw, one_mul]
  have hA : ∑ i ∈ s, w i * (p i).1 - a.1 = ∑ i ∈ s, w i * ((p i).1 - a.1) := by
    conv_lhs => rw [← ha1]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
  have hB : ∑ i ∈ s, w i * (p i).2 - a.2 = ∑ i ∈ s, w i * ((p i).2 - a.2) := by
    conv_lhs => rw [← ha2]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]; congr 1; ext i; ring
  simp only [planarTurn, Matrix.det_fin_two_of, hfst, hsnd, hA, hB]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1; ext i; ring

private lemma mem_planarHullVertices_of_supporting_edge {P : Finset (ℝ × ℝ)}
    (hgen : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0)
    {a u : ℝ × ℝ} (ha : a ∈ P) (hu : u ∈ P) (hne : a ≠ u)
    (hsupp : ∀ p ∈ P, 0 ≤ planarTurn a u p) :
    u ∈ planarHullVertices P := by
  classical
  rw [planarHullVertices, Finset.mem_filter]
  refine ⟨hu, fun hconv => ?_⟩
  rw [Finset.mem_convexHull] at hconv
  obtain ⟨w, hw0, hw1, hsum⟩ := hconv
  have hturn0 : ∑ p ∈ P.erase u, w p * planarTurn a u p = 0 := by
    have := planarTurn_affine a u (P.erase u) w id hw1
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hsum
    rw [hsum, planarTurn_self_right] at this
    exact this.symm
  have hall_a : ∀ p ∈ P.erase u, w p ≠ 0 → p = a := by
    intro p hp hwp
    have hge0 : 0 ≤ w p * planarTurn a u p :=
      mul_nonneg (hw0 p hp) (hsupp p (Finset.mem_of_mem_erase hp))
    have hle0 : w p * planarTurn a u p ≤ 0 := by
      have hsingle : w p * planarTurn a u p ≤ ∑ q ∈ P.erase u, w q * planarTurn a u q :=
        Finset.single_le_sum (fun q hq => mul_nonneg (hw0 q hq)
          (hsupp q (Finset.mem_of_mem_erase hq))) hp
      linarith
    have hmul0 : w p * planarTurn a u p = 0 := le_antisymm hle0 hge0
    have hpt0 : planarTurn a u p = 0 := (mul_eq_zero.mp hmul0).resolve_left hwp
    by_contra hpa
    have hd0 : direction a u p = 0 := by
      have := planarTurn_eq_neg_direction a u p
      linarith
    exact hgen a ha u hu p (Finset.mem_of_mem_erase hp) hne (Finset.ne_of_mem_erase hp).symm
      (Ne.symm hpa) hd0
  have hu_eq : u = a := by
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hsum
    rw [← hsum]
    calc ∑ p ∈ P.erase u, w p • p
        = ∑ p ∈ P.erase u, w p • a := by
          refine Finset.sum_congr rfl fun p hp => ?_
          by_cases hwp : w p = 0
          · simp [hwp]
          · rw [hall_a p hp hwp]
      _ = (∑ p ∈ P.erase u, w p) • a := by rw [Finset.sum_smul]
      _ = a := by rw [hw1, one_smul]
  exact hne hu_eq.symm

private lemma mem_convexHull_triangle {A B C p : ℝ × ℝ}
    (hABC : 0 < planarTurn A B C)
    (hAB : 0 ≤ planarTurn A B p) (hBC : 0 ≤ planarTurn B C p) (hCA : 0 ≤ planarTurn C A p) :
    p ∈ convexHull ℝ ({A, B, C} : Set (ℝ × ℝ)) := by
  let Δ := planarTurn A B C
  let α := planarTurn B C p
  let β := planarTurn C A p
  let γ := planarTurn A B p
  have hsum : α + β + γ = Δ := by
    simp only [α, β, γ, Δ, planarTurn, Matrix.det_fin_two_of]; ring
  have hvec1 : α * A.1 + β * B.1 + γ * C.1 = Δ * p.1 := by
    simp only [α, β, γ, Δ, planarTurn, Matrix.det_fin_two_of]; ring
  have hvec2 : α * A.2 + β * B.2 + γ * C.2 = Δ * p.2 := by
    simp only [α, β, γ, Δ, planarTurn, Matrix.det_fin_two_of]; ring
  have hΔ : Δ ≠ 0 := ne_of_gt hABC
  have hp_eq : p = (α / Δ) • A + (β / Δ) • B + (γ / Δ) • C := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      exact mul_left_cancel₀ hΔ (by field_simp [hΔ]; linarith [hvec1])
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      exact mul_left_cancel₀ hΔ (by field_simp [hΔ]; linarith [hvec2])
  rw [hp_eq]
  have hsum_div : α / Δ + β / Δ + γ / Δ = 1 := by
    have : (α + β + γ) / Δ = 1 := by rw [hsum, div_self hΔ]
    linarith [show (α + β + γ) / Δ = α / Δ + β / Δ + γ / Δ by ring]
  let w : Fin 3 → ℝ := ![α / Δ, β / Δ, γ / Δ]
  let z : Fin 3 → ℝ × ℝ := ![A, B, C]
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact div_nonneg hBC hABC.le
    · exact div_nonneg hCA hABC.le
    · exact div_nonneg hAB hABC.le
  have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    simp [Fin.sum_univ_three, w, hsum_div]
  have hcm : (Finset.univ : Finset (Fin 3)).centerMass w z =
      (α / Δ) • A + (β / Δ) • B + (γ / Δ) • C := by
    rw [Finset.centerMass_eq_of_sum_1 _ z hw1]
    simp [Fin.sum_univ_three, w, z, add_assoc]
  rw [← hcm]
  refine convexHull_mono ?_ (Finset.centerMass_mem_convexHull _ hw0 (by linarith) fun i _ =>
    Finset.mem_coe.mpr (Finset.mem_image_of_mem z (Finset.mem_univ i)))
  intro x hx
  simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range, z] at hx
  obtain ⟨i, rfl⟩ := hx
  fin_cases i <;> simp

private def yLexLt (q b : ℝ × ℝ) : Prop := q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1)

private lemma yLexLt_trans {a b c : ℝ × ℝ} (hab : yLexLt a b) (hbc : yLexLt b c) :
    yLexLt a c := by
  rcases hab with hab | ⟨hab2, hab1⟩ <;> rcases hbc with hbc | ⟨hbc2, hbc1⟩
  · exact Or.inl (lt_trans hab hbc)
  · exact Or.inl (hbc2 ▸ hab)
  · exact Or.inl (hab2.symm ▸ hbc)
  · exact Or.inr ⟨hab2.trans hbc2, lt_trans hab1 hbc1⟩

private lemma yLexLt_trichotomy (a b : ℝ × ℝ) : yLexLt a b ∨ a = b ∨ yLexLt b a := by
  rcases lt_trichotomy a.2 b.2 with h | h2 | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy a.1 b.1 with h1 | h1 | h1
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl (Prod.ext h1 h2))
    · exact Or.inr (Or.inr (Or.inr ⟨h2.symm, h1⟩))
  · exact Or.inr (Or.inr (Or.inl h))

private lemma yLexLe_trans {a b c : ℝ × ℝ}
    (hab : a = b ∨ yLexLt a b) (hbc : b = c ∨ yLexLt b c) : a = c ∨ yLexLt a c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (yLexLt_trans hab hbc)

private lemma foldl_yLex_min (l : List (ℝ × ℝ)) (b : ℝ × ℝ) :
    let m := l.foldl (fun b q => if q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1) then q else b) b
    (m = b ∨ yLexLt m b) ∧ ∀ q ∈ l, m = q ∨ yLexLt m q := by
  induction l generalizing b with
  | nil => exact ⟨Or.inl rfl, fun _ hq => absurd hq List.not_mem_nil⟩
  | cons r rs ih =>
    dsimp only [List.foldl_cons]
    let b' := if r.2 < b.2 ∨ (r.2 = b.2 ∧ r.1 < b.1) then r else b
    obtain ⟨hmb', hmrs⟩ := ih b'
    have hb'b : b' = b ∨ yLexLt b' b := by
      dsimp only [b']; split_ifs with h
      · exact Or.inr h
      · exact Or.inl rfl
    have hb'r : b' = r ∨ yLexLt b' r := by
      dsimp only [b']; split_ifs with h
      · exact Or.inl rfl
      · rcases yLexLt_trichotomy r b with hrb | rfl | hbr
        · exact absurd hrb h
        · exact Or.inl rfl
        · exact Or.inr hbr
    refine ⟨yLexLe_trans hmb' hb'b, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hqrs
    · exact yLexLe_trans hmb' hb'r
    · exact hmrs q hqrs

private lemma jarvisStart_mem {pts : List (ℝ × ℝ)} (hne : pts ≠ []) :
    jarvisStart pts ∈ pts := by
  cases pts with
  | nil => exact absurd rfl hne
  | cons p ps =>
    have hfold : ∀ (l : List (ℝ × ℝ)) (b : ℝ × ℝ), b ∈ p :: ps → (∀ x ∈ l, x ∈ p :: ps) →
        l.foldl (fun b q => if q.2 < b.2 ∨ (q.2 = b.2 ∧ q.1 < b.1) then q else b) b ∈
          p :: ps := by
      intro l
      induction l with
      | nil => intro b hb _; exact hb
      | cons q qs ih =>
        intro b hb hqs
        dsimp only [List.foldl_cons]
        refine ih _ ?_ (fun x hx => hqs x (List.mem_cons_of_mem q hx))
        split_ifs
        · exact hqs q List.mem_cons_self
        · exact hb
    exact hfold ps p List.mem_cons_self (fun x hx => List.mem_cons_of_mem p hx)

private lemma jarvisStart_min {pts : List (ℝ × ℝ)} :
    ∀ q ∈ pts, q = jarvisStart pts ∨ yLexLt (jarvisStart pts) q := by
  cases pts with
  | nil => intro q hq; simp at hq
  | cons p ps =>
    intro q hq
    obtain ⟨hmp, hmps⟩ := foldl_yLex_min ps p
    rcases List.mem_cons.mp hq with rfl | hqps
    · exact hmp.imp Eq.symm id
    · exact (hmps q hqps).imp Eq.symm id

private lemma jarvisStart_mem_hull {pts : List (ℝ × ℝ)} (hne : pts ≠ []) :
    jarvisStart pts ∈ planarHullVertices pts.toFinset := by
  classical
  have hp1 : jarvisStart pts ∈ pts.toFinset := List.mem_toFinset.mpr (jarvisStart_mem hne)
  rw [planarHullVertices, Finset.mem_filter]
  refine ⟨hp1, fun hconv => ?_⟩
  rw [Finset.mem_convexHull] at hconv
  obtain ⟨w, hw0, hw1, hsum⟩ := hconv
  rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hsum
  have hle2 : ∀ q ∈ pts.toFinset.erase (jarvisStart pts), (jarvisStart pts).2 ≤ q.2 := by
    intro q hq
    rcases jarvisStart_min q (List.mem_toFinset.mp (Finset.mem_of_mem_erase hq)) with heq | hlt
    · exact absurd heq (Finset.ne_of_mem_erase hq)
    · rcases hlt with h2 | ⟨h2, _⟩
      · exact h2.le
      · exact h2.le
  have hsnd : ∑ q ∈ pts.toFinset.erase (jarvisStart pts), w q * q.2 = (jarvisStart pts).2 := by
    have := congrArg Prod.snd hsum
    rw [Prod.snd_sum] at this
    simpa [smul_eq_mul] using this
  have h1_lt : ∀ q ∈ pts.toFinset.erase (jarvisStart pts),
      w q ≠ 0 → (jarvisStart pts).1 < q.1 := by
    intro q hq hwq
    have hge : w q * (jarvisStart pts).2 ≤ w q * q.2 :=
      mul_le_mul_of_nonneg_left (hle2 q hq) (hw0 q hq)
    have hsum_ge : (jarvisStart pts).2 = ∑ r ∈ pts.toFinset.erase (jarvisStart pts),
        w r * (jarvisStart pts).2 := by rw [← Finset.sum_mul, hw1, one_mul]
    have hq_eq : w q * q.2 = w q * (jarvisStart pts).2 := by
      have hdiff : ∑ r ∈ pts.toFinset.erase (jarvisStart pts),
          w r * (r.2 - (jarvisStart pts).2) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, hsnd, ← hsum_ge, sub_self]
      have hterm0 : w q * (q.2 - (jarvisStart pts).2) = 0 := by
        have h1 : 0 ≤ w q * (q.2 - (jarvisStart pts).2) :=
          mul_nonneg (hw0 q hq) (sub_nonneg.mpr (hle2 q hq))
        have h2 : w q * (q.2 - (jarvisStart pts).2) ≤
            ∑ r ∈ pts.toFinset.erase (jarvisStart pts), w r * (r.2 - (jarvisStart pts).2) :=
          Finset.single_le_sum (fun r hr => mul_nonneg (hw0 r hr)
            (sub_nonneg.mpr (hle2 r hr))) hq
        linarith
      linarith [mul_sub (w q) q.2 (jarvisStart pts).2]
    have hq2 : q.2 = (jarvisStart pts).2 := by
      have : w q * (q.2 - (jarvisStart pts).2) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hwq)
    rcases jarvisStart_min q (List.mem_toFinset.mp (Finset.mem_of_mem_erase hq)) with heq | hlt
    · exact absurd heq (Finset.ne_of_mem_erase hq)
    · rcases hlt with hlt2 | ⟨_, hlt1⟩
      · linarith
      · exact hlt1
  have hfst : ∑ q ∈ pts.toFinset.erase (jarvisStart pts), w q * q.1 = (jarvisStart pts).1 := by
    have := congrArg Prod.fst hsum
    rw [Prod.fst_sum] at this
    simpa [smul_eq_mul] using this
  have hex : ∃ q ∈ pts.toFinset.erase (jarvisStart pts), w q ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have : ∑ q ∈ pts.toFinset.erase (jarvisStart pts), w q = 0 :=
      Finset.sum_eq_zero hnone
    linarith
  obtain ⟨q₀, hq₀, hwq₀⟩ := hex
  have hpos_w₀ : 0 < w q₀ := lt_of_le_of_ne (hw0 q₀ hq₀) (Ne.symm hwq₀)
  have hstrict : ∑ q ∈ pts.toFinset.erase (jarvisStart pts), w q * (jarvisStart pts).1 <
      ∑ q ∈ pts.toFinset.erase (jarvisStart pts), w q * q.1 := by
    refine Finset.sum_lt_sum ?_ ⟨q₀, hq₀, mul_lt_mul_of_pos_left (h1_lt q₀ hq₀ hwq₀) hpos_w₀⟩
    intro q hq
    by_cases hwq : w q = 0
    · simp [hwq]
    · exact (mul_lt_mul_of_pos_left (h1_lt q hq hwq)
        (lt_of_le_of_ne (hw0 q hq) (Ne.symm hwq))).le
  have hsum1 : ∑ q ∈ pts.toFinset.erase (jarvisStart pts), w q * (jarvisStart pts).1 =
      (jarvisStart pts).1 := by rw [← Finset.sum_mul, hw1, one_mul]
  linarith

private lemma foldlM_step_ret_and_time (curr : ℝ × ℝ) (rest : List (ℝ × ℝ)) (best : ℝ × ℝ) :
    let m : TimeM ℕ (ℝ × ℝ) := rest.foldlM (fun b r => do
      ✓
      pure (if direction curr r b < 0 then r else b)) best
    m.ret = rest.foldl (fun b r => if direction curr r b < 0 then r else b) best ∧
    m.time = rest.length := by
  intro m
  induction rest generalizing best with
  | nil => simp [m, TimeM.ret_pure, TimeM.time_pure]
  | cons r rs ih =>
    dsimp only [m]
    rw [List.foldlM_cons, List.foldl_cons]
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick,
      TimeM.ret_pure, TimeM.time_pure]
    have h := ih (if direction curr r best < 0 then r else best)
    refine ⟨h.1, ?_⟩
    rw [h.2, List.length_cons]; omega

private lemma jarvisNext_time_le (prev : Option (ℝ × ℝ)) (curr : ℝ × ℝ) (pts : List (ℝ × ℝ)) :
    (jarvisNext prev curr pts).time ≤ pts.length := by
  dsimp only [jarvisNext]
  generalize hcands : (pts.filter fun q => match prev with
    | none => decide (q ≠ curr)
    | some p => decide (q ≠ curr ∧ p ≠ q)) = cands
  cases cands with
  | nil => simp [TimeM.time_pure]
  | cons best rest =>
    have h := (foldlM_step_ret_and_time curr rest best).2
    dsimp only
    rw [h]
    have hlen : (best :: rest).length ≤ pts.length := by
      rw [← hcands]; exact List.length_filter_le _ _
    simp only [List.length_cons] at hlen
    omega

private lemma foldl_angle_min {curr : ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (htrans : ∀ {u v w : ℝ × ℝ}, u ∈ S → v ∈ S → w ∈ S →
      0 < planarTurn curr u v → 0 < planarTurn curr v w → 0 < planarTurn curr u w)
    (htot : ∀ {u v : ℝ × ℝ}, u ∈ S → v ∈ S → u ≠ v →
      0 < planarTurn curr u v ∨ 0 < planarTurn curr v u)
    (best : ℝ × ℝ) (rest : List (ℝ × ℝ))
    (hbest : best ∈ S) (hrest : ∀ r ∈ rest, r ∈ S) :
    let m := rest.foldl (fun b r => if direction curr r b < 0 then r else b) best
    m ∈ S ∧ ∀ q ∈ best :: rest, 0 ≤ planarTurn curr m q := by
  intro m
  induction rest generalizing best with
  | nil =>
    refine ⟨hbest, fun q hq => ?_⟩
    dsimp only [m, List.foldl_nil]
    rw [List.mem_singleton.mp hq, planarTurn_self_right]
  | cons r rs ih =>
    dsimp only [m, List.foldl_cons]
    have hrS : r ∈ S := hrest r List.mem_cons_self
    have hrsS : ∀ x ∈ rs, x ∈ S := fun x hx => hrest x (List.mem_cons_of_mem r hx)
    let b' := if direction curr r best < 0 then r else best
    have hb'S : b' ∈ S := by dsimp only [b']; split_ifs <;> assumption
    obtain ⟨hmS, hm_min⟩ := ih b' hb'S hrsS
    refine ⟨hmS, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with hq_eq | hq'
    · rw [hq_eq]
      by_cases hlt : direction curr r best < 0
      · have hb'_eq : b' = r := by simp [b', hlt]
        have hm_le_r : 0 ≤ planarTurn curr (rs.foldl (fun b x =>
            if direction curr x b < 0 then x else b) b') r := by
          conv_rhs => arg 3; rw [← hb'_eq]
          exact hm_min b' List.mem_cons_self
        by_cases hmr : rs.foldl (fun b x =>
            if direction curr x b < 0 then x else b) b' = r
        · rw [hmr]; exact ((direction_lt_zero_iff _ _ _).mp hlt).le
        · have hpos_mr : 0 < planarTurn curr (rs.foldl (fun b x =>
              if direction curr x b < 0 then x else b) b') r := by
            rcases htot hmS hrS hmr with h | h
            · exact h
            · rw [planarTurn_swap] at h; linarith
          exact (htrans hmS hrS hbest hpos_mr ((direction_lt_zero_iff _ _ _).mp hlt)).le
      · have hb'_eq : b' = best := by simp [b', hlt]
        conv_rhs => arg 3; rw [← hb'_eq]
        exact hm_min b' List.mem_cons_self
    · rcases List.mem_cons.mp hq' with hq_eq | hqrs
      · rw [hq_eq]
        by_cases hlt : direction curr r best < 0
        · have hb'_eq : b' = r := by simp [b', hlt]
          conv_rhs => arg 3; rw [← hb'_eq]
          exact hm_min b' List.mem_cons_self
        · have hb'_eq : b' = best := by simp [b', hlt]
          have hm_le_best : 0 ≤ planarTurn curr (rs.foldl (fun b x =>
              if direction curr x b < 0 then x else b) b') best := by
            conv_rhs => arg 3; rw [← hb'_eq]
            exact hm_min b' List.mem_cons_self
          by_cases hrb : r = best
          · conv_rhs => arg 3; rw [hrb]
            exact hm_le_best
          · have hbest_r : 0 < planarTurn curr best r := by
              rcases htot hbest hrS (Ne.symm hrb) with h | h
              · exact h
              · exact absurd ((direction_lt_zero_iff _ _ _).mpr h) hlt
            by_cases hmb : rs.foldl (fun b x =>
                if direction curr x b < 0 then x else b) b' = best
            · rw [hmb]; exact hbest_r.le
            · have hpos_mb : 0 < planarTurn curr (rs.foldl (fun b x =>
                  if direction curr x b < 0 then x else b) b') best := by
                rcases htot hmS hbest hmb with h | h
                · exact h
                · rw [planarTurn_swap] at h; linarith
              exact (htrans hmS hbest hrS hpos_mb hbest_r).le
      · exact hm_min q (List.mem_cons_of_mem b' hqrs)

private lemma planarTurn_trans_upper {p₁ u v w : ℝ × ℝ}
    (hu : yLexLt p₁ u) (hv : yLexLt p₁ v) (hw : yLexLt p₁ w)
    (huv : 0 < planarTurn p₁ u v) (hvw : 0 < planarTurn p₁ v w) :
    0 < planarTurn p₁ u w := by
  have hid : (v.2 - p₁.2) * planarTurn p₁ u w =
      (u.2 - p₁.2) * planarTurn p₁ v w + (w.2 - p₁.2) * planarTurn p₁ u v := by
    simp only [planarTurn, Matrix.det_fin_two_of]; ring
  have hv2 : 0 ≤ v.2 - p₁.2 := by rcases hv with h | ⟨h, _⟩ <;> linarith
  rcases eq_or_lt_of_le hv2 with hv0 | hvpos
  · have hv1 : 0 < v.1 - p₁.1 := by
      rcases hv with h | ⟨_, h⟩
      · linarith
      · linarith
    have hu2 : 0 ≤ u.2 - p₁.2 := by rcases hu with h | ⟨h, _⟩ <;> linarith
    have huv_eq : planarTurn p₁ u v = -(u.2 - p₁.2) * (v.1 - p₁.1) := by
      simp only [planarTurn, Matrix.det_fin_two_of]; rw [← hv0]; ring
    nlinarith
  · have hu2 : 0 ≤ u.2 - p₁.2 := by rcases hu with h | ⟨h, _⟩ <;> linarith
    have hw2 : 0 ≤ w.2 - p₁.2 := by rcases hw with h | ⟨h, _⟩ <;> linarith
    by_cases hu0 : u.2 - p₁.2 = 0 ∧ w.2 - p₁.2 = 0
    · have hu1 : 0 < u.1 - p₁.1 := by
        rcases hu with h | ⟨_, h⟩
        · linarith [hu0.1]
        · linarith
      have hw1 : 0 < w.1 - p₁.1 := by
        rcases hw with h | ⟨_, h⟩
        · linarith [hu0.2]
        · linarith
      have hw20 : w.2 - p₁.2 = 0 := by linarith
      have hvw_eq : planarTurn p₁ v w = -(v.2 - p₁.2) * (w.1 - p₁.1) := by
        simp only [planarTurn, Matrix.det_fin_two_of, hw20]; ring
      nlinarith
    · have hrhs : 0 < (u.2 - p₁.2) * planarTurn p₁ v w + (w.2 - p₁.2) * planarTurn p₁ u v := by
        rcases not_and_or.mp hu0 with hu_ne | hw_ne
        · have hupos : 0 < u.2 - p₁.2 := lt_of_le_of_ne hu2 (Ne.symm hu_ne)
          nlinarith
        · have hwpos : 0 < w.2 - p₁.2 := lt_of_le_of_ne hw2 (Ne.symm hw_ne)
          nlinarith
      nlinarith

private lemma planarTurn_trans_halfplane {p curr u v w : ℝ × ℝ}
    (hu : 0 < planarTurn p curr u) (hv : 0 < planarTurn p curr v)
    (hw : 0 < planarTurn p curr w)
    (huv : 0 < planarTurn curr u v) (hvw : 0 < planarTurn curr v w) :
    0 < planarTurn curr u w := by
  have hid : planarTurn p curr v * planarTurn curr u w =
      planarTurn p curr u * planarTurn curr v w + planarTurn p curr w * planarTurn curr u v := by
    simp only [planarTurn, Matrix.det_fin_two_of]; ring
  nlinarith

private lemma jarvisNext_none_spec {pts : List (ℝ × ℝ)}
    (hcard : 3 ≤ pts.toFinset.card)
    (hgen : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0) :
    let p₁ := jarvisStart pts
    let next := (jarvisNext none p₁ pts).ret
    next ∈ pts ∧ next ≠ p₁ ∧ ∀ q ∈ pts, 0 ≤ planarTurn p₁ next q := by
  intro p₁
  have hne : pts ≠ [] := by
    intro h; rw [h] at hcard; simp at hcard
  have hp₁_mem : p₁ ∈ pts := jarvisStart_mem hne
  dsimp only [jarvisNext]
  generalize hcands : (pts.filter fun q => decide (q ≠ p₁)) = cands
  have hcands_mem : ∀ q, q ∈ cands ↔ q ∈ pts ∧ q ≠ p₁ := by
    intro q; rw [← hcands, List.mem_filter]; simp
  have hcands_ne : cands ≠ [] := by
    intro hnil
    have hle1 : pts.toFinset.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have ha' : a = p₁ := by
        by_contra hne_a
        have : a ∈ cands := (hcands_mem a).mpr ⟨List.mem_toFinset.mp ha, hne_a⟩
        rw [hnil] at this; simp at this
      have hb' : b = p₁ := by
        by_contra hne_b
        have : b ∈ cands := (hcands_mem b).mpr ⟨List.mem_toFinset.mp hb, hne_b⟩
        rw [hnil] at this; simp at this
      rw [ha', hb']
    omega
  cases hcs : cands with
  | nil => exact absurd hcs hcands_ne
  | cons best rest =>
    have hret := (foldlM_step_ret_and_time p₁ rest best).1
    rw [hret]
    let S : Set (ℝ × ℝ) := {q | q ∈ pts ∧ yLexLt p₁ q}
    have htrans : ∀ {u v w : ℝ × ℝ}, u ∈ S → v ∈ S → w ∈ S →
        0 < planarTurn p₁ u v → 0 < planarTurn p₁ v w → 0 < planarTurn p₁ u w :=
      fun hu hv hw huv hvw => planarTurn_trans_upper hu.2 hv.2 hw.2 huv hvw
    have htot : ∀ {u v : ℝ × ℝ}, u ∈ S → v ∈ S → u ≠ v →
        0 < planarTurn p₁ u v ∨ 0 < planarTurn p₁ v u := by
      intro u v hu hv huv
      have hne0 : direction p₁ u v ≠ 0 := by
        refine hgen p₁ (List.mem_toFinset.mpr hp₁_mem) u (List.mem_toFinset.mpr hu.1)
          v (List.mem_toFinset.mpr hv.1) ?_ huv ?_
        · intro h; rw [← h] at hu
          exact absurd hu.2 (by intro h'; rcases h' with h' | ⟨_, h'⟩ <;> linarith)
        · intro h; rw [← h] at hv
          exact absurd hv.2 (by intro h'; rcases h' with h' | ⟨_, h'⟩ <;> linarith)
      have hpt : planarTurn p₁ u v ≠ 0 := by
        rw [planarTurn_eq_neg_direction]; exact neg_ne_zero.mpr hne0
      rcases lt_or_gt_of_ne hpt with hlt | hgt
      · right; rw [planarTurn_swap]; linarith
      · left; exact hgt
    have hinS : ∀ q ∈ best :: rest, q ∈ S := by
      intro q hq
      rw [← hcs, hcands_mem] at hq
      refine ⟨hq.1, ?_⟩
      rcases jarvisStart_min q hq.1 with rfl | hlt
      · exact absurd rfl hq.2
      · exact hlt
    obtain ⟨hmS, hm_min⟩ := foldl_angle_min htrans htot best rest
      (hinS best List.mem_cons_self) (fun r hr => hinS r (List.mem_cons_of_mem best hr))
    have hm_ne : rest.foldl (fun b r => if direction p₁ r b < 0 then r else b) best ≠ p₁ := by
      intro h
      rw [h] at hmS
      rcases hmS.2 with h2 | ⟨_, h1⟩ <;> linarith
    refine ⟨hmS.1, hm_ne, fun q hq => ?_⟩
    by_cases hqp : q = p₁
    · rw [hqp]; simp [planarTurn, Matrix.det_fin_two_of]
    · exact hm_min q (by rw [← hcs, hcands_mem]; exact ⟨hq, hqp⟩)

private lemma jarvisNext_some_spec {pts : List (ℝ × ℝ)}
    (hcard : 3 ≤ pts.toFinset.card)
    (hgen : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0)
    {p curr : ℝ × ℝ} (hp : p ∈ pts) (hcurr : curr ∈ pts) (hpc : p ≠ curr)
    (hsupp : ∀ q ∈ pts, 0 ≤ planarTurn p curr q) :
    let next := (jarvisNext (some p) curr pts).ret
    next ∈ pts ∧ next ≠ curr ∧ next ≠ p ∧
    0 < planarTurn p curr next ∧ ∀ q ∈ pts, 0 ≤ planarTurn curr next q := by
  dsimp only [jarvisNext]
  generalize hcands : (pts.filter fun q => decide (q ≠ curr ∧ p ≠ q)) = cands
  have hcands_mem : ∀ q, q ∈ cands ↔ q ∈ pts ∧ q ≠ curr ∧ p ≠ q := by
    intro q; rw [← hcands, List.mem_filter]; simp
  have hcands_ne : cands ≠ [] := by
    intro hnil
    have hsub : pts.toFinset ⊆ ({p, curr} : Finset (ℝ × ℝ)) := by
      intro q hq
      by_cases hqp : q = p
      · simp [hqp]
      · by_cases hqc : q = curr
        · simp [hqc]
        · have : q ∈ cands := (hcands_mem q).mpr ⟨List.mem_toFinset.mp hq, hqc, Ne.symm hqp⟩
          rw [hnil] at this; simp at this
    have hle2 : pts.toFinset.card ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  cases hcs : cands with
  | nil => exact absurd hcs hcands_ne
  | cons best rest =>
    have hret := (foldlM_step_ret_and_time curr rest best).1
    rw [hret]
    let S : Set (ℝ × ℝ) := {q | q ∈ pts ∧ q ≠ curr ∧ p ≠ q ∧ 0 < planarTurn p curr q}
    have htrans : ∀ {u v w : ℝ × ℝ}, u ∈ S → v ∈ S → w ∈ S →
        0 < planarTurn curr u v → 0 < planarTurn curr v w → 0 < planarTurn curr u w :=
      fun hu hv hw huv hvw => planarTurn_trans_halfplane hu.2.2.2 hv.2.2.2 hw.2.2.2 huv hvw
    have htot : ∀ {u v : ℝ × ℝ}, u ∈ S → v ∈ S → u ≠ v →
        0 < planarTurn curr u v ∨ 0 < planarTurn curr v u := by
      intro u v hu hv huv
      have hne0 : direction curr u v ≠ 0 :=
        hgen curr (List.mem_toFinset.mpr hcurr) u (List.mem_toFinset.mpr hu.1)
          v (List.mem_toFinset.mpr hv.1) hu.2.1.symm huv hv.2.1.symm
      have hpt : planarTurn curr u v ≠ 0 := by
        rw [planarTurn_eq_neg_direction]; exact neg_ne_zero.mpr hne0
      rcases lt_or_gt_of_ne hpt with hlt | hgt
      · right; rw [planarTurn_swap]; linarith
      · left; exact hgt
    have hinS : ∀ q ∈ best :: rest, q ∈ S := by
      intro q hq
      rw [← hcs, hcands_mem] at hq
      refine ⟨hq.1, hq.2.1, hq.2.2, ?_⟩
      have hge := hsupp q hq.1
      have hne0 : direction p curr q ≠ 0 :=
        hgen p (List.mem_toFinset.mpr hp) curr (List.mem_toFinset.mpr hcurr)
          q (List.mem_toFinset.mpr hq.1) hpc hq.2.1.symm hq.2.2
      have hpt : planarTurn p curr q ≠ 0 := by
        rw [planarTurn_eq_neg_direction]; exact neg_ne_zero.mpr hne0
      exact lt_of_le_of_ne hge (Ne.symm hpt)
    obtain ⟨hmS, hm_min⟩ := foldl_angle_min htrans htot best rest
      (hinS best List.mem_cons_self) (fun r hr => hinS r (List.mem_cons_of_mem best hr))
    refine ⟨hmS.1, hmS.2.1, hmS.2.2.1.symm, hmS.2.2.2, fun q hq => ?_⟩
    by_cases hqc : q = curr
    · rw [hqc]; simp [planarTurn, Matrix.det_fin_two_of]
    · by_cases hqp : p = q
      · rw [← hqp, planarTurn_cyclic, planarTurn_cyclic]
        exact hmS.2.2.2.le
      · exact hm_min q (by rw [← hcs, hcands_mem]; exact ⟨hq, hqc, hqp⟩)

private lemma mem_zip_rotate_one_iff {α : Type*} (l : List α) (hlen : 2 ≤ l.length) (u v : α) :
    (u, v) ∈ l.zip (l.rotate 1) ↔
      (∃ i : ℕ, ∃ hi : i + 1 < l.length, l[i] = u ∧ l[i + 1] = v) ∨
      (l.getLast (List.ne_nil_of_length_pos (by omega)) = u ∧
        l.head (List.ne_nil_of_length_pos (by omega)) = v) := by
  have hlne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlen_rot : (l.rotate 1).length = l.length := List.length_rotate l 1
  have hzip_len : (l.zip (l.rotate 1)).length = l.length := by simp [hlen_rot]
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, heq⟩
    have hil : i < l.length := by rw [← hzip_len]; exact hi
    rw [List.getElem_zip] at heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    simp only at h1 h2
    by_cases him : i + 1 < l.length
    · left
      refine ⟨i, him, h1, ?_⟩
      rw [List.getElem_rotate] at h2
      have hmod : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt him
      simpa only [hmod] using h2
    · right
      have hi_eq : i = l.length - 1 := by omega
      subst hi_eq
      refine ⟨?_, ?_⟩
      · rw [List.getLast_eq_getElem hlne]; exact h1
      · rw [List.getElem_rotate] at h2
        have hmod : (l.length - 1 + 1) % l.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        simpa only [hmod, ← List.head_eq_getElem_zero hlne] using h2
  · rintro (⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · refine ⟨i, by rw [hzip_len]; omega, ?_⟩
      simp only [List.getElem_zip, List.getElem_rotate, Nat.mod_eq_of_lt hi]
    · refine ⟨l.length - 1, by rw [hzip_len]; omega, ?_⟩
      have hmod : (l.length - 1 + 1) % l.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [List.getElem_zip, List.getElem_rotate, hmod, List.getLast_eq_getElem hlne,
        List.head_eq_getElem_zero hlne]

private lemma mem_cyclicTriples_iff (l : List (ℝ × ℝ)) (hlen : 3 ≤ l.length)
    (a b c : ℝ × ℝ) :
    (a, b, c) ∈ cyclicTriples l ↔
      (∃ i : ℕ, ∃ hi : i + 2 < l.length, l[i] = a ∧ l[i + 1] = b ∧ l[i + 2] = c) ∨
      (l[l.length - 2]'(by omega) = a ∧ l[l.length - 1]'(by omega) = b ∧
        l[0]'(by omega) = c) ∨
      (l[l.length - 1]'(by omega) = a ∧ l[0]'(by omega) = b ∧ l[1]'(by omega) = c) := by
  dsimp only [cyclicTriples]
  rw [List.mem_map]
  have hlen1 : (l.rotate 1).length = l.length := List.length_rotate l 1
  have hlen2 : (l.rotate 2).length = l.length := List.length_rotate l 2
  have hziplen : ((l.zip (l.rotate 1)).zip (l.rotate 2)).length = l.length := by
    simp [hlen1, hlen2]
  constructor
  · rintro ⟨⟨⟨a', b'⟩, c'⟩, hmem, heq⟩
    have ha : a' = a := congrArg Prod.fst heq
    have hb : b' = b := congrArg (fun x => x.2.1) heq
    have hc : c' = c := congrArg (fun x => x.2.2) heq
    subst ha hb hc
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, hget⟩ := hmem
    have hil_lt : i < l.length := by rw [← hziplen]; exact hi
    have hlpos : 0 < l.length := by omega
    have hm1_lt : (i + 1) % l.length < l.length := Nat.mod_lt _ hlpos
    have hm2_lt : (i + 2) % l.length < l.length := Nat.mod_lt _ hlpos
    rw [List.getElem_zip, List.getElem_zip, List.getElem_rotate, List.getElem_rotate] at hget
    have h1 : l[i] = a' := congrArg (fun x => x.1.1) hget
    have h2 : l[(i + 1) % l.length] = b' := congrArg (fun x => x.1.2) hget
    have h3 : l[(i + 2) % l.length] = c' := congrArg Prod.snd hget
    by_cases hi2 : i + 2 < l.length
    · left
      have hm1 : (i + 1) % l.length = i + 1 := Nat.mod_eq_of_lt (by omega)
      have hm2 : (i + 2) % l.length = i + 2 := Nat.mod_eq_of_lt hi2
      exact ⟨i, hi2, h1, by simpa only [hm1] using h2, by simpa only [hm2] using h3⟩
    · by_cases hi1 : i = l.length - 2
      · right; left
        subst hi1
        have hm1 : (l.length - 2 + 1) % l.length = l.length - 1 := by
          rw [show l.length - 2 + 1 = l.length - 1 by omega]
          exact Nat.mod_eq_of_lt (by omega)
        have hm2 : (l.length - 2 + 2) % l.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        exact ⟨h1, by simpa only [hm1] using h2, by simpa only [hm2] using h3⟩
      · have hil : i = l.length - 1 := by omega
        right; right
        subst hil
        have hm1 : (l.length - 1 + 1) % l.length = 0 := by
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        have hm2 : (l.length - 1 + 2) % l.length = 1 := by
          rw [show l.length - 1 + 2 = l.length + 1 by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        exact ⟨h1, by simpa only [hm1] using h2, by simpa only [hm2] using h3⟩
  · rintro (⟨i, hi, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · refine ⟨((l[i], l[i + 1]), l[i + 2]), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      refine ⟨i, by rw [hziplen]; omega, ?_⟩
      simp only [List.getElem_zip, List.getElem_rotate,
        Nat.mod_eq_of_lt (by omega : i + 1 < l.length), Nat.mod_eq_of_lt hi]
    · refine ⟨((l[l.length - 2], l[l.length - 1]), l[0]), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      refine ⟨l.length - 2, by rw [hziplen]; omega, ?_⟩
      have hm1 : (l.length - 2 + 1) % l.length = l.length - 1 := by
        rw [show l.length - 2 + 1 = l.length - 1 by omega]
        exact Nat.mod_eq_of_lt (by omega)
      have hm2 : (l.length - 2 + 2) % l.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      simp only [List.getElem_zip, List.getElem_rotate, hm1, hm2]
    · refine ⟨((l[l.length - 1], l[0]), l[1]), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      refine ⟨l.length - 1, by rw [hziplen]; omega, ?_⟩
      have hm1 : (l.length - 1 + 1) % l.length = 0 := by
        rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      have hm2 : (l.length - 1 + 2) % l.length = 1 := by
        rw [show l.length - 1 + 2 = l.length + 1 by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
      simp only [List.getElem_zip, List.getElem_rotate, hm1, hm2]

private lemma region_subset_convexHull {P : Finset (ℝ × ℝ)}
    (hgen : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0)
    {out : List (ℝ × ℝ)} (hlen : 3 ≤ out.length) (hnd : out.Nodup)
    (hsub : ∀ x ∈ out, x ∈ P)
    (htri : ∀ t ∈ cyclicTriples out, 0 < planarTurn t.1 t.2.1 t.2.2)
    (hleft : ∀ u v, (u, v) ∈ out.zip (out.rotate 1) → ∀ p ∈ P, 0 ≤ planarTurn u v p) :
    ∀ p ∈ P, p ∈ convexHull ℝ (out.toFinset : Set (ℝ × ℝ)) := by
  intro p hp
  have hlne : out ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hedge : ∀ i : ℕ, (hi : i + 1 < out.length) →
      ∀ q ∈ P, 0 ≤ planarTurn out[i] out[i + 1] q := by
    intro i hi q hq
    exact hleft out[i] out[i + 1]
      ((mem_zip_rotate_one_iff out (by omega) out[i] out[i + 1]).mpr
        (Or.inl ⟨i, hi, rfl, rfl⟩)) q hq
  have hlast_edge : ∀ q ∈ P,
      (0 : ℝ) ≤ planarTurn (out[out.length - 1]'(by omega)) (out[0]'(by omega)) q := by
    intro q hq
    refine hleft (out[out.length - 1]'(by omega)) (out[0]'(by omega))
      ((mem_zip_rotate_one_iff out (by omega) _ _).mpr (Or.inr ⟨?_, ?_⟩)) q hq
    · exact List.getLast_eq_getElem hlne
    · exact List.head_eq_getElem_zero hlne
  have hs1 : (0 : ℝ) ≤ planarTurn (out[0]'(by omega)) (out[1]'(by omega)) p :=
    hedge 0 (by omega) p hp
  have hs_last : planarTurn (out[0]'(by omega)) (out[out.length - 1]'(by omega)) p ≤ 0 := by
    have h := hlast_edge p hp
    rw [planarTurn_cyclic, planarTurn_swap] at h
    linarith
  have hex_k : ∃ (k : ℕ) (_ : 1 ≤ k) (hkm : k + 1 < out.length),
      (0 : ℝ) ≤ planarTurn (out[0]'(by omega)) (out[k]'(by omega)) p ∧
      planarTurn (out[0]'(by omega)) (out[k + 1]'(by omega)) p ≤ 0 := by
    have hrec : ∀ n : ℕ, 1 ≤ n → ∀ (_ : n ≤ out.length - 2),
        (∀ (j : ℕ) (_ : 1 ≤ j) (_ : j ≤ n),
          (0 : ℝ) ≤ planarTurn (out[0]'(by omega)) (out[j]'(by omega)) p) ∨
        (∃ (k : ℕ) (_ : 1 ≤ k) (_ : k < n),
          (0 : ℝ) ≤ planarTurn (out[0]'(by omega)) (out[k]'(by omega)) p ∧
          planarTurn (out[0]'(by omega)) (out[k + 1]'(by omega)) p ≤ 0) := by
      intro n hn hnm
      induction n with
      | zero => omega
      | succ n ih =>
        rcases eq_or_lt_of_le hn with hn1 | hlt
        · left; intro j hj1 hj2; have hj : j = 1 := by omega
          simp only [hj]; exact hs1
        · rcases ih (by omega) (by omega) with hall | hex
          · by_cases hpos : (0 : ℝ) ≤ planarTurn (out[0]'(by omega)) (out[n + 1]'(by omega)) p
            · left; intro j hj1 hj2
              rcases eq_or_lt_of_le hj2 with rfl | hjlt
              · exact hpos
              · exact hall j hj1 (by omega)
            · right
              refine ⟨n, by omega, by omega, hall n (by omega) (le_refl n), (not_le.mp hpos).le⟩
          · obtain ⟨k', hk1', hkm', ha, hb⟩ := hex
            exact Or.inr ⟨k', hk1', by omega, ha, hb⟩
    rcases hrec (out.length - 2) (by omega) (le_refl _) with hall | hex
    · refine ⟨out.length - 2, by omega, by omega,
        hall (out.length - 2) (by omega) (le_refl _), ?_⟩
      simpa only [show out.length - 2 + 1 = out.length - 1 by omega] using hs_last
    · obtain ⟨k', hk1', hkm', ha, hb⟩ := hex
      exact ⟨k', hk1', by omega, ha, hb⟩
  obtain ⟨k, hk1, hkm, hsk, hsk1⟩ := hex_k
  have htri_pos :
      (0 : ℝ) < planarTurn (out[0]'(by omega)) (out[k]'(by omega)) (out[k + 1]'(by omega)) := by
    rcases eq_or_lt_of_le hk1 with hk_eq | hk2
    · have hk1' : k = 1 := hk_eq.symm
      subst hk1'
      simpa only [show (1 : ℕ) + 1 = 2 by rfl] using
        htri (out[0]'(by omega), out[1]'(by omega), out[2]'(by omega))
          ((mem_cyclicTriples_iff out hlen _ _ _).mpr (Or.inl ⟨0, by omega, rfl, rfl, rfl⟩))
    · have hge : (0 : ℝ) ≤ planarTurn (out[k]'(by omega)) (out[k + 1]'(by omega))
          (out[0]'(by omega)) :=
        hedge k hkm (out[0]'(by omega)) (hsub _ (List.getElem_mem (by omega)))
      rw [planarTurn_cyclic]
      have hne0 : direction (out[k]'(by omega)) (out[k + 1]'(by omega))
          (out[0]'(by omega)) ≠ 0 := by
        refine hgen _ (hsub _ (List.getElem_mem _)) _ (hsub _ (List.getElem_mem _))
          _ (hsub _ (List.getElem_mem _)) ?_ ?_ ?_
        · intro h; have := hnd.getElem_inj_iff.mp h; omega
        · intro h; have := hnd.getElem_inj_iff.mp h; omega
        · intro h; have := hnd.getElem_inj_iff.mp h; omega
      have hpt : planarTurn (out[k]'(by omega)) (out[k + 1]'(by omega))
          (out[0]'(by omega)) ≠ 0 := by
        rw [planarTurn_eq_neg_direction]; exact neg_ne_zero.mpr hne0
      exact lt_of_le_of_ne hge (Ne.symm hpt)
  have hCA : (0 : ℝ) ≤ planarTurn (out[k + 1]'(by omega)) (out[0]'(by omega)) p := by
    rw [planarTurn_cyclic, planarTurn_swap]; linarith
  have hmem_tri := mem_convexHull_triangle htri_pos hsk (hedge k hkm p hp) hCA
  refine convexHull_mono ?_ hmem_tri
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)

private lemma jarvisLoop_step_exit {pts : List (ℝ × ℝ)}
    (hgen : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0)
    {prev : Option (ℝ × ℝ)} {curr : ℝ × ℝ} {acc : List (ℝ × ℝ)}
    (hhead : acc.head? = some (jarvisStart pts))
    (hlast : acc.getLast? = some curr)
    (hnd : acc.Nodup)
    (haccP : ∀ x ∈ acc, x ∈ pts)
    (haccV : ∀ x ∈ acc, x ∈ planarHullVertices pts.toFinset)
    (hedges : ∀ i : ℕ, ∀ hi : i + 1 < acc.length, ∀ q ∈ pts, 0 ≤ planarTurn acc[i] acc[i + 1] q)
    (htris : ∀ i : ℕ, ∀ hi : i + 2 < acc.length, 0 < planarTurn acc[i] acc[i + 1] acc[i + 2])
    (hprev : (prev = none → acc = [jarvisStart pts] ∧ curr = jarvisStart pts) ∧
      (∀ p, prev = some p → 2 ≤ acc.length ∧ acc[acc.length - 2]? = some p ∧ p ∈ pts ∧
        curr ∈ pts ∧ p ≠ curr ∧ ∀ q ∈ pts, 0 ≤ planarTurn p curr q))
    {next : ℝ × ℝ}
    (heq_p1 : next = jarvisStart pts)
    (hnextP : next ∈ pts) (hnext_curr : next ≠ curr)
    (hnext_supp : ∀ q ∈ pts, 0 ≤ planarTurn curr next q)
    (hnext_some : ∀ p, prev = some p → next ≠ p ∧ 0 < planarTurn p curr next)
    (hstep_time : (jarvisNext prev curr pts).time ≤ pts.length) :
    acc.head? = some (jarvisStart pts) ∧
    acc.Nodup ∧
    3 ≤ acc.length ∧
    (∀ x ∈ acc, x ∈ pts) ∧
    (∀ x ∈ acc, x ∈ planarHullVertices pts.toFinset) ∧
    (∀ u v, (u, v) ∈ acc.zip (acc.rotate 1) → ∀ q ∈ pts, 0 ≤ planarTurn u v q) ∧
    (∀ t ∈ cyclicTriples acc, 0 < planarTurn t.1 t.2.1 t.2.2) ∧
    (jarvisNext prev curr pts).time + 0 ≤
      ((planarHullVertices pts.toFinset).card + 1 - acc.length) * pts.length := by
  have hlen3 : 3 ≤ acc.length := by
    cases prev with
    | none =>
      rcases hprev.1 rfl with ⟨_, hcurr_eq⟩
      rw [hcurr_eq] at hnext_curr
      exact absurd heq_p1 hnext_curr
    | some p =>
      rcases hprev.2 p rfl with ⟨h2, hpen, _, _, _, _⟩
      by_contra hlt3
      have hlen2 : acc.length = 2 := by omega
      have hp1 : acc[0]'(by omega) = jarvisStart pts := by
        cases acc with
        | nil => simp at hhead
        | cons a t => simp only [List.head?_cons, Option.some.injEq] at hhead; exact hhead
      have hp_eq : acc[0]'(by omega) = p := by
        have := hpen; rw [show acc.length - 2 = 0 by omega] at this
        simp only [List.getElem?_eq_getElem (by omega : 0 < acc.length), Option.some.injEq] at this
        exact this
      have hp_p1 : p = jarvisStart pts := hp_eq.symm.trans hp1
      exact (hnext_some p rfl).1 (heq_p1.trans hp_p1.symm)
  have hacc_ne : acc ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hlast_eq : acc.getLast hacc_ne = curr :=
    Option.some.inj ((List.getLast?_eq_some_getLast hacc_ne).symm.trans hlast)
  have hhead_eq : acc.head hacc_ne = jarvisStart pts := by
    cases acc with
    | nil => exact absurd rfl hacc_ne
    | cons a t => simp only [List.head?_cons, Option.some.injEq] at hhead; exact hhead
  refine ⟨hhead, hnd, hlen3, haccP, haccV, ?_, ?_, ?_⟩
  · intro u v huv q hq
    rw [mem_zip_rotate_one_iff acc (by omega)] at huv
    rcases huv with ⟨i, hi, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hedges i hi q hq
    · rw [hlast_eq, hhead_eq, ← heq_p1]
      exact hnext_supp q hq
  · intro t ht
    rcases t with ⟨a, b, c⟩
    rw [mem_cyclicTriples_iff acc hlen3] at ht
    rcases ht with ⟨i, hi, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact htris i hi
    · cases prev with
      | none => rcases hprev.1 rfl with ⟨hacc1, _⟩; rw [hacc1] at hlen3; simp at hlen3
      | some p =>
        rcases hprev.2 p rfl with ⟨_, hpen, _, _, _, _⟩
        have ha : acc[acc.length - 2]'(by omega) = p := by
          rw [List.getElem?_eq_getElem (by omega)] at hpen; exact Option.some.inj hpen
        have hb : acc[acc.length - 1]'(by omega) = curr := by
          rw [← List.getLast_eq_getElem hacc_ne]; exact hlast_eq
        have hc : acc[0]'(by omega) = next := by
          rw [← List.head_eq_getElem_zero hacc_ne, hhead_eq, heq_p1]
        rw [ha, hb, hc]
        exact (hnext_some p rfl).2
    · have h1_lt : 1 < acc.length := by omega
      have ha : acc[acc.length - 1]'(by omega) = curr := by
        rw [← List.getLast_eq_getElem hacc_ne]; exact hlast_eq
      have hb : acc[0]'(by omega) = next := by
        rw [← List.head_eq_getElem_zero hacc_ne, hhead_eq, heq_p1]
      have hcurrP : curr ∈ pts := by
        rw [← ha]; exact haccP _ (List.getElem_mem (by omega))
      have h1P : acc[1]'h1_lt ∈ pts := haccP _ (List.getElem_mem h1_lt)
      rw [ha, hb]
      have hge := hnext_supp (acc[1]'h1_lt) h1P
      have hne0 : direction curr next (acc[1]'h1_lt) ≠ 0 := by
        refine hgen curr (List.mem_toFinset.mpr hcurrP)
          next (List.mem_toFinset.mpr hnextP)
          (acc[1]'h1_lt) (List.mem_toFinset.mpr h1P)
          hnext_curr.symm ?_ ?_
        · rw [heq_p1, ← hhead_eq, List.head_eq_getElem_zero hacc_ne]
          intro h; have := hnd.getElem_inj_iff.mp h; omega
        · rw [← ha]
          intro h; have := hnd.getElem_inj_iff.mp h; omega
      have hpt : planarTurn curr next (acc[1]'h1_lt) ≠ 0 := by
        rw [planarTurn_eq_neg_direction]; exact neg_ne_zero.mpr hne0
      exact lt_of_le_of_ne hge (Ne.symm hpt)
  · have hle : acc.length ≤ (planarHullVertices pts.toFinset).card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card fun x hx => haccV x (List.mem_toFinset.mp hx)
    have hpos : 1 ≤ (planarHullVertices pts.toFinset).card + 1 - acc.length := by omega
    calc (jarvisNext prev curr pts).time + 0
        = (jarvisNext prev curr pts).time := add_zero _
      _ ≤ pts.length := hstep_time
      _ = 1 * pts.length := (one_mul _).symm
      _ ≤ ((planarHullVertices pts.toFinset).card + 1 - acc.length) * pts.length :=
          Nat.mul_le_mul_right _ hpos

private lemma jarvisLoop_step_cont {pts : List (ℝ × ℝ)}
    (hgen : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0)
    {fuel : ℕ} {prev : Option (ℝ × ℝ)} {curr : ℝ × ℝ} {acc : List (ℝ × ℝ)}
    (hfuel : acc.length + (fuel + 1) ≥ (planarHullVertices pts.toFinset).card + 1)
    (hhead : acc.head? = some (jarvisStart pts))
    (hlast : acc.getLast? = some curr)
    (hnd : acc.Nodup)
    (haccP : ∀ x ∈ acc, x ∈ pts)
    (haccV : ∀ x ∈ acc, x ∈ planarHullVertices pts.toFinset)
    (hedges : ∀ i : ℕ, ∀ hi : i + 1 < acc.length, ∀ q ∈ pts, 0 ≤ planarTurn acc[i] acc[i + 1] q)
    (htris : ∀ i : ℕ, ∀ hi : i + 2 < acc.length, 0 < planarTurn acc[i] acc[i + 1] acc[i + 2])
    (hprev : (prev = none → acc = [jarvisStart pts] ∧ curr = jarvisStart pts) ∧
      (∀ p, prev = some p → 2 ≤ acc.length ∧ acc[acc.length - 2]? = some p ∧ p ∈ pts ∧
        curr ∈ pts ∧ p ≠ curr ∧ ∀ q ∈ pts, 0 ≤ planarTurn p curr q))
    {next : ℝ × ℝ}
    (heq_p1 : next ≠ jarvisStart pts)
    (hnextP : next ∈ pts) (hnext_curr : next ≠ curr)
    (hnext_supp : ∀ q ∈ pts, 0 ≤ planarTurn curr next q)
    (hnext_some : ∀ p, prev = some p → next ≠ p ∧ 0 < planarTurn p curr next) :
    (acc ++ [next]).length + fuel ≥ (planarHullVertices pts.toFinset).card + 1 ∧
    (acc ++ [next]).head? = some (jarvisStart pts) ∧
    (acc ++ [next]).getLast? = some next ∧
    (acc ++ [next]).Nodup ∧
    (∀ x ∈ acc ++ [next], x ∈ pts) ∧
    (∀ x ∈ acc ++ [next], x ∈ planarHullVertices pts.toFinset) ∧
    (∀ i : ℕ, ∀ hi : i + 1 < (acc ++ [next]).length,
      ∀ q ∈ pts, 0 ≤ planarTurn (acc ++ [next])[i] (acc ++ [next])[i + 1] q) ∧
    (∀ i : ℕ, ∀ hi : i + 2 < (acc ++ [next]).length,
      0 < planarTurn (acc ++ [next])[i] (acc ++ [next])[i + 1] (acc ++ [next])[i + 2]) ∧
    (2 ≤ (acc ++ [next]).length ∧
      (acc ++ [next])[(acc ++ [next]).length - 2]? = some curr ∧
      curr ∈ pts ∧ next ∈ pts ∧ curr ≠ next ∧ ∀ q ∈ pts, 0 ≤ planarTurn curr next q) := by
  have hcurrP : curr ∈ pts := haccP curr (List.mem_of_getLast? hlast)
  have hnextV : next ∈ planarHullVertices pts.toFinset :=
    mem_planarHullVertices_of_supporting_edge hgen (List.mem_toFinset.mpr hcurrP)
      (List.mem_toFinset.mpr hnextP) hnext_curr.symm
      (fun q hq => hnext_supp q (List.mem_toFinset.mp hq))
  have hnext_not_mem : next ∉ acc := by
    intro hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨j, hj, hj_eq⟩ := hmem
    have hj0 : 0 < j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      have h0 : acc[0]'(by omega) = jarvisStart pts := by
        cases acc with
        | nil => simp at hj
        | cons a t => simp only [List.head?_cons, Option.some.injEq] at hhead; exact hhead
      have h0' : acc[j]'hj = jarvisStart pts := by rw [← h0]; congr 1
      exact heq_p1 (hj_eq.symm.trans h0')
    have huP : acc[j - 1]'(by omega) ∈ pts := haccP _ (List.getElem_mem (by omega))
    have hj_sub : j - 1 + 1 = j := by omega
    have hge_u0 := hedges (j - 1) (by omega) curr hcurrP
    have hge_u : (0 : ℝ) ≤ planarTurn (acc[j - 1]'(by omega)) (acc[j]'hj) curr := by
      simpa only [hj_sub] using hge_u0
    have hacc_ne : acc ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hlast_eq : acc.getLast hacc_ne = curr :=
      Option.some.inj ((List.getLast?_eq_some_getLast hacc_ne).symm.trans hlast)
    have hne_u_curr : acc[j - 1]'(by omega) ≠ curr := by
      intro heq
      have hj_last : j - 1 = acc.length - 1 := by
        rw [← hlast_eq, List.getLast_eq_getElem hacc_ne] at heq
        exact hnd.getElem_inj_iff.mp heq
      omega
    have hne_j_jm1 : acc[j - 1]'(by omega) ≠ acc[j]'hj := by
      intro heq; have := hnd.getElem_inj_iff.mp heq; omega
    have hne0 : direction (acc[j - 1]'(by omega)) (acc[j]'hj) curr ≠ 0 :=
      hgen _ (List.mem_toFinset.mpr huP) _ (List.mem_toFinset.mpr (hj_eq ▸ hnextP))
        _ (List.mem_toFinset.mpr hcurrP) hne_j_jm1 (hj_eq ▸ hnext_curr) hne_u_curr
    have hpt : planarTurn (acc[j - 1]'(by omega)) (acc[j]'hj) curr ≠ 0 := by
      rw [planarTurn_eq_neg_direction]; exact neg_ne_zero.mpr hne0
    have hpos_u : 0 < planarTurn (acc[j - 1]'(by omega)) (acc[j]'hj) curr :=
      lt_of_le_of_ne hge_u (Ne.symm hpt)
    have hge_back := hnext_supp (acc[j - 1]'(by omega)) huP
    rw [← hj_eq, planarTurn_cyclic, planarTurn_cyclic, planarTurn_swap] at hge_back
    linarith
  have hnd' : (acc ++ [next]).Nodup := by
    rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton next, fun a ha b hb => by
      rw [List.mem_singleton.mp hb]; intro heq; subst heq; exact hnext_not_mem ha⟩
  have hlen_acc' : (acc ++ [next]).length = acc.length + 1 := by simp
  have hhead' : (acc ++ [next]).head? = some (jarvisStart pts) := by
    cases acc with
    | nil => simp at hhead
    | cons a t => simpa using hhead
  have hlast' : (acc ++ [next]).getLast? = some next := by simp
  have haccP' : ∀ x ∈ acc ++ [next], x ∈ pts := by
    intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact haccP x hx
    · exact hnextP
  have haccV' : ∀ x ∈ acc ++ [next], x ∈ planarHullVertices pts.toFinset := by
    intro x hx; rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact haccV x hx
    · exact hnextV
  have hedges' : ∀ i : ℕ, ∀ hi : i + 1 < (acc ++ [next]).length,
      ∀ q ∈ pts, 0 ≤ planarTurn (acc ++ [next])[i] (acc ++ [next])[i + 1] q := by
    intro i hi q hq
    rw [List.length_append, List.length_singleton] at hi
    by_cases hil : i + 1 < acc.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hil]
      exact hedges i hil q hq
    · have hieq : i = acc.length - 1 := by omega
      have hacc_ne : acc ≠ [] := by
        cases acc with | nil => simp at hhead | cons => exact List.cons_ne_nil _ _
      have hlast_eq : acc.getLast hacc_ne = curr :=
        Option.some.inj ((List.getLast?_eq_some_getLast hacc_ne).symm.trans hlast)
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : i + 1 - acc.length = 0 := by omega
      have h_idx : acc[i]'(by omega) = curr := by
        rw [← hlast_eq, List.getLast_eq_getElem hacc_ne]; congr 1
      rw [h_idx]
      simp only [h0, List.getElem_singleton]
      exact hnext_supp q hq
  have htris' : ∀ i : ℕ, ∀ hi : i + 2 < (acc ++ [next]).length,
      0 < planarTurn (acc ++ [next])[i] (acc ++ [next])[i + 1] (acc ++ [next])[i + 2] := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hil : i + 2 < acc.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_append_left hil]
      exact htris i hil
    · have hieq : i = acc.length - 2 := by omega
      cases prev with
      | none =>
        rcases hprev.1 rfl with ⟨hacc1, _⟩
        rw [hacc1] at hi; simp at hi
      | some p =>
        rcases hprev.2 p rfl with ⟨h2, hpen, _, _, _, _⟩
        have hacc_ne : acc ≠ [] := List.ne_nil_of_length_pos (by omega)
        have hlast_eq : acc.getLast hacc_ne = curr :=
          Option.some.inj ((List.getLast?_eq_some_getLast hacc_ne).symm.trans hlast)
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_append_right (by omega)]
        have h0 : i + 2 - acc.length = 0 := by omega
        have ha : acc[i]'(by omega) = p := by
          have hp' : acc[acc.length - 2]'(by omega) = p := by
            rw [List.getElem?_eq_getElem (by omega)] at hpen; exact Option.some.inj hpen
          rw [← hp']; congr 1
        have hb : acc[i + 1]'(by omega) = curr := by
          rw [← hlast_eq, List.getLast_eq_getElem hacc_ne]; congr 1; omega
        rw [ha, hb]
        simp only [h0, List.getElem_singleton]
        exact (hnext_some p rfl).2
  have hprev' : 2 ≤ (acc ++ [next]).length ∧
      (acc ++ [next])[(acc ++ [next]).length - 2]? = some curr ∧
      curr ∈ pts ∧ next ∈ pts ∧ curr ≠ next ∧ ∀ q ∈ pts, 0 ≤ planarTurn curr next q := by
    have hacc_ne : acc ≠ [] := by
      cases acc with | nil => simp at hhead | cons => exact List.cons_ne_nil _ _
    have hlast_eq : acc.getLast hacc_ne = curr :=
      Option.some.inj ((List.getLast?_eq_some_getLast hacc_ne).symm.trans hlast)
    have hpos_acc : 1 ≤ acc.length := List.length_pos_of_ne_nil hacc_ne
    refine ⟨by rw [hlen_acc']; omega, ?_, hcurrP, hnextP, hnext_curr.symm, hnext_supp⟩
    have hlt_app : (acc ++ [next]).length - 2 < (acc ++ [next]).length := by
      rw [hlen_acc']; omega
    rw [List.getElem?_eq_getElem hlt_app, List.getElem_append_left (by rw [hlen_acc']; omega)]
    congr 1
    rw [← hlast_eq, List.getLast_eq_getElem hacc_ne]
    congr 1
    omega
  exact ⟨by omega, hhead', hlast', hnd', haccP', haccV', hedges', htris', hprev'⟩

private lemma jarvisLoop_invariant (pts : List (ℝ × ℝ))
    (hcard : 3 ≤ pts.toFinset.card)
    (hgen : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0) :
    ∀ (fuel : ℕ) (prev : Option (ℝ × ℝ)) (curr : ℝ × ℝ) (acc : List (ℝ × ℝ)),
      acc.length + fuel ≥ (planarHullVertices pts.toFinset).card + 1 →
      acc.head? = some (jarvisStart pts) →
      acc.getLast? = some curr →
      acc.Nodup →
      (∀ x ∈ acc, x ∈ pts) →
      (∀ x ∈ acc, x ∈ planarHullVertices pts.toFinset) →
      (∀ i : ℕ, ∀ hi : i + 1 < acc.length, ∀ q ∈ pts, 0 ≤ planarTurn acc[i] acc[i + 1] q) →
      (∀ i : ℕ, ∀ hi : i + 2 < acc.length, 0 < planarTurn acc[i] acc[i + 1] acc[i + 2]) →
      ((prev = none → acc = [jarvisStart pts] ∧ curr = jarvisStart pts) ∧
        (∀ p, prev = some p → 2 ≤ acc.length ∧ acc[acc.length - 2]? = some p ∧ p ∈ pts ∧
          curr ∈ pts ∧ p ≠ curr ∧ ∀ q ∈ pts, 0 ≤ planarTurn p curr q)) →
      let out := (jarvisLoop pts (jarvisStart pts) prev curr acc fuel).ret
      out.head? = some (jarvisStart pts) ∧
      out.Nodup ∧
      3 ≤ out.length ∧
      (∀ x ∈ out, x ∈ pts) ∧
      (∀ x ∈ out, x ∈ planarHullVertices pts.toFinset) ∧
      (∀ u v, (u, v) ∈ out.zip (out.rotate 1) → ∀ q ∈ pts, 0 ≤ planarTurn u v q) ∧
      (∀ t ∈ cyclicTriples out, 0 < planarTurn t.1 t.2.1 t.2.2) ∧
      (jarvisLoop pts (jarvisStart pts) prev curr acc fuel).time ≤
        ((planarHullVertices pts.toFinset).card + 1 - acc.length) * pts.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro prev curr acc hfuel _ _ hnd _ haccV _ _ _
    have hle : acc.length ≤ (planarHullVertices pts.toFinset).card := by
      rw [← List.toFinset_card_of_nodup hnd]
      exact Finset.card_le_card fun x hx => haccV x (List.mem_toFinset.mp hx)
    omega
  | succ fuel ih =>
    intro prev curr acc hfuel hhead hlast hnd haccP haccV hedges htris hprev
    dsimp only [jarvisLoop]
    rw [TimeM.ret_bind, TimeM.time_bind]
    have hstep_time : (jarvisNext prev curr pts).time ≤ pts.length :=
      jarvisNext_time_le prev curr pts
    have hnext_spec :
        let next := (jarvisNext prev curr pts).ret
        next ∈ pts ∧ next ≠ curr ∧ (∀ q ∈ pts, 0 ≤ planarTurn curr next q) ∧
        (∀ p, prev = some p → next ≠ p ∧ 0 < planarTurn p curr next) := by
      cases prev with
      | none =>
        rcases hprev.1 rfl with ⟨_, hcurr_eq⟩
        have h := jarvisNext_none_spec hcard hgen
        rw [hcurr_eq]
        exact ⟨h.1, h.2.1, h.2.2, fun _ hp => by simp at hp⟩
      | some p =>
        rcases hprev.2 p rfl with ⟨_, _, hpP, hcurrP, hpc, hsupp⟩
        have h := jarvisNext_some_spec hcard hgen hpP hcurrP hpc hsupp
        exact ⟨h.1, h.2.1, h.2.2.2.2,
          fun _ hp => by injection hp with hp'; subst hp'; exact ⟨h.2.2.1, h.2.2.2.1⟩⟩
    obtain ⟨hnextP, hnext_curr, hnext_supp, hnext_some⟩ := hnext_spec
    set next := (jarvisNext prev curr pts).ret
    by_cases heq_p1 : next = jarvisStart pts
    · simp only [heq_p1, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
      exact jarvisLoop_step_exit hgen hhead hlast hnd haccP haccV hedges htris hprev
        heq_p1 hnextP hnext_curr hnext_supp hnext_some hstep_time
    · simp only [heq_p1, ↓reduceIte]
      have hcont := jarvisLoop_step_cont hgen hfuel hhead hlast hnd haccP haccV hedges htris hprev
        heq_p1 hnextP hnext_curr hnext_supp hnext_some
      have hprev' : ((some curr : Option (ℝ × ℝ)) = none →
          acc ++ [next] = [jarvisStart pts] ∧ next = jarvisStart pts) ∧
          (∀ p, (some curr : Option (ℝ × ℝ)) = some p →
            2 ≤ (acc ++ [next]).length ∧ (acc ++ [next])[(acc ++ [next]).length - 2]? = some p ∧
            p ∈ pts ∧ next ∈ pts ∧ p ≠ next ∧ ∀ q ∈ pts, 0 ≤ planarTurn p next q) :=
        ⟨fun h => by simp at h, fun _ hp => by cases hp; exact hcont.2.2.2.2.2.2.2.2⟩
      have hrec := ih (some curr) next (acc ++ [next]) hcont.1 hcont.2.1 hcont.2.2.1 hcont.2.2.2.1
        hcont.2.2.2.2.1 hcont.2.2.2.2.2.1 hcont.2.2.2.2.2.2.1 hcont.2.2.2.2.2.2.2.1 hprev'
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
        hrec.2.2.2.2.2.2.1, ?_⟩
      have htime := hrec.2.2.2.2.2.2.2
      rw [List.length_append, List.length_singleton] at htime
      have hle : acc.length ≤ (planarHullVertices pts.toFinset).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card fun x hx => haccV x (List.mem_toFinset.mp hx)
      have hsub_eq : (planarHullVertices pts.toFinset).card + 1 - acc.length =
          1 + ((planarHullVertices pts.toFinset).card + 1 - (acc.length + 1)) := by omega
      rw [hsub_eq, Nat.add_mul, one_mul]
      exact Nat.add_le_add hstep_time htime

end Helpers

/--
**Jarvis's march (gift wrapping) is correct and runs in $O(nh)$ time.** Let `pts` list without
repetition a set of `n ≥ 3` planar points with no three collinear, and let `h` be the number of
hull vertices. With fuel `n`, Jarvis's march starts at the least point in `(y,x)` order, a hull
vertex. Its output lists exactly the `h` hull vertices once each: every cyclic triple turns
strictly left, and every input point lies on or to the left of each directed cyclic edge.
Counting orientation tests, each call to `jarvisNext` costs at most `n`, and the march costs at
most `n*h`.

Here $p_1$ is `jarvisStart pts` (ties broken by least $x$), the output is
`(jarvisMarch pts n).ret`, vertices are `planarHullVertices P`, counterclockwise order means
the output starts at $p_1$ and every cyclically consecutive pair is a hull edge with every
point of $P$ on or to its left (`0 ≤ planarTurn`), with every cyclically consecutive triple
turning strictly left (`0 < planarTurn`), and time counts orientation tests
(`direction` evaluations), one unit each.

Sources: T. M. Chan, "Optimal output-sensitive convex hull algorithms in two and three
dimensions", Discrete & Computational Geometry 16 (1996), 361–368,
https://doi.org/10.1007/BF02712873, Section 2; R. Seidel, "Convex hull computations",
Handbook of Discrete and Computational Geometry, 3rd ed. (2017), Section 26.4,
https://doi.org/10.1201/9781315119601; D. M. Mount, CMSC 754: Computational Geometry,
Spring 2020, Lecture 3,
https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf. -/
theorem jarvisMarch_correct (pts : List (ℝ × ℝ)) (n : ℕ)
    (hcard : pts.toFinset.card = n) (hn : 3 ≤ n) (hnd : pts.Nodup)
    (hgen : ∀ a ∈ pts.toFinset, ∀ b ∈ pts.toFinset, ∀ c ∈ pts.toFinset,
      a ≠ b → b ≠ c → a ≠ c → direction a b c ≠ 0) :
    let P := pts.toFinset
    let V := planarHullVertices P
    let h := V.card
    let out := (jarvisMarch pts n).ret
    jarvisStart pts ∈ V ∧
    out.head? = some (jarvisStart pts) ∧
    out.toFinset = V ∧
    out.Nodup ∧
    out.length = h ∧
    (∀ t ∈ cyclicTriples out, 0 < planarTurn t.1 t.2.1 t.2.2) ∧
    (∀ u v, (u, v) ∈ out.zip (out.rotate 1) → ∀ p ∈ P, 0 ≤ planarTurn u v p) ∧
    (∀ prev curr, (jarvisNext prev curr pts).time ≤ n) ∧
    (jarvisMarch pts n).time ≤ n * h := by
  classical
  intro P V h out
  have hlen_pts : pts.length = n := by rw [← List.toFinset_card_of_nodup hnd, hcard]
  have hcard3 : 3 ≤ pts.toFinset.card := hcard ▸ hn
  have hne : pts ≠ [] := by intro h0; rw [h0, List.length_nil] at hlen_pts; omega
  have hp1_V : jarvisStart pts ∈ V := jarvisStart_mem_hull hne
  have hV_le : h ≤ n := by
    dsimp only [V, h, P]
    rw [← hcard]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have hloop := jarvisLoop_invariant pts hcard3 hgen n none (jarvisStart pts) [jarvisStart pts]
    (by have hV_le' : (planarHullVertices pts.toFinset).card ≤ n := hV_le
        simp only [List.length_singleton]; omega)
    rfl rfl (List.nodup_singleton _)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact jarvisStart_mem hne)
    (fun x hx => by rw [List.mem_singleton.mp hx]; exact hp1_V)
    (fun i hi => by simp at hi)
    (fun i hi => by simp at hi)
    ⟨fun _ => ⟨rfl, rfl⟩, fun _ hp => by simp at hp⟩
  have hout_eq_V : out.toFinset = V := by
    refine Finset.Subset.antisymm ?_ ?_
    · intro x hx
      exact hloop.2.2.2.2.1 x (List.mem_toFinset.mp hx)
    · intro p hp
      by_contra hp_not
      have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
      have hconv := region_subset_convexHull hgen hloop.2.2.1 hloop.2.1
        (fun x hx => List.mem_toFinset.mpr (hloop.2.2.2.1 x hx))
        hloop.2.2.2.2.2.2.1
        (fun u v huv p hp => hloop.2.2.2.2.2.1 u v huv p (List.mem_toFinset.mp hp)) p hpP
      have hsub_erase : (out.toFinset : Set (ℝ × ℝ)) ⊆ ↑(P.erase p) := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_erase]
        refine ⟨fun hxp => hp_not (hxp ▸ hx), List.mem_toFinset.mpr
          (hloop.2.2.2.1 x (List.mem_toFinset.mp hx))⟩
      have hnot := (Finset.mem_filter.mp hp).2
      exact hnot (convexHull_mono hsub_erase hconv)
  have hout_len : out.length = h := by
    dsimp only [out, jarvisMarch, h] at hout_eq_V ⊢
    rw [← hout_eq_V, ← List.toFinset_card_of_nodup hloop.2.1]
  refine ⟨hp1_V, hloop.1, hout_eq_V, hloop.2.1, hout_len, hloop.2.2.2.2.2.2.1,
    fun u v huv p hp => hloop.2.2.2.2.2.1 u v huv p (List.mem_toFinset.mp hp),
    fun prev curr => hlen_pts ▸ jarvisNext_time_le prev curr pts, ?_⟩
  have htime := hloop.2.2.2.2.2.2.2
  simp only [List.length_singleton, Nat.add_sub_cancel] at htime
  dsimp only [jarvisMarch, h, V, P]
  have htime' : (jarvisLoop pts (jarvisStart pts) none (jarvisStart pts) [jarvisStart pts] n).time ≤
      (planarHullVertices pts.toFinset).card * n := hlen_pts ▸ htime
  rw [mul_comm]
  exact htime'

end Cslib.Algorithms.Lean.Geometry
