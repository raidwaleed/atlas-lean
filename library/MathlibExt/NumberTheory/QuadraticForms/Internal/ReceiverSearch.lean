/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.Internal.BoundedTriple
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Enumerating the reduced matrices at a fixed determinant

Write the diagonal entries as twice the norms. Once the first two norms and all three
pairings have been specified, the determinant is linear in the last norm. This saves a
search over that coordinate.
-/

open Matrix

@[expose] public section

namespace NumberTheory.QuadraticForms.Internal

/- Three integral norms followed by the three polar pairings in the order 01, 02, 12. -/
structure TernaryData where
  /- The first norm. -/
  a : ℤ
  /- The second norm. -/
  b : ℤ
  /- The third norm. -/
  c : ℤ
  /- Pairing of the first two vectors. -/
  u : ℤ
  /- Pairing of the first and last vectors. -/
  v : ℤ
  /- Pairing of the last two vectors. -/
  w : ℤ

namespace TernaryData

/- The integral polar matrix with these entries. -/
def matrix (t : TernaryData) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![2 * t.a, t.u, t.v; t.u, 2 * t.b, t.w; t.v, t.w, 2 * t.c]

/- Half the determinant, expanded along the last diagonal entry. -/
def halfDet (t : TernaryData) : ℤ :=
  (4 * t.a * t.b - t.u ^ 2) * t.c + t.u * t.v * t.w - t.a * t.w ^ 2 - t.b * t.v ^ 2

/- Evaluation of the determinant of the polar matrix. -/
private theorem det_matrix (t : TernaryData) : t.matrix.det = 2 * t.halfDet := by
  rw [Matrix.det_fin_three]
  simp [matrix, halfDet]
  ring

/- Compute the candidate last norm; the determinant test discards nonintegral quotients. -/
def complete (d a b u v w : ℤ) : TernaryData :=
  ⟨a, b, (d / 2 + a * w ^ 2 + b * v ^ 2 - u * v * w) / (4 * a * b - u ^ 2), u, v, w⟩

/- Predicate for the remaining bounds and the exact determinant equality. -/
def keep (d : ℤ) (t : TernaryData) : Bool :=
  decide (t.a ≤ t.b ∧ t.b ≤ t.c ∧ t.u + t.v - t.w ≤ t.a + t.b ∧
    2 * t.halfDet = d ∧ 2 * t.a * t.b * t.c ≤ d)

/- Candidates of determinant `d` include every symmetric bounded triple with even diagonal of
that determinant when `d ≤ 80`. -/
def candidates (d : ℤ) : List TernaryData :=
  ((List.range 3).flatMap fun i =>
    (List.range 6).flatMap fun j =>
      (List.range (i + 2)).flatMap fun (u : ℕ) =>
        (List.range (i + 2)).flatMap fun (v : ℕ) =>
          (List.range (2 * j + 3)).map fun (k : ℕ) =>
            complete d ((i : ℤ) + 1) ((j : ℤ) + 1) (u : ℤ) (v : ℤ)
              ((k : ℤ) - ((j : ℤ) + 1))).filter (keep d)

private theorem compute_last {a b c u v w d : ℤ} (ha : 0 < a) (hb : a ≤ b)
    (hu : 0 ≤ u) (hu' : u ≤ a)
    (h : 2 * (TernaryData.mk a b c u v w).halfDet = d) :
    complete d a b u v w = ⟨a,b,c,u,v,w⟩ := by
  have hpos : 0 < 4 * a * b - u ^ 2 := by nlinarith
  have eq : d / 2 + a * w ^ 2 + b * v ^ 2 - u * v * w = (4 * a * b - u ^ 2) * c := by
    rw [← h, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
    simp only [halfDet]
    ring
  unfold complete
  rw [eq, Int.mul_ediv_cancel_left _ hpos.ne']

private theorem bounds {a b c : ℤ} (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ c)
    (hp : a * b * c ≤ 40) : a ≤ 3 ∧ b ≤ 6 := by
  constructor
  · by_contra! h
    have hab := mul_le_mul (show 4 ≤ a by omega) (show 4 ≤ b by omega)
      (by decide : (0 : ℤ) ≤ 4) ha.le
    have h' := mul_le_mul hab (show 4 ≤ c by omega) (by decide : (0 : ℤ) ≤ 4)
      (mul_nonneg ha.le (ha.le.trans hb))
    omega
  · by_contra! h
    have hab := mul_le_mul (show 1 ≤ a by omega) (show 7 ≤ b by omega)
      (by decide : (0 : ℤ) ≤ 7) ha.le
    have h' := mul_le_mul hab (show 7 ≤ c by omega) (by decide : (0 : ℤ) ≤ 7)
      (mul_nonneg ha.le (ha.le.trans hb))
    omega

private theorem in_box {a b c u v w d : ℤ} (ha : 0 < a) (hb : a ≤ b) (hc : b ≤ c)
    (hu : 0 ≤ u) (hu' : u ≤ a) (hv : 0 ≤ v) (hv' : v ≤ a)
    (hw : -b ≤ w) (hw' : w ≤ b) (htr : u + v - w ≤ a + b)
    (hp : 2 * a * b * c ≤ d) (hmax : d ≤ 80)
    (hd : 2 * (TernaryData.mk a b c u v w).halfDet = d) :
    TernaryData.mk a b c u v w ∈ candidates d := by
  obtain ⟨ha3, hb6⟩ := bounds ha hb hc (by linarith)
  rw [candidates, List.mem_filter]
  refine ⟨?_, ?_⟩
  · apply List.mem_flatMap.mpr
    refine ⟨(a - 1).toNat, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
    refine ⟨(b - 1).toNat, List.mem_range.mpr (by omega), List.mem_flatMap.mpr ?_⟩
    have hu0 : u.toNat ∈ List.range ((a - 1).toNat + 2) := by rw [List.mem_range]; omega
    have hv0 : v.toNat ∈ List.range ((a - 1).toNat + 2) := by rw [List.mem_range]; omega
    have hw0 : (w + b).toNat ∈ List.range (2 * (b - 1).toNat + 3) := by
      rw [List.mem_range]; omega
    refine ⟨u.toNat, hu0, List.mem_flatMap.mpr ?_⟩
    refine ⟨v.toNat, hv0, List.mem_map.mpr ?_⟩
    refine ⟨(w + b).toNat, hw0, ?_⟩
    have ea : ((a - 1).toNat : ℤ) + 1 = a := by omega
    have eb : ((b - 1).toNat : ℤ) + 1 = b := by omega
    have ew : ((w + b).toNat : ℤ) - b = w := by omega
    change complete d (((a - 1).toNat : ℤ) + 1) (((b - 1).toNat : ℤ) + 1)
      (u.toNat : ℤ) (v.toNat : ℤ) (((w + b).toNat : ℤ) - (((b - 1).toNat : ℤ) + 1)) = _
    rw [ea, eb, Int.toNat_of_nonneg hu, Int.toNat_of_nonneg hv, ew]
    exact compute_last ha hb hu hu' hd
  · simp only [keep, decide_eq_true_eq]
    exact ⟨hb, hc, htr, hd, hp⟩

/- A bounded symmetric matrix with even diagonal and determinant at most 80 is enumerated. -/
theorem enumerate {B : Matrix (Fin 3) (Fin 3) ℤ} (hs : B.IsSymm) (he : ∀ i, 2 ∣ B i i)
    (hr : BoundedTriple B) (hd : B.det ≤ 80) : ∃ t ∈ candidates B.det, t.matrix = B := by
  obtain ⟨a, ha⟩ := he 0
  obtain ⟨b, hb⟩ := he 1
  obtain ⟨c, hc⟩ := he 2
  let t := TernaryData.mk a b c (B 0 1) (B 0 2) (B 1 2)
  have hm : t.matrix = B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [t, matrix, ha, hb, hc, hs.apply 0 1,
      hs.apply 0 2, hs.apply 1 2]
  have ht : 2 * t.halfDet = B.det := by rw [← det_matrix, hm]
  obtain ⟨h0, h1, h2, ⟨hu, hv⟩, ⟨hu', hv'⟩, ⟨hw, hw'⟩, htr, hp⟩ := hr
  rw [ha, hb, hc] at hp
  refine ⟨t, ?_, hm⟩
  exact in_box (a := a) (b := b) (c := c) (u := B 0 1) (v := B 0 2) (w := B 1 2)
    (by omega) (by omega) (by omega) hu (by omega) hv (by omega) (by omega) (by omega)
    (by omega) (by linarith only [hp]) hd ht

end TernaryData

end NumberTheory.QuadraticForms.Internal
