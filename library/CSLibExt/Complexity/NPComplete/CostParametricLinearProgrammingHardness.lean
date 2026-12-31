/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CostParametricLinearProgrammingDefs
public import CSLibExt.Computability.Complexity.Karp.ThreeSat
import CSLibExt.Complexity.NPComplete.SetSplittingSatDecPolyManyOneRedSetSplitting
import CSLibExt.Computability.Complexity.Karp.ThreeSatComplete
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cost-parametric linear programming via set splitting

Reduce 3SAT through SAT and SET SPLITTING. Undecodable or malformed set systems go to
`(0, [], [], 0, 0)`, rejected for its empty coordinate list and invalid bound. For a
well-formed empty family use the splittable family `[[0, 1]]` instead. For a well-formed
nonempty family use the following construction directly.

Use one cube coordinate per distinct label in the sets together with label zero. For each
input set take the two faces on which its coordinates are all zero or all one. Auxiliary
coordinates give convex weights on these faces. The minimum of a linear functional on the
selected coordinates is attained on a cheapest face. The signs of a separating cost give a
split; conversely, a split yields a cost with entries of magnitude one on the cube coordinates.

Source for the problem: M. R. Garey and D. S. Johnson, *Computers and Intractability* (1979),
[MP3], p. 245 (not read; unverified); R. G. Jeroslow, *Bracketing discrete problems by two
problems of linear optimization* (1976), 205–216 (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming

open IntegerProgramming (toInt)
open SetSplitting (SetSplittingInstance SetSplittingFeasible setSplittingDec
  satDec_polyManyOneRed_setSplitting)
open BitstringEncoding Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := CostParametricLinearProgrammingInstance
private abbrev Face := List ℕ × Bool
private abbrev Code := ℕ × ℕ
private abbrev Row := List Code × Code

-- A face fixes all coordinates labelled by members of its list to its Boolean value.
private def low (a : ℕ) (d : Face) : ℚ := if a ∈ d.1 ∧ d.2 then 1 else 0
private def high (a : ℕ) (d : Face) : ℚ := if a ∈ d.1 ∧ !d.2 then 0 else 1

private def totalRow (L : List ℕ) (D : List Face) (b : Code) : Row :=
  (L.map (fun _ => (0, 0)) ++ D.map (fun _ => b), b)

private def lowerRow (L : List ℕ) (D : List Face) (i : ℕ) : Row :=
  ((List.range L.length).map (fun j => if j = i then (1, 0) else (0, 0)) ++
    D.map (fun d => if decide (L.getD i 0 ∈ d.1) && d.2 then (0, 1) else (0, 0)), (0, 0))

private def upperRow (L : List ℕ) (D : List Face) (i : ℕ) : Row :=
  ((List.range L.length).map (fun j => if j = i then (0, 1) else (0, 0)) ++
    D.map (fun d => if decide (L.getD i 0 ∈ d.1) && !d.2 then (0, 0) else (1, 0)), (0, 0))

private abbrev instanceOf (L : List ℕ) (D : List Face) : Inst :=
  (L.length + D.length,
    totalRow L D (1, 0) :: totalRow L D (0, 1) ::
      ((List.range L.length).map (lowerRow L D) ++ (List.range L.length).map (upperRow L D)),
    List.range L.length, L.length + 1, 1)

private theorem wellFormed (L : List ℕ) (D : List Face) (h : L ≠ []) :
    WellFormed (instanceOf L D) := by
  have : 0 < L.length := List.length_pos_iff.mpr h
  simp only [WellFormed, List.forall_mem_cons, List.forall_mem_append,
    List.forall_mem_map, List.mem_range]
  simp [totalRow, lowerRow, upperRow, List.range_eq_nil, h]
  omega

private abbrev Vec (L : List ℕ) (D : List Face) := Fin (L.length + D.length) → ℚ

private def xPart {L : List ℕ} {D : List Face} (y : Vec L D) (j : Fin L.length) : ℚ :=
  y (Fin.castAdd D.length j)

private def wPart {L : List ℕ} {D : List Face} (y : Vec L D) (t : Fin D.length) : ℚ :=
  y (Fin.natAdd L.length t)

variable (L : List ℕ) (D : List (List ℕ × Bool))

private def dotRow (y : Vec L D) (r : Row) : ℚ :=
  ∑ j : Fin (L.length + D.length), (toInt (r.1.getD j (0, 0)) : ℚ) * y j

private theorem dot_split (y : Vec L D) (A B : List Code)
    (ha : A.length = L.length) (b : Code) :
    dotRow L D y (A ++ B, b) =
      (∑ j : Fin L.length, (toInt (A.getD j (0, 0)) : ℚ) * xPart y j) +
      ∑ t : Fin D.length, (toInt (B.getD t (0, 0)) : ℚ) * wPart y t := by
  unfold dotRow
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : j.val < A.length := ha.symm ▸ j.isLt
    simp [xPart, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp [wPart, List.getD_eq_getElem?_getD, List.getElem?_append_right, ha]

private theorem total_dot (y : Vec L D) (b : Code) :
    dotRow L D y (totalRow L D b) = (toInt b : ℚ) * ∑ t, wPart y t := by
  unfold totalRow
  rw [dot_split L D y _ _ (by simp), Finset.mul_sum]
  simp [List.getD_eq_getElem?_getD, toInt]

private theorem lower_dot (y : Vec L D) (i : Fin L.length) :
    dotRow L D y (lowerRow L D i) = xPart y i -
      ∑ t, low (L.get i) (D.get t) * wPart y t := by
  unfold lowerRow
  rw [dot_split L D y _ _ (by simp), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · have hx : (∑ j : Fin L.length, if j = i then xPart y j else 0) = xPart y i := by simp
    rw [← hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [List.getD_eq_getElem?_getD, ← Fin.ext_iff, toInt]
    split <;> simp
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp [List.getD_eq_getElem?_getD, List.get_eq_getElem, low, toInt]
    split <;> simp

private theorem upper_dot (y : Vec L D) (i : Fin L.length) :
    dotRow L D y (upperRow L D i) = -xPart y i +
      ∑ t, high (L.get i) (D.get t) * wPart y t := by
  unfold upperRow
  rw [dot_split L D y _ _ (by simp)]
  congr 1
  · have hx : (∑ j : Fin L.length, if j = i then -xPart y j else 0) = -xPart y i := by simp
    rw [← hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [List.getD_eq_getElem?_getD, ← Fin.ext_iff, toInt]
    split <;> simp
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp [List.getD_eq_getElem?_getD, List.get_eq_getElem, high, toInt]
    split <;> simp

private theorem feasible_iff (y : Vec L D) : y ∈ feasibleSet (instanceOf L D) ↔
    (∀ j, 0 ≤ y j) ∧ (∑ t, wPart y t) = 1 ∧
    (∀ i, (∑ t, low (L.get i) (D.get t) * wPart y t) ≤ xPart y i) ∧
    ∀ i, xPart y i ≤ ∑ t, high (L.get i) (D.get t) * wPart y t := by
  change ((∀ j, 0 ≤ y j) ∧ ∀ r ∈ (instanceOf L D).2.1, (toInt r.2 : ℚ) ≤ dotRow L D y r) ↔ _
  simp only [List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map,
    List.mem_range]
  have ht (b : Code) : (toInt (totalRow L D b).2 : ℚ) = toInt b := rfl
  have hl (i : ℕ) : (toInt (lowerRow L D i).2 : ℚ) = 0 := by simp [lowerRow, toInt]
  have hu (i : ℕ) : (toInt (upperRow L D i).2 : ℚ) = 0 := by simp [upperRow, toInt]
  rw [total_dot, total_dot, ht, ht]
  simp only [hl, hu]
  norm_num [toInt]
  intro _
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨le_antisymm h2 h1, fun i => ?_, fun i => ?_⟩
    · have hh := h3 i i.isLt
      rw [lower_dot] at hh
      exact sub_nonneg.mp hh
    · have hh := h4 i i.isLt
      rw [upper_dot] at hh
      rw [add_comm, ← sub_eq_add_neg] at hh
      exact sub_nonneg.mp hh
  · rintro ⟨hw, h1, h2⟩
    refine ⟨hw.ge, hw.le, ?_, ?_⟩
    · intro i hi
      rw [lower_dot L D y ⟨i, hi⟩]
      exact sub_nonneg.mpr (h1 _)
    · intro i hi
      rw [upper_dot L D y ⟨i, hi⟩]
      rw [add_comm, ← sub_eq_add_neg]
      exact sub_nonneg.mpr (h2 ⟨i, hi⟩)

private theorem obj (f : Vec L D) :
    ∑ j ∈ coords (instanceOf L D), f j = ∑ i, xPart f i := by
  unfold coords instanceOf
  dsimp only
  rw [Finset.sum_filter, Fin.sum_univ_add]
  simp [xPart]

private def best (c : Vec L D) (t : Fin D.length) (i : Fin L.length) : ℚ :=
  if xPart c i < 0 then high (L.get i) (D.get t) else low (L.get i) (D.get t)

private def score (c : Vec L D) (t : Fin D.length) : ℚ :=
  ∑ i, xPart c i * best L D c t i

private theorem attains (c : Vec L D) (t : Fin D.length) :
    score L D c t ∈ (fun y => ∑ j ∈ coords (instanceOf L D), c j * y j) ''
      feasibleSet (instanceOf L D) := by
  let y := Fin.append (best L D c t) (fun u => if t = u then (1 : ℚ) else 0)
  have valid (i : Fin L.length) : 0 ≤ best L D c t i ∧
      low (L.get i) (D.get t) ≤ best L D c t i ∧
      best L D c t i ≤ high (L.get i) (D.get t) := by
    unfold best low high
    cases h : (D.get t).2 <;> simp <;> split_ifs <;> norm_num
  refine ⟨y, (feasible_iff L D y).mpr ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.addCases (m := L.length) (n := D.length) ?_ ?_ j
      · intro i
        simpa [y] using (valid i).1
      · intro u
        simp [y]; split <;> norm_num
    · simp [wPart, y]
    · intro i
      simpa [wPart, xPart, y, mul_ite] using (valid i).2.1
    · intro i
      simpa [wPart, xPart, y, mul_ite] using (valid i).2.2
  · dsimp only
    rw [obj L D (fun j => c j * y j)]
    simp [score, xPart, y]

private theorem cheapest (c : Vec L D) (t : Fin D.length)
    (ht : ∀ u, score L D c t ≤ score L D c u) :
    IsLeast ((fun y => ∑ j ∈ coords (instanceOf L D), c j * y j) ''
      feasibleSet (instanceOf L D)) (score L D c t) := by
  refine ⟨attains L D c t, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨hpos, hw, hlo, hhi⟩ := (feasible_iff L D y).mp hy
  dsimp only
  rw [obj L D (fun j => c j * y j)]
  calc
    score L D c t = ∑ u, score L D c t * wPart y u := by rw [← Finset.mul_sum, hw, mul_one]
    _ ≤ ∑ u, score L D c u * wPart y u :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (ht u) (hpos _)
    _ ≤ _ := by
      simp only [score, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      change _ ≤ xPart c i * xPart y i
      by_cases h : xPart c i < 0
      · simp only [best, h, ↓reduceIte]
        exact mul_le_mul_of_nonpos_left (hhi i) h.le
      · simp only [best, h, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (hlo i) (le_of_not_gt h)

-- The excess over the minimum on the unconstrained cube is a sum of coordinate losses.
private def loss (c : Vec L D) (t : Fin D.length) (i : Fin L.length) : ℚ :=
  xPart c i * best L D c t i - min 0 (xPart c i)

private theorem loss_sum (c : Vec L D) (t : Fin D.length) :
    ∑ i, loss L D c t i = score L D c t - ∑ i, min 0 (xPart c i) := by
  simp only [loss, score, Finset.sum_sub_distrib]

private theorem loss_zero (c : Vec L D) (t : Fin D.length) (i : Fin L.length)
    (h : L.get i ∈ (D.get t).1 → (xPart c i < 0 ↔ (D.get t).2 = true)) :
    loss L D c t i = 0 := by
  unfold loss best low high
  by_cases hs : xPart c i < 0
  · have hh : ¬ (L.get i ∈ (D.get t).1 ∧ (!(D.get t).2) = true) := by
      rintro ⟨hi, hfalse⟩
      rw [(h hi).mp hs] at hfalse
      contradiction
    rw [ite_eq_left hs, ite_eq_right hh, mul_one, min_eq_right hs.le, sub_self]
  · have hh : ¬ (L.get i ∈ (D.get t).1 ∧ (D.get t).2 = true) :=
      fun h' => hs ((h h'.1).mpr h'.2)
    rw [ite_eq_right hs, ite_eq_right hh, mul_zero, min_eq_left (le_of_not_gt hs), sub_self]

private def signCost (s : Fin L.length → Bool) : Vec L D :=
  Fin.append (fun i => if s i then (-1 : ℚ) else 1) (fun _ => 0)

private theorem loss_sign (s : Fin L.length → Bool) (t : Fin D.length) (i : Fin L.length) :
    loss L D (signCost L D s) t i =
      if L.get i ∈ (D.get t).1 ∧ s i ≠ (D.get t).2 then 1 else 0 := by
  unfold loss best low high
  cases hs : s i <;> cases hd : (D.get t).2 <;> by_cases hm : L.get i ∈ (D.get t).1 <;>
    norm_num [xPart, signCost, hs, hd, hm, List.get_eq_getElem] at * <;> simp [hm]

private theorem sign_norm (s : Fin L.length → Bool) :
    ∑ j, signCost L D s j * signCost L D s j ≤ qVal (instanceOf L D) ^ 2 := by
  rw [Fin.sum_univ_add]
  have h (j : Fin L.length) : signCost L D s (Fin.castAdd D.length j) *
      signCost L D s (Fin.castAdd D.length j) = 1 := by
    simp [signCost]; split <;> norm_num
  simp only [h]
  simp [qVal, signCost]
  nlinarith [show (0 : ℚ) ≤ L.length by positivity]

private theorem margin (c : Vec L D) :
    threshold (instanceOf L D) c =
      (coords (instanceOf L D)).fold max 0 (fun j => |c j|) / 2 +
        ∑ i, min 0 (xPart c i) := by
  unfold threshold
  rw [obj L D (fun j => min 0 (c j))]
  rfl

private def Separates : Prop :=
  ∃ s : Fin L.length → Bool, ∀ t : Fin D.length,
    ∃ i : Fin L.length, L.get i ∈ (D.get t).1 ∧ s i ≠ (D.get t).2

private theorem separation (hD : D ≠ []) :
    CostParametricLinearProgrammingFeasible (instanceOf L D) ↔ Separates L D := by
  constructor
  · rintro ⟨c, _, μ, hμ, hlt⟩
    let s := fun i => decide (xPart (L := L) (D := D) c i < 0)
    refine ⟨s, fun t => ?_⟩
    by_contra! hn
    have hz : ∑ i, loss L D c t i = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply loss_zero
      intro hi
      rw [← hn i hi]
      simp [s]
    rw [loss_sum, sub_eq_zero] at hz
    have hb := hμ.2 (attains L D c t)
    rw [hz] at hb
    have hm : 0 ≤ (coords (instanceOf L D)).fold max 0 (fun j => |c j|) :=
      (Finset.le_fold_max _).mpr (.inl le_rfl)
    rw [margin] at hlt
    exact (not_lt_of_ge (hb.trans (le_add_of_nonneg_left (div_nonneg hm (by norm_num))))) hlt
  · rintro ⟨s, h⟩
    let c := signCost L D s
    let t₀ : Fin D.length := ⟨0, List.length_pos_iff.mpr hD⟩
    obtain ⟨t, _, ht⟩ := Finset.exists_min_image Finset.univ (score L D c)
      ⟨t₀, Finset.mem_univ _⟩
    refine ⟨c, sign_norm L D s, score L D c t, cheapest L D c t (fun u => ht u
      (Finset.mem_univ u)), ?_⟩
    have hmax : (coords (instanceOf L D)).fold max 0 (fun j => |c j|) ≤ 1 := by
      refine (Finset.fold_max_le _).mpr ⟨zero_le_one, ?_⟩
      intro j _
      change |signCost L D s j| ≤ 1
      refine Fin.addCases (m := L.length) (n := D.length) ?_ ?_ j
      · intro i
        simp [signCost]; split <;> norm_num
      · intro u
        simp [signCost]
    obtain ⟨i, hi⟩ := h t
    have hsum : 1 ≤ ∑ j, loss L D c t j := by
      have one : loss L D c t i = 1 := by rw [loss_sign, ite_eq_left hi]
      rw [← one]
      refine Finset.single_le_sum (f := loss L D c t) (fun j _ => ?_) (Finset.mem_univ i)
      rw [loss_sign]
      split <;> norm_num
    rw [loss_sum] at hsum
    rw [margin]
    linarith

private def labels (C : List (List ℕ)) := (0 :: C.flatten).dedup
private def faces (C : List (List ℕ)) :=
  C.map (fun e => (e, false)) ++ C.map (fun e => (e, true))

private theorem mem_faces (C : List (List ℕ)) (e : List ℕ) (b : Bool) :
    (e, b) ∈ faces C ↔ e ∈ C := by
  cases b <;> simp [faces]

private theorem labels_mem {C : List (List ℕ)} {e : List ℕ} (he : e ∈ C) {a : ℕ}
    (ha : a ∈ e) : a ∈ labels C := by
  apply List.mem_dedup.mpr
  exact List.mem_cons_of_mem _ (List.mem_flatten.mpr ⟨e, he, ha⟩)

private theorem split_iff (n : ℕ) (C : List (List ℕ)) (hw : SetSplitting.WellFormed (n, C)) :
    SetSplittingFeasible (n, C) ↔ Separates (labels C) (faces C) := by
  constructor
  · rintro ⟨S, _, hs⟩
    refine ⟨fun i => decide ((labels C).get i ∈ S), fun t => ?_⟩
    obtain ⟨d, b, hd, heq⟩ : ∃ d b, d ∈ C ∧ (faces C).get t = (d, b) := by
      obtain ⟨d, b, h⟩ := show ∃ d b, (faces C).get t = (d, b) from ⟨_, _, rfl⟩
      exact ⟨d, b, (mem_faces C d b).mp (h ▸ List.get_mem _ t), h⟩
    rw [heq]
    cases b with
    | false =>
      obtain ⟨x, hx, hxS⟩ := (hs d hd).1
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (labels_mem hd hx)
      exact ⟨i, by rw [hi]; exact hx, by dsimp only; rw [hi]; simp [hxS]⟩
    | true =>
      obtain ⟨x, hx, hxS⟩ := (hs d hd).2
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp (labels_mem hd hx)
      exact ⟨i, by rw [hi]; exact hx, by dsimp only; rw [hi]; simp [hxS]⟩
  · rintro ⟨s, hs⟩
    let S := (Finset.range n).filter fun a => ∃ i, (labels C).get i = a ∧ s i = true
    refine ⟨S, fun _ ha => Finset.mem_range.mp (Finset.mem_filter.mp ha).1, ?_⟩
    intro d hd
    have pick (b : Bool) : ∃ i, (labels C).get i ∈ d ∧ s i ≠ b := by
      obtain ⟨t, ht⟩ := List.mem_iff_get.mp ((mem_faces C d b).mpr hd)
      have hh := hs t
      rw [ht] at hh
      exact hh
    obtain ⟨i, hi, hsi⟩ := pick false
    obtain ⟨j, hj, hsj⟩ := pick true
    refine ⟨⟨_, hi, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hw d hd).2 _ hi),
      i, rfl, by simpa using hsi⟩⟩, _, hj, ?_⟩
    intro h
    obtain ⟨k, hk, hsk⟩ := (Finset.mem_filter.mp h).2
    have hn : (labels C).Nodup := List.nodup_dedup _
    exact hsj ((hn.get_inj_iff.mp hk) ▸ hsk)

private def build (C : List (List ℕ)) := instanceOf (labels C) (faces C)

private theorem build_iff (n : ℕ) (C : List (List ℕ)) (hw : SetSplitting.WellFormed (n, C))
    (hne : C ≠ []) :
    WellFormed (build C) ∧ CostParametricLinearProgrammingFeasible (build C) ↔
      SetSplittingFeasible (n, C) := by
  have hl : labels C ≠ [] := List.ne_nil_of_mem (a := 0) (by simp [labels])
  have hd : faces C ≠ [] := by simp [faces, hne]
  rw [build, and_iff_right (wellFormed _ _ hl), separation _ _ hd, split_iff n C hw]

private def reject : Inst := (0, [], [], 0, 0)

private def good (i : SetSplittingInstance) : Bool :=
  i.2.all fun e => decide (e.dedup = e) && e.all fun a => decide (a < i.1)

private def convert (i : SetSplittingInstance) : Inst :=
  if good i then build (if i.2.isEmpty then [[0, 1]] else i.2) else reject

private theorem convert_iff (i : SetSplittingInstance) :
    WellFormed (convert i) ∧ CostParametricLinearProgrammingFeasible (convert i) ↔
      SetSplitting.WellFormed i ∧ SetSplittingFeasible i := by
  have hg : good i = true ↔ SetSplitting.WellFormed i := by
    simp only [good, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.dedup_eq_self,
      SetSplitting.WellFormed]
  unfold convert
  split
  · rename_i hg'
    have hw := hg.mp hg'
    rw [and_iff_right hw]
    by_cases h : i.2 = []
    · simp only [h, List.isEmpty_nil, ↓reduceIte]
      rw [build_iff 2 _ (by simp [SetSplitting.WellFormed]) (by decide)]
      refine iff_of_true ⟨{0}, by simp, by simp⟩ ⟨∅, by simp, ?_⟩
      simp [h]
    · simp only [List.isEmpty_iff, h, ↓reduceIte]
      exact build_iff i.1 i.2 hw h
  · rename_i hn
    have hw := mt hg.mpr hn
    have hr : ¬ WellFormed reject := by simp [WellFormed, reject]
    simp [hr, hw]

private theorem polyBuild : PolyRaw build := by
  have hl : PolyRaw labels := by unfold labels; fun_prop
  have hd : PolyRaw faces := by unfold faces; fun_prop
  have hr : PolyRaw (fun C => List.range (labels C).length) := PolyRaw.range_length_comp hl
  have hlow : PolyRaw (fun p : List (List ℕ) × ℕ => lowerRow (labels p.1) (faces p.1) p.2) := by
    unfold lowerRow
    fun_prop
  have hupp : PolyRaw (fun p : List (List ℕ) × ℕ => upperRow (labels p.1) (faces p.1) p.2) := by
    unfold upperRow
    fun_prop
  have htot (b : Code) : PolyRaw (fun C => totalRow (labels C) (faces C) b) := by
    unfold totalRow
    fun_prop
  have hrows := PolyRaw.append
    (PolyRaw.listMap (f := fun C i => lowerRow (labels C) (faces C) i) hr hlow)
    (PolyRaw.listMap (f := fun C i => upperRow (labels C) (faces C) i) hr hupp)
  have hlen := hl.comp PolyRaw.length
  exact (PolyRaw.natAdd hlen (hd.comp PolyRaw.length)).pair
    ((PolyRaw.cons (htot (1, 0)) (PolyRaw.cons (htot (0, 1)) hrows)).pair
      (hr.pair ((PolyRaw.natAdd hlen (PolyRaw.const 1)).pair (PolyRaw.const 1))))

private theorem polyConvert : PolyRaw convert := by
  have hg : PolyRaw good := by unfold good; fun_prop
  have h : PolyRaw (fun i : SetSplittingInstance => if i.2.isEmpty then [[0, 1]] else i.2) := by
    fun_prop
  exact PolyRaw.ite hg (h.comp polyBuild) (PolyRaw.const reject)

private theorem splitting_reduction :
    Cslib.Complexity.PolyManyOneRed setSplittingDec costParametricLinearProgrammingDec := by
  have hc := polyCanonical_prod polyCanonical_nat (polyCanonical_list
    (polyCanonical_list polyCanonical_nat))
  have hd := polyDecodable_prod polyDecodable_nat (polyDecodable_list
    (polyDecodable_list polyDecodable_nat))
  have h := PolyRaw.decodeElim hc hd polyConvert reject
  refine ⟨_, h.comp KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have read (i : Inst) : costParametricLinearProgrammingDec (bitEncode i) = true ↔
      WellFormed i ∧ CostParametricLinearProgrammingFeasible i := by
    simp [costParametricLinearProgrammingDec]
  rw [Bool.eq_iff_iff, Function.comp_apply, read]
  unfold setSplittingDec
  cases hx : bitDecode (α := SetSplittingInstance) x with
  | none => simp [reject, WellFormed]
  | some i => simpa only [decide_eq_true_eq, Option.elim_some] using (convert_iff i).symm

/-- **3SAT reduces to COST-PARAMETRIC LINEAR PROGRAMMING.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP3]; Jeroslow (1976). -/
public theorem sat3Dec_polyManyOneRed_costParametricLinearProgramming :
    Cslib.Complexity.PolyManyOneRed
      Cslib.Complexity.Karp.sat3Dec costParametricLinearProgrammingDec := by
  have h := Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2 _
    Cslib.Complexity.Karp.sat3Dec_npComplete.1
  exact (h.trans satDec_polyManyOneRed_setSplitting).trans splitting_reduction

end MetaMathlibExt.Complexity.NPComplete.CostParametricLinearProgramming
