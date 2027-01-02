/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ContinuumLimsupConstant.ProjectedCover
public import MathlibExt.Analysis.ContinuumLimsupConstant.RowVariation

/-!
# Projected length in a logarithmic band

For a periodic test obeying the half-plane mean inequality, disks of vanishing test around
a set force a small projection of its image under an entire map whose derivative is small at
low test values. The estimate remains uniform as the top of the set approaches the boundary.
-/

open Set MeasureTheory Complex
open scoped ENNReal
noncomputable section
namespace MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band

variable {A B Z T η e α D q d : ℝ} {v : ℝ → ℝ → ℝ} {n m : ℕ} {H : ℂ → ℂ}

private def test (B α : ℝ) (v : ℝ → ℝ → ℝ) (d : ℝ) :=
  avg (α * d) (v (B - (1 - 2 * α) * d))

private lemma row_density (hT : 0 < T) (hα : 0 < α) (ha : α < 1 / 4)
    (hv : ∀ x < B, Density T (v x)) (hd : 0 < d) : Density T (test B α v d) := by
  exact (averaging hT).map (mul_pos hα hd)
    (hv _ (sub_lt_self _ (mul_pos (by linarith) hd)))

private lemma row_step (hT : 0 < T) (hα : 0 < α) (ha : α < 1 / 4)
    (hv : ∀ x < B, Density T (v x)) (hmean : ∀ x < B, ∀ s > 0, v (x - s) ≤ avg s (v x))
    (hd : 0 < d) :
    test B α v d ≤ avg ((1 - α) * (α * d)) (test B α v ((1 - α) * d)) := by
  let x := B - (1 - 2 * α) * ((1 - α) * d)
  let s := (1 - 2 * α) * (α * d)
  have hr : 0 < 1 - α := by linarith
  have hr' : 0 < 1 - 2 * α := by linarith
  have hs : 0 < s := mul_pos hr' (mul_pos hα hd)
  have hx : x < B := sub_lt_self _ (by positivity)
  have he : B - (1 - 2 * α) * d = x - s := by unfold x s; ring
  have hh : α * d + s = (1 - α) * (α * d) + α * ((1 - α) * d) := by unfold s; ring
  have hp := mul_pos hα hd
  have h := avg_mono hp (hv _ ((sub_lt_self _ hs).trans hx))
    ((averaging hT).map hs (hv _ hx)) (hmean _ hx _ hs)
  rw [(averaging hT).semigroup hp hs (hv _ hx), hh, ← (averaging hT).semigroup
    (mul_pos hr hp) (mul_pos hα (mul_pos hr hd)) (hv _ hx), ← he] at h
  exact h

private lemma row_low (hα : 0 < α) (ha : α < 1 / 4) (hη : 32 * α ≤ η) (he : 8 * α ≤ η * e)
    (hv : ∀ x < B, Density T (v x)) (hd : 0 < d) {z : ℂ}
    (hx : z.re ∈ Icc (B - d) (B - (1 - α) * d))
    (hflat : ∀ w : ℂ, ‖w - z‖ ≤ η * (B - z.re) → v w.re w.im = 0)
    {y : ℝ} (hy : |y - z.im| ≤ 10 * (α * d)) : test B α v d y ≤ e := by
  let x := B - (1 - 2 * α) * d
  have hη' : 0 < η := by linarith
  have hxp : x < B := sub_lt_self _ (mul_pos (by linarith) hd)
  have hr : 0 < η * d / 4 := by positivity
  have hzero (u : ℝ) (hu : |u - y| ≤ η * d / 4) : v x u = 0 := by
    apply hflat ⟨x, u⟩
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    change |x - z.re| + |u - z.im| ≤ _
    have h₁ : |x - z.re| ≤ 2 * (α * d) := by
      unfold x
      rw [abs_le]
      constructor <;> nlinarith [hx.1, hx.2]
    have h₂ : 3 * d / 4 ≤ B - z.re := by nlinarith [hx.2]
    linarith [abs_sub_le u y z.im, mul_le_mul_of_nonneg_left h₂ hη'.le,
      mul_le_mul_of_nonneg_right hη hd.le]
  have h := avg_local (mul_pos hα hd) (hv x hxp) hr ⟨le_rfl, zero_le_one⟩ hzero
  rw [sub_zero] at h
  refine (le_abs_self _).trans (h.trans ((div_le_iff₀ hr).mpr ?_))
  linarith [mul_le_mul_of_nonneg_right he hd.le]

private lemma row_high (hα : 0 < α) (ha : α < 1 / 4)
    (hv : ∀ x < B, Density T (v x)) (hmean : ∀ x < B, ∀ s > 0, v (x - s) ≤ avg s (v x))
    (hd : 0 < d) {z : ℂ} (hx : z.re ∈ Icc (B - d) (B - (1 - α) * d))
    {y : ℝ} (hy : |y - z.im| ≤ 10 * (α * d)) (hle : test B α v d y < 3 * e) :
    v z.re z.im ≤ 1206 * e := by
  let x := B - (1 - 2 * α) * d
  have hxp : x < B := sub_lt_self _ (mul_pos (by linarith) hd)
  have hs := mul_pos hα hd
  have h₁ : α * d ≤ x - z.re := by unfold x; linarith [hx.2]
  have h₂ : x - z.re ≤ 2 * (α * d) := by unfold x; linarith [hx.1]
  have h := hmean x hxp _ (hs.trans_le h₁) z.im
  rw [sub_sub_cancel] at h
  rw [abs_sub_comm] at hy
  refine h.trans ((avg_compare hs h₁ h₂ hy (hv x hxp)).trans ?_)
  change avg (α * d) (v x) y < 3 * e at hle
  linarith

private lemma in_cell {X : ℕ → ℝ} {x : ℝ} (hn : 0 < n) (hx : x ∈ Icc (X 0) (X n)) :
    ∃ i < n, x ∈ Icc (X i) (X (i + 1)) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases le_or_gt (X k) x with h | h
    · exact ⟨k, Nat.lt_succ_self _, h, hx.2⟩
    have hk : 0 < k := Nat.pos_of_ne_zero fun hk => by rw [hk] at h; exact h.not_ge hx.1
    obtain ⟨i, hi, hi'⟩ := ih hk ⟨hx.1, h.le⟩
    exact ⟨i, by omega, hi'⟩

private lemma mesh (hT : 0 < T) {s : ℕ → ℝ} (hs : ∀ i, 0 < s i) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ q : ℝ, 0 < q ∧ (m : ℝ) * q = T ∧ ∀ i < n, q ≤ s (i + 1) := by
  let F := fun i => T / s (i + 1)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 + ∑ i ∈ Finset.range n, F i)
  have hp (i) : 0 ≤ F i := (div_pos hT (hs (i + 1))).le
  have hm' : 0 < (m : ℝ) := by linarith [Finset.sum_nonneg (s := Finset.range n) (fun i _ => hp i)]
  refine ⟨m, by exact_mod_cast hm', T / m, by positivity, mul_div_cancel₀ _ hm'.ne', ?_⟩
  intro i hi
  have hle : F i ≤ ∑ j ∈ Finset.range n, F j :=
    Finset.single_le_sum (fun j _ => hp j) (Finset.mem_range.mpr hi)
  have h : T / s (i + 1) < m := hle.trans_lt (by linarith)
  rw [div_le_iff₀ hm', mul_comm]
  exact ((div_lt_iff₀ (hs _)).mp h).le

private lemma near_cell (hα : 0 < α) (hd : 0 < d) {j : ℕ} {u y : ℝ}
    (hq : q ≤ (1 - α) * (α * d)) (hu : u ∈ Icc ((j : ℝ) * q) (↑(j + 1 : ℕ) * q))
    (hy : ∃ x ∈ Icc ((j : ℝ) * q) (↑(j + 1 : ℕ) * q), |y - x| ≤ 8 * ((1 - α) * (α * d))) :
    |y - u| ≤ 10 * (α * d) := by
  obtain ⟨x, hx, h⟩ := hy
  have hx' : |x - u| ≤ q := by
    push_cast at hx hu
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hu.1, hu.2]
  nlinarith [abs_sub_le y x u, mul_nonneg (sq_nonneg α) hd.le]

private lemma grid_sum {X s : ℕ → ℝ} {L : ℕ → ℕ → ℝ} {J : ℝ} (hq : 0 < q)
    (hm : (m : ℝ) * q = T) (hs : ∀ i, 0 < s i)
    (hr : ∀ i, X (i + 1) - X i ≤ 2 * s i) (hw : X n - X 0 ≤ B - A)
    (hL : ∑ i ∈ Finset.range n, ((∑ j ∈ Finset.range m, s i * |L (i + 1) (j + 1) - L (i + 1) j|) +
        ∑ j ∈ Finset.range m, q * |L (i + 1) j - L i j|) ≤ J) :
    ((∑ j ∈ Finset.range m, (↑(j + 1 : ℕ) * q - (j : ℝ) * q) *
        (2 + ∑ i ∈ Finset.range (n - 1), |L (i + 1 + 1) j - L (i + 1) j|)) +
      ∑ i ∈ Finset.range n, (X (i + 1) - X i) *
        (2 + ∑ j ∈ Finset.range (m - 1), |L (i + 1) (j + 1) - L (i + 1) j|)) ≤
      2 * T + 2 * (B - A) + 2 * J := by
  let P := fun i => ∑ j ∈ Finset.range m, s i * |L (i + 1) (j + 1) - L (i + 1) j|
  let Q := fun i => ∑ j ∈ Finset.range m, q * |L (i + 1) j - L i j|
  have hQ (i) : 0 ≤ Q i := Finset.sum_nonneg fun _ _ => mul_nonneg hq.le (abs_nonneg _)
  change ∑ i ∈ Finset.range n, (P i + Q i) ≤ J at hL
  rw [Finset.sum_add_distrib] at hL
  have hh : (∑ i ∈ Finset.range (n - 1), Q (i + 1)) ≤ ∑ i ∈ Finset.range n, Q i := by
    cases n with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, Finset.sum_range_succ' Q]
      exact le_add_of_nonneg_right (hQ 0)
  have h₁ : (∑ j ∈ Finset.range m, (↑(j + 1 : ℕ) * q - (j : ℝ) * q) *
        (2 + ∑ i ∈ Finset.range (n - 1), |L (i + 1 + 1) j - L (i + 1) j|)) ≤
      2 * T + ∑ i ∈ Finset.range n, Q i := by
    have hw (j : ℕ) : ↑(j + 1 : ℕ) * q - (j : ℝ) * q = q := by push_cast; ring
    simp_rw [hw, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_comm]
    rw [← mul_assoc, hm, mul_comm T]
    exact add_le_add le_rfl hh
  have h₂ : (∑ i ∈ Finset.range n, (X (i + 1) - X i) *
        (2 + ∑ j ∈ Finset.range (m - 1), |L (i + 1) (j + 1) - L (i + 1) j|)) ≤
      2 * (B - A) + 2 * ∑ i ∈ Finset.range n, P i := by
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_sub, Finset.mul_sum]
    refine add_le_add (by linarith) (Finset.sum_le_sum fun i _ => ?_)
    unfold P
    rw [Finset.mul_sum, Finset.mul_sum]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le m 1)) fun j _ _ => ?_)
    · refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hr i) (abs_nonneg _)
    · exact mul_nonneg (by norm_num) (mul_nonneg (hs _).le (abs_nonneg _))
  linarith only [h₁, h₂, hL, Finset.sum_nonneg (s := Finset.range n) (fun i _ => hQ i)]

/-- Let `A ≤ Z < B`. On `x < B` let `v x` be densities of positive period `T` satisfying the
leftward Cauchy mean inequality. Suppose `S` lies in `[A,Z] × [0,T]` and `v` vanishes in the
closed disk of radius `η(B - Re z)` about each `z ∈ S`. Suppose `H` is entire and has derivative
of norm at most `D ≥ 0` where `A ≤ x < B` and `v x y ≤ 1206e`. For `e > 0` and
`0 < α < 1/4` with `32α ≤ η` and `8α ≤ ηe`, the real projection of `H '' S` satisfies the
following bound, independent of `Z`. -/
public theorem band_estimate (hAZ : A ≤ Z) (hZ : Z < B) (hT : 0 < T) (he : 0 < e)
    (hα : 0 < α) (ha : α < 1 / 4) (hη : 32 * α ≤ η) (he' : 8 * α ≤ η * e)
    (hv : ∀ x < B, Density T (v x)) (hmean : ∀ x < B, ∀ s > 0, v (x - s) ≤ avg s (v x))
    {S : Set ℂ} (hs : ∀ z ∈ S, z.re ∈ Icc A Z ∧ z.im ∈ Icc 0 T)
    (hflat : ∀ z ∈ S, ∀ w : ℂ, ‖w - z‖ ≤ η * (B - z.re) → v w.re w.im = 0)
    (hH : Differentiable ℂ H) (hD : 0 ≤ D)
    (hder : ∀ z : ℂ, z.re ∈ Ico A B → v z.re z.im ≤ 1206 * e → ‖deriv H z‖ ≤ D) :
    volume ((fun z => (H z).re) '' S) ≤ ENNReal.ofReal (2 * D * (3 *
      (2 * T + 2 * (B - A) + 2 * ((1 + 8 / α) * ((1 + 2 * e) * T / e))) + 1)) := by
  let d := fun i : ℕ => (B - A) * (1 - α) ^ i
  let X := fun i => B - d i
  let s := fun i => (1 - α) * (α * d i)
  let V := fun i => test B α v (d i)
  have hr : 0 < 1 - α := by linarith
  have hAB : 0 < B - A := by linarith
  have hd (i) : 0 < d i := by unfold d; positivity
  have hnext (i) : d (i + 1) = (1 - α) * d i := by unfold d; rw [pow_succ]; ring
  have hzero : X 0 = A := by simp [X, d]
  have hX : StrictMono X := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    unfold X
    rw [hnext]
    nlinarith [hd i]
  have hpos (i) : 0 < s i := mul_pos hr (mul_pos hα (hd i))
  have hscale (i) : s (i + 1) = (1 - α) * s i := by unfold s; rw [hnext]; ring
  have hdec (i) : s (i + 1) ≤ s i := by rw [hscale]; nlinarith [hpos i]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hZ) hAB)
    (show 1 - α < 1 by linarith)
  have hn' : Z < X n := by
    unfold X d
    linarith [(lt_div_iff₀ hAB).mp hn]
  have hnp : 0 < n := Nat.pos_of_ne_zero fun h => by rw [h, hzero] at hn'; linarith
  obtain ⟨m, hmp, q, hq, hm, hmesh⟩ := mesh hT hpos n
  let Y := fun j : ℕ => (j : ℝ) * q
  have hY : StrictMono Y := fun i j hij =>
    mul_lt_mul_of_pos_right (by exact_mod_cast hij) hq
  have hV : ∀ i, Density T (V i) := fun i => row_density hT hα ha hv (hd i)
  have hstep (i) : V i ≤ avg (s i) (V (i + 1)) := by
    unfold V
    rw [hnext]
    exact row_step hT hα ha hv hmean (hd i)
  obtain ⟨L, hloc, hsum⟩ := transfer hT he (averaging hT) (by linarith : 1 - α < 1)
    hpos hscale hV hstep n m hq hm hmesh
  rw [show 1 - (1 - α) = α by ring] at hsum
  have hw (i) : X (i + 1) - X i ≤ 2 * s i := by
    unfold X s
    rw [hnext]
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * (1 - α) by linarith)
      (mul_pos hα (hd i)).le]
  have hwidth : X n - X 0 ≤ B - A := by rw [hzero]; unfold X; linarith [hd n]
  have hc := grid_sum hq hm hpos hw hwidth hsum
  refine (projected_cover (n := n) (m := m) (l := fun i => L (i + 1)) hX hY hH hD ?_ ?_).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 3)) le_rfl) (by positivity)))
  · intro z hz
    obtain ⟨hx, hy⟩ := hs z hz
    obtain ⟨i, hi, hi'⟩ := in_cell (X := X) hnp (x := z.re)
      ⟨hzero.le.trans hx.1, hx.2.trans hn'.le⟩
    obtain ⟨j, hj, hj'⟩ := in_cell (X := Y) hmp (x := z.im) (by simpa [Y, hm] using hy)
    refine ⟨i, hi, j, hj, (hloc i j).2.1 ?_, hi', hj'⟩
    unfold X at hi'
    rw [hnext] at hi'
    exact fun y hy' => row_low hα ha hη he' hv (hd i) hi' (hflat z hz)
      (near_cell hα (hd i) ((hmesh i hi).trans (hdec i)) hj' hy')
  · intro i hi j _ hl z hx hy
    apply hder z
    · exact ⟨hzero.ge.trans ((hX.monotone (Nat.zero_le i)).trans hx.1),
        hx.2.trans_lt (sub_lt_self _ (hd _))⟩
    by_contra! hbad
    have hh := (hloc i j).2.2
    have : L (i + 1) j ≤ 1 / 4 := by
      apply hh
      intro y hy'
      by_contra! hlt
      unfold X at hx
      rw [hnext] at hx
      exact hbad.not_ge (row_high hα ha hv hmean (hd i) hx
        (near_cell hα (hd i) ((hmesh i hi).trans (hdec i)) hy hy') hlt)
    linarith

end MathlibExt.Analysis.ContinuumLimsupConstantWanted.Band
