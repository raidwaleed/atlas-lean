/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.FixedColumnHooks
public import MathlibExt.Combinatorics.Enumerative.FixedFirstColumnHook

/-!
# Fixed column hooks from a part of size $k$ in distinct partitions

The number of partitions of $n$ into distinct parts with an $h$-fixed hook in
column $m$ arising from a part of size $k$ is the coefficient of $q^n$ in an
explicit $q$-series. The proof cuts each qualifying partition at the hook row:
with $s$ the number of rows below the hook row whose parts are at least $m$,
and $d = k - m + 1 - h$, removing a staircase and the base $k + 1$ from the
rows above (inverse of `shiftUp`) leaves a partition in a box with
$s + d - 1 = s + k - h - m$ rows. Imposing width at most $n$ leaves the coefficients through
degree $n$ unchanged from those of the unbounded-width series,
so it gives $1/(q;q)_{s+k-h-m}$ via `coeff_box_stable`, the rows below inside
the column give a Gaussian binomial coefficient, and the short rows give a
finite product. The main result is `fixedColumnHook_part_distinct_genFun`.

Reference: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*,
INTEGERS 25 (2025), Article A28, Theorem 9.
-/

namespace MetaMathlibExt
namespace fixedColumnHook_part_distinct_genFun

open Finset PowerSeries MathlibExt
open MetaMathlibExt.fixedFirstColumnHook_part_genFun

/-- Add a staircase and a base to a weakly decreasing list. -/
private def shiftUp : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: u, c => (x + c + u.length) :: shiftUp u c

private theorem length_shiftUp (u : List ℕ) (c : ℕ) :
    (shiftUp u c).length = u.length := by
  induction u with
  | nil => rfl
  | cons x u ih => simp [shiftUp, ih]

private theorem sum_shiftUp (u : List ℕ) (c : ℕ) :
    (shiftUp u c).sum = u.sum + u.length * c + u.length.choose 2 := by
  induction u with
  | nil => simp [shiftUp]
  | cons x u ih =>
      simp only [shiftUp, List.sum_cons, List.length_cons, ih,
        Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
      ring

private theorem mem_shiftUp_lower (v : List ℕ) (c y : ℕ) (hy : y ∈ shiftUp v c) :
    c ≤ y := by
  induction v generalizing y with
  | nil => simp [shiftUp] at hy
  | cons x u ih =>
      simp only [shiftUp, List.mem_cons] at hy
      rcases hy with rfl | hy
      · omega
      · exact ih y hy

private theorem mem_shiftUp_upper (v : List ℕ) (c y : ℕ) (hy : y ∈ shiftUp v c) :
    ∃ z ∈ v, y + 1 ≤ z + c + v.length := by
  induction v generalizing y with
  | nil => simp [shiftUp] at hy
  | cons x u ih =>
      simp only [shiftUp, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact ⟨x, List.mem_cons.mpr (Or.inl rfl), by simp only [List.length_cons]; omega⟩
      · obtain ⟨z, hz, hle⟩ := ih y hy
        exact ⟨z, List.mem_cons.mpr (Or.inr hz),
          by simp only [List.length_cons] at hle ⊢; omega⟩

private theorem pairwise_shiftUp (u : List ℕ) (c : ℕ) (h : u.Pairwise (· ≥ ·)) :
    (shiftUp u c).Pairwise (· > ·) := by
  revert h
  induction u with
  | nil => intro _; simp [shiftUp]
  | cons x u ih =>
      intro h
      simp only [shiftUp, List.pairwise_cons] at h ⊢
      obtain ⟨hrel, htail⟩ := h
      refine ⟨?_, ih htail⟩
      intro y hy
      obtain ⟨z, hz, hle⟩ := mem_shiftUp_upper u c y hy
      have hzx : z ≤ x := hrel z hz
      omega

/-- Remove a staircase and a base from a strictly decreasing list. -/
private def unshiftUp : List ℕ → ℕ → List ℕ
  | [], _ => []
  | x :: w, c => (x - (c + w.length)) :: unshiftUp w c

private theorem length_unshiftUp (w : List ℕ) (c : ℕ) :
    (unshiftUp w c).length = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [unshiftUp, ih]

/-- A duplicate-free list `w` whose entries `y` all satisfy `c ≤ y < K` has length at most
`K - c`. -/
private theorem length_le_sub {w : List ℕ} {c K : ℕ} (h : w.Nodup)
    (hw : ∀ y ∈ w, c ≤ y ∧ y < K) : w.length ≤ K - c := by
  have hsub : w ⊆ List.range' c (K - c) := fun y hy =>
    List.mem_range'_1.mpr (by have := hw y hy; omega)
  simpa only [List.length_range'] using (h.subperm hsub).length_le

/-- If `w` is strictly decreasing with all entries below `K`, then every entry `z` of
`unshiftUp w c` is at most `K - c - w.length`. -/
private theorem unshiftUp_mem_le {w : List ℕ} {c K z : ℕ} (h : w.Pairwise (· > ·))
    (hw : ∀ y ∈ w, y < K) (hz : z ∈ unshiftUp w c) : z ≤ K - c - w.length := by
  induction w generalizing K with
  | nil => simp [unshiftUp] at hz
  | cons x w ih =>
      obtain ⟨hx, h⟩ := List.pairwise_cons.mp h
      have hxK := hw x List.mem_cons_self
      simp only [unshiftUp, List.mem_cons, List.length_cons] at hz ⊢
      rcases hz with rfl | hz
      · omega
      · have := ih h hx hz
        omega

private theorem pairwise_unshiftUp (w : List ℕ) (c : ℕ) (h : w.Pairwise (· > ·)) :
    (unshiftUp w c).Pairwise (· ≥ ·) := by
  induction w with
  | nil => exact List.Pairwise.nil
  | cons x w ih =>
      obtain ⟨hx, h⟩ := List.pairwise_cons.mp h
      exact List.pairwise_cons.mpr
        ⟨fun z hz => (unshiftUp_mem_le h hx hz).trans_eq (Nat.sub_sub ..), ih h⟩

private theorem shiftUp_unshiftUp (w : List ℕ) (c : ℕ) (h : w.Pairwise (· > ·))
    (hlo : ∀ y ∈ w, c ≤ y) : shiftUp (unshiftUp w c) c = w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
      obtain ⟨hx, h⟩ := List.pairwise_cons.mp h
      obtain ⟨hcx, hlo⟩ := List.forall_mem_cons.mp hlo
      have hlen := length_le_sub (h.imp ne_of_gt) fun y hy => ⟨hlo y hy, hx y hy⟩
      simp only [unshiftUp, shiftUp, length_unshiftUp, ih h hlo]
      congr 1
      omega

private theorem unshift_shiftUp (u : List ℕ) (c : ℕ) :
    unshiftUp (shiftUp u c) c = u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
      simp only [shiftUp, unshiftUp, length_shiftUp, ih]
      congr 1
      omega

/-- Read a column length of a list assembled from an upper, middle and small part. -/
private theorem col_at {n a m : ℕ} (p : n.Partition) (U M S : List ℕ)
    (hp : p.parts = ↑(U ++ a :: (M ++ S)))
    (hU : ∀ x ∈ U, m ≤ x) (ha : m ≤ a) (hM : ∀ x ∈ M, m ≤ x)
    (hS : ∀ x ∈ S, x < m) :
    partitionColLen p m = U.length + 1 + M.length := by
  unfold partitionColLen
  rw [hp, Multiset.filter_coe, Multiset.coe_card]
  have eU : (U.filter fun b => decide (m ≤ b)) = U :=
    List.filter_eq_self.mpr fun b hb => decide_eq_true (hU b hb)
  have eM : (M.filter fun b => decide (m ≤ b)) = M :=
    List.filter_eq_self.mpr fun b hb => decide_eq_true (hM b hb)
  have eS : (S.filter fun b => decide (m ≤ b)) = [] :=
    List.filter_eq_nil_iff.mpr fun b hb h => not_le_of_gt (hS b hb) (of_decide_eq_true h)
  rw [List.filter_append,
    List.filter_cons_of_pos (p := fun b => decide (m ≤ b)) (decide_eq_true ha),
    List.filter_append, eU, eM, eS]
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

/-- The short rows contribute a finite product. -/
private theorem small_sum (m : ℕ) :
    ∑ S ∈ (Icc 1 (m - 1)).powerset, (X : ℚ⟦X⟧) ^ (∑ x ∈ S, x) =
      ∏ i ∈ range (m - 1), (1 + X ^ (i + 1)) := by
  simp only [← prod_pow_eq_pow_sum, ← prod_one_add]
  rw [← Ico_succ_right_eq_Icc, prod_Ico_eq_prod_range]
  simp [Nat.add_comm 1]

private abbrev Shape := Σ _ : ℕ, List ℕ × List ℕ × Finset ℕ

/-- With `s` rows below the hook in the column there are `s + d - 1` rows above it. -/
private def shapes (n k m d : ℕ) : Finset Shape :=
  (range (k - m + 1)).sigma fun s =>
    box (s + d - 1) n ×ˢ (box s (k - m - s) ×ˢ (Icc 1 (m - 1)).powerset)

private theorem mem_shapes {n k m d s : ℕ} {u v : List ℕ} {S : Finset ℕ} :
    (⟨s, u, v, S⟩ : Shape) ∈ shapes n k m d ↔
      s ≤ k - m ∧ u ∈ box (s + d - 1) n ∧ v ∈ box s (k - m - s) ∧
        S ∈ (Icc 1 (m - 1)).powerset := by
  simp [shapes]

private def rows (k m : ℕ) (t : List ℕ × List ℕ × Finset ℕ) : List ℕ :=
  shiftUp t.1 (k + 1) ++ k :: (shiftUp t.2.1 m ++ t.2.2.sort (· ≥ ·))

private theorem rows_pos {k m : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (t : List ℕ × List ℕ × Finset ℕ) (hS : t.2.2 ⊆ Icc 1 (m - 1)) :
    ∀ x ∈ rows k m t, 1 ≤ x := by
  simp only [rows, List.mem_append, List.mem_cons, Finset.mem_sort]
  rintro x (hx | rfl | hx | hx)
  · have h2 := mem_shiftUp_lower _ _ _ hx; omega
  · omega
  · have h2 := mem_shiftUp_lower _ _ _ hx; omega
  · have h2 := hS hx
    simp only [Finset.mem_Icc] at h2
    omega

/-- If `m ≤ k`, `s ≤ k - m`, and `v` has length `s` and entries at most `k - m - s`, then every
entry `b` of `shiftUp v m` satisfies `m ≤ b < k`. -/
private theorem mem_middle {k m s : ℕ} (hmk : m ≤ k) (hskm : s ≤ k - m) {v : List ℕ}
    (hvlen : v.length = s) (hvle : ∀ x ∈ v, x ≤ k - m - s) (b : ℕ) (hb : b ∈ shiftUp v m) :
    m ≤ b ∧ b < k := by
  obtain ⟨z, hz, hle⟩ := mem_shiftUp_upper v m b hb
  have := hvle z hz
  exact ⟨mem_shiftUp_lower v m b hb, by omega⟩

/-- If `1 ≤ m` and `S ⊆ Icc 1 (m - 1)`, then every entry `c` of the sorted list of `S` satisfies
`c < m`. -/
private theorem mem_small {m : ℕ} (hm : 1 ≤ m) {S : Finset ℕ} (hS : S ⊆ Icc 1 (m - 1)) (c : ℕ)
    (hc : c ∈ S.sort (· ≥ ·)) : c < m := by
  have := Finset.mem_Icc.mp (hS ((Finset.mem_sort _).mp hc))
  omega

private theorem rows_sorted {k m s : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hskm : s ≤ k - m)
    {u v : List ℕ} {S : Finset ℕ}
    (huge : u.Pairwise (· ≥ ·)) (hvge : v.Pairwise (· ≥ ·))
    (hvle : ∀ x ∈ v, x ≤ k - m - s) (hS : S ⊆ Icc 1 (m - 1))
    (hvlen : v.length = s) :
    (rows k m (u, v, S)).Pairwise (· > ·) := by
  have hM := mem_middle hmk hskm hvlen hvle
  have hS := mem_small hm hS
  simp only [rows, List.pairwise_append, List.pairwise_cons, List.mem_cons, List.mem_append]
  refine ⟨pairwise_shiftUp u _ huge, ⟨?_, pairwise_shiftUp v m hvge, S.sortedGT_sort.pairwise,
    fun b hb c hc => (hS c hc).trans_le (hM b hb).1⟩, ?_⟩
  · rintro b (hb | hb)
    · exact (hM b hb).2
    · exact (hS b hb).trans_le hmk
  · intro a ha b hb
    have := mem_shiftUp_lower u _ a ha
    rcases hb with rfl | hb | hb
    · omega
    · have := hM b hb
      omega
    · have := hS b hb
      omega

private theorem rows_sum (k m : ℕ) (u v : List ℕ) (S : Finset ℕ) :
    (rows k m (u, v, S)).sum =
      (u.length * (k + 1) + u.length.choose 2) + k + (v.length * m + v.length.choose 2) +
        u.sum + v.sum + (∑ x ∈ S, x) := by
  have hS : (S.sort (· ≥ ·)).sum = ∑ x ∈ S, x := by
    rw [← Multiset.sum_coe, Finset.sort_eq]
    change Multiset.sum S.val = Multiset.sum (Multiset.map (fun x => x) S.val)
    rw [Multiset.map_id']
  simp only [rows, List.sum_append, List.sum_cons, sum_shiftUp, hS]
  ring

private theorem weighted_shapes (n k m d : ℕ) :
    ∑ t ∈ shapes n k m d, (X : ℚ⟦X⟧) ^ (rows k m t.2).sum =
      ∑ s ∈ range (k - m + 1),
        X ^ ((s + d - 1) * (k + 1) + (s + d - 1).choose 2 + k + (s * m + s.choose 2)) *
        gaussBinom X (s + d - 1 + n) n * gaussBinom X (s + (k - m - s)) (k - m - s) *
        ∏ i ∈ range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1)) := by
  unfold shapes
  rw [← sum_sigma' _ _ (fun (_ : ℕ) (t : List ℕ × List ℕ × Finset ℕ) =>
    (X : ℚ⟦X⟧) ^ (rows k m t).sum)]
  apply sum_congr rfl
  intro s _
  rw [sum_product, ← sum_box, ← sum_box, ← small_sum, mul_assoc, mul_assoc, sum_mul,
    sum_mul, mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [sum_product, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v hv
  rw [mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro S _
  rw [rows_sum, ((mem_box _ _ _).mp hu).1, ((mem_box _ _ _).mp hv).1, ← pow_add,
    ← pow_add, ← pow_add]
  congr 1
  ring

private def qualifying (n m k : ℕ) (h : ℤ) : Finset n.Partition :=
  (Nat.Partition.distincts n).filter fun p =>
    ((Icc 1 n).filter fun s => IsFixedColumnHook p m s h ∧ partitionRowLen p s = k).Nonempty

private theorem qualifies_of_shape {n k m d s : ℕ} {h : ℤ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hd : (d : ℤ) = k - m + 1 - h) (hh : h + m ≤ k) (hskm : s ≤ k - m)
    {u v : List ℕ} {SS : Finset ℕ}
    (hu : u ∈ box (s + d - 1) n) (hv : v ∈ box s (k - m - s))
    (hSS : SS ∈ (Icc 1 (m - 1)).powerset)
    (p : n.Partition) (hp : p.parts = ↑(rows k m (u, v, SS))) : p ∈ qualifying n m k h := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hulen, huge, -⟩ := (mem_box _ _ _).mp hu
  obtain ⟨hvlen, hvge, hvle⟩ := (mem_box _ _ _).mp hv
  have hSS := Finset.mem_powerset.mp hSS
  have hnodup : p.parts.Nodup := hp ▸ Multiset.coe_nodup.mpr
    ((rows_sorted hm hmk hskm huge hvge hvle hSS hvlen).imp ne_of_gt)
  have hU (x) (hx : x ∈ shiftUp u (k + 1)) : k ≤ x := (mem_shiftUp_lower u _ x hx).trans' (by omega)
  have hM := mem_middle hmk hskm hvlen hvle
  have hS := mem_small hm hSS
  have hrow := row_at p _ _ hp hU fun x hx => (List.mem_append.mp hx).elim
    (fun hx => (hM x hx).2.le) (fun hx => (hS x hx).le.trans hmk)
  have hcol := col_at p _ _ _ hp (fun x hx => hmk.trans (hU x hx)) hmk (fun x hx => (hM x hx).1) hS
  rw [length_shiftUp, hulen] at hrow hcol
  rw [length_shiftUp, hvlen] at hcol
  have hle : partitionColLen p m ≤ n := by
    refine (Multiset.card_le_card (Multiset.filter_le _ _)).trans ?_
    simpa [p.parts_sum] using
      Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) (fun _ hx => p.parts_pos hx)
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnodup⟩, s + d - 1 + 1,
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      ⟨by omega, hm, hmk.trans_eq hrow.symm, ?_⟩, hrow⟩⟩
  rw [partitionHookLength, hrow, hcol]
  omega

private theorem shape_subset_of_mem {n k m d : ℕ} {t : Shape} (ht : t ∈ shapes n k m d) :
    t.2.2.2 ⊆ Icc 1 (m - 1) := by
  obtain ⟨s, u, v, SS⟩ := t
  exact Finset.mem_powerset.mp (mem_shapes.mp ht).2.2.2

private theorem filter_mid_eq {k m s : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) (hskm : s ≤ k - m)
    {u v : List ℕ} {S : Finset ℕ} (hvlen : v.length = s)
    (hvle : ∀ x ∈ v, x ≤ k - m - s) (hS : S ⊆ Icc 1 (m - 1)) :
    ((rows k m (u, v, S)).filter fun b => decide (m ≤ b ∧ b < k)) = shiftUp v m := by
  have hUeq : ((shiftUp u (k + 1)).filter fun b => decide (m ≤ b ∧ b < k)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx h => by
      have := mem_shiftUp_lower u _ x hx
      have := of_decide_eq_true h
      omega
  have hMeq : ((shiftUp v m).filter fun b => decide (m ≤ b ∧ b < k)) = shiftUp v m :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (mem_middle hmk hskm hvlen hvle x hx)
  have hSeq : ((S.sort (· ≥ ·)).filter fun b => decide (m ≤ b ∧ b < k)) = [] :=
    List.filter_eq_nil_iff.mpr fun x hx h =>
      (mem_small hm hS x hx).not_ge (of_decide_eq_true h).1
  simp only [rows, List.filter_append, List.filter_cons, hUeq, hMeq, hSeq]
  simp

/-- Cut the sorted list at the qualifying row, removing the compulsory cells on each side. -/
private theorem exists_shape {n k m d : ℕ} {h : ℤ} (hm : 1 ≤ m) (hmk : m ≤ k)
    (hd : (d : ℤ) = k - m + 1 - h) (hh : h + m ≤ k) (p : n.Partition)
    (hp : p ∈ qualifying n m k h) :
    ∃ t ∈ shapes n k m d, p.parts = ↑(rows k m t.2) := by
  obtain ⟨hdist, r, hr⟩ := Finset.mem_filter.mp hp
  obtain ⟨-, ⟨hr, -, -, he⟩, hrk⟩ := Finset.mem_filter.mp hr
  obtain ⟨l, hl, hlt⟩ : ∃ l : List ℕ, (l : Multiset ℕ) = p.parts ∧ l.Pairwise (· > ·) :=
    ⟨Finset.sort ⟨p.parts, (Finset.mem_filter.mp hdist).2⟩ (· ≥ ·), Finset.sort_eq ..,
      (Finset.sortedGT_sort _).pairwise⟩
  have hlen : r - 1 < l.length := by
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < partitionRowLen p r by omega)
    have := (Finset.mem_filter.mp hj).2.trans (Multiset.card_le_card (Multiset.filter_le _ _))
    rw [← hl, Multiset.coe_card] at this
    omega
  obtain ⟨u, a, v, rfl, hulen⟩ : ∃ u a v, l = u ++ a :: v ∧ u.length = r - 1 :=
    ⟨l.take (r - 1), l[r - 1], l.drop (r - 1 + 1), by simp, by simp; omega⟩
  obtain ⟨hu, hvs, huv⟩ := List.pairwise_append.mp hlt
  obtain ⟨hav, hv⟩ := List.pairwise_cons.mp hvs
  have hua (x) (hx : x ∈ u) : a < x := huv x hx a List.mem_cons_self
  have ha := row_at p u v hl.symm (fun x hx => (hua x hx).le) fun x hx => (hav x hx).le
  rw [hulen, Nat.sub_add_cancel hr, hrk] at ha
  subst ha
  let mid := v.filter fun b => decide (m ≤ b)
  let sml := v.filter fun b => !decide (m ≤ b)
  have hmid (y) (hy : y ∈ mid) : m ≤ y ∧ y < k :=
    ⟨of_decide_eq_true (List.mem_filter.mp hy).2, hav y (List.mem_filter.mp hy).1⟩
  have hsml (y) (hy : y ∈ sml) : y < m := by simpa using (List.mem_filter.mp hy).2
  have hmid_gt : mid.Pairwise (· > ·) := hv.filter _
  have hsml_gt : sml.Pairwise (· > ·) := hv.filter _
  have hparts : p.parts = ↑(u ++ k :: (mid ++ sml)) := hl.symm.trans
    (Multiset.coe_eq_coe.mpr (((List.filter_append_perm _ v).symm.cons k).append_left u))
  have hcol := col_at p u mid sml hparts (fun x hx => hmk.trans (hua x hx).le) hmk
    (fun x hx => (hmid x hx).1) hsml
  rw [partitionHookLength, hrk] at he
  refine ⟨⟨mid.length, unshiftUp u (k + 1), unshiftUp mid m, sml.toFinset⟩, mem_shapes.mpr
    ⟨length_le_sub (hmid_gt.imp ne_of_gt) hmid,
      (mem_box _ _ _).mpr ⟨?_, pairwise_unshiftUp u _ hu, fun z hz => ?_⟩,
      (mem_box _ _ _).mpr ⟨length_unshiftUp mid m, pairwise_unshiftUp mid m hmid_gt,
        fun z hz => unshiftUp_mem_le hmid_gt (fun y hy => (hmid y hy).2) hz⟩,
      Finset.mem_powerset.mpr fun y hy => ?_⟩, ?_⟩
  · rw [length_unshiftUp]
    omega
  · have := unshiftUp_mem_le (K := n + 1) hu (fun y hy => Nat.lt_succ_of_le
      (Nat.Partition.le_of_mem_parts (p := p) (by simp [hparts, hy]))) hz
    omega
  · have hy := List.mem_toFinset.mp hy
    have := hsml y hy
    have : 0 < y := p.parts_pos (by simp [hparts, hy])
    exact Finset.mem_Icc.mpr (by omega)
  · rw [hparts, rows, shiftUp_unshiftUp u _ hu hua,
      shiftUp_unshiftUp mid m hmid_gt fun y hy => (hmid y hy).1,
      (List.toFinset_sort (· ≥ ·) (hsml_gt.imp ne_of_gt)).mpr (hsml_gt.imp le_of_lt)]

private theorem shapes_inj {n k m d : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k)
    {t t' : Shape} (ht : t ∈ shapes n k m d) (ht' : t' ∈ shapes n k m d)
    (he : (↑(rows k m t.2) : Multiset ℕ) = ↑(rows k m t'.2)) : t = t' := by
  obtain ⟨s, u, v, S⟩ := t
  obtain ⟨s', u', v', S'⟩ := t'
  obtain ⟨hskm, hu, hv, hS⟩ := mem_shapes.mp ht
  obtain ⟨hskm', hu', hv', hS'⟩ := mem_shapes.mp ht'
  obtain ⟨hulen, huge, -⟩ := (mem_box _ _ _).mp hu
  obtain ⟨hvlen, hvge, hvle⟩ := (mem_box _ _ _).mp hv
  obtain ⟨hulen', huge', -⟩ := (mem_box _ _ _).mp hu'
  obtain ⟨hvlen', hvge', hvle'⟩ := (mem_box _ _ _).mp hv'
  rw [Finset.mem_powerset] at hS hS'
  have hl : rows k m (u, v, S) = rows k m (u', v', S') := List.Perm.eq_of_pairwise'
    ((rows_sorted hm hmk hskm huge hvge hvle hS hvlen).imp le_of_lt)
    ((rows_sorted hm hmk hskm' huge' hvge' hvle' hS' hvlen').imp le_of_lt)
    (Multiset.coe_eq_coe.mp he)
  have inj (c : ℕ) : Function.Injective (shiftUp · c) :=
    Function.LeftInverse.injective (g := (unshiftUp · c)) (unshift_shiftUp · c)
  obtain rfl : v = v' := inj m <| by
    simpa only [filter_mid_eq hm hmk hskm hvlen hvle hS,
      filter_mid_eq hm hmk hskm' hvlen' hvle' hS'] using
      congrArg (List.filter fun b => decide (m ≤ b ∧ b < k)) hl
  obtain rfl : s = s' := hvlen.symm.trans hvlen'
  obtain ⟨hU, hrest⟩ := List.append_inj hl (by simp only [length_shiftUp, hulen, hulen'])
  obtain rfl : u = u' := inj _ hU
  obtain rfl : S = S' := by
    simpa only [Finset.sort_toFinset] using
      congrArg List.toFinset (List.append_cancel_left (List.cons.inj hrest).2)
  rfl

private theorem count_shapes (n k m d : ℕ) (h : ℤ) (hm : 1 ≤ m) (hmk : m ≤ k)
    (hd : (d : ℤ) = k - m + 1 - h) (hh : h + m ≤ k) :
    ((qualifying n m k h).card : ℚ) =
      coeff n (∑ t ∈ shapes n k m d, (X : ℚ⟦X⟧) ^ (rows k m t.2).sum) := by
  let S := (shapes n k m d).filter (fun t => n = (rows k m t.2).sum)
  let assemble (t : Shape) (ht : t ∈ S) : n.Partition :=
    ⟨↑(rows k m t.2), fun hx => rows_pos hm hmk t.2
      (shape_subset_of_mem (Finset.mem_filter.mp ht).1) _ hx,
      (Multiset.sum_coe _).trans (Finset.mem_filter.mp ht).2.symm⟩
  have e : S.card = (qualifying n m k h).card := by
    apply card_bij assemble
    · rintro ⟨s, u, v, SS⟩ ht
      obtain ⟨hskm, hu, hv, hSS⟩ := mem_shapes.mp (Finset.mem_filter.mp ht).1
      exact qualifies_of_shape hm hmk hd hh hskm hu hv hSS _ rfl
    · intro t ht t' ht' e
      exact shapes_inj hm hmk (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht').1
        (congrArg Nat.Partition.parts e)
    · intro p hp
      obtain ⟨t, ht, he⟩ := exists_shape hm hmk hd hh p hp
      have hn := p.parts_sum
      rw [he, Multiset.sum_coe] at hn
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, hn.symm⟩, Nat.Partition.ext he.symm⟩
  rw [← e, map_sum]
  simpa only [coeff_X_pow] using (sum_boole (R := ℚ)
    (fun t : Shape => n = (rows k m t.2).sum) (shapes n k m d)).symm

private theorem gaussBinom_symm {a b : ℕ} (h : b ≤ a) :
    gaussBinom (X : ℚ⟦X⟧) a (a - b) = gaussBinom X a b := by
  have e1 := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℚ⟦X⟧) a (a - b) (by omega)
  have e2 := gaussBinom_mul_qPochFin_mul_qPochFin (X : ℚ⟦X⟧) a b h
  rw [Nat.sub_sub_self h] at e1
  have hc1 : PowerSeries.constantCoeff (qPochFin (X : ℚ⟦X⟧) (a - b)) = 1 := by
    simp [qPochFin, map_prod]
  have hc2 : PowerSeries.constantCoeff (qPochFin (X : ℚ⟦X⟧) b) = 1 := by
    simp [qPochFin, map_prod]
  have hu : IsUnit (qPochFin (X : ℚ⟦X⟧) (a - b) * qPochFin X b) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, hc1, hc2, mul_one]
    exact isUnit_one
  exact IsUnit.mul_right_cancel hu (by linear_combination e1 - e2)

end fixedColumnHook_part_distinct_genFun

open PowerSeries MathlibExt fixedColumnHook_part_distinct_genFun fixedFirstColumnHook_part_genFun

/-- **Fixed column hooks from a part of size $k$ in distinct partitions.** Let $n$, $m \ge 1$
and $k \ge m$ be natural numbers and let $h$ be an integer with $h + m \le k$.
For a partition $\lambda$, write $\lambda_r$ for its $r$-th largest part ($0$ if it has fewer
than $r$ parts), $\lambda'_m$ for the number of its parts that are at least $m$, and
$h_{r,m}(\lambda) = \lambda_r + \lambda'_m - r - m + 1$ for the hook length of the square $(r, m)$.
The partition $\lambda$ has an $h$-fixed hook in column $m$ at row $r$ when $r \ge 1$,
$m \le \lambda_r$ and $h_{r,m}(\lambda) = r + h$.
The number of partitions $\lambda$ of $n$ into distinct parts that have an $h$-fixed hook in
column $m$ at some row $r \le n$ with $\lambda_r = k$ equals the coefficient of $q^n$ in
$$
\sum_{s=0}^{k-m} q^{s(k+m) + k(k-h-m+1) + \binom{s+k-m+1-h}{2} + \binom{s}{2}}
\frac{(-q;q)_{m-1}}{(q;q)_{s+k-h-m}} \binom{k-m}{s}_q,
$$
where $(q;q)_j = \prod_{i=1}^{j} (1 - q^i)$, $(-q;q)_j = \prod_{i=1}^{j} (1 + q^i)$ and
$\binom{a}{b}_q$ is the Gaussian binomial coefficient.

The denominator $(q;q)_{s+k-h-m}$ follows the journal version. The arXiv version
(arXiv:2406.08609) prints $(q;q)_{k-h-1}$, which is false: for $m = 1$, $k = 2$, $h = 0$ the
number of such partitions of $12$ is $3$, but the coefficient of $q^{12}$ is $2$.

Source: Philip Cuthbertson, *Fixed Hooks in Arbitrary Columns of Partitions*, INTEGERS 25
(2025), Article A28, Theorem 9 (`integers-2025-A28-thm-9`). -/
public theorem fixedColumnHook_part_distinct_genFun (n m k : ℕ) (h : ℤ) (hm : 1 ≤ m)
    (hmk : m ≤ k) (hh : h + m ≤ k) :
    (((Nat.Partition.distincts n).filter (fun p =>
        ((Finset.Icc 1 n).filter (fun s =>
          IsFixedColumnHook p m s h ∧ partitionRowLen p s = k)).Nonempty)).card : ℚ) =
      coeff n (∑ s ∈ Finset.range (k - m + 1),
        X ^ ((s : ℤ) * (k + m) + k * (k - h - m + 1) +
            (((s : ℤ) + k - m + 1 - h).toNat.choose 2 : ℕ) + (s.choose 2 : ℕ)).toNat *
          (∏ i ∈ Finset.range (m - 1), (1 + (X : ℚ⟦X⟧) ^ (i + 1))) *
          (qPochFin (X : ℚ⟦X⟧) ((s : ℤ) + k - h - m).toNat)⁻¹ * gaussBinom X (k - m) s)
    := by
  let d := ((k : ℤ) - m + 1 - h).toNat
  have hd : (d : ℤ) = k - m + 1 - h := Int.toNat_of_nonneg (by omega)
  have hd1 : 1 ≤ d := by omega
  change ((qualifying n m k h).card : ℚ) = _
  rw [count_shapes n k m d h hm hmk hd hh, weighted_shapes, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hskm : s ≤ k - m := Finset.mem_range_succ_iff.mp hs
  set L : ℕ := s + d - 1 with hLdef
  have hL : (L : ℤ) + 1 = s + d := by omega
  have hsd : ((s : ℤ) + k - m + 1 - h).toNat = L + 1 := by omega
  have hG : ((s : ℤ) + k - h - m).toNat = L := by omega
  have hE : (s : ℤ) * (k + m) + k * (k - h - m + 1) + ((L + 1).choose 2 : ℕ) + (s.choose 2 : ℕ) =
      ((L * (k + 1) + L.choose 2 + k + (s * m + s.choose 2) : ℕ) : ℤ) := by
    rw [Nat.choose_succ_succ' _ 1, Nat.choose_one_right]
    push_cast
    linear_combination -k * hL - k * hd
  rw [hsd, hG, hE, Int.toNat_natCast, Nat.add_sub_cancel' hskm, gaussBinom_symm hskm,
    mul_right_comm _ (gaussBinom X (L + n) n), mul_right_comm _ (gaussBinom X (L + n) n),
    coeff_box_stable]
  congr 1
  ring

end MetaMathlibExt
