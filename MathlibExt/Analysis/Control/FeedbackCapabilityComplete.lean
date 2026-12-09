/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The critical uncertainty `3/2 + √2` for feedback stabilisation

Xie and Guo (*How much uncertainty can be dealt with by feedback?*, IEEE Trans. Automat. Control
45 (2000)) determined exactly how much nonparametric uncertainty feedback can handle for the
first-order system `y_{t+1} = f(y_t) + u_t + w_{t+1}` with bounded noise: measured by the
generalized Lipschitz quasi-norm of the unknown `f`, the critical radius is `3/2 + √2`. The
statement is taken from Guo's ICM 2002 lecture (*Exploring the capability and limits of the
feedback mechanism*, Proc. ICM 2002, Vol. III; arXiv:math/0305011, Theorem 4.1), read in place of
the original paper.

A function `f : ℝ → ℝ` has quasi-norm
`‖f‖ = lim_{a → ∞} sup_{x, x'} |f x - f x'| / (|x - x'| + a)`, and `‖f‖ ≤ L` holds exactly when
for every `L' > L` there is `a` with `|f x - f x'| ≤ L' (|x - x'| + a)` for all `x, x'`; this is
the form used below. In the source a feedback law is a sequence of Lebesgue measurable maps
`h_t : ℝ^{t+1} → ℝ`, applied as `u_t = h_t(y_0, …, y_t)`. Both statements below use exactly this
notion: `NullMeasurable (h t) volume`, for Lebesgue measure `volume` on
`ℝ^{t+1} = Fin (t + 1) → ℝ`, says that preimages of Borel sets are Lebesgue measurable. Every
Borel measurable law is Lebesgue measurable (`Measurable.nullMeasurable`), and for real-valued
maps Lebesgue measurability is the same as almost-everywhere measurability
(`AEMeasurable.nullMeasurable`, `NullMeasurable.aemeasurable`).
-/

open Set MeasureTheory

@[expose] public section

namespace MathlibExt.Analysis.Control.FeedbackCapabilityWanted

noncomputable section

/-! ### Part 1: Universal midpoint-aiming nearest-neighbor feedback law (`L < 3/2 + √2`) -/

private def minPrefix : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, v => v 0
  | n + 1, v => min (minPrefix n (fun i => v i.castSucc)) (v (Fin.last (n + 1)))

private def maxPrefix : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ
  | 0, v => v 0
  | n + 1, v => max (maxPrefix n (fun i => v i.castSucc)) (v (Fin.last (n + 1)))

private lemma minPrefix_measurable : ∀ n, Measurable (minPrefix n)
  | 0 => measurable_pi_apply 0
  | n + 1 =>
    ((minPrefix_measurable n).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc)).min
      (measurable_pi_apply (Fin.last (n + 1)))

private lemma maxPrefix_measurable : ∀ n, Measurable (maxPrefix n)
  | 0 => measurable_pi_apply 0
  | n + 1 =>
    ((maxPrefix_measurable n).comp
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.castSucc)).max
      (measurable_pi_apply (Fin.last (n + 1)))

private def nearestPair {n : ℕ} (target : ℝ) (x z : Fin (n + 1) → ℝ) :
    (k : ℕ) → k ≤ n → ℝ × ℝ
  | 0, _ => (|target - x ⟨0, Nat.zero_lt_succ n⟩|, z ⟨0, Nat.zero_lt_succ n⟩)
  | k + 1, hk =>
    let prev := nearestPair target x z k (Nat.le_of_succ_le hk)
    let curD := |target - x ⟨k + 1, Nat.lt_succ_of_le hk⟩|
    if curD < prev.1 then (curD, z ⟨k + 1, Nat.lt_succ_of_le hk⟩) else prev

private lemma nearestPair_spec {n : ℕ} (target : ℝ) (x z : Fin (n + 1) → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∃ i : Fin (n + 1), i.1 ≤ k ∧
        (nearestPair target x z k hk).1 = |target - x i| ∧
        (nearestPair target x z k hk).2 = z i) ∧
      (∀ i : Fin (n + 1), i.1 ≤ k → (nearestPair target x z k hk).1 ≤ |target - x i|)
  | 0, _ => by
    refine ⟨⟨⟨0, Nat.zero_lt_succ n⟩, le_rfl, rfl, rfl⟩, fun i hi => ?_⟩
    have hi0 : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
    subst hi0
    exact le_rfl
  | k + 1, hk => by
    obtain ⟨⟨i₀, hi₀, hd₀, hz₀⟩, hmin⟩ :=
      nearestPair_spec target x z k (Nat.le_of_succ_le hk)
    simp only [nearestPair]
    split_ifs with hlt
    · refine ⟨⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, le_rfl, rfl, rfl⟩, fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with heq | hlt_i
      · have hi' : i = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext heq
        rw [hi']
      · exact le_trans (le_of_lt hlt) (hmin i (Nat.lt_succ_iff.mp hlt_i))
    · refine ⟨⟨i₀, Nat.le_succ_of_le hi₀, hd₀, hz₀⟩, fun i hi => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with heq | hlt_i
      · have hi' : i = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext heq
        rw [hi']
        exact le_of_not_gt hlt
      · exact hmin i (Nat.lt_succ_iff.mp hlt_i)

private lemma nearestPair_measurable {α : Type*} [MeasurableSpace α] {n : ℕ}
    {target : α → ℝ} {x z : Fin (n + 1) → α → ℝ}
    (ht : Measurable target) (hx : ∀ i, Measurable (x i)) (hz : ∀ i, Measurable (z i)) :
    ∀ (k : ℕ) (hk : k ≤ n),
      Measurable (fun a => (nearestPair (target a) (fun i => x i a) (fun i => z i a) k hk).1) ∧
      Measurable (fun a => (nearestPair (target a) (fun i => x i a) (fun i => z i a) k hk).2)
  | 0, _ =>
    ⟨continuous_abs.measurable.comp (ht.sub (hx ⟨0, Nat.zero_lt_succ n⟩)),
      hz ⟨0, Nat.zero_lt_succ n⟩⟩
  | k + 1, hk => by
    obtain ⟨h1, h2⟩ := nearestPair_measurable ht hx hz k (Nat.le_of_succ_le hk)
    have hcurD : Measurable (fun a => |target a - x ⟨k + 1, Nat.lt_succ_of_le hk⟩ a|) :=
      continuous_abs.measurable.comp (ht.sub (hx ⟨k + 1, Nat.lt_succ_of_le hk⟩))
    have hset : MeasurableSet {a | |target a - x ⟨k + 1, Nat.lt_succ_of_le hk⟩ a| <
        (nearestPair (target a) (fun i => x i a) (fun i => z i a) k
          (Nat.le_of_succ_le hk)).1} :=
      measurableSet_lt hcurD h1
    constructor
    · simpa only [nearestPair, apply_ite Prod.fst] using Measurable.ite hset hcurD h1
    · simpa only [nearestPair, apply_ite Prod.snd] using
        Measurable.ite hset (hz ⟨k + 1, Nat.lt_succ_of_le hk⟩) h2

private def feedbackLaw : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ
  | 0, _ => 0
  | t + 1, v =>
    let mid := (minPrefix (t + 1) v + maxPrefix (t + 1) v) / 2
    let x : Fin (t + 1) → ℝ := fun s => v s.castSucc
    let z : Fin (t + 1) → ℝ := fun s =>
      v s.succ - feedbackLaw s.1 (fun i => v ⟨i.1, by omega⟩)
    mid - (nearestPair (v (Fin.last (t + 1))) x z t le_rfl).2
termination_by t => t

private lemma feedbackLaw_measurable (t : ℕ) : Measurable (feedbackLaw t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      have h0 : feedbackLaw 0 = fun _ => 0 := by ext v; simp [feedbackLaw]
      rw [h0]
      exact measurable_const
    | succ t =>
      have hmid : Measurable (fun v : Fin (t + 2) → ℝ =>
          (minPrefix (t + 1) v + maxPrefix (t + 1) v) / 2) :=
        ((minPrefix_measurable (t + 1)).add (maxPrefix_measurable (t + 1))).div_const 2
      have hz : ∀ s : Fin (t + 1), Measurable (fun v : Fin (t + 2) → ℝ =>
          v s.succ - feedbackLaw s.1
            (fun i => v ⟨i.1, by omega⟩)) := fun s =>
        (measurable_pi_apply s.succ).sub
          ((ih s.1 s.2).comp
            (measurable_pi_iff.mpr fun i =>
              measurable_pi_apply (⟨i.1, by omega⟩ : Fin (t + 2))))
      have hnear := (nearestPair_measurable
        (measurable_pi_apply (Fin.last (t + 1)))
        (fun s : Fin (t + 1) => measurable_pi_apply s.castSucc)
        hz t le_rfl).2
      have hfun : feedbackLaw (t + 1) = fun v =>
          (minPrefix (t + 1) v + maxPrefix (t + 1) v) / 2 -
          (nearestPair (v (Fin.last (t + 1))) (fun s : Fin (t + 1) => v s.castSucc)
            (fun s : Fin (t + 1) =>
              v s.succ - feedbackLaw s.1 (fun i => v ⟨i.1, by omega⟩)) t le_rfl).2 := by
        ext v; simp only [feedbackLaw]
      rw [hfun]
      exact hmid.sub hnear

private def visited (y : ℕ → ℝ) (t : ℕ) : Finset ℝ :=
  (Finset.range (t + 1)).image y

private lemma visited_nonempty (y : ℕ → ℝ) (t : ℕ) : (visited y t).Nonempty :=
  ⟨y 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t), rfl⟩⟩

private lemma visited_succ (y : ℕ → ℝ) (t : ℕ) :
    visited y (t + 1) = insert (y (t + 1)) (visited y t) := by
  simp [visited, Finset.range_add_one]

private lemma minPrefix_eq_min' (y : ℕ → ℝ) :
    ∀ t, minPrefix t (fun i => y i) = (visited y t).min' (visited_nonempty y t)
  | 0 => by simp [minPrefix, visited]
  | t + 1 => by
    have ih := minPrefix_eq_min' y t
    simp only [minPrefix, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    apply le_antisymm
    · apply Finset.le_min'
      intro x hx
      rw [visited_succ, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact min_le_right _ _
      · exact le_trans (min_le_left _ _) (Finset.min'_le _ _ hx)
    · apply le_min
      · exact Finset.min'_le _ _ (by
          rw [visited_succ]
          exact Finset.mem_insert_of_mem (Finset.min'_mem _ _))
      · exact Finset.min'_le _ _ (by
          rw [visited_succ]
          exact Finset.mem_insert_self _ _)

private lemma maxPrefix_eq_max' (y : ℕ → ℝ) :
    ∀ t, maxPrefix t (fun i => y i) = (visited y t).max' (visited_nonempty y t)
  | 0 => by simp [maxPrefix, visited]
  | t + 1 => by
    have ih := maxPrefix_eq_max' y t
    simp only [maxPrefix, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    apply le_antisymm
    · apply max_le
      · exact Finset.le_max' _ _ (by
          rw [visited_succ]
          exact Finset.mem_insert_of_mem (Finset.max'_mem _ _))
      · exact Finset.le_max' _ _ (by
          rw [visited_succ]
          exact Finset.mem_insert_self _ _)
    · apply Finset.max'_le
      intro x hx
      rw [visited_succ, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact le_max_right _ _
      · exact le_trans (Finset.le_max' _ _ hx) (le_max_left _ _)

private def diam (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  (visited y t).max' (visited_nonempty y t) - (visited y t).min' (visited_nonempty y t)

private lemma diam_nonneg (y : ℕ → ℝ) (t : ℕ) : 0 ≤ diam y t :=
  sub_nonneg.mpr (Finset.min'_le _ _ (Finset.max'_mem _ _))

private lemma diam_mono (y : ℕ → ℝ) : Monotone (diam y) := by
  apply monotone_nat_of_le_succ
  intro t
  have hsub : visited y t ⊆ visited y (t + 1) := by
    rw [visited_succ]
    exact Finset.subset_insert _ _
  have hmax : (visited y t).max' (visited_nonempty y t) ≤
      (visited y (t + 1)).max' (visited_nonempty y (t + 1)) :=
    Finset.max'_subset (visited_nonempty y t) hsub
  have hmin : (visited y (t + 1)).min' (visited_nonempty y (t + 1)) ≤
      (visited y t).min' (visited_nonempty y t) :=
    Finset.min'_subset (visited_nonempty y t) hsub
  unfold diam
  linarith

private def GapLe (S : Finset ℝ) (hS : S.Nonempty) (B : ℝ) : Prop :=
  ∀ x ∈ S, x < S.max' hS → ∃ z ∈ S, x < z ∧ z - x ≤ B

private lemma gapLe_mono {S : Finset ℝ} {hS : S.Nonempty} {B₁ B₂ : ℝ}
    (hB : B₁ ≤ B₂) (h : GapLe S hS B₁) : GapLe S hS B₂ := fun x hx hlt => by
  obtain ⟨z, hz, hxz, hle⟩ := h x hx hlt
  exact ⟨z, hz, hxz, le_trans hle hB⟩

private lemma gapLe_diam (y : ℕ → ℝ) (t : ℕ) :
    GapLe (visited y t) (visited_nonempty y t) (diam y t) := fun x hx hlt =>
  ⟨(visited y t).max' (visited_nonempty y t), Finset.max'_mem _ _, hlt, by
    unfold diam
    have := Finset.min'_le _ x hx
    linarith⟩

private lemma gapLe_insert_interior {S : Finset ℝ} {hS : S.Nonempty} {z B : ℝ}
    (hmin : S.min' hS ≤ z) (hmax : z ≤ S.max' hS) (hgap : GapLe S hS B) :
    GapLe (insert z S) (Finset.insert_nonempty z S) B := by
  have hmax_eq : (insert z S).max' (Finset.insert_nonempty z S) = S.max' hS := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hmax
      · exact Finset.le_max' _ _ hx
    · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.max'_mem _ _))
  intro x hx hlt
  rw [hmax_eq] at hlt
  rcases Finset.mem_insert.mp hx with hxz | hx
  · subst hxz
    let T := S.filter (fun s => s ≤ x)
    have hT : T.Nonempty := ⟨S.min' hS, Finset.mem_filter.mpr ⟨Finset.min'_mem _ _, hmin⟩⟩
    let p := T.max' hT
    have hpT : p ∈ T := Finset.max'_mem T hT
    have hpS : p ∈ S := (Finset.mem_filter.mp hpT).1
    have hpx : p ≤ x := (Finset.mem_filter.mp hpT).2
    have hplt : p < S.max' hS := lt_of_le_of_lt hpx hlt
    obtain ⟨w, hwS, hpw, hwp⟩ := hgap p hpS hplt
    have hxw : x < w := by
      by_contra hle
      push Not at hle
      have hwT : w ∈ T := Finset.mem_filter.mpr ⟨hwS, hle⟩
      exact not_lt_of_ge (Finset.le_max' T w hwT) hpw
    exact ⟨w, Finset.mem_insert_of_mem hwS, hxw, by linarith⟩
  · obtain ⟨w, hwS, hxw, hwx⟩ := hgap x hx hlt
    exact ⟨w, Finset.mem_insert_of_mem hwS, hxw, hwx⟩

private lemma gapLe_insert_gt {S : Finset ℝ} {hS : S.Nonempty} {z B : ℝ}
    (hgt : S.max' hS < z) (hstep : z - S.max' hS ≤ B) (hgap : GapLe S hS B) :
    GapLe (insert z S) (Finset.insert_nonempty z S) B := by
  have hmax_eq : (insert z S).max' (Finset.insert_nonempty z S) = z := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_rfl
      · exact le_of_lt (lt_of_le_of_lt (Finset.le_max' _ _ hx) hgt)
    · exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  intro x hx hlt
  rw [hmax_eq] at hlt
  rcases Finset.mem_insert.mp hx with hxz | hx
  · subst hxz; exact (lt_irrefl _ hlt).elim
  · rcases lt_or_eq_of_le (Finset.le_max' S x hx) with hxlt | hxeq
    · obtain ⟨w, hwS, hxw, hwx⟩ := hgap x hx hxlt
      exact ⟨w, Finset.mem_insert_of_mem hwS, hxw, hwx⟩
    · rw [hxeq]
      exact ⟨z, Finset.mem_insert_self _ _, hgt, hstep⟩

private lemma gapLe_insert_lt {S : Finset ℝ} {hS : S.Nonempty} {z B : ℝ}
    (hlt_min : z < S.min' hS) (hstep : S.min' hS - z ≤ B) (hgap : GapLe S hS B) :
    GapLe (insert z S) (Finset.insert_nonempty z S) B := by
  have hmax_eq : (insert z S).max' (Finset.insert_nonempty z S) = S.max' hS := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact le_of_lt (lt_of_lt_of_le hlt_min (Finset.min'_le _ _ (Finset.max'_mem _ _)))
      · exact Finset.le_max' _ _ hx
    · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.max'_mem _ _))
  intro x hx hlt
  rw [hmax_eq] at hlt
  rcases Finset.mem_insert.mp hx with hxz | hx
  · subst hxz
    exact ⟨S.min' hS, Finset.mem_insert_of_mem (Finset.min'_mem _ _), hlt_min, hstep⟩
  · obtain ⟨w, hwS, hxw, hwx⟩ := hgap x hx hlt
    exact ⟨w, Finset.mem_insert_of_mem hwS, hxw, hwx⟩

private lemma exists_prev_dist_le_of_gapLe (y : ℕ → ℝ) (t : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hgap : GapLe (visited y (t + 1)) (visited_nonempty y (t + 1)) B) :
    ∃ s < t + 1, |y (t + 1) - y s| ≤ B := by
  have hy_mem : y (t + 1) ∈ visited y (t + 1) := by
    rw [visited_succ]
    exact Finset.mem_insert_self _ _
  rcases lt_or_eq_of_le (Finset.le_max' _ _ hy_mem) with hlt | heq
  · obtain ⟨z, hz, hyz, hle⟩ := hgap (y (t + 1)) hy_mem hlt
    rw [visited_succ, Finset.mem_insert] at hz
    rcases hz with rfl | hz
    · exact (lt_irrefl _ hyz).elim
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨s, Finset.mem_range.mp hs, by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hyz)]; exact hle⟩
  · by_cases hmem : y (t + 1) ∈ visited y t
    · obtain ⟨s, hs, hys⟩ := Finset.mem_image.mp hmem
      exact ⟨s, Finset.mem_range.mp hs, by rw [hys, sub_self, abs_zero]; exact hB⟩
    · set bprev := (visited y t).max' (visited_nonempty y t)
      have hbprev_mem_prev : bprev ∈ visited y t := Finset.max'_mem _ _
      have hbprev_mem : bprev ∈ visited y (t + 1) := by
        rw [visited_succ]
        exact Finset.mem_insert_of_mem hbprev_mem_prev
      have hbprev_lt : bprev < (visited y (t + 1)).max' (visited_nonempty y (t + 1)) := by
        rw [← heq]
        apply lt_of_le_of_ne
        · rw [heq]; exact Finset.le_max' _ _ hbprev_mem
        · intro h; exact hmem (h ▸ hbprev_mem_prev)
      obtain ⟨z, hz, hbz, hle⟩ := hgap bprev hbprev_mem hbprev_lt
      rw [visited_succ, Finset.mem_insert] at hz
      rcases hz with rfl | hz
      · obtain ⟨s, hs, hys⟩ := Finset.mem_image.mp hbprev_mem_prev
        exact ⟨s, Finset.mem_range.mp hs, by
          rw [hys, abs_of_pos (sub_pos.mpr hbz)]; exact hle⟩
      · exact (not_lt_of_ge (Finset.le_max' _ z hz) hbz).elim

private lemma quad_step_contraction {L' : ℝ} (hL1 : 1 ≤ L') (hL2 : L' < 3 / 2 + √2) :
    ∃ δ > 0, ∃ η > 0, ∀ M D Δ : ℝ, 0 ≤ M → M ≤ 1 → 0 < D → 0 < Δ →
      Δ ≤ (L' * M + δ - 1 / 2) * D → Δ ≤ (M - η) * (D + Δ) := by
  have hsq : (L' - 3 / 2) ^ 2 < 2 := by
    have hlo : -(√2) < L' - 3 / 2 := by
      have : (1 : ℝ) < √2 := by
        rw [Real.lt_sqrt zero_le_one]; norm_num
      linarith
    have hhi : L' - 3 / 2 < √2 := by linarith
    have habs : |L' - 3 / 2| < √2 := abs_lt.mpr ⟨hlo, hhi⟩
    have h1 : |L' - 3 / 2| ^ 2 < (√2) ^ 2 := by nlinarith [abs_nonneg (L' - 3 / 2)]
    rw [sq_abs, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h1
    exact h1
  set γ : ℝ := (2 - (L' - 3 / 2) ^ 2) / (4 * L')
  have hγ : 0 < γ := by positivity
  set δ : ℝ := γ / 2
  have hδ : 0 < δ := by positivity
  set η : ℝ := (γ / 2) / (L' + δ + 1 / 2)
  have hη : 0 < η := by positivity
  refine ⟨δ, hδ, η, hη, fun M D Δ hM0 hM1 hD hΔ hstep => ?_⟩
  have hQ : γ ≤ L' * M ^ 2 - (L' - 1 / 2) * M + 1 / 2 := by
    have hcomp : L' * M ^ 2 - (L' - 1 / 2) * M + 1 / 2 - γ =
        L' * (M - (L' - 1 / 2) / (2 * L')) ^ 2 := by
      dsimp only [γ]; field_simp; ring
    have hsq_nonneg : 0 ≤ L' * (M - (L' - 1 / 2) / (2 * L')) ^ 2 := by positivity
    linarith
  have hdenom_pos : 0 < L' * M + δ + 1 / 2 := by nlinarith
  have hdenom_le : L' * M + δ + 1 / 2 ≤ L' + δ + 1 / 2 := by nlinarith
  have hη_mul : η * (L' * M + δ + 1 / 2) ≤ γ / 2 := by
    have h1 : η * (L' + δ + 1 / 2) = γ / 2 := by
      dsimp only [η]; field_simp
    nlinarith
  have hkey : (L' * M + δ - 1 / 2) ≤ (M - η) * (L' * M + δ + 1 / 2) := by
    have hdiff : (M - η) * (L' * M + δ + 1 / 2) - (L' * M + δ - 1 / 2) =
        (L' * M ^ 2 - (L' - 1 / 2) * M + 1 / 2) - δ * (1 - M) - η * (L' * M + δ + 1 / 2) := by
      ring
    have hδM : δ * (1 - M) ≤ γ / 2 := by
      have : δ * (1 - M) ≤ δ := by nlinarith
      dsimp only [δ] at this ⊢
      linarith
    linarith
  have hMη_lt1 : M - η < 1 := by linarith
  nlinarith

/-- **Feedback can stabilise every system with uncertainty below `3/2 + √2`** (Xie and Guo,
IEEE Trans. Automat. Control 45 (2000); stated as Guo, Proc. ICM 2002, arXiv:math/0305011,
Theorem 4.1(i)). Let `L < 3/2 + √2`. There is a feedback law `u_t = h_t(y_0, …, y_t)`, with
each `h_t` Lebesgue measurable as in the source, such that for every noise bound `W > 0`, every
`f : ℝ → ℝ` with generalized Lipschitz quasi-norm `‖f‖ ≤ L`, every noise sequence with
`|w_t| ≤ W` and every initial value `y_0`, the closed loop `y_{t+1} = f(y_t) + u_t + w_{t+1}`
satisfies `sup_t (|y_t| + |u_t|) < ∞`. As in the source, one law serves every noise bound, which
it does not know. -/
theorem exists_feedback_bddAbove_of_lt (L : ℝ) (hL : L < 3 / 2 + √2) :
    ∃ h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ, (∀ t, NullMeasurable (h t) volume) ∧
      ∀ W : ℝ, 0 < W →
      ∀ f : ℝ → ℝ, (∀ L' > L, ∃ a : ℝ, ∀ x x', |f x - f x'| ≤ L' * (|x - x'| + a)) →
      ∀ w : ℕ → ℝ, (∀ t, |w t| ≤ W) →
      ∀ y u : ℕ → ℝ, (∀ t, u t = h t (fun i => y i)) →
        (∀ t, y (t + 1) = f (y t) + u t + w (t + 1)) →
        BddAbove (range fun t => |y t| + |u t|) := by
  refine ⟨feedbackLaw, fun t => (feedbackLaw_measurable t).nullMeasurable, ?_⟩
  intro W hW f hf w hw y u hu hdyn
  -- Pick L' ∈ [1, 3/2 + √2) strictly greater than L.
  set L' : ℝ := max 1 ((L + (3 / 2 + √2)) / 2)
  have hL_lt : L < L' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hL1 : 1 ≤ L' := le_max_left _ _
  have hL2 : L' < 3 / 2 + √2 := by
    have hsqrt : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    exact max_lt (by linarith) (by linarith)
  obtain ⟨a, ha⟩ := hf L' hL_lt
  set C : ℝ := L' * a + 2 * W
  have ha0 : 0 ≤ a := by
    have h0 := ha 0 0
    simp only [sub_self, abs_zero, zero_add] at h0
    nlinarith
  have hC0 : 0 ≤ C := by positivity
  -- Key step bound: for every t ≥ 1 and any s < t, |y (t + 1) - mid_t| ≤ L' * |y t - y s| + C.
  have hstep_mid : ∀ t : ℕ, ∀ s < t + 1,
      |y (t + 2) - ((visited y (t + 1)).min' (visited_nonempty y (t + 1)) +
        (visited y (t + 1)).max' (visited_nonempty y (t + 1))) / 2| ≤
        L' * |y (t + 1) - y s| + C := by
    intro t s hs
    have hu_eq : u (t + 1) = feedbackLaw (t + 1) (fun i => y i) := hu (t + 1)
    let x : Fin (t + 1) → ℝ := fun j => y j.1
    let z : Fin (t + 1) → ℝ := fun j =>
      y (j.1 + 1) - feedbackLaw j.1 (fun i => y i.1)
    have hspec := nearestPair_spec (y (t + 1)) x z t le_rfl
    obtain ⟨⟨j₀, _, hd₀, hz₀⟩, hmin⟩ := hspec
    have hz_eq : ∀ j : Fin (t + 1), z j = f (y j.1) + w (j.1 + 1) := by
      intro j
      dsimp only [z]
      rw [← hu j.1, hdyn j.1]
      ring
    have hmid_eq : (minPrefix (t + 1) (fun i => y i) + maxPrefix (t + 1) (fun i => y i)) / 2 =
        ((visited y (t + 1)).min' (visited_nonempty y (t + 1)) +
          (visited y (t + 1)).max' (visited_nonempty y (t + 1))) / 2 := by
      rw [minPrefix_eq_min', maxPrefix_eq_max']
    have hu_unfold : u (t + 1) =
        ((visited y (t + 1)).min' (visited_nonempty y (t + 1)) +
          (visited y (t + 1)).max' (visited_nonempty y (t + 1))) / 2 - z j₀ := by
      rw [hu_eq]
      simp only [feedbackLaw, Fin.val_last, Fin.val_castSucc, Fin.val_succ]
      rw [hmid_eq, ← hz₀]
    have hdiff : y (t + 2) - ((visited y (t + 1)).min' (visited_nonempty y (t + 1)) +
        (visited y (t + 1)).max' (visited_nonempty y (t + 1))) / 2 =
        (f (y (t + 1)) - f (y j₀.1)) + (w (t + 2) - w (j₀.1 + 1)) := by
      rw [hdyn (t + 1), hu_unfold, hz_eq j₀]
      ring
    have hd_le : |y (t + 1) - y j₀.1| ≤ |y (t + 1) - y s| := by
      have := hmin ⟨s, hs⟩ (Nat.le_of_lt_succ hs)
      rwa [hd₀] at this
    have h1 : |f (y (t + 1)) - f (y j₀.1)| ≤ L' * (|y (t + 1) - y s| + a) :=
      le_trans (ha _ _) (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have h2 : |w (t + 2) - w (j₀.1 + 1)| ≤ W + W :=
      le_trans (abs_sub _ _) (add_le_add (hw _) (hw _))
    calc |y (t + 2) - ((visited y (t + 1)).min' (visited_nonempty y (t + 1)) +
            (visited y (t + 1)).max' (visited_nonempty y (t + 1))) / 2|
        = |(f (y (t + 1)) - f (y j₀.1)) + (w (t + 2) - w (j₀.1 + 1))| := by rw [hdiff]
      _ ≤ |f (y (t + 1)) - f (y j₀.1)| + |w (t + 2) - w (j₀.1 + 1)| := abs_add_le _ _
      _ ≤ L' * (|y (t + 1) - y s| + a) + (W + W) := add_le_add h1 h2
      _ = L' * |y (t + 1) - y s| + C := by dsimp only [C]; ring
  -- Diameter increase bound: Δ_{t+1} ≤ L' * |y t - y s| + C - diam y t / 2.
  have hdiam_step : ∀ t : ℕ, ∀ s < t + 1,
      diam y (t + 2) - diam y (t + 1) ≤
        max 0 (L' * |y (t + 1) - y s| + C - diam y (t + 1) / 2) := by
    intro t s hs
    set a1 := (visited y (t + 1)).min' (visited_nonempty y (t + 1))
    set b1 := (visited y (t + 1)).max' (visited_nonempty y (t + 1))
    have hmid := hstep_mid t s hs
    by_cases hgt : b1 < y (t + 2)
    · have hmax2 : (visited y (t + 2)).max' (visited_nonempty y (t + 2)) = y (t + 2) := by
        apply le_antisymm
        · apply Finset.max'_le
          intro x hx
          rw [visited_succ, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact le_rfl
          · exact le_of_lt (lt_of_le_of_lt (Finset.le_max' _ _ hx) hgt)
        · exact Finset.le_max' _ _ (by rw [visited_succ]; exact Finset.mem_insert_self _ _)
      have hmin2 : (visited y (t + 2)).min' (visited_nonempty y (t + 2)) = a1 := by
        apply le_antisymm
        · exact Finset.min'_le _ _
            (by rw [visited_succ]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ _))
        · apply Finset.le_min'
          intro x hx
          rw [visited_succ, Finset.mem_insert] at hx
          rcases hx with rfl | hx
          · exact le_of_lt (lt_of_le_of_lt (Finset.min'_le _ _ (Finset.max'_mem _ _)) hgt)
          · exact Finset.min'_le _ _ hx
      have hΔ : diam y (t + 2) - diam y (t + 1) = y (t + 2) - b1 := by
        unfold diam; rw [hmax2, hmin2]; ring
      have habs : y (t + 2) - (a1 + b1) / 2 ≤ L' * |y (t + 1) - y s| + C :=
        (abs_le.mp hmid).2
      have hD : diam y (t + 1) = b1 - a1 := rfl
      exact le_trans (by linarith) (le_max_right _ _)
    · by_cases hlt : y (t + 2) < a1
      · have hmin2 : (visited y (t + 2)).min' (visited_nonempty y (t + 2)) = y (t + 2) := by
          apply le_antisymm
          · exact Finset.min'_le _ _ (by rw [visited_succ]; exact Finset.mem_insert_self _ _)
          · apply Finset.le_min'
            intro x hx
            rw [visited_succ, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact le_rfl
            · exact le_of_lt (lt_of_lt_of_le hlt (Finset.min'_le _ _ hx))
        have hmax2 : (visited y (t + 2)).max' (visited_nonempty y (t + 2)) = b1 := by
          apply le_antisymm
          · apply Finset.max'_le
            intro x hx
            rw [visited_succ, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact le_of_lt (lt_of_lt_of_le hlt (Finset.min'_le _ _ (Finset.max'_mem _ _)))
            · exact Finset.le_max' _ _ hx
          · exact Finset.le_max' _ _
              (by rw [visited_succ]; exact Finset.mem_insert_of_mem (Finset.max'_mem _ _))
        have hΔ : diam y (t + 2) - diam y (t + 1) = a1 - y (t + 2) := by
          unfold diam; rw [hmax2, hmin2]; ring
        have habs : (a1 + b1) / 2 - y (t + 2) ≤ L' * |y (t + 1) - y s| + C := by
          linarith [(abs_le.mp hmid).1]
        have hD : diam y (t + 1) = b1 - a1 := rfl
        exact le_trans (by linarith) (le_max_right _ _)
      · push Not at hgt hlt
        have hmax2 : (visited y (t + 2)).max' (visited_nonempty y (t + 2)) = b1 := by
          apply le_antisymm
          · apply Finset.max'_le
            intro x hx
            rw [visited_succ, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact hgt
            · exact Finset.le_max' _ _ hx
          · exact Finset.le_max' _ _
              (by rw [visited_succ]; exact Finset.mem_insert_of_mem (Finset.max'_mem _ _))
        have hmin2 : (visited y (t + 2)).min' (visited_nonempty y (t + 2)) = a1 := by
          apply le_antisymm
          · exact Finset.min'_le _ _
              (by rw [visited_succ]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ _))
          · apply Finset.le_min'
            intro x hx
            rw [visited_succ, Finset.mem_insert] at hx
            rcases hx with rfl | hx
            · exact hlt
            · exact Finset.min'_le _ _ hx
        have hΔ : diam y (t + 2) - diam y (t + 1) = 0 := by
          unfold diam; rw [hmax2, hmin2]; ring
        rw [hΔ]
        exact le_max_left _ _
  -- Step 1: Prove diam y is bounded above.
  have hdiam_bdd : BddAbove (range (diam y)) := by
    by_contra hunbdd
    have hunbdd' : ∀ R : ℝ, ∀ T : ℕ, ∃ t ≥ T, R < diam y t := by
      intro R T
      by_contra h
      push Not at h
      apply hunbdd
      refine ⟨max R (diam y T), ?_⟩
      rintro _ ⟨t, rfl⟩
      rcases le_or_gt T t with hle | hlt
      · exact le_trans (h t hle) (le_max_left _ _)
      · exact le_trans (diam_mono y (le_of_lt hlt)) (le_max_right _ _)
    obtain ⟨δ, hδ, η, hη, hquad⟩ := quad_step_contraction hL1 hL2
    obtain ⟨T₀, hT₀_ge, hT₀_gt⟩ := hunbdd' (max 1 (C / δ)) 1
    have hD_pos : ∀ t ≥ T₀, 0 < diam y t := fun t ht => by
      have h1 : (1 : ℝ) < diam y T₀ := lt_of_le_of_lt (le_max_left 1 (C / δ)) hT₀_gt
      linarith [diam_mono y ht]
    have hC_le : ∀ t ≥ T₀, C ≤ δ * diam y t := fun t ht => by
      have h1 : C / δ < diam y t :=
        lt_of_lt_of_le (lt_of_le_of_lt (le_max_right 1 (C / δ)) hT₀_gt) (diam_mono y ht)
      linarith [(div_lt_iff₀ hδ).mp h1]
    -- Helper: if t ≥ T₀, GapLe (visited y t) (M * diam y t), M ∈ [0, 1], and diam increases,
    -- then Δ ≤ (M - η) * diam y (t + 1).
    have hstep_gap : ∀ t ≥ T₀, ∀ M : ℝ, 0 ≤ M → M ≤ 1 →
        GapLe (visited y t) (visited_nonempty y t) (M * diam y t) →
        diam y t < diam y (t + 1) →
        diam y (t + 1) - diam y t ≤ (M - η) * diam y (t + 1) := by
      intro t ht M hM0 hM1 hgap hinc
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hB0 : 0 ≤ M * diam y (t' + 1) := mul_nonneg hM0 (diam_nonneg y _)
      obtain ⟨s, hs, hdist⟩ := exists_prev_dist_le_of_gapLe y t' hB0 hgap
      have hstep := hdiam_step t' s hs
      have hΔ_pos : 0 < diam y (t' + 2) - diam y (t' + 1) := sub_pos.mpr hinc
      have hΔ_le : diam y (t' + 2) - diam y (t' + 1) ≤
          (L' * M + δ - 1 / 2) * diam y (t' + 1) := by
        have h1 : diam y (t' + 2) - diam y (t' + 1) ≤
            L' * |y (t' + 1) - y s| + C - diam y (t' + 1) / 2 := by
          rcases max_choice (0 : ℝ)
            (L' * |y (t' + 1) - y s| + C - diam y (t' + 1) / 2) with h | h
          · rw [h] at hstep; linarith
          · rwa [h] at hstep
        have hC := hC_le (t' + 1) ht
        nlinarith
      have hq := hquad M (diam y (t' + 1)) (diam y (t' + 2) - diam y (t' + 1))
        hM0 hM1 (hD_pos _ ht) hΔ_pos hΔ_le
      linarith
    -- Induction on k: ∃ T ≥ T₀, GapLe (visited y T) ((1 - k * η) * diam y T).
    have hind : ∀ k : ℕ, ∃ T ≥ T₀,
        GapLe (visited y T) (visited_nonempty y T) ((1 - (k : ℝ) * η) * diam y T) := by
      intro k
      induction k with
      | zero =>
        refine ⟨T₀, le_rfl, ?_⟩
        simpa using gapLe_diam y T₀
      | succ k ih =>
        obtain ⟨T, hT_ge, hT_gap⟩ := ih
        set M : ℝ := 1 - (k : ℝ) * η
        have hM_le1 : M ≤ 1 := by
          dsimp only [M]
          have : (0 : ℝ) ≤ (k : ℝ) * η := by positivity
          linarith
        have hM_pos : 0 < M := by
          have hDT := hD_pos T hT_ge
          have hmin_lt : (visited y T).min' (visited_nonempty y T) <
              (visited y T).max' (visited_nonempty y T) := by
            unfold diam at hDT; linarith
          obtain ⟨z, _, hz_gt, hz_le⟩ :=
            hT_gap _ (Finset.min'_mem _ _) hmin_lt
          have : 0 < M * diam y T := by linarith
          exact pos_of_mul_pos_left this (le_of_lt hDT)
        set M' : ℝ := M - η
        have hM'_eq : (1 - ((k + 1 : ℕ) : ℝ) * η) = M' := by
          dsimp only [M', M]; push_cast; ring
        rw [hM'_eq]
        by_cases hM'pos : 0 < M'
        · -- Subcase: M' > 0. Maintain GapLe (visited y t) (max (M * diam y T) (M' * diam y t)).
          have hinv : ∀ t ≥ T,
              GapLe (visited y t) (visited_nonempty y t)
                (max (M * diam y T) (M' * diam y t)) := by
            intro t ht
            induction t, ht using Nat.le_induction with
            | base =>
              exact gapLe_mono (le_max_left _ _) hT_gap
            | succ t ht iht =>
              have ht_T0 : t ≥ T₀ := le_trans hT_ge ht
              have hDt_ge : diam y T ≤ diam y t := diam_mono y ht
              have hB_le_M : max (M * diam y T) (M' * diam y t) ≤ M * diam y t := by
                apply max_le
                · exact mul_le_mul_of_nonneg_left hDt_ge (le_of_lt hM_pos)
                · exact mul_le_mul_of_nonneg_right (by dsimp only [M']; linarith) (diam_nonneg y t)
              have hgap_M : GapLe (visited y t) (visited_nonempty y t) (M * diam y t) :=
                gapLe_mono hB_le_M iht
              set Bnext := max (M * diam y T) (M' * diam y (t + 1))
              have hB_mono : max (M * diam y T) (M' * diam y t) ≤ Bnext :=
                max_le_max_left _ (mul_le_mul_of_nonneg_left (diam_mono y (Nat.le_succ t))
                  (le_of_lt hM'pos))
              have hgap_Bnext : GapLe (visited y t) (visited_nonempty y t) Bnext :=
                gapLe_mono hB_mono iht
              set at_ := (visited y t).min' (visited_nonempty y t)
              set bt_ := (visited y t).max' (visited_nonempty y t)
              simp only [visited_succ]
              by_cases hgt : bt_ < y (t + 1)
              · have hinc : diam y t < diam y (t + 1) := by
                  have hmax1 : bt_ < (visited y (t + 1)).max' (visited_nonempty y (t + 1)) :=
                    lt_of_lt_of_le hgt (Finset.le_max' _ _
                      (by rw [visited_succ]; exact Finset.mem_insert_self _ _))
                  have hmin1 : (visited y (t + 1)).min' (visited_nonempty y (t + 1)) ≤ at_ :=
                    Finset.min'_le _ _
                      (by rw [visited_succ]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ _))
                  unfold diam; linarith
                have hΔ_le := hstep_gap t ht_T0 M (le_of_lt hM_pos) hM_le1 hgap_M hinc
                have hstep_le : y (t + 1) - bt_ ≤ diam y (t + 1) - diam y t := by
                  have hmax1 : y (t + 1) ≤ (visited y (t + 1)).max' (visited_nonempty y (t + 1)) :=
                    Finset.le_max' _ _ (by rw [visited_succ]; exact Finset.mem_insert_self _ _)
                  have hmin1 : (visited y (t + 1)).min' (visited_nonempty y (t + 1)) ≤ at_ :=
                    Finset.min'_le _ _
                      (by rw [visited_succ]; exact Finset.mem_insert_of_mem (Finset.min'_mem _ _))
                  unfold diam; linarith
                exact gapLe_insert_gt hgt (le_trans (le_trans hstep_le hΔ_le) (le_max_right _ _))
                  hgap_Bnext
              · by_cases hlt : y (t + 1) < at_
                · have hinc : diam y t < diam y (t + 1) := by
                    have hmin1 : (visited y (t + 1)).min' (visited_nonempty y (t + 1)) < at_ :=
                      lt_of_le_of_lt (Finset.min'_le _ _
                        (by rw [visited_succ]; exact Finset.mem_insert_self _ _)) hlt
                    have hmax1 : bt_ ≤ (visited y (t + 1)).max' (visited_nonempty y (t + 1)) :=
                      Finset.le_max' _ _
                        (by rw [visited_succ]; exact Finset.mem_insert_of_mem (Finset.max'_mem _ _))
                    unfold diam; linarith
                  have hΔ_le := hstep_gap t ht_T0 M (le_of_lt hM_pos) hM_le1 hgap_M hinc
                  have hstep_le : at_ - y (t + 1) ≤ diam y (t + 1) - diam y t := by
                    have hmin1 :
                        (visited y (t + 1)).min' (visited_nonempty y (t + 1)) ≤ y (t + 1) :=
                      Finset.min'_le _ _ (by rw [visited_succ]; exact Finset.mem_insert_self _ _)
                    have hmax1 : bt_ ≤ (visited y (t + 1)).max' (visited_nonempty y (t + 1)) :=
                      Finset.le_max' _ _
                        (by rw [visited_succ]; exact Finset.mem_insert_of_mem (Finset.max'_mem _ _))
                    unfold diam; linarith
                  exact gapLe_insert_lt hlt (le_trans (le_trans hstep_le hΔ_le) (le_max_right _ _))
                    hgap_Bnext
                · push Not at hgt hlt
                  exact gapLe_insert_interior hlt hgt hgap_Bnext
          obtain ⟨T', hT'_ge, hT'_gt⟩ := hunbdd' ((M / M') * diam y T) T
          refine ⟨T', le_trans hT_ge hT'_ge, ?_⟩
          have hmax_eq : max (M * diam y T) (M' * diam y T') = M' * diam y T' := by
            apply max_eq_right
            have : M * diam y T < M' * diam y T' := by
              have h1 := mul_lt_mul_of_pos_left hT'_gt hM'pos
              have h2 : M' * (M / M' * diam y T) = M * diam y T := by field_simp
              linarith
            exact le_of_lt this
          simpa [hmax_eq] using hinv T' hT'_ge
        · -- Subcase: M' ≤ 0. Then diam y is constant for t ≥ T, contradicting unboundedness.
          push Not at hM'pos
          have hconst : ∀ t ≥ T, diam y t = diam y T ∧
              GapLe (visited y t) (visited_nonempty y t) (M * diam y t) := by
            intro t ht
            induction t, ht using Nat.le_induction with
            | base => exact ⟨rfl, hT_gap⟩
            | succ t ht iht =>
              have hnoinc : ¬ diam y t < diam y (t + 1) := by
                intro hinc
                have hΔ := hstep_gap t (le_trans hT_ge ht) M (le_of_lt hM_pos) hM_le1 iht.2 hinc
                have hpos : 0 < diam y (t + 1) - diam y t := sub_pos.mpr hinc
                have hneg : M' * diam y (t + 1) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg hM'pos (diam_nonneg y _)
                linarith
              have heq : diam y (t + 1) = diam y t :=
                le_antisymm (le_of_not_gt hnoinc) (diam_mono y (Nat.le_succ t))
              have hsub : visited y t ⊆ visited y (t + 1) := by
                rw [visited_succ]; exact Finset.subset_insert _ _
              have hmax_ge : (visited y t).max' (visited_nonempty y t) ≤
                  (visited y (t + 1)).max' (visited_nonempty y (t + 1)) :=
                Finset.max'_subset (visited_nonempty y t) hsub
              have hmin_le : (visited y (t + 1)).min' (visited_nonempty y (t + 1)) ≤
                  (visited y t).min' (visited_nonempty y t) :=
                Finset.min'_subset (visited_nonempty y t) hsub
              have hmax_eq : (visited y (t + 1)).max' (visited_nonempty y (t + 1)) =
                  (visited y t).max' (visited_nonempty y t) := by
                unfold diam at heq; linarith
              have hmin_eq : (visited y (t + 1)).min' (visited_nonempty y (t + 1)) =
                  (visited y t).min' (visited_nonempty y t) := by
                unfold diam at heq; linarith
              have hy_ge : (visited y t).min' (visited_nonempty y t) ≤ y (t + 1) := by
                rw [← hmin_eq]
                exact Finset.min'_le _ _ (by rw [visited_succ]; exact Finset.mem_insert_self _ _)
              have hy_le : y (t + 1) ≤ (visited y t).max' (visited_nonempty y t) := by
                rw [← hmax_eq]
                exact Finset.le_max' _ _ (by rw [visited_succ]; exact Finset.mem_insert_self _ _)
              refine ⟨heq.trans iht.1, ?_⟩
              rw [heq]
              simp only [visited_succ]
              exact gapLe_insert_interior hy_ge hy_le iht.2
          obtain ⟨T', hT'_ge, hT'_gt⟩ := hunbdd' (diam y T) T
          exact absurd (hconst T' hT'_ge).1 (ne_of_gt hT'_gt)
    -- Choose k with 1 < k * η to get a contradiction.
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / η)
    obtain ⟨T, hT_ge, hT_gap⟩ := hind k
    have hDT := hD_pos T hT_ge
    have hmin_lt : (visited y T).min' (visited_nonempty y T) <
        (visited y T).max' (visited_nonempty y T) := by
      unfold diam at hDT; linarith
    obtain ⟨z, _, hz_gt, hz_le⟩ := hT_gap _ (Finset.min'_mem _ _) hmin_lt
    have hkη : 1 < (k : ℝ) * η := (div_lt_iff₀ hη).mp hk
    have hneg : (1 - (k : ℝ) * η) * diam y T < 0 := by nlinarith
    linarith
  -- Step 2: Deduce BddAbove (range fun t => |y t| + |u t|) from BddAbove (range (diam y)).
  obtain ⟨M_D, hM_D⟩ := hdiam_bdd
  have hy_bdd : ∀ t, |y t| ≤ |y 0| + M_D := by
    intro t
    have h0_mem : y 0 ∈ visited y t :=
      Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ t), rfl⟩
    have ht_mem : y t ∈ visited y t :=
      Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t), rfl⟩
    have h0_min := Finset.min'_le _ _ h0_mem
    have h0_max := Finset.le_max' _ _ h0_mem
    have ht_min := Finset.min'_le _ _ ht_mem
    have ht_max := Finset.le_max' _ _ ht_mem
    have hd : diam y t ≤ M_D := hM_D ⟨t, rfl⟩
    have hsub : |y t - y 0| ≤ M_D := by
      rw [abs_le]; unfold diam at hd; constructor <;> linarith
    have htri : |y t| ≤ |y t - y 0| + |y 0| := by
      simpa using abs_add_le (y t - y 0) (y 0)
    linarith
  set M_y : ℝ := |y 0| + M_D
  refine ⟨M_y + (M_y + |f 0| + L' * (M_y + a) + W), ?_⟩
  rintro _ ⟨t, rfl⟩
  have hyt : |y t| ≤ M_y := hy_bdd t
  have hyt1 : |y (t + 1)| ≤ M_y := hy_bdd (t + 1)
  have hf_le : |f (y t)| ≤ |f 0| + L' * (M_y + a) := by
    have h1 := ha (y t) 0
    simp only [sub_zero] at h1
    have htri : |f (y t)| ≤ |f (y t) - f 0| + |f 0| := by
      simpa using abs_add_le (f (y t) - f 0) (f 0)
    nlinarith
  have hu_le : |u t| ≤ M_y + |f 0| + L' * (M_y + a) + W := by
    have heq : u t = y (t + 1) - f (y t) - w (t + 1) := by
      have := hdyn t; linarith
    rw [heq]
    have h1 : |y (t + 1) - f (y t) - w (t + 1)| ≤ |y (t + 1) - f (y t)| + |w (t + 1)| :=
      abs_sub _ _
    have h2 : |y (t + 1) - f (y t)| ≤ |y (t + 1)| + |f (y t)| := abs_sub _ _
    have hw1 : |w (t + 1)| ≤ W := hw (t + 1)
    linarith
  linarith

/-! ### Part 2: Adversary construction for `L ≥ 3/2 + √2` -/

private structure AdvState (L : ℝ) (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (n : ℕ) where
  ys : Fin (n + 2) → ℝ
  fs : Fin (n + 1) → ℝ
  a : ℝ
  b : ℝ
  ia : Fin (n + 2)
  ib : Fin (n + 2)
  fnbr : ℝ
  nbr : ℝ
  Δ : ℝ
  ha_le : ∀ i : Fin (n + 2), a ≤ ys i
  hb_ge : ∀ i : Fin (n + 2), ys i ≤ b
  hia : ys ia = a
  hib : ys ib = b
  hnbr_mem : ∃ i : Fin (n + 1), ys i.castSucc = nbr ∧ fs i = fnbr
  hprev_bounds : ∀ i : Fin (n + 1), |ys (Fin.last (n + 1)) - ys i.castSucc| =
    Δ + |nbr - ys i.castSucc|
  hΔ_ge : (√2 - 1) * (b - a) ≤ Δ
  hD_ge : (1 + 1 / √2) ^ n ≤ b - a
  hlip : ∀ i j : Fin (n + 1), |fs i - fs j| ≤ L * |ys i.castSucc - ys j.castSucc|
  hdyn : ∀ i : Fin (n + 1), ys i.succ = fs i + h i.1 (fun k => ys ⟨k.1, by omega⟩)

private def advInit (L : ℝ) (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (y₀ : ℝ) :
    AdvState L h 0 where
  ys := ![y₀, y₀ + 1]
  fs := ![y₀ + 1 - h 0 (fun _ => y₀)]
  a := y₀
  b := y₀ + 1
  ia := 0
  ib := 1
  fnbr := y₀ + 1 - h 0 (fun _ => y₀)
  nbr := y₀
  Δ := 1
  ha_le := fun i => by fin_cases i <;> simp
  hb_ge := fun i => by fin_cases i <;> simp
  hia := rfl
  hib := rfl
  hnbr_mem := ⟨0, rfl, rfl⟩
  hprev_bounds := fun i => by fin_cases i; simp
  hΔ_ge := by
    have hsq : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  hD_ge := by norm_num
  hlip := fun i j => by fin_cases i; fin_cases j; simp
  hdyn := fun i => by
    fin_cases i
    have hfun : (fun k : Fin 1 => (![y₀, y₀ + 1] : Fin 2 → ℝ) ⟨k.1, by omega⟩) = fun _ => y₀ := by
      ext k; fin_cases k; rfl
    change y₀ + 1 = (y₀ + 1 - h 0 (fun _ => y₀)) +
      h 0 (fun k : Fin 1 => (![y₀, y₀ + 1] : Fin 2 → ℝ) ⟨k.1, by omega⟩)
    rw [hfun]
    ring

private def advStep {L : ℝ} (hL : 3 / 2 + √2 ≤ L)
    (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) {n : ℕ} (S : AdvState L h n) :
    AdvState L h (n + 1) := by
  have hsqrt_pos : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hD_pos : 0 < S.b - S.a := by
    have h1 : (0 : ℝ) < (1 + 1 / √2) ^ n := by positivity
    linarith [S.hD_ge]
  set u_cur : ℝ := h (n + 1) S.ys
  set c_cur : ℝ := S.fnbr + u_cur
  set mid : ℝ := (S.a + S.b) / 2
  set sgn : ℝ := if mid ≤ c_cur then 1 else -1
  set f_cur : ℝ := S.fnbr + sgn * L * S.Δ
  set y_next : ℝ := f_cur + u_cur
  have hL_pos : 0 < L := by linarith
  have hΔ_pos : 0 < S.Δ := by
    have h1 : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    nlinarith [S.hΔ_ge]
  have hLΔ_sub : (1 / √2) * (S.b - S.a) ≤ L * S.Δ - (S.b - S.a) / 2 := by
    have h1 : (3 / 2 + √2) * (√2 - 1) - 1 / 2 = 1 / √2 := by
      have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp
      nlinarith
    have h2 : (3 / 2 + √2) * ((√2 - 1) * (S.b - S.a)) ≤ L * S.Δ := by
      have hsq : (1 : ℝ) < √2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
      have h3 : 0 ≤ (√2 - 1) * (S.b - S.a) := by nlinarith
      nlinarith [S.hΔ_ge]
    nlinarith
  have hstep_pos : 0 < L * S.Δ - (S.b - S.a) / 2 := by
    have : 0 < (1 / √2) * (S.b - S.a) := by positivity
    linarith
  let ys' : Fin (n + 3) → ℝ := Fin.snoc S.ys y_next
  let fs' : Fin (n + 2) → ℝ := Fin.snoc S.fs f_cur
  have hlip' : ∀ i j : Fin (n + 2), |fs' i - fs' j| ≤ L * |ys' i.castSucc - ys' j.castSucc| := by
    have hcur_lip : ∀ i : Fin (n + 1),
        |f_cur - S.fs i| ≤ L * |S.ys (Fin.last (n + 1)) - S.ys i.castSucc| := by
      intro i
      obtain ⟨j₀, hj₀_y, hj₀_f⟩ := S.hnbr_mem
      have h1 : |f_cur - S.fnbr| ≤ L * S.Δ := by
        have hsgn : |sgn| = 1 := by
          dsimp only [sgn]; split_ifs <;> norm_num
        have : f_cur - S.fnbr = sgn * (L * S.Δ) := by dsimp only [f_cur]; ring
        rw [this, abs_mul, hsgn, one_mul, abs_of_pos (mul_pos hL_pos hΔ_pos)]
      have h2 : |S.fnbr - S.fs i| ≤ L * |S.nbr - S.ys i.castSucc| := by
        rw [← hj₀_y, ← hj₀_f]
        exact S.hlip j₀ i
      calc |f_cur - S.fs i|
          = |(f_cur - S.fnbr) + (S.fnbr - S.fs i)| := by ring_nf
        _ ≤ |f_cur - S.fnbr| + |S.fnbr - S.fs i| := abs_add_le _ _
        _ ≤ L * S.Δ + L * |S.nbr - S.ys i.castSucc| := add_le_add h1 h2
        _ = L * (S.Δ + |S.nbr - S.ys i.castSucc|) := by ring
        _ = L * |S.ys (Fin.last (n + 1)) - S.ys i.castSucc| := by rw [← S.hprev_bounds i]
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp [fs', ys']
      · simp only [fs', ys', Fin.snoc_last, Fin.snoc_castSucc]
        exact hcur_lip j
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [fs', ys', Fin.snoc_last, Fin.snoc_castSucc]
        rw [abs_sub_comm, abs_sub_comm (S.ys i.castSucc)]
        exact hcur_lip i
      · simp only [fs', ys', Fin.snoc_castSucc]
        exact S.hlip i j
  have hdyn' : ∀ i : Fin (n + 2), ys' i.succ = fs' i + h i.1 (fun k => ys' ⟨k.1, by omega⟩) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [Fin.succ_last, Fin.val_last]
      have hfun : (fun k : Fin (n + 2) => ys' ⟨k.1, by omega⟩) = S.ys := by
        ext k
        have hk : (⟨k.1, by omega⟩ : Fin (n + 3)) = k.castSucc := rfl
        rw [hk]
        simp [ys']
      rw [hfun]
      simp only [ys', fs', Fin.snoc_last]
      rfl
    · simp only [Fin.val_castSucc]
      have hfun : (fun k : Fin (i.1 + 1) => ys' ⟨k.1, by omega⟩) =
          (fun k : Fin (i.1 + 1) => S.ys ⟨k.1, by omega⟩) := by
        ext k
        have hk : (⟨k.1, by omega⟩ : Fin (n + 3)) = (⟨k.1, by omega⟩ : Fin (n + 2)).castSucc := rfl
        rw [hk]
        simp only [ys', Fin.snoc_castSucc]
      rw [hfun]
      have hsucc : ys' i.castSucc.succ = S.ys i.succ := by
        have hk : i.castSucc.succ = i.succ.castSucc := rfl
        rw [hk]
        simp only [ys', Fin.snoc_castSucc]
      rw [hsucc]
      simp only [fs', Fin.snoc_castSucc]
      exact S.hdyn i
  have hratio_step : ∀ Δ' : ℝ, (1 / √2) * (S.b - S.a) ≤ Δ' →
      (√2 - 1) * (S.b - S.a + Δ') ≤ Δ' ∧ (1 + 1 / √2) ^ (n + 1) ≤ S.b - S.a + Δ' := by
    intro Δ' hΔ'
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    constructor
    · have hmul : (√2 - 1) * (1 + 1 / √2) = 1 / √2 := by
        field_simp; nlinarith
      have h1 : (√2 - 1) ≤ 1 := by
        have : √2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        linarith
      have h2 : (√2 - 1) * (S.b - S.a) = (2 - √2) * ((1 / √2) * (S.b - S.a)) := by
        field_simp; nlinarith
      have h3 : (2 - √2) * Δ' = (1 - (√2 - 1)) * Δ' := by ring
      have h4 : (0 : ℝ) < 2 - √2 := by
        have : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      nlinarith
    · rw [pow_succ]
      have h1 : (1 + 1 / √2) ^ n * (1 + 1 / √2) ≤ (S.b - S.a) * (1 + 1 / √2) := by
        exact mul_le_mul_of_nonneg_right S.hD_ge (by positivity)
      linarith
  by_cases hcmp : mid ≤ c_cur
  · -- Right jump: y_next > S.b.
    have hsgn1 : sgn = 1 := by simp [sgn, hcmp]
    have hy_gt : S.b < y_next := by
      have : y_next = c_cur + L * S.Δ := by
        dsimp only [y_next, f_cur, c_cur]; rw [hsgn1]; ring
      dsimp only [mid] at hcmp
      linarith
    have hΔ'_ge : (1 / √2) * (S.b - S.a) ≤ y_next - S.b := by
      have : y_next = c_cur + L * S.Δ := by
        dsimp only [y_next, f_cur, c_cur]; rw [hsgn1]; ring
      dsimp only [mid] at hcmp
      linarith
    obtain ⟨hΔ_next, hD_next⟩ := hratio_step (y_next - S.b) hΔ'_ge
    refine
      { ys := ys'
        fs := fs'
        a := S.a
        b := y_next
        ia := S.ia.castSucc
        ib := Fin.last (n + 2)
        fnbr := fs' S.ib
        nbr := S.b
        Δ := y_next - S.b
        ha_le := fun i => Fin.lastCases (by simp only [ys', Fin.snoc_last]; linarith)
          (fun i => by simp only [ys', Fin.snoc_castSucc]; exact S.ha_le i) i
        hb_ge := fun i => Fin.lastCases (by simp only [ys', Fin.snoc_last]; exact le_rfl)
          (fun i => by
            simp only [ys', Fin.snoc_castSucc]
            exact le_trans (S.hb_ge i) (le_of_lt hy_gt)) i
        hia := by simp [ys', S.hia]
        hib := by simp [ys']
        hnbr_mem := ⟨S.ib, by simp [ys', S.hib], rfl⟩
        hprev_bounds := fun i => by
          simp only [ys', Fin.snoc_last, Fin.snoc_castSucc]
          have hle : S.ys i ≤ S.b := S.hb_ge i
          rw [abs_of_pos (by linarith), abs_of_nonneg (sub_nonneg.mpr hle)]
          ring
        hΔ_ge := by linarith
        hD_ge := by linarith
        hlip := hlip'
        hdyn := hdyn' }
  · -- Left jump: y_next < S.a.
    push Not at hcmp
    have hsgn1 : sgn = -1 := by simp [sgn, not_le_of_gt hcmp]
    have hy_lt : y_next < S.a := by
      have : y_next = c_cur - L * S.Δ := by
        dsimp only [y_next, f_cur, c_cur]; rw [hsgn1]; ring
      dsimp only [mid] at hcmp
      linarith
    have hΔ'_ge : (1 / √2) * (S.b - S.a) ≤ S.a - y_next := by
      have : y_next = c_cur - L * S.Δ := by
        dsimp only [y_next, f_cur, c_cur]; rw [hsgn1]; ring
      dsimp only [mid] at hcmp
      linarith
    obtain ⟨hΔ_next, hD_next⟩ := hratio_step (S.a - y_next) hΔ'_ge
    refine
      { ys := ys'
        fs := fs'
        a := y_next
        b := S.b
        ia := Fin.last (n + 2)
        ib := S.ib.castSucc
        fnbr := fs' S.ia
        nbr := S.a
        Δ := S.a - y_next
        ha_le := fun i => Fin.lastCases (by simp only [ys', Fin.snoc_last]; exact le_rfl)
          (fun i => by
            simp only [ys', Fin.snoc_castSucc]
            exact le_trans (le_of_lt hy_lt) (S.ha_le i)) i
        hb_ge := fun i => Fin.lastCases (by simp only [ys', Fin.snoc_last]; linarith)
          (fun i => by simp only [ys', Fin.snoc_castSucc]; exact S.hb_ge i) i
        hia := by simp [ys']
        hib := by simp [ys', S.hib]
        hnbr_mem := ⟨S.ia, by simp [ys', S.hia], rfl⟩
        hprev_bounds := fun i => by
          simp only [ys', Fin.snoc_last, Fin.snoc_castSucc]
          have hge : S.a ≤ S.ys i := S.ha_le i
          rw [abs_of_neg (by linarith), abs_of_nonpos (sub_nonpos.mpr hge)]
          ring
        hΔ_ge := by linarith
        hD_ge := by linarith
        hlip := hlip'
        hdyn := hdyn' }

private def advSeq {L : ℝ} (hL : 3 / 2 + √2 ≤ L)
    (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (y₀ : ℝ) : (n : ℕ) → AdvState L h n
  | 0 => advInit L h y₀
  | n + 1 => advStep hL h (advSeq hL h y₀ n)

private lemma advSeq_ys_succ {L : ℝ} (hL : 3 / 2 + √2 ≤ L)
    (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (y₀ : ℝ) (n : ℕ) (i : Fin (n + 2)) :
    (advSeq hL h y₀ (n + 1)).ys i.castSucc = (advSeq hL h y₀ n).ys i := by
  dsimp only [advSeq, advStep]
  split_ifs <;> simp

private lemma advSeq_fs_succ {L : ℝ} (hL : 3 / 2 + √2 ≤ L)
    (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (y₀ : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    (advSeq hL h y₀ (n + 1)).fs i.castSucc = (advSeq hL h y₀ n).fs i := by
  dsimp only [advSeq, advStep]
  split_ifs <;> simp

private lemma advSeq_ys_stable {L : ℝ} (hL : 3 / 2 + √2 ≤ L)
    (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (y₀ : ℝ) {m n : ℕ} (hmn : m ≤ n) (i : Fin (m + 2)) :
    (advSeq hL h y₀ n).ys ⟨i.1, by omega⟩ = (advSeq hL h y₀ m).ys i := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have h1 := advSeq_ys_succ hL h y₀ n ⟨i.1, by omega⟩
    simpa [Fin.castSucc] using h1.trans ih

private lemma advSeq_fs_stable {L : ℝ} (hL : 3 / 2 + √2 ≤ L)
    (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (y₀ : ℝ) {m n : ℕ} (hmn : m ≤ n) (i : Fin (m + 1)) :
    (advSeq hL h y₀ n).fs ⟨i.1, by omega⟩ = (advSeq hL h y₀ m).fs i := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    have h1 := advSeq_fs_succ hL h y₀ n ⟨i.1, by omega⟩
    simpa [Fin.castSucc] using h1.trans ih

/-- **No feedback stabilises every system with uncertainty at least `3/2 + √2`** (Xie and Guo,
IEEE Trans. Automat. Control 45 (2000); stated as Guo, Proc. ICM 2002, arXiv:math/0305011,
Theorem 4.1(ii)). Let `L ≥ 3/2 + √2` and `W > 0`. For every feedback law
`u_t = h_t(y_0, …, y_t)` with each `h_t` Lebesgue measurable, as in the source (so in
particular every Borel measurable law), and every initial value `y_0`, there are `f : ℝ → ℝ`
with generalized Lipschitz quasi-norm `‖f‖ ≤ L` and a noise sequence with `|w_t| ≤ W` such that
the closed loop `y_{t+1} = f(y_t) + u_t + w_{t+1}` is unbounded: `sup_t |y_t| = ∞`. The source
does not say how the noise is chosen, so letting the adversary choose it, as here, is the
weakest reading. -/
theorem exists_unbounded_of_le (L : ℝ) (hL : 3 / 2 + √2 ≤ L) (W : ℝ) (hW : 0 < W)
    (h : (t : ℕ) → (Fin (t + 1) → ℝ) → ℝ) (hh : ∀ t, NullMeasurable (h t) volume) (y₀ : ℝ) :
    ∃ f : ℝ → ℝ, (∀ L' > L, ∃ a : ℝ, ∀ x x', |f x - f x'| ≤ L' * (|x - x'| + a)) ∧
      ∃ w : ℕ → ℝ, (∀ t, |w t| ≤ W) ∧
      ∃ y u : ℕ → ℝ, y 0 = y₀ ∧ (∀ t, u t = h t (fun i => y i)) ∧
        (∀ t, y (t + 1) = f (y t) + u t + w (t + 1)) ∧
        ¬ BddAbove (range fun t => |y t|) := by
  have _ := hh
  have hL_pos : 0 < L := by
    have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  let y : ℕ → ℝ := fun t => (advSeq hL h y₀ t).ys ⟨t, by omega⟩
  let fseq : ℕ → ℝ := fun t => (advSeq hL h y₀ t).fs ⟨t, by omega⟩
  have hy_eq : ∀ n (i : Fin (n + 2)), (advSeq hL h y₀ n).ys i = y i.1 := by
    intro n i
    rcases le_or_gt i.1 n with hle | hgt
    · exact advSeq_ys_stable hL h y₀ hle ⟨i.1, by omega⟩
    · have hi : i = Fin.last (n + 1) := Fin.ext (by simp [Fin.last]; omega)
      subst hi
      rw [← advSeq_ys_succ hL h y₀ n (Fin.last (n + 1))]
      rfl
  have hfs_eq : ∀ n (i : Fin (n + 1)), (advSeq hL h y₀ n).fs i = fseq i.1 := by
    intro n i
    exact advSeq_fs_stable hL h y₀ (Nat.le_of_lt_succ i.2) ⟨i.1, by omega⟩
  have hfseq_lip : ∀ m n : ℕ, |fseq m - fseq n| ≤ L * |y m - y n| := by
    intro m n
    set N := max m n
    have hm : m < N + 1 := by omega
    have hn : n < N + 1 := by omega
    have h1 := (advSeq hL h y₀ N).hlip ⟨m, hm⟩ ⟨n, hn⟩
    rw [hfs_eq, hfs_eq, hy_eq, hy_eq] at h1
    exact h1
  -- McShane–Whitney L-Lipschitz extension of (y, fseq) to all of ℝ.
  let f : ℝ → ℝ := fun x => sInf (range fun n => fseq n + L * |x - y n|)
  have hf_bddBelow : ∀ x : ℝ, BddBelow (range fun n => fseq n + L * |x - y n|) := by
    intro x
    refine ⟨fseq 0 - L * |x - y 0|, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h1 : fseq 0 - fseq n ≤ L * |y 0 - y n| := le_trans (le_abs_self _) (hfseq_lip 0 n)
    have h2 : |y 0 - y n| ≤ |x - y 0| + |x - y n| := by
      have : y 0 - y n = (x - y n) - (x - y 0) := by ring
      rw [this]
      linarith [abs_sub (x - y n) (x - y 0)]
    nlinarith
  have hf_on_y : ∀ m : ℕ, f (y m) = fseq m := by
    intro m
    apply le_antisymm
    · exact csInf_le (hf_bddBelow (y m)) ⟨m, by simp⟩
    · apply le_csInf (range_nonempty _)
      rintro _ ⟨n, rfl⟩
      have h1 : fseq m - fseq n ≤ L * |y m - y n| := le_trans (le_abs_self _) (hfseq_lip m n)
      linarith
  have hf_lip : ∀ x x' : ℝ, |f x - f x'| ≤ L * |x - x'| := by
    have hle : ∀ x x' : ℝ, f x - f x' ≤ L * |x - x'| := by
      intro x x'
      have h1 : f x - L * |x - x'| ≤ f x' := by
        apply le_csInf (range_nonempty _)
        rintro _ ⟨n, rfl⟩
        have hcs : f x ≤ fseq n + L * |x - y n| := csInf_le (hf_bddBelow x) ⟨n, rfl⟩
        have htri : |x - y n| ≤ |x - x'| + |x' - y n| := by
          have : x - y n = (x - x') + (x' - y n) := by ring
          rw [this]; exact abs_add_le _ _
        nlinarith
      linarith
    intro x x'
    have h1 := hle x' x
    rw [abs_sub_comm] at h1
    exact abs_le.mpr ⟨by linarith, hle x x'⟩
  refine ⟨f, ?_, fun _ => 0, fun _ => by simp [le_of_lt hW],
    y, fun t => h t (fun i => y i), ?_, fun _ => rfl, ?_, ?_⟩
  · intro L' hL'
    refine ⟨0, fun x x' => ?_⟩
    rw [add_zero]
    exact le_trans (hf_lip x x') (mul_le_mul_of_nonneg_right (le_of_lt hL') (abs_nonneg _))
  · dsimp only [y, advSeq, advInit]; rfl
  · intro t
    rw [add_zero, hf_on_y t]
    have hd := (advSeq hL h y₀ t).hdyn ⟨t, Nat.lt_succ_self t⟩
    rw [hy_eq, hfs_eq] at hd
    simp only [Fin.val_succ] at hd
    rw [hd]
    congr 1
    congr 1
    ext k
    exact hy_eq t ⟨k.1, by omega⟩
  · rintro ⟨M, hM⟩
    have hbase : 1 < 1 + 1 / √2 := by
      have : (0 : ℝ) < √2 := Real.sqrt_pos.mpr (by norm_num)
      linarith [one_div_pos.mpr this]
    have hbound : ∀ n : ℕ, (1 + 1 / √2) ^ n ≤ 2 * M := by
      intro n
      set S := advSeq hL h y₀ n
      have hya : |y S.ia.1| ≤ M := hM ⟨S.ia.1, rfl⟩
      have hyb : |y S.ib.1| ≤ M := hM ⟨S.ib.1, rfl⟩
      rw [← hy_eq n S.ia, S.hia] at hya
      rw [← hy_eq n S.ib, S.hib] at hyb
      have hba : S.b - S.a ≤ 2 * M := by
        linarith [(abs_le.mp hya).1, (abs_le.mp hyb).2]
      exact le_trans S.hD_ge hba
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (2 * M + 1) by
      have h0 : 0 ≤ M := le_trans (abs_nonneg (y 0)) (hM ⟨0, rfl⟩)
      positivity) (show (1 + 1 / √2)⁻¹ < 1 by exact inv_lt_one_of_one_lt₀ hbase)
    have h0 : 0 ≤ M := le_trans (abs_nonneg (y 0)) (hM ⟨0, rfl⟩)
    have hpow_pos : 0 < (1 + 1 / √2) ^ n := by positivity
    rw [inv_pow, inv_lt_comm₀ hpow_pos (by positivity)] at hn
    have hinv : (1 / (2 * M + 1))⁻¹ = 2 * M + 1 := by field_simp
    rw [hinv] at hn
    linarith [hbound n]

end

end MathlibExt.Analysis.Control.FeedbackCapabilityWanted
