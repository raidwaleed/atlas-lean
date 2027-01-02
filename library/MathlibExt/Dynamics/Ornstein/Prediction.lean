/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ornstein.Clock

/-!
# Simultaneous prediction with arbitrarily small error

Keep a finite set of window tests with a common positive margin below their budgets.
To add one test use a small part of this margin for typical sets, truncation, the control
letters and synchronization. All block lengths are fixed before the final horizon grows.
-/

noncomputable section

namespace MathlibExt.Dynamics.Ornstein

open Finset Filter _root_.InformationTheory MathlibExt.Probability.FiniteProbability

variable {A B : Type*} [Fintype A] [Fintype B] {p : PMF A} {q : PMF B}
  {Ts : Finset (Test A B)}

private def Feasible (p : PMF A) (q : PMF B) (Ts : Finset (Test A B)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, ∃ D : Table A B, D.Law p q n ∧
    ∀ T ∈ Ts, D.cost n T ≤ (T.budget - ε) * n

private lemma iid_words (p : PMF A) (n : ℕ) :
    ∃ x, Iid p n (words p n) x := by
  obtain ⟨a, -⟩ := p.support_nonempty
  refine ⟨fun w i => if hi : i < n then w ⟨i, hi⟩ else a, fun f => ?_⟩
  refine Weights.congr _ fun w _ => congrArg f ?_
  ext i; simp [cut]

private lemma Feasible.empty (p : PMF A) (q : PMF B) : Feasible p q ∅ := by
  refine ⟨1, one_pos, Eventually.of_forall fun n => ?_⟩
  obtain ⟨x, hx⟩ := iid_words p n
  obtain ⟨y, hy⟩ := iid_words q n
  let D : Table A B := ⟨(Fin n → A) × (Fin n → B), (words p n).prod (words q n),
    fun z => x z.1, fun z => y z.2⟩
  refine ⟨D, ⟨fun f => ?_, fun f => ?_⟩, by simp⟩
  · simp only [D, Weights.avg_prod]
    simpa [Weights.avg, expectation_const (words q n).total] using hx f
  · simp only [D, Weights.avg_prod, hy f]
    exact expectation_const (words p n).total _

open Classical in
private lemma Feasible.swap (h : Feasible p q Ts) : Feasible q p (Ts.image Test.swap) := by
  obtain ⟨ε, hε, h⟩ := h
  refine ⟨ε, hε, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨D, law, hD⟩ := hn
  refine ⟨D.swap, ⟨law.2, law.1⟩, ?_⟩
  intro T hT
  obtain ⟨T, hmem, rfl⟩ := mem_image.mp hT
  exact hD _ hmem

private lemma eventually_small {δ : ℝ} (hd : 0 < δ) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c ≤ δ * n :=
  ((tendsto_const_mul_atTop_of_pos hd).mpr tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop c)

open Classical in
private lemma Feasible.extend (h : Feasible p q Ts) (he : shannonEntropy p = shannonEntropy q)
    (hp : 0 < shannonEntropy p) {b : ℝ} (hb : 0 < b) :
    ∃ f : Rule A B, Feasible p q (insert (f.test b hb) Ts) := by
  obtain ⟨ε, hε, h⟩ := h
  obtain ⟨δ, hd, hδ⟩ := exists_between (show 0 < min 1 (min (ε / 5) (b / 8)) by positivity)
  obtain ⟨hd1, hdε, hdb⟩ := (show δ < 1 ∧ δ < ε / 5 ∧ δ < b / 8 by
    simpa only [lt_min_iff] using hδ)
  obtain ⟨a, ha, ha'⟩ := marker p hp
  let c := (1 - (p a).toReal)⁻¹
  have hc : 1 ≤ (1 - (p a).toReal) * c := (mul_inv_cancel₀ (sub_pos.mpr ha').ne').ge
  have hlarge : ∀ᶠ n : ℕ in atTop, ∀ T ∈ Ts, 2 * T.len + c ≤ δ * n :=
    (eventually_all_finset Ts).mpr fun _ _ => eventually_small hd _
  obtain ⟨n, hn, ⟨D, law, hD⟩, hL, hcn, ⟨m, hm, hgap, R, C, d, hR, hC, hd0, hr, hs⟩⟩ :=
    ((eventually_gt_atTop 0).and (h.and (hlarge.and ((eventually_small hd c).and
      (typical_blocks p q he hp (Ts.card+1) hd hd1))))).exists
  obtain ⟨U, g, hU, hu, herr⟩ := D.predictive law Ts hm hgap R C hR hC hd0 hr hs
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 ≤ 1 - (p a).toReal ^ n := sub_nonneg.mpr (pow_le_one₀ ha.le ha'.le)
  have h1 : 1 - (p a).toReal ^ n < 1 := sub_lt_self _ (pow_pos ha _)
  obtain ⟨j, hj, hmj⟩ := ((eventually_ge_atTop 1).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).eventually (ge_mem_nhds hd))).exists
  have hrun := (Clock.loss_bound a g U hm).renew hU.1 hn (b := 5*δ) (by positivity) hc
  have hnew : ∀ k, (Clock.loss a g).expected (U.roll a n k) k ≤ 5 * δ * (k + (n : ℝ)) := by
    apply hrun
    rw [Weights.avg, expectation_add, expectation_const_mul, expectation_const U.w.total]
    rw [Weights.avg] at herr
    linarith [mul_le_mul_of_nonneg_right herr hn'.le]
  have hold (T) (ht : T ∈ Ts) (k : ℕ) :
      (U.roll a n k).cost k T ≤ (T.budget - 2*δ) * (k + (n : ℝ)) := by
    have hn0 : 0 ≤ D.cost n T := (expectation_const D.w.total 0).symm.le.trans
      (D.w.mono fun i _ => T.nonneg _ _ _)
    have he' : ε ≤ T.budget := by nlinarith [hD T ht]
    apply (T.bound a n U).renew hU.1 hn (by linarith) hc _ k
    rw [Weights.avg, expectation_add, expectation_const U.w.total]
    change U.cost n T + _ + _ ≤ _
    linarith [hu T ht, hD T ht, hL T ht, mul_lt_mul_of_pos_right hdε hn']
  refine ⟨Clock.rule a g (j*n), δ, hd, ?_⟩
  have htail : ∀ᶠ k : ℕ in atTop, ∀ T ∈ Ts, (T.budget - 2*δ) * n ≤ δ * k :=
    (eventually_all_finset Ts).mpr fun _ _ => eventually_small hd _
  filter_upwards [htail, eventually_ge_atTop (j*n),
    eventually_small hd (5 * δ * n + ((j*n : ℕ) : ℝ))] with k hk hkj hk'
  have hlaw := U.law_roll a n hU hn k
  refine ⟨U.roll a n k, hlaw, fun T ht => ?_⟩
  rcases mem_insert.mp ht with rfl | ht
  · have hscore := Clock.score a g _ p hlaw.1 hb j (Nat.le_mul_of_pos_left _ hj) hkj h0 hmj hd.le
    change _ ≤ (b - δ) * k
    linarith [hnew k, mul_le_mul_of_nonneg_right hdb.le (Nat.cast_nonneg (α := ℝ) k)]
  · linarith [hold T ht k, hk T ht]

-- One step in each direction; no symmetry of the alphabets is required.
open Classical in
private lemma Feasible.both (h : Feasible p q Ts) (he : shannonEntropy p = shannonEntropy q)
    (hp : 0 < shannonEntropy p) {b : ℝ} (hb : 0 < b) :
    ∃ (U : Finset (Test A B)) (f : Rule A B) (g : Rule B A),
      Feasible p q U ∧ Ts ⊆ U ∧ f.test b hb ∈ U ∧ (g.test b hb).swap ∈ U := by
  obtain ⟨f, hf⟩ := h.extend he hp hb
  obtain ⟨g, hg⟩ := hf.swap.extend he.symm (he ▸ hp) hb
  refine ⟨_, f, g, hg.swap, fun T ht => ?_, ?_, ?_⟩
  · exact mem_image.mpr ⟨T.swap, mem_insert_of_mem
      (mem_image.mpr ⟨T, mem_insert_of_mem ht, rfl⟩), rfl⟩
  · exact mem_image.mpr ⟨(f.test b hb).swap, mem_insert_of_mem
      (mem_image.mpr ⟨_, mem_insert_self _ _, rfl⟩), rfl⟩
  · exact mem_image_of_mem _ (mem_insert_self _ _)

/-- For laws `p` and `q` on finite alphabets with equal, positive Shannon entropies, there
are couplings of iid words of lengths `3 * L i`, where `L i` is positive and tends to infinity,
and sequences of local prediction rules in both directions. For each fixed `j`, for all
sufficiently large `i`, the expected number of failures of the `j`th rule over `3 * L i`
starting positions is at most `2⁻ʲ * (3 * L i)` in each direction. -/
public theorem predictors (p : PMF A) (q : PMF B) (he : shannonEntropy p = shannonEntropy q)
    (hp : 0 < shannonEntropy p) :
    ∃ (f : ℕ → Rule A B) (g : ℕ → Rule B A) (D : ℕ → Table A B) (L : ℕ → ℕ),
      Tendsto L atTop atTop ∧ (∀ i, 0 < L i) ∧ (∀ i, (D i).Law p q (3 * L i)) ∧
      ∀ j : ℕ, ∀ᶠ i : ℕ in atTop,
        (D i).cost (3 * L i) ((f j).test ((1/2 : ℝ)^j) (by positivity)) ≤
          (1/2 : ℝ)^j * ↑(3 * L i) ∧
        (D i).swap.cost (3 * L i) ((g j).test ((1/2 : ℝ)^j) (by positivity)) ≤
          (1/2 : ℝ)^j * ↑(3 * L i) := by
  classical
  let State := {Ts : Finset (Test A B) // Feasible p q Ts}
  have next (j : ℕ) (s : State) : ∃ (t : State) (f : Rule A B) (g : Rule B A),
      s.val ⊆ t.val ∧ f.test ((1/2 : ℝ)^j) (by positivity) ∈ t.val ∧
        (g.test ((1/2 : ℝ)^j) (by positivity)).swap ∈ t.val := by
    obtain ⟨U, f, g, hu, hh⟩ := s.property.both he hp (show 0 < (1/2 : ℝ)^j by positivity)
    exact ⟨⟨U, hu⟩, f, g, hh⟩
  choose step f g hstep using next
  let s : ℕ → State := Nat.rec ⟨∅, Feasible.empty p q⟩ step
  have mono : Monotone (fun j => (s j).val) :=
    monotone_nat_of_le_succ fun j => (hstep j (s j)).1
  have witness (i : ℕ) : ∃ (D : Table A B) (n : ℕ), i < n ∧ D.Law p q (3 * n) ∧
      ∀ T ∈ (s i).val, D.cost (3 * n) T ≤ T.budget * ↑(3 * n) := by
    obtain ⟨ε, hε, h⟩ := (s i).property
    have hm : Tendsto (fun n : ℕ => 3 * n) atTop atTop :=
      tendsto_atTop_mono (fun i => show i ≤ 3 * i by omega) tendsto_id
    obtain ⟨n, hn, D, hd, hc⟩ := ((eventually_gt_atTop i).and (hm.eventually h)).exists
    exact ⟨D, n, hn, hd, fun T ht => (hc T ht).trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ hε.le) (Nat.cast_nonneg _))⟩
  choose D L hw using witness
  refine ⟨fun j => f j (s j), fun j => g j (s j), D, L,
    tendsto_atTop_mono (fun i => (hw i).1.le) tendsto_id,
    fun i => Nat.zero_lt_of_lt (hw i).1, fun i => (hw i).2.1, fun j => ?_⟩
  filter_upwards [eventually_ge_atTop (j+1)] with i hi
  exact ⟨(hw i).2.2 _ (mono hi (hstep j (s j)).2.1), (hw i).2.2 _ (mono hi (hstep j (s j)).2.2)⟩

end MathlibExt.Dynamics.Ornstein
